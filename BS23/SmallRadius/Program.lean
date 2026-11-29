module

public import BS23.SmallRadius.RawAlg

/-!
# The sum-of-squares program of the small-radius algorithm

One round of the algorithm for [BS23, Theorem 1.3] hands the sum-of-squares solver a Boolean
program on the `n` remaining points `z₀, …, zₙ₋₁ ∈ ℚ^d`. Its variables (`BS23.SmallRadius.Lay`)
are, in this order,

* `wᵢ` for `i < n` (`Lay.wv`), the indicator of the cluster being found;
* `μₐ` for `a < d` (`Lay.mv`), its mean;
* `σ` (`Lay.sv`), its size;
* `C_α` for the exponent vectors `α` of degree at most `2s` (`Lay.cv`, the list `Lay.As`), the
  coefficients of `∑ᵢ wᵢ ⟨zᵢ - μ, v⟩^{2s}` as a polynomial in an auxiliary `v ∈ ℝ^d`;
* `P_{βc}` for `β, c` in the exponent vectors of degree at most `t` (`Lay.pv`, the list
  `Lay.Bs`), a Gram factor.

The constraints: the inequality (Ball) and the equalities (`Lay.equalities`):

* (Ball) `Bd - ∑ xₖ² ≥ 0` over all variables;
* (Bool) `wᵢ² - wᵢ = 0` (only the `w`-variables are Boolean);
* (Sum) `σ - ∑ᵢ wᵢ = 0`;
* (Coef) for every `α` with `|α| ≤ 2s`: `Coef_α = 0`, the coefficient of `v^α` in
  `F_coef = ∑_α C_α v^α - ∑ᵢ wᵢ ⟨zᵢ - μ, v⟩^{2s}`;
* (Mom) for every `γ` with `|γ| ≤ 2t`: `Mom_γ = 0`, the coefficient of `v^γ` in
  `F_mom = K σ^m B̃(v) - (∑_α C_α v^α)^m - ∑_c (∑_β P_{βc} v^β)²`, where
  `B̃(v) = ∑_γ b_γ v^γ` has the given coefficients `b`.

The objective is `q₀ = -∑ᵢ wᵢ` and the degree is `64 t` (`BS23.SmallRadius.problem`).

Rather than expanding these coefficients by hand (multinomial coefficients, tuples summing to
`γ`), the polynomials `F_coef` and `F_mom` are built as raw polynomials in the program variables
together with `d` extra variables `v` (with `SoS.Solver.Poly.prodRaw` for the powers), and the
constraint for `γ` keeps their terms with `v`-exponent `γ` (`RawAlg.coeffV`). So `C_α` exists also
for `|α| < 2s`, where the constraint forces `C_α = 0`.

## Main statements

* **The identities** (`Lay.mom_identity`, `Lay.coef_identity`), in every commutative
  `ℝ`-algebra, after substituting `ψ` for the program variables and `φ` for `v`:
  `∑_γ φ^γ Mom_γ = K σ^m B̃(φ) - (∑_α C_α φ^α)^m - ∑_c (∑_β P_{βc} φ^β)²` and
  `∑_α φ^α Coef_α = ∑_α C_α φ^α - ∑ᵢ wᵢ ⟨zᵢ - μ, φ⟩^{2s}`. Their forms for symbolic real
  polynomials `φ` (`Lay.mom_identity_X`, `Lay.coef_identity_X`) and at a real point, where a
  constraint is the coefficient of `v^γ` in a polynomial in `v` (`Lay.eval_momRaw`,
  `Lay.eval_coefRaw`).
  They need `Lay.Good`: the lists of exponent vectors are the right ones and nothing is cut.
* **The system** (`BS23.SmallRadius.bool_mem`, `sum_mem`, `coef_mem`, `mom_mem`,
  `ball_mem_system`), the degrees of the constraints (`Lay.totalDegree_coefRaw_le`,
  `Lay.totalDegree_momRaw_le`, `BS23.SmallRadius.totalDegree_le_of_mem_eq`), validity
  (`BS23.SmallRadius.problem_valid`), satisfaction at a feasible point
  (`BS23.SmallRadius.satisfies_of_eval`; points are built block by block with `Lay.point`), so
  that the program is `SoS.Solver.Problem.Solvable`, and the objective
  (`BS23.SmallRadius.objective_eq`).
* **`B̃` from data** (`BS23.SmallRadius.bOf`): the coefficients of `(n t^t)⁻¹ ∑ⱼ ⟨Yⱼ, v⟩^{2t}`,
  so that `B̃(φ) = (n t^t)⁻¹ ∑ⱼ ⟨Yⱼ, φ⟩^{2t}` (`BS23.SmallRadius.sum_bOf_mul_powE`).

The lists of exponent vectors are cut by a unary budget `Lb` (`SoS.Solver.Mono.allB`), which also
cuts the products; nothing is cut when `m s ≤ t`, `s ≤ t` and `(2d + 2)^{2t} ≤ Lb`
(`BS23.SmallRadius.Fits`; then `BS23.SmallRadius.good_lay` gives `Lay.Good`).
-/

@[expose] public section

namespace BS23.SmallRadius

open MvPolynomial SoS SoS.Solver SoS.Solver.Poly RawAlg

/-! ### The layout of the variables -/

/-- The variables of the program: `n` weights, `d` mean coordinates, the size, one coefficient per
exponent vector in `As`, and one Gram entry per pair of exponent vectors in `Bs`. -/
structure Lay where
  /-- The number of points. -/
  n : ℕ
  /-- The dimension. -/
  d : ℕ
  /-- The exponent vectors indexing the coefficients `C_α`. -/
  As : List (List ℕ)
  /-- The exponent vectors indexing the rows and columns of the Gram factor `P`. -/
  Bs : List (List ℕ)

namespace Lay

variable (L : Lay)

/-- The number of coefficient variables. -/
abbrev A : ℕ := L.As.length

/-- The number of rows (and columns) of the Gram factor. -/
abbrev B : ℕ := L.Bs.length

/-- The number of variables. -/
abbrev N : ℕ := L.n + L.d + 1 + L.A + L.B * L.B

/-- The weight `wᵢ`. -/
def wv (i : Fin L.n) : Fin L.N :=
  Fin.castAdd (L.B * L.B) (Fin.castAdd L.A (Fin.castAdd 1 (Fin.castAdd L.d i)))

/-- The mean coordinate `μₐ`. -/
def mv (a : Fin L.d) : Fin L.N :=
  Fin.castAdd (L.B * L.B) (Fin.castAdd L.A (Fin.castAdd 1 (Fin.natAdd L.n a)))

/-- The size `σ`. -/
def sv : Fin L.N :=
  Fin.castAdd (L.B * L.B) (Fin.castAdd L.A (Fin.natAdd (L.n + L.d) (0 : Fin 1)))

/-- The coefficient `C_α` for `α = As[j]`. -/
def cv (j : Fin L.A) : Fin L.N := Fin.castAdd (L.B * L.B) (Fin.natAdd (L.n + L.d + 1) j)

/-- The Gram entry `P_{βc}` for `β = Bs[β]`, `c = Bs[c]`. -/
def pv (β c : Fin L.B) : Fin L.N := Fin.natAdd (L.n + L.d + 1 + L.A) (finProdFinEquiv (β, c))

@[simp] theorem val_wv (i : Fin L.n) : (L.wv i : ℕ) = i := rfl

@[simp] theorem val_mv (a : Fin L.d) : (L.mv a : ℕ) = L.n + a := rfl

@[simp] theorem val_sv : (L.sv : ℕ) = L.n + L.d := rfl

@[simp] theorem val_cv (j : Fin L.A) : (L.cv j : ℕ) = L.n + L.d + 1 + j := rfl

@[simp] theorem val_pv (β c : Fin L.B) :
    (L.pv β c : ℕ) = L.n + L.d + 1 + L.A + (c + L.B * β) := by
  simp [pv, finProdFinEquiv_apply_val]

/-- A point of the program, given by its blocks. -/
def point {R : Type*} (yw : Fin L.n → R) (yμ : Fin L.d → R) (yσ : R) (yC : Fin L.A → R)
    (yP : Fin L.B → Fin L.B → R) : Fin L.N → R :=
  Fin.append (Fin.append (Fin.append (Fin.append yw yμ) fun _ : Fin 1 => yσ) yC)
    fun k => yP (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

section Point

variable {R : Type*} (yw : Fin L.n → R) (yμ : Fin L.d → R) (yσ : R) (yC : Fin L.A → R)
  (yP : Fin L.B → Fin L.B → R)

@[simp] theorem point_wv (i : Fin L.n) : L.point yw yμ yσ yC yP (L.wv i) = yw i := by
  simp [point, wv]

@[simp] theorem point_mv (a : Fin L.d) : L.point yw yμ yσ yC yP (L.mv a) = yμ a := by
  simp [point, mv]

@[simp] theorem point_sv : L.point yw yμ yσ yC yP L.sv = yσ := by
  simp [point, sv]

@[simp] theorem point_cv (j : Fin L.A) : L.point yw yμ yσ yC yP (L.cv j) = yC j := by
  simp [point, cv]

@[simp] theorem point_pv (β c : Fin L.B) : L.point yw yμ yσ yC yP (L.pv β c) = yP β c := by
  simp only [point, pv, Fin.append_right, Equiv.symm_apply_apply]

/-- The sum of squares of the coordinates of a point, block by block. -/
theorem sum_point_sq [CommSemiring R] :
    ∑ k, L.point yw yμ yσ yC yP k ^ 2 = ∑ i, yw i ^ 2 + ∑ a, yμ a ^ 2 + yσ ^ 2 + ∑ j, yC j ^ 2 +
      ∑ β, ∑ c, yP β c ^ 2 := by
  simp only [point, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.univ_unique,
    Finset.sum_singleton]
  congr 1
  rw [← Finset.sum_product', Finset.univ_product_univ]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

end Point

/-! ### The raw polynomials -/

section Raw

variable (z : Fin L.n → Fin L.d → ℚ)

/-- `⟨zᵢ - μ, v⟩ = ∑ₐ (zᵢₐ - μₐ) vₐ`, in the program variables and `v`. -/
def linRaw (i : Fin L.n) : RawPoly :=
  (List.finRange L.d).flatMap fun a : Fin L.d =>
    [tm (List.replicate L.N 0) (unitExp L.d a 1) (z i a),
      tm (unitExp L.N (L.mv a) 1) (unitExp L.d a 1) (-1)]

/-- `wᵢ`, in the program variables and `v`. -/
def wTerm (i : Fin L.n) : RawPoly := [tm (unitExp L.N (L.wv i) 1) [] 1]

/-- `∑_α C_α v^α`. -/
def cLin : RawPoly := (List.finRange L.A).map fun j => tm (unitExp L.N (L.cv j) 1) (L.As.get j) 1

/-- `∑_β P_{βc} v^β`, the `c`-th column of the Gram factor. -/
def pLin (c : Fin L.B) : RawPoly :=
  (List.finRange L.B).map fun β => tm (unitExp L.N (L.pv β c) 1) (L.Bs.get β) 1

/-- `F_coef = ∑_α C_α v^α - ∑ᵢ wᵢ ⟨zᵢ - μ, v⟩^{2s}`. -/
def coefF (s Lb : ℕ) : RawPoly :=
  L.cLin ++ neg ((List.finRange L.n).flatMap fun i =>
    prodRaw (L.N + L.d) Lb (L.wTerm i :: List.replicate (2 * s) (L.linRaw z i)))

/-- `K σ^m B̃(v)`, with `B̃(v) = ∑_{γ ∈ Gs} b_γ v^γ`. -/
def bPart (Gs : List (List ℕ)) (b : List ℕ → ℚ) (m : ℕ) (K : ℚ) : RawPoly :=
  Gs.map fun γ => tm (unitExp L.N L.sv m) γ (K * b γ)

/-- `F_mom = K σ^m B̃(v) - (∑_α C_α v^α)^m - ∑_c (∑_β P_{βc} v^β)²`. -/
def momF (Gs : List (List ℕ)) (b : List ℕ → ℚ) (m : ℕ) (K : ℚ) (Lb : ℕ) : RawPoly :=
  L.bPart Gs b m K ++ neg (prodRaw (L.N + L.d) Lb (List.replicate m L.cLin)) ++
    neg ((List.finRange L.B).flatMap fun c => prodRaw (L.N + L.d) Lb (List.replicate 2 (L.pLin c)))

/-- The constraint `Coef_α`: the coefficient of `v^α` in `F_coef`. -/
def coefRaw (s Lb : ℕ) (α : List ℕ) : RawPoly := coeffV L.N L.d (L.coefF z s Lb) α

/-- The constraint `Mom_γ`: the coefficient of `v^γ` in `F_mom`. -/
def momRaw (Gs : List (List ℕ)) (b : List ℕ → ℚ) (m : ℕ) (K : ℚ) (Lb : ℕ) (γ : List ℕ) :
    RawPoly :=
  coeffV L.N L.d (L.momF Gs b m K Lb) γ

/-- The ball `Bd - ∑ₖ xₖ²`, over all variables. -/
def ballRaw (Bd : ℚ) : RawPoly :=
  ([], Bd) :: (List.finRange L.N).map fun k : Fin L.N => (unitExp L.N k 2, -1)

/-- `wᵢ² - wᵢ`. -/
def boolRaw (i : Fin L.n) : RawPoly := [(unitExp L.N (L.wv i) 2, 1), (unitExp L.N (L.wv i) 1, -1)]

/-- `σ - ∑ᵢ wᵢ`. -/
def sumRaw : RawPoly :=
  (unitExp L.N L.sv 1, 1) :: (List.finRange L.n).map fun i => (unitExp L.N (L.wv i) 1, -1)

/-- The objective `q₀ = -∑ᵢ wᵢ`. -/
def objRaw : RawPoly := (List.finRange L.n).map fun i => (unitExp L.N (L.wv i) 1, -1)

/-- The equality constraints: the Boolean, size, coefficient and moment equalities. -/
def equalities (Gs : List (List ℕ)) (b : List ℕ → ℚ) (s m : ℕ) (K : ℚ) (Lb : ℕ) :
    List RawPoly :=
  (List.finRange L.n).map L.boolRaw ++ [L.sumRaw] ++ L.As.map (L.coefRaw z s Lb) ++
    Gs.map (L.momRaw Gs b m K Lb)

end Raw

end Lay

/-! ### The problem -/

/-- The layout for `n` points in dimension `d`, with the exponent vectors of degree at most `2s`
and at most `t` (cut by the budget `Lb`). -/
def lay (n d s t Lb : ℕ) : Lay := ⟨n, d, Mono.allB Lb d (2 * s), Mono.allB Lb d t⟩

/-- The exponent vectors `γ` of the moment constraints: degree at most `2t`. -/
def gams (d t Lb : ℕ) : List (List ℕ) := Mono.allB Lb d (2 * t)

/-- **The program of one round** on the points `z₀, …, zₙ₋₁ ∈ ℚ^d`, with the coefficients `b`
of `B̃`, the degrees `s, t`, the power `m`, the constant `K`, the ball radius `Bd` and the budget
`Lb`: degree `64 t`, the inequality `Bd - ∑ₖ xₖ² ≥ 0`, the equalities
`BS23.SmallRadius.Lay.equalities`, objective `-∑ᵢ wᵢ`. -/
def problem {n d : ℕ} (z : Fin n → Fin d → ℚ) (b : List ℕ → ℚ) (s t m : ℕ) (K Bd : ℚ)
    (Lb : ℕ) : Problem :=
  ((lay n d s t Lb).N, 64 * t,
    ([(lay n d s t Lb).ballRaw Bd], (lay n d s t Lb).equalities z (gams d t Lb) b s m K Lb),
    ((lay n d s t Lb).objRaw, []))

/-! ### The polynomials -/

namespace Lay

variable (L : Lay)

theorem toPoly_ballRaw (Bd : ℚ) : (L.ballRaw Bd).toPoly L.N = C (Bd : ℝ) - ∑ k, X k ^ 2 := by
  rw [ballRaw, toPoly_cons, termPoly_nil, toPoly_map, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, Fin.sum_univ_def]
  congr 2
  refine List.map_congr_left fun k _ => ?_
  rw [termPoly_unitExp, Rat.cast_neg, Rat.cast_one, map_neg, map_one, neg_one_mul]

theorem toPoly_boolRaw (i : Fin L.n) : (L.boolRaw i).toPoly L.N = X (L.wv i) ^ 2 - X (L.wv i) := by
  rw [boolRaw, toPoly_cons, toPoly_cons, toPoly_nil, termPoly_unitExp, termPoly_unitExp]
  simp only [Rat.cast_one, Rat.cast_neg, map_one, one_mul, map_neg, neg_mul, pow_one, add_zero]
  ring

theorem toPoly_sumRaw : L.sumRaw.toPoly L.N = X L.sv - ∑ i, X (L.wv i) := by
  rw [sumRaw, toPoly_cons, termPoly_unitExp, toPoly_map, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, Fin.sum_univ_def]
  simp only [Rat.cast_one, map_one, one_mul, pow_one]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  rw [termPoly_unitExp, Rat.cast_neg, Rat.cast_one, map_neg, map_one, neg_one_mul, pow_one]

theorem toPoly_objRaw : L.objRaw.toPoly L.N = -∑ i, X (L.wv i) := by
  rw [objRaw, toPoly_map, ← Finset.sum_neg_distrib, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [termPoly_unitExp, Rat.cast_neg, Rat.cast_one, map_neg, map_one, neg_one_mul, pow_one]

@[simp] theorem length_cLin : L.cLin.length = L.A := by simp [cLin]

@[simp] theorem length_pLin (c : Fin L.B) : (L.pLin c).length = L.B := by simp [pLin]

@[simp] theorem length_linRaw (z : Fin L.n → Fin L.d → ℚ) (i : Fin L.n) :
    (L.linRaw z i).length = 2 * L.d := by
  simp [linRaw, List.length_flatMap, mul_comm]

section Aeval

variable {S : Type*} [CommRing S] [Algebra ℝ S] (ψ : Fin L.N → S) (φ : Fin L.d → S)

theorem aeval_linRaw (z : Fin L.n → Fin L.d → ℚ) (i : Fin L.n) :
    aeval (Fin.append ψ φ) ((L.linRaw z i).toPoly (L.N + L.d)) =
      ∑ a, (algebraMap ℝ S (z i a : ℝ) - ψ (L.mv a)) * φ a := by
  rw [linRaw, toPoly_flatMap, map_list_sum, List.map_map, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, toPoly_cons, toPoly_nil, add_zero, map_add, aeval_append_tm0,
    aeval_append_tm, powE_unitExp, Rat.cast_neg, Rat.cast_one, map_neg, map_one, pow_one]
  ring

theorem aeval_wTerm (i : Fin L.n) :
    aeval (Fin.append ψ φ) ((L.wTerm i).toPoly (L.N + L.d)) = ψ (L.wv i) := by
  simp only [wTerm, toPoly_cons, toPoly_nil, add_zero, aeval_append_tm, powE_nil, Rat.cast_one,
    map_one, one_mul, pow_one, mul_one]

theorem aeval_cLin :
    aeval (Fin.append ψ φ) (L.cLin.toPoly (L.N + L.d)) = ∑ j, ψ (L.cv j) * powE φ (L.As.get j) := by
  rw [cLin, toPoly_map, map_list_sum, List.map_map, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, aeval_append_tm, Rat.cast_one, map_one, one_mul, pow_one]

theorem aeval_pLin (c : Fin L.B) :
    aeval (Fin.append ψ φ) ((L.pLin c).toPoly (L.N + L.d)) =
      ∑ β, ψ (L.pv β c) * powE φ (L.Bs.get β) := by
  rw [pLin, toPoly_map, map_list_sum, List.map_map, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun β _ => ?_
  simp only [Function.comp_apply, aeval_append_tm, Rat.cast_one, map_one, one_mul, pow_one]

theorem aeval_bPart (Gs : List (List ℕ)) (b : List ℕ → ℚ) (m : ℕ) (K : ℚ) :
    aeval (Fin.append ψ φ) ((L.bPart Gs b m K).toPoly (L.N + L.d)) =
      algebraMap ℝ S (K : ℝ) * ψ L.sv ^ m *
        (Gs.map fun γ => algebraMap ℝ S (b γ : ℝ) * powE φ γ).sum := by
  rw [bPart, toPoly_map, map_list_sum, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun γ _ => ?_
  simp only [Function.comp_apply, aeval_append_tm, Rat.cast_mul, map_mul]
  ring

/-- `F_coef(ψ, φ) = ∑_α C_α φ^α - ∑ᵢ wᵢ ⟨zᵢ - μ, φ⟩^{2s}`, when the products are not cut. -/
theorem aeval_coefF (z : Fin L.n → Fin L.d → ℚ) {s Lb : ℕ} (hLb : (2 * L.d) ^ (2 * s) ≤ Lb) :
    aeval (Fin.append ψ φ) ((L.coefF z s Lb).toPoly (L.N + L.d)) =
      ∑ j, ψ (L.cv j) * powE φ (L.As.get j) -
        ∑ i, ψ (L.wv i) * (∑ a, (algebraMap ℝ S (z i a : ℝ) - ψ (L.mv a)) * φ a) ^ (2 * s) := by
  rw [coefF, toPoly_append, toPoly_neg, toPoly_flatMap, map_add, map_neg, aeval_cLin,
    map_list_sum, List.map_map, sub_eq_add_neg]
  congr 2
  rw [Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, toPoly_prodRaw' (by simpa [wTerm] using hLb), List.map_cons,
    List.prod_cons, List.map_replicate, List.prod_replicate, map_mul, map_pow, aeval_wTerm,
    aeval_linRaw]

/-- `F_mom(ψ, φ) = K σ^m B̃(φ) - (∑_α C_α φ^α)^m - ∑_c (∑_β P_{βc} φ^β)²`, when the products are
not cut. -/
theorem aeval_momF {Gs : List (List ℕ)} {b : List ℕ → ℚ} {m : ℕ} {K : ℚ} {Lb : ℕ}
    (hA : L.A ^ m ≤ Lb) (hB : L.B ^ 2 ≤ Lb) :
    aeval (Fin.append ψ φ) ((L.momF Gs b m K Lb).toPoly (L.N + L.d)) =
      algebraMap ℝ S (K : ℝ) * ψ L.sv ^ m *
        (Gs.map fun γ => algebraMap ℝ S (b γ : ℝ) * powE φ γ).sum -
        (∑ j, ψ (L.cv j) * powE φ (L.As.get j)) ^ m -
        ∑ c, (∑ β, ψ (L.pv β c) * powE φ (L.Bs.get β)) ^ 2 := by
  rw [momF, toPoly_append, toPoly_append, toPoly_neg, toPoly_neg,
    toPoly_prodRaw_replicate (by rwa [length_cLin]), toPoly_flatMap, map_add, map_add, map_neg,
    map_neg, map_pow, aeval_bPart, aeval_cLin, map_list_sum, List.map_map,
    sub_eq_add_neg, sub_eq_add_neg]
  congr 2
  rw [Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  rw [Function.comp_apply, toPoly_prodRaw_replicate (by rwa [length_pLin]), map_pow, aeval_pLin]

end Aeval

/-! ### Where the terms live: `v`-degrees and degrees -/

theorem vpart_tm_unit {k : Fin L.N} {e : ℕ} {α : List ℕ} {c : ℚ} (hα : α.length = L.d) :
    vpart L.N L.d (tm (unitExp L.N k e) α c).1 = α :=
  vpart_append_of_length (length_unitExp _ _ _) hα

/-- Every `v`-part of a term of `F_coef` is an exponent vector of degree at most `2s`. -/
theorem vpart_mem_coefF {s : ℕ} (memA : ∀ e, e ∈ L.As ↔ e.length = L.d ∧ e.sum ≤ 2 * s)
    (z : Fin L.n → Fin L.d → ℚ) (Lb : ℕ) : ∀ τ ∈ L.coefF z s Lb, vpart L.N L.d τ.1 ∈ L.As := by
  intro τ hτ
  rcases List.mem_append.1 hτ with hτ | hτ
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hτ
    rw [L.vpart_tm_unit ((memA _).1 (List.get_mem _ _)).1]
    exact List.get_mem _ _
  · obtain ⟨τ', hτ', he⟩ := mem_neg hτ
    rw [he]
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hτ'
    obtain ⟨tup, htup, rfl⟩ := mem_prodRaw hi
    rw [List.forall₂_cons_right_iff] at htup
    obtain ⟨t0, tup', h0, htup', rfl⟩ := htup
    obtain ⟨hlen, hmem⟩ := forall₂_replicate htup'
    refine (memA _).2 ⟨length_vpart _ _ _, ?_⟩
    rw [sum_vpart_prodTerm, List.map_cons, List.sum_cons]
    have h0' : (vpart L.N L.d t0.1).sum = 0 := by
      rw [wTerm, List.mem_singleton] at h0
      rw [h0, tm, sum_vpart_append (length_unitExp _ _ _)]
      simp
    have h1 : ∀ τ ∈ tup', (vpart L.N L.d τ.1).sum ≤ 1 := by
      intro τ hτ
      obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 (hmem τ hτ)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [tm, vpart_append_of_length (List.length_replicate ..) (length_unitExp _ _ _),
          sum_unitExp]
      · rw [L.vpart_tm_unit (length_unitExp _ _ _), sum_unitExp]
    have := sum_map_le tup' (fun τ => (vpart L.N L.d τ.1).sum) h1
    rw [hlen] at this
    omega

/-- Every `v`-part of a term of `F_mom` lies in `Gs`, the exponent vectors of degree at most
`2t`, when `m s ≤ t`. -/
theorem vpart_mem_momF {Gs : List (List ℕ)} {s t m : ℕ}
    (memA : ∀ e, e ∈ L.As ↔ e.length = L.d ∧ e.sum ≤ 2 * s)
    (memB : ∀ e, e ∈ L.Bs ↔ e.length = L.d ∧ e.sum ≤ t)
    (memG : ∀ e, e ∈ Gs ↔ e.length = L.d ∧ e.sum ≤ 2 * t) (hms : m * s ≤ t)
    (b : List ℕ → ℚ) (K : ℚ) (Lb : ℕ) : ∀ τ ∈ L.momF Gs b m K Lb, vpart L.N L.d τ.1 ∈ Gs := by
  intro τ hτ
  rcases List.mem_append.1 hτ with hτ | hτ
  · rcases List.mem_append.1 hτ with hτ | hτ
    · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hτ
      rw [L.vpart_tm_unit ((memG _).1 hγ).1]
      exact hγ
    · obtain ⟨τ', hτ', he⟩ := mem_neg hτ
      rw [he]
      obtain ⟨tup, htup, rfl⟩ := mem_prodRaw hτ'
      obtain ⟨hlen, hmem⟩ := forall₂_replicate htup
      refine (memG _).2 ⟨length_vpart _ _ _, ?_⟩
      rw [sum_vpart_prodTerm]
      have h1 : ∀ τ ∈ tup, (vpart L.N L.d τ.1).sum ≤ 2 * s := by
        intro τ hτ
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 (hmem τ hτ)
        rw [L.vpart_tm_unit ((memA _).1 (List.get_mem _ _)).1]
        exact ((memA _).1 (List.get_mem _ _)).2
      have := sum_map_le tup (fun τ => (vpart L.N L.d τ.1).sum) h1
      rw [hlen] at this
      nlinarith
  · obtain ⟨τ', hτ', he⟩ := mem_neg hτ
    rw [he]
    obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hτ'
    obtain ⟨tup, htup, rfl⟩ := mem_prodRaw hc
    obtain ⟨hlen, hmem⟩ := forall₂_replicate htup
    refine (memG _).2 ⟨length_vpart _ _ _, ?_⟩
    rw [sum_vpart_prodTerm]
    have h1 : ∀ τ ∈ tup, (vpart L.N L.d τ.1).sum ≤ t := by
      intro τ hτ
      obtain ⟨β, -, rfl⟩ := List.mem_map.1 (hmem τ hτ)
      rw [L.vpart_tm_unit ((memB _).1 (List.get_mem _ _)).1]
      exact ((memB _).1 (List.get_mem _ _)).2
    have := sum_map_le tup (fun τ => (vpart L.N L.d τ.1).sum) h1
    rw [hlen] at this
    omega

/-- Every term of `F_coef` has degree at most `2s + 1` in the program variables. -/
theorem udeg_coefF (z : Fin L.n → Fin L.d → ℚ) (s Lb : ℕ) :
    ∀ τ ∈ L.coefF z s Lb, udeg L.N τ.1 ≤ 2 * s + 1 := by
  intro τ hτ
  rcases List.mem_append.1 hτ with hτ | hτ
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hτ
    rw [udeg_tm]
    omega
  · obtain ⟨τ', hτ', he⟩ := mem_neg hτ
    rw [he]
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hτ'
    obtain ⟨tup, htup, rfl⟩ := mem_prodRaw hi
    rw [List.forall₂_cons_right_iff] at htup
    obtain ⟨t0, tup', h0, htup', rfl⟩ := htup
    obtain ⟨hlen, hmem⟩ := forall₂_replicate htup'
    rw [udeg_prodTerm (Nat.le_add_right _ _), List.map_cons, List.sum_cons]
    have h0' : udeg L.N t0.1 = 1 := by
      rw [wTerm, List.mem_singleton] at h0
      rw [h0, udeg_tm]
    have h1 : ∀ τ ∈ tup', udeg L.N τ.1 ≤ 1 := by
      intro τ hτ
      obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 (hmem τ hτ)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [udeg_tm0]
        omega
      · rw [udeg_tm]
    have := sum_map_le tup' (fun τ => udeg L.N τ.1) h1
    rw [hlen] at this
    omega

/-- Every term of `F_mom` has degree at most `max m 2` in the program variables. -/
theorem udeg_momF (Gs : List (List ℕ)) (b : List ℕ → ℚ) (m : ℕ) (K : ℚ) (Lb : ℕ) :
    ∀ τ ∈ L.momF Gs b m K Lb, udeg L.N τ.1 ≤ max m 2 := by
  intro τ hτ
  rcases List.mem_append.1 hτ with hτ | hτ
  · rcases List.mem_append.1 hτ with hτ | hτ
    · obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hτ
      rw [udeg_tm]
      omega
    · obtain ⟨τ', hτ', he⟩ := mem_neg hτ
      rw [he]
      obtain ⟨tup, htup, rfl⟩ := mem_prodRaw hτ'
      obtain ⟨hlen, hmem⟩ := forall₂_replicate htup
      rw [udeg_prodTerm (Nat.le_add_right _ _)]
      have h1 : ∀ τ ∈ tup, udeg L.N τ.1 ≤ 1 := by
        intro τ hτ
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 (hmem τ hτ)
        rw [udeg_tm]
      have := sum_map_le tup (fun τ => udeg L.N τ.1) h1
      rw [hlen] at this
      omega
  · obtain ⟨τ', hτ', he⟩ := mem_neg hτ
    rw [he]
    obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hτ'
    obtain ⟨tup, htup, rfl⟩ := mem_prodRaw hc
    obtain ⟨hlen, hmem⟩ := forall₂_replicate htup
    rw [udeg_prodTerm (Nat.le_add_right _ _)]
    have h1 : ∀ τ ∈ tup, udeg L.N τ.1 ≤ 1 := by
      intro τ hτ
      obtain ⟨β, -, rfl⟩ := List.mem_map.1 (hmem τ hτ)
      rw [udeg_tm]
    have := sum_map_le tup (fun τ => udeg L.N τ.1) h1
    rw [hlen] at this
    omega

/-- **`Coef_α` has degree at most `2s + 1`.** -/
theorem totalDegree_coefRaw_le (z : Fin L.n → Fin L.d → ℚ) (s Lb : ℕ) (α : List ℕ) :
    ((L.coefRaw z s Lb α).toPoly L.N).totalDegree ≤ 2 * s + 1 :=
  totalDegree_toPoly_le fun τ hτ => L.udeg_coefF z s Lb τ (coeffV_sublist _ _ _ _ hτ)

/-- **`Mom_γ` has degree at most `max m 2`.** -/
theorem totalDegree_momRaw_le (Gs : List (List ℕ)) (b : List ℕ → ℚ) (m : ℕ) (K : ℚ) (Lb : ℕ)
    (γ : List ℕ) : ((L.momRaw Gs b m K Lb γ).toPoly L.N).totalDegree ≤ max m 2 :=
  totalDegree_toPoly_le fun τ hτ => L.udeg_momF Gs b m K Lb τ (coeffV_sublist _ _ _ _ hτ)

/-! ### The identities -/

/-- What the identities need: the lists of exponent vectors are the right ones, without
duplicates, and the products are not cut. -/
structure Good (Gs : List (List ℕ)) (s t m Lb : ℕ) : Prop where
  memA : ∀ e, e ∈ L.As ↔ e.length = L.d ∧ e.sum ≤ 2 * s
  memB : ∀ e, e ∈ L.Bs ↔ e.length = L.d ∧ e.sum ≤ t
  memG : ∀ e, e ∈ Gs ↔ e.length = L.d ∧ e.sum ≤ 2 * t
  nodupA : L.As.Nodup
  nodupB : L.Bs.Nodup
  nodupG : Gs.Nodup
  ms : m * s ≤ t
  lin : (2 * L.d) ^ (2 * s) ≤ Lb
  powA : L.A ^ m ≤ Lb
  powB : L.B ^ 2 ≤ Lb

variable {L} {Gs : List (List ℕ)} {s t m Lb : ℕ}

section Identities

variable {S : Type*} [CommRing S] [Algebra ℝ S] (ψ : Fin L.N → S) (φ : Fin L.d → S)

/-- **The coefficient identity**: `∑_α φ^α Coef_α = ∑_α C_α φ^α - ∑ᵢ wᵢ ⟨zᵢ - μ, φ⟩^{2s}`, after
substituting `ψ` for the program variables, in every commutative `ℝ`-algebra. -/
theorem coef_identity (hL : L.Good Gs s t m Lb) (z : Fin L.n → Fin L.d → ℚ) :
    (L.As.map fun α => powE φ α * aeval ψ ((L.coefRaw z s Lb α).toPoly L.N)).sum =
      ∑ j, ψ (L.cv j) * powE φ (L.As.get j) -
        ∑ i, ψ (L.wv i) * (∑ a, (algebraMap ℝ S (z i a : ℝ) - ψ (L.mv a)) * φ a) ^ (2 * s) := by
  rw [← L.aeval_coefF ψ φ z hL.lin]
  exact (aeval_append_eq_sum_coeffV ψ φ hL.nodupA (L.vpart_mem_coefF hL.memA z Lb)).symm

/-- **The moment identity**:
`∑_γ φ^γ Mom_γ = K σ^m B̃(φ) - (∑_α C_α φ^α)^m - ∑_c (∑_β P_{βc} φ^β)²` with
`B̃(φ) = ∑_γ b_γ φ^γ`, after substituting `ψ` for the program variables, in every commutative
`ℝ`-algebra. -/
theorem mom_identity (hL : L.Good Gs s t m Lb) (b : List ℕ → ℚ) (K : ℚ) :
    (Gs.map fun γ => powE φ γ * aeval ψ ((L.momRaw Gs b m K Lb γ).toPoly L.N)).sum =
      algebraMap ℝ S (K : ℝ) * ψ L.sv ^ m *
        (Gs.map fun γ => algebraMap ℝ S (b γ : ℝ) * powE φ γ).sum -
        (∑ j, ψ (L.cv j) * powE φ (L.As.get j)) ^ m -
        ∑ c, (∑ β, ψ (L.pv β c) * powE φ (L.Bs.get β)) ^ 2 := by
  rw [← L.aeval_momF ψ φ hL.powA hL.powB]
  exact (aeval_append_eq_sum_coeffV ψ φ hL.nodupG
    (L.vpart_mem_momF hL.memA hL.memB hL.memG hL.ms b K Lb)).symm

end Identities

/-- **The coefficient identity** for real polynomials `φ` in the program variables. -/
theorem coef_identity_X (hL : L.Good Gs s t m Lb) (z : Fin L.n → Fin L.d → ℚ)
    (φ : Fin L.d → MvPolynomial (Fin L.N) ℝ) :
    (L.As.map fun α => powE φ α * (L.coefRaw z s Lb α).toPoly L.N).sum =
      ∑ j, X (L.cv j) * powE φ (L.As.get j) -
        ∑ i, X (L.wv i) * (∑ a, (C (z i a : ℝ) - X (L.mv a)) * φ a) ^ (2 * s) := by
  have h := coef_identity X φ hL z
  simp only [aeval_X_left_apply, MvPolynomial.algebraMap_apply] at h
  simpa using h

/-- **The moment identity** for real polynomials `φ` in the program variables. -/
theorem mom_identity_X (hL : L.Good Gs s t m Lb) (b : List ℕ → ℚ) (K : ℚ)
    (φ : Fin L.d → MvPolynomial (Fin L.N) ℝ) :
    (Gs.map fun γ => powE φ γ * (L.momRaw Gs b m K Lb γ).toPoly L.N).sum =
      C (K : ℝ) * X L.sv ^ m * (Gs.map fun γ => C (b γ : ℝ) * powE φ γ).sum -
        (∑ j, X (L.cv j) * powE φ (L.As.get j)) ^ m -
        ∑ c, (∑ β, X (L.pv β c) * powE φ (L.Bs.get β)) ^ 2 := by
  have h := mom_identity X φ hL b K
  simp only [aeval_X_left_apply, MvPolynomial.algebraMap_apply] at h
  simpa using h

/-- **`Coef_α` at a point** `y`: the coefficient of `v^α` in
`∑_α C_α v^α - ∑ᵢ wᵢ ⟨zᵢ - μ, v⟩^{2s}` at `y`. -/
theorem eval_coefRaw (hL : L.Good Gs s t m Lb) (z : Fin L.n → Fin L.d → ℚ) (y : Fin L.N → ℝ)
    {α : List ℕ} (hα : α ∈ L.As) :
    eval y ((L.coefRaw z s Lb α).toPoly L.N) =
      (∑ j, C (y (L.cv j)) * powE X (L.As.get j) -
        ∑ i, C (y (L.wv i)) * (∑ a, (C (z i a : ℝ) - C (y (L.mv a))) * X a) ^ (2 * s) :
          MvPolynomial (Fin L.d) ℝ).coeff (Mono.toFinsupp L.d α) := by
  rw [coefRaw, eval_coeffV y hL.nodupA (fun e he => ((hL.memA e).1 he).1)
    (L.vpart_mem_coefF hL.memA z Lb) hα, L.aeval_coefF _ _ z hL.lin]
  simp

/-- **`Mom_γ` at a point** `y`: the coefficient of `v^γ` in
`K σ^m B̃(v) - (∑_α C_α v^α)^m - ∑_c (∑_β P_{βc} v^β)²` at `y`. -/
theorem eval_momRaw (hL : L.Good Gs s t m Lb) (b : List ℕ → ℚ) (K : ℚ) (y : Fin L.N → ℝ)
    {γ : List ℕ} (hγ : γ ∈ Gs) :
    eval y ((L.momRaw Gs b m K Lb γ).toPoly L.N) =
      (C ((K : ℝ) * y L.sv ^ m) * (Gs.map fun γ' => C (b γ' : ℝ) * powE X γ').sum -
        (∑ j, C (y (L.cv j)) * powE X (L.As.get j)) ^ m -
        ∑ c, (∑ β, C (y (L.pv β c)) * powE X (L.Bs.get β)) ^ 2 :
          MvPolynomial (Fin L.d) ℝ).coeff (Mono.toFinsupp L.d γ) := by
  rw [momRaw, eval_coeffV y hL.nodupG (fun e he => ((hL.memG e).1 he).1)
    (L.vpart_mem_momF hL.memA hL.memB hL.memG hL.ms b K Lb) hγ,
    L.aeval_momF _ _ hL.powA hL.powB]
  simp

/-! ### The coefficient norms of the constraints -/

section Norms

open SoS.Solver.Correctness (rawNorm1 coeffNorm1_toPoly_le)

variable (L)

theorem rawNorm1_cLin : rawNorm1 L.cLin = L.A := by
  simp [rawNorm1, cLin, tm, Function.comp_def]

theorem rawNorm1_pLin (c : Fin L.B) : rawNorm1 (L.pLin c) = L.B := by
  simp [rawNorm1, pLin, tm, Function.comp_def]

theorem rawNorm1_wTerm (i : Fin L.n) : rawNorm1 (L.wTerm i) = 1 := by
  simp [rawNorm1, wTerm, tm]

theorem rawNorm1_linRaw (z : Fin L.n → Fin L.d → ℚ) (i : Fin L.n) :
    rawNorm1 (L.linRaw z i) = ∑ a, (|(z i a : ℝ)| + 1) := by
  rw [linRaw, rawNorm1_flatMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp [rawNorm1, tm]

theorem rawNorm1_momF {Gs : List (List ℕ)} (b : List ℕ → ℚ) {m : ℕ} (K : ℚ) {Lb : ℕ}
    (hA : L.A ^ m ≤ Lb) (hB : L.B ^ 2 ≤ Lb) :
    rawNorm1 (L.momF Gs b m K Lb) =
      (Gs.map fun γ => |((K * b γ : ℚ) : ℝ)|).sum + (L.A : ℝ) ^ m + L.B * (L.B : ℝ) ^ 2 := by
  rw [momF, rawNorm1_append, rawNorm1_append, rawNorm1_neg, rawNorm1_neg,
    rawNorm1_prodRaw (by simpa using hA), rawNorm1_flatMap]
  have h2 : ∀ c : Fin L.B,
      rawNorm1 (prodRaw (L.N + L.d) Lb (List.replicate 2 (L.pLin c))) = (L.B : ℝ) ^ 2 := by
    intro c
    rw [rawNorm1_prodRaw (by simpa [sq] using hB), List.map_replicate, List.prod_replicate,
      rawNorm1_pLin]
  simp only [h2, List.map_replicate, List.prod_replicate, rawNorm1_cLin, List.map_const',
    List.sum_replicate, List.length_finRange, nsmul_eq_mul]
  congr 2
  simp [rawNorm1, bPart, tm, Function.comp_def]

theorem rawNorm1_coefF (z : Fin L.n → Fin L.d → ℚ) {s Lb : ℕ} (hLb : (2 * L.d) ^ (2 * s) ≤ Lb) :
    rawNorm1 (L.coefF z s Lb) = L.A + ∑ i, (∑ a, (|(z i a : ℝ)| + 1)) ^ (2 * s) := by
  rw [coefF, rawNorm1_append, rawNorm1_neg, rawNorm1_cLin, rawNorm1_flatMap, Fin.sum_univ_def]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  rw [rawNorm1_prodRaw (by simpa [wTerm] using hLb), List.map_cons, List.prod_cons,
    List.map_replicate, List.prod_replicate, rawNorm1_wTerm, rawNorm1_linRaw, one_mul]

variable {L}

/-- **The moment constraints are small**: `‖Mom_γ‖₁ ≤ |K| |Gs| b₀ + |𝒜|^m + |ℬ|³` for
coefficients `|b_γ| ≤ b₀`. -/
theorem coeffNorm1_momRaw_le (hL : L.Good Gs s t m Lb) (b : List ℕ → ℚ) (K : ℚ) {b₀ : ℝ}
    (hb : ∀ γ ∈ Gs, |(b γ : ℝ)| ≤ b₀) (γ : List ℕ) :
    coeffNorm1 ((L.momRaw Gs b m K Lb γ).toPoly L.N) ≤
      |(K : ℝ)| * (Gs.length * b₀) + (L.A : ℝ) ^ m + (L.B : ℝ) ^ 3 := by
  refine (coeffNorm1_toPoly_le _ _).trans ((rawNorm1_coeffV_le _ _ _ _).trans ?_)
  rw [L.rawNorm1_momF b K hL.powA hL.powB]
  have h : (Gs.map fun γ => |((K * b γ : ℚ) : ℝ)|).sum ≤ |(K : ℝ)| * (Gs.length * b₀) := by
    calc (Gs.map fun γ => |((K * b γ : ℚ) : ℝ)|).sum
        ≤ (Gs.map fun _ => |(K : ℝ)| * b₀).sum := List.sum_le_sum fun γ hγ => by
          rw [Rat.cast_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hb γ hγ) (abs_nonneg _)
      _ = |(K : ℝ)| * (Gs.length * b₀) := by
          rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
          ring
  nlinarith

/-- **The coefficient constraints are small**: `‖Coef_α‖₁ ≤ |𝒜| + n (d (Z₀ + 1))^{2s}` for data
`|zᵢₐ| ≤ Z₀`. -/
theorem coeffNorm1_coefRaw_le (hL : L.Good Gs s t m Lb) (z : Fin L.n → Fin L.d → ℚ) {Z₀ : ℝ}
    (hz : ∀ i a, |(z i a : ℝ)| ≤ Z₀) (α : List ℕ) :
    coeffNorm1 ((L.coefRaw z s Lb α).toPoly L.N) ≤ L.A + L.n * (L.d * (Z₀ + 1)) ^ (2 * s) := by
  refine (coeffNorm1_toPoly_le _ _).trans ((rawNorm1_coeffV_le _ _ _ _).trans ?_)
  rw [L.rawNorm1_coefF z hL.lin]
  have h : ∀ i, (∑ a, (|(z i a : ℝ)| + 1)) ^ (2 * s) ≤ (L.d * (Z₀ + 1)) ^ (2 * s) := fun i => by
    refine pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => by positivity) ?_ _
    calc ∑ a, (|(z i a : ℝ)| + 1) ≤ ∑ _a : Fin L.d, (Z₀ + 1) :=
          Finset.sum_le_sum fun a _ => by linarith [hz i a]
      _ = L.d * (Z₀ + 1) := by simp; ring
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

/-- `‖σ - ∑ᵢ wᵢ‖₁ ≤ n + 1`. -/
theorem coeffNorm1_sum_sub_le :
    coeffNorm1 (X L.sv - ∑ i, X (L.wv i) : MvPolynomial (Fin L.N) ℝ) ≤ L.n + 1 := by
  refine (coeffNorm1_sub_le _ _).trans ?_
  rw [coeffNorm1_X]
  have := coeffNorm1_sum_le_card_mul (Finset.univ : Finset (Fin L.n))
    (fun i => (X (L.wv i) : MvPolynomial (Fin L.N) ℝ)) (b := 1) fun i _ => (coeffNorm1_X _).le
  simp only [Finset.card_univ, Fintype.card_fin, mul_one] at this
  linarith

end Norms

end Lay

/-! ### The constraints -/

namespace Lay

variable (L : Lay) (z : Fin L.n → Fin L.d → ℚ) (Gs : List (List ℕ)) (b : List ℕ → ℚ)
  (s m : ℕ) (K Bd : ℚ) (Lb : ℕ)

theorem boolRaw_mem (i : Fin L.n) : L.boolRaw i ∈ L.equalities z Gs b s m K Lb :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)))

theorem sumRaw_mem : L.sumRaw ∈ L.equalities z Gs b s m K Lb :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))

theorem coefRaw_mem {α : List ℕ} (hα : α ∈ L.As) :
    L.coefRaw z s Lb α ∈ L.equalities z Gs b s m K Lb :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨α, hα, rfl⟩))

theorem momRaw_mem {γ : List ℕ} (hγ : γ ∈ Gs) :
    L.momRaw Gs b m K Lb γ ∈ L.equalities z Gs b s m K Lb :=
  List.mem_append_right _ (List.mem_map.2 ⟨γ, hγ, rfl⟩)

variable {L z Gs b s m K Lb} in
/-- **The equalities, case by case.** -/
theorem cases_of_mem_equalities {r : RawPoly} (hr : r ∈ L.equalities z Gs b s m K Lb) :
    (∃ i, r = L.boolRaw i) ∨ r = L.sumRaw ∨ (∃ α ∈ L.As, r = L.coefRaw z s Lb α) ∨
      ∃ γ ∈ Gs, r = L.momRaw Gs b m K Lb γ := by
  simp only [equalities, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((⟨i, h⟩ | h) | ⟨α, hα, h⟩) | ⟨γ, hγ, h⟩
  · exact Or.inl ⟨i, h.symm⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨α, hα, h.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨γ, hγ, h.symm⟩))

theorem totalDegree_ballRaw_le : ((L.ballRaw Bd).toPoly L.N).totalDegree ≤ 2 := by
  refine totalDegree_toPoly_le fun τ hτ => ?_
  rcases List.mem_cons.1 hτ with rfl | hτ
  · simp [udeg, List.getD_eq_getElem?_getD]
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hτ
    rw [udeg_unitExp]

variable {L z Gs b s m K Lb} in
/-- **Every equality has degree at most `max (2s + 1) (max m 2)`.** -/
theorem totalDegree_le_of_mem {r : RawPoly} (hr : r ∈ L.equalities z Gs b s m K Lb) :
    (r.toPoly L.N).totalDegree ≤ max (2 * s + 1) (max m 2) := by
  rcases cases_of_mem_equalities hr with ⟨i, rfl⟩ | rfl | ⟨α, -, rfl⟩ | ⟨γ, -, rfl⟩
  · refine totalDegree_toPoly_le fun τ hτ => ?_
    simp only [boolRaw, List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl <;> rw [udeg_unitExp] <;> omega
  · refine totalDegree_toPoly_le fun τ hτ => ?_
    rcases List.mem_cons.1 hτ with rfl | hτ
    · rw [udeg_unitExp]
      omega
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hτ
      rw [udeg_unitExp]
      omega
  · exact (L.totalDegree_coefRaw_le z s Lb α).trans (le_max_left _ _)
  · exact (L.totalDegree_momRaw_le Gs b m K Lb γ).trans (le_max_right _ _)

end Lay

/-! ### The problem: no cuts, the system, validity, the objective -/

/-- **Nothing is cut** by the budget `Lb` when `m s ≤ t`, `s ≤ t` and `(2d + 2)^{2t} ≤ Lb`. -/
def Fits (d s t m Lb : ℕ) : Prop := m * s ≤ t ∧ s ≤ t ∧ (2 * d + 2) ^ (2 * t) ≤ Lb

theorem allB_eq_of_fits {d s t m Lb D : ℕ} (h : Fits d s t m Lb) (hD : D ≤ 2 * t) :
    Mono.allB Lb d D = Mono.all d D := by
  obtain ⟨-, -, hLb⟩ := h
  have h1 : (d + 1) ^ D ≤ (2 * d + 2) ^ (2 * t) :=
    (Nat.pow_le_pow_right (by omega) hD).trans (Nat.pow_le_pow_left (by omega) _)
  have h2 : D ≤ (2 * d + 2) ^ (2 * t) :=
    hD.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
  exact Mono.allB_eq (h2.trans hLb) (h1.trans hLb)

/-- **The layout of the problem satisfies the hypotheses of the identities** when nothing is
cut. -/
theorem good_lay {n d s t m Lb : ℕ} (h : Fits d s t m Lb) :
    (lay n d s t Lb).Good (gams d t Lb) s t m Lb := by
  have hA : Mono.allB Lb d (2 * s) = Mono.all d (2 * s) :=
    allB_eq_of_fits h (by have := h.2.1; omega)
  have hB : Mono.allB Lb d t = Mono.all d t := allB_eq_of_fits h (by omega)
  have hG : Mono.allB Lb d (2 * t) = Mono.all d (2 * t) := allB_eq_of_fits h le_rfl
  obtain ⟨hms, hst, hLb⟩ := h
  have hd : (d + 1) ^ (2 * t) ≤ Lb := (Nat.pow_le_pow_left (by omega) _).trans hLb
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, ?_, ?_, ?_, hms, ?_, ?_, ?_⟩
  · change e ∈ Mono.allB Lb d (2 * s) ↔ _
    rw [hA, Mono.mem_all]
    exact Iff.rfl
  · change e ∈ Mono.allB Lb d t ↔ _
    rw [hB, Mono.mem_all]
    exact Iff.rfl
  · change e ∈ Mono.allB Lb d (2 * t) ↔ _
    rw [hG, Mono.mem_all]
    exact Iff.rfl
  · change (Mono.allB Lb d (2 * s)).Nodup
    rw [hA]
    exact Mono.nodup_all _ _
  · change (Mono.allB Lb d t).Nodup
    rw [hB]
    exact Mono.nodup_all _ _
  · change (Mono.allB Lb d (2 * t)).Nodup
    rw [hG]
    exact Mono.nodup_all _ _
  · change (2 * d) ^ (2 * s) ≤ Lb
    exact (Nat.pow_le_pow_left (by omega) _).trans
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans hLb)
  · change (Mono.allB Lb d (2 * s)).length ^ m ≤ Lb
    rw [hA]
    calc (Mono.all d (2 * s)).length ^ m ≤ ((d + 1) ^ (2 * s)) ^ m :=
          Nat.pow_le_pow_left (Mono.length_all_le _ _) _
      _ = (d + 1) ^ (2 * s * m) := (pow_mul _ _ _).symm
      _ ≤ (d + 1) ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ Lb := hd
  · change (Mono.allB Lb d t).length ^ 2 ≤ Lb
    rw [hB]
    calc (Mono.all d t).length ^ 2 ≤ ((d + 1) ^ t) ^ 2 :=
          Nat.pow_le_pow_left (Mono.length_all_le _ _) _
      _ = (d + 1) ^ (2 * t) := by rw [← pow_mul, mul_comm]
      _ ≤ Lb := hd

section System

variable {n d : ℕ} (z : Fin n → Fin d → ℚ) (b : List ℕ → ℚ) (s t m : ℕ) (K Bd : ℚ) (Lb : ℕ)

/-- The system of the problem. -/
noncomputable abbrev realSystem : System (Fin (lay n d s t Lb).N) :=
  (problem z b s t m K Bd Lb).system

variable {z b s t m K Bd Lb}

theorem mem_eq {r : RawPoly}
    (hr : r ∈ (lay n d s t Lb).equalities z (gams d t Lb) b s m K Lb) :
    r.toPoly (lay n d s t Lb).N ∈ (realSystem z b s t m K Bd Lb).eq :=
  List.mem_map.2 ⟨r, hr, rfl⟩

/-- **The ball** `Bd - ∑ₖ xₖ² ≥ 0` is the only inequality. -/
theorem ineq_realSystem :
    (realSystem z b s t m K Bd Lb).ineq = {C (Bd : ℝ) - ∑ k : Fin (lay n d s t Lb).N, X k ^ 2} := by
  ext f
  change f ∈ [((lay n d s t Lb).ballRaw Bd).toPoly (lay n d s t Lb).N] ↔ _
  rw [Lay.toPoly_ballRaw, List.mem_singleton, Set.mem_singleton_iff]

theorem ball_mem_system :
    (C (Bd : ℝ) - ∑ k : Fin (lay n d s t Lb).N, X k ^ 2) ∈ (realSystem z b s t m K Bd Lb).ineq := by
  rw [ineq_realSystem]
  rfl

/-- **Booleanity of the weights** `wᵢ² = wᵢ` (only of the weights). -/
theorem bool_mem (i : Fin n) :
    X ((lay n d s t Lb).wv i) ^ 2 - X ((lay n d s t Lb).wv i) ∈
      (realSystem z b s t m K Bd Lb).eq := by
  have := mem_eq (Bd := Bd) ((lay n d s t Lb).boolRaw_mem z (gams d t Lb) b s m K Lb i)
  rwa [Lay.toPoly_boolRaw (lay n d s t Lb) i] at this

/-- **The size** `σ = ∑ᵢ wᵢ`. -/
theorem sum_mem :
    X (lay n d s t Lb).sv - ∑ i, X ((lay n d s t Lb).wv i) ∈
      (realSystem z b s t m K Bd Lb).eq := by
  have := mem_eq (Bd := Bd) ((lay n d s t Lb).sumRaw_mem z (gams d t Lb) b s m K Lb)
  rwa [Lay.toPoly_sumRaw] at this

/-- **The coefficient constraints** `Coef_α = 0`, `|α| ≤ 2s`. -/
theorem coef_mem {α : List ℕ} (hα : α ∈ (lay n d s t Lb).As) :
    ((lay n d s t Lb).coefRaw z s Lb α).toPoly (lay n d s t Lb).N ∈
      (realSystem z b s t m K Bd Lb).eq :=
  mem_eq ((lay n d s t Lb).coefRaw_mem z (gams d t Lb) b s m K Lb hα)

/-- **The moment constraints** `Mom_γ = 0`, `|γ| ≤ 2t`. -/
theorem mom_mem {γ : List ℕ} (hγ : γ ∈ gams d t Lb) :
    ((lay n d s t Lb).momRaw (gams d t Lb) b m K Lb γ).toPoly (lay n d s t Lb).N ∈
      (realSystem z b s t m K Bd Lb).eq :=
  mem_eq ((lay n d s t Lb).momRaw_mem z (gams d t Lb) b s m K Lb hγ)

/-- **Every equality of the problem has degree at most `max (2s + 1) (max m 2)`.** -/
theorem totalDegree_le_of_mem_eq {f : MvPolynomial (Fin (lay n d s t Lb).N) ℝ}
    (hf : f ∈ (realSystem z b s t m K Bd Lb).eq) :
    f.totalDegree ≤ max (2 * s + 1) (max m 2) := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hf
  exact Lay.totalDegree_le_of_mem hr

/-- **Validity**: for `t ≥ 1` and `Bd ≥ 0` the problem is valid for the solver. -/
theorem problem_valid (ht : 1 ≤ t) (hBd : 0 ≤ Bd) : (problem z b s t m K Bd Lb).Valid := by
  refine ⟨⟨32 * t, show 64 * t = 32 * t + 32 * t by ring⟩, show 2 ≤ 64 * t by omega, ?_,
    ⟨Bd, ?_⟩, List.nodup_singleton _, ?_, ?_⟩
  · intro q hq
    change q ∈ [(lay n d s t Lb).objRaw] at hq
    rw [List.mem_singleton] at hq
    subst hq
    refine (totalDegree_toPoly_le (D := 1) fun τ hτ => ?_).trans (show 1 ≤ 64 * t by omega)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hτ
    change udeg (lay n d s t Lb).N (unitExp (lay n d s t Lb).N ((lay n d s t Lb).wv i) 1) ≤ 1
    rw [udeg_unitExp]
  · change _ ∈ [((lay n d s t Lb).ballRaw Bd).toPoly (lay n d s t Lb).N]
    rw [Lay.toPoly_ballRaw]
    exact List.mem_singleton_self _
  · intro f hf _
    change f ∈ [((lay n d s t Lb).ballRaw Bd).toPoly (lay n d s t Lb).N] at hf
    rw [Lay.toPoly_ballRaw] at hf
    obtain rfl := List.mem_singleton.1 hf
    have h0 : ∀ k : Fin (lay n d s t Lb).N, (X k ^ 2 : MvPolynomial _ ℝ).coeff 0 = 0 := fun k => by
      simp [coeff_X_pow]
    change 0 ≤ (C (Bd : ℝ) - ∑ k : Fin (lay n d s t Lb).N, X k ^ 2 :
      MvPolynomial (Fin (lay n d s t Lb).N) ℝ).coeff 0
    simp only [AddMonoidAlgebra.coeff_sub_apply, coeff_sum, h0, Finset.sum_const_zero, sub_zero,
      coeff_zero_C]
    exact_mod_cast hBd
  · change 0 < (lay n d s t Lb).n + (lay n d s t Lb).d + 1 + (lay n d s t Lb).A +
      (lay n d s t Lb).B * (lay n d s t Lb).B
    omega

/-- **A program the solver handles and that some pseudo-expectation satisfies.** -/
def _root_.SoS.Solver.Problem.Solvable (P : Problem) : Prop :=
  P.Valid ∧ ∃ E : PseudoExpectation (Fin P.numVars) P.degree, E.Satisfies P.system

/-- **The evaluation at a feasible point satisfies the program**: a real point `y` that satisfies
the ball, the Boolean and size equalities and the coefficient and moment equalities. -/
theorem satisfies_of_eval (y : Fin (lay n d s t Lb).N → ℝ)
    (hball : ∑ k, y k ^ 2 ≤ Bd)
    (hbool : ∀ i, y ((lay n d s t Lb).wv i) ^ 2 = y ((lay n d s t Lb).wv i))
    (hsum : y (lay n d s t Lb).sv = ∑ i, y ((lay n d s t Lb).wv i))
    (hcoef : ∀ α ∈ (lay n d s t Lb).As,
      eval y (((lay n d s t Lb).coefRaw z s Lb α).toPoly (lay n d s t Lb).N) = 0)
    (hmom : ∀ γ ∈ gams d t Lb,
      eval y (((lay n d s t Lb).momRaw (gams d t Lb) b m K Lb γ).toPoly
        (lay n d s t Lb).N) = 0) (ℓ : ℕ) :
    (PseudoExpectation.ofPoint ℓ y).Satisfies (realSystem z b s t m K Bd Lb) := by
  refine PseudoExpectation.satisfies_ofPoint (fun f hf => ?_) fun f hf => ?_
  · rw [ineq_realSystem, Set.mem_singleton_iff] at hf
    subst hf
    simp only [map_sub, eval_C, map_sum, map_pow, eval_X]
    linarith
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hf
    rcases Lay.cases_of_mem_equalities hr with ⟨i, rfl⟩ | rfl | ⟨α, hα, rfl⟩ | ⟨γ, hγ, rfl⟩
    · change eval y (((lay n d s t Lb).boolRaw i).toPoly (lay n d s t Lb).N) = 0
      rw [Lay.toPoly_boolRaw]
      simp [hbool]
    · change eval y ((lay n d s t Lb).sumRaw.toPoly (lay n d s t Lb).N) = 0
      rw [Lay.toPoly_sumRaw]
      simp [hsum]
    · exact hcoef α hα
    · exact hmom γ hγ

/-- **The objective** `Ẽ[q₀] = -∑ᵢ Ẽ[wᵢ]`. -/
theorem objective_eq {ℓ : ℕ} (E : PseudoExpectation (Fin (lay n d s t Lb).N) ℓ) :
    (problem z b s t m K Bd Lb).objective E = -∑ i, E (X ((lay n d s t Lb).wv i)) := by
  change E ((lay n d s t Lb).objRaw.toPoly (lay n d s t Lb).N) +
    (([] : List RawPoly).map fun q => E (q.toPoly (lay n d s t Lb).N) ^ 2).sum = _
  rw [Lay.toPoly_objRaw, List.map_nil, List.sum_nil, add_zero, map_neg, map_sum]

end System

/-! ### The coefficients of `B̃` from data -/

section BTilde

variable {nY d : ℕ} (Y : Fin nY → Fin d → ℚ)

/-- `⟨Yⱼ, v⟩` in the variables `v`. -/
def yLin (j : Fin nY) : RawPoly := (List.finRange d).map fun a : Fin d => (unitExp d a 1, Y j a)

/-- `B̃(v) = (n t^t)⁻¹ ∑ⱼ ⟨Yⱼ, v⟩^{2t}`, in the variables `v`, for `n` points `Yⱼ`. -/
def bRaw (t Lb : ℕ) : RawPoly :=
  (List.finRange nY).flatMap fun j =>
    smul ((nY : ℚ) * t ^ t)⁻¹ (prodRaw d Lb (List.replicate (2 * t) (yLin Y j)))

/-- The coefficients of `B̃`: `b_γ = (n t^t)⁻¹ ∑ⱼ multinom(γ) Yⱼ^γ`, read off `bRaw`. -/
def bOf (t Lb : ℕ) (γ : List ℕ) : ℚ := Poly.coeff d (bRaw Y t Lb) γ

theorem expo_mem_bRaw {t Lb : ℕ} {Gs : List (List ℕ)}
    (memG : ∀ e, e ∈ Gs ↔ e.length = d ∧ e.sum ≤ 2 * t) :
    ∀ τ ∈ bRaw Y t Lb, expo d τ.1 ∈ Gs := by
  intro τ hτ
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hτ
  obtain ⟨τ', hτ', he⟩ := mem_smul hj
  rw [he]
  obtain ⟨tup, htup, rfl⟩ := mem_prodRaw hτ'
  obtain ⟨hlen, hmem⟩ := forall₂_replicate htup
  refine (memG _).2 ⟨length_expo _ _, ?_⟩
  have hsum : (expo d (prodTerm d tup).1).sum =
      (tup.map fun τ => ((List.range d).map fun i => τ.1.getD i 0).sum).sum :=
    sum_getD_sumE (List.range d) (fun i hi => List.mem_range.1 hi) tup
  rw [hsum]
  have h1 : ∀ τ ∈ tup, ((List.range d).map fun i => τ.1.getD i 0).sum ≤ 1 := by
    intro τ hτ
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 (hmem τ hτ)
    rw [map_getD_range (length_unitExp _ _ _), sum_unitExp]
  have := sum_map_le tup (fun τ => ((List.range d).map fun i => τ.1.getD i 0).sum) h1
  rw [hlen] at this
  omega

/-- **`B̃` from its coefficients**: `∑_{γ ∈ Gs} b_γ φ^γ = (n t^t)⁻¹ ∑ⱼ ⟨Yⱼ, φ⟩^{2t}`, when `Gs`
lists the exponent vectors of degree at most `2t` once each and nothing is cut. -/
theorem sum_bOf_mul_powE {S : Type*} [CommRing S] [Algebra ℝ S] {t Lb : ℕ}
    (hLb : d ^ (2 * t) ≤ Lb) {Gs : List (List ℕ)}
    (memG : ∀ e, e ∈ Gs ↔ e.length = d ∧ e.sum ≤ 2 * t) (hG : Gs.Nodup) (φ : Fin d → S) :
    (Gs.map fun γ => algebraMap ℝ S (bOf Y t Lb γ : ℝ) * powE φ γ).sum =
      algebraMap ℝ S (((nY : ℚ) * t ^ t)⁻¹ : ℚ) *
        ∑ j, (∑ a, algebraMap ℝ S (Y j a : ℝ) * φ a) ^ (2 * t) := by
  rw [show (Gs.map fun γ => algebraMap ℝ S (bOf Y t Lb γ : ℝ) * powE φ γ) =
      Gs.map fun γ => algebraMap ℝ S (Poly.coeff d (bRaw Y t Lb) γ : ℝ) * powE φ γ from rfl,
    sum_coeff_mul_powE φ hG (expo_mem_bRaw Y memG), bRaw, toPoly_flatMap, map_list_sum,
    List.map_map, Finset.mul_sum, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  have hlin : aeval φ ((yLin Y j).toPoly d) = ∑ a, algebraMap ℝ S (Y j a : ℝ) * φ a := by
    rw [yLin, toPoly_map, map_list_sum, List.map_map, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [Function.comp_apply, termPoly_unitExp]
    simp
  rw [Function.comp_apply, toPoly_smul, toPoly_prodRaw_replicate (by simpa [yLin] using hLb),
    map_mul, map_pow, aeval_C, hlin]

/-- `sum_bOf_mul_powE` for the problem, when nothing is cut. -/
theorem sum_bOf_mul_powE_of_fits {S : Type*} [CommRing S] [Algebra ℝ S] {s t m Lb : ℕ}
    (h : Fits d s t m Lb) (φ : Fin d → S) :
    ((gams d t Lb).map fun γ => algebraMap ℝ S (bOf Y t Lb γ : ℝ) * powE φ γ).sum =
      algebraMap ℝ S (((nY : ℚ) * t ^ t)⁻¹ : ℚ) *
        ∑ j, (∑ a, algebraMap ℝ S (Y j a : ℝ) * φ a) ^ (2 * t) :=
  sum_bOf_mul_powE Y ((Nat.pow_le_pow_left (by omega) _).trans h.2.2)
    ((good_lay (n := 0) h).memG) ((good_lay (n := 0) h).nodupG) φ

end BTilde

end BS23.SmallRadius

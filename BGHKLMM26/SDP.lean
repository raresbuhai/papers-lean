module

public import BGHKLMM26.Ideal
public import BGHKLMM26.Opt
public import SumOfSquaresSolver.Algorithm.Correct

/-!
# The SDP, through the sum-of-squares solver

[BGHKLMM26, Section 3]: the Goemans–Williamson SDP with triangle inequalities, as a degree-2
sum-of-squares problem in `n` variables (`BGHKLMM26.SDP.problem`): the equalities `xᵢ² = 1`, the
triangle inequalities `1 - b xᵢxⱼ - b' xᵢxₖ + b b' xⱼxₖ ≥ 0` for `i < j < k` and signs
`b, b' = ±1` (each of the four triangle inequalities of a triple once, which those of the other
orders of the triple repeat), and the bound `n - ∑ xᵢ² ≥ 0`, minimizing `-∑ w (1 + b xᵢxⱼ)/2`.

From the solver's guarantee (`SoS.Solver.Correct`), the moments `Mᵢⱼ = Ẽ[xᵢ xⱼ]`
(`BGHKLMM26.SDP.momentsOf`) form a positive semidefinite matrix that satisfies the constraints up
to the solver's accuracy and has value at least `opt - γ`, since every assignment is a competitor
(`BGHKLMM26.SDP.correct_spec`).
-/

@[expose] public section

namespace BGHKLMM26.SDP

open SoS SoS.Solver MvPolynomial GW

/-! ### The problem -/

/-- The exponent vector of `xᵢ xⱼ` (of `xᵢ²` for `i = j`). -/
def pairExp (n i j : ℕ) : List ℕ :=
  (List.range n).map fun l ↦ (if l = i then 1 else 0) + (if l = j then 1 else 0)

/-- The bound `n - ∑ xᵢ² ≥ 0`. -/
def ballC (n : ℕ) : RawPoly := ([], (n : ℚ)) :: (List.range n).map fun i ↦ (pairExp n i i, -1)

/-- `s (xᵢ² - 1)`. -/
def sqC (n i : ℕ) (s : ℚ) : RawPoly := [(pairExp n i i, s), ([], -s)]

/-- The triangle inequality `1 - b xᵢxⱼ - b' xᵢxₖ + b b' xⱼxₖ ≥ 0`. -/
def triC (n i j k : ℕ) (b b' : ℚ) : RawPoly :=
  [([], 1), (pairExp n i j, -b), (pairExp n i k, -b'), (pairExp n j k, b * b')]

/-- The triples `i < j < k` below `n`. -/
def triples (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun i ↦ ((List.range n).filter fun j ↦ i < j).flatMap fun j ↦
    ((List.range n).filter fun k ↦ j < k).map fun k ↦ (i, j, k)

/-- The signs `(b, b')` of the four triangle inequalities of a triple. -/
def signs : List (ℚ × ℚ) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]

/-- The inequalities: the bound and the triangle inequalities. -/
def constraints (n : ℕ) : List RawPoly :=
  ballC n :: (triples n).flatMap fun t ↦ signs.map fun s ↦ triC n t.1 t.2.1 t.2.2 s.1 s.2

/-- The equalities `xᵢ² - 1 = 0`. -/
def equalities (n : ℕ) : List RawPoly := (List.range n).map fun i ↦ sqC n i 1

/-- The objective `-∑ w (1 + b xᵢxⱼ) / 2`. -/
def objective (I : Instance) : RawPoly :=
  I.2.flatMap fun c ↦ [([], -(c.2.2 / 2)), (pairExp I.1 c.1.1 c.1.2, -(c.2.2 * bsignQ c.2.1 / 2))]
where
  /-- `±1` on rationals. -/
  bsignQ (b : Bool) : ℚ := if b then 1 else -1

/-- The SDP as a degree-2 sum-of-squares problem. -/
def problem (I : Instance) : Problem :=
  (I.1, 2, (constraints I.1, equalities I.1), (objective I, []))

/-! ### The polynomials -/

theorem length_pairExp (n i j : ℕ) : (pairExp n i j).length = n := by simp [pairExp]

theorem expo_pairExp (n i j : ℕ) : Poly.expo n (pairExp n i j) = pairExp n i j := by
  unfold Poly.expo
  refine List.ext_getElem (by simp [pairExp]) fun l h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa [pairExp] using h2)]

theorem toFinsupp_pairExp {n i j : ℕ} (hi : i < n) (hj : j < n) :
    Mono.toFinsupp n (pairExp n i j) =
      Finsupp.single (⟨i, hi⟩ : Fin n) 1 + Finsupp.single (⟨j, hj⟩ : Fin n) 1 := by
  ext l
  simp only [Mono.toFinsupp_apply, Finsupp.add_apply, Finsupp.single_apply, pairExp]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_range]
  by_cases h1 : (l : ℕ) = i <;> by_cases h2 : (l : ℕ) = j <;>
    simp [h1, h2, Fin.ext_iff, eq_comm]

/-- The monomial `xᵢ xⱼ`. -/
noncomputable def xx (n i j : ℕ) : MvPolynomial (Fin n) ℝ :=
  if h : i < n ∧ j < n then X ⟨i, h.1⟩ * X ⟨j, h.2⟩ else 0

theorem xx_comm (n i j : ℕ) : xx n i j = xx n j i := by
  unfold xx
  by_cases h : i < n ∧ j < n
  · rw [dite_eq_left h, dite_eq_left ⟨h.2, h.1⟩, mul_comm]
  · rw [dite_eq_right h, dite_eq_right fun h' ↦ h ⟨h'.2, h'.1⟩]

theorem monomial_pairExp {n i j : ℕ} (hi : i < n) (hj : j < n) (c : ℝ) :
    monomial (Mono.toFinsupp n (pairExp n i j)) c = C c * xx n i j := by
  rw [toFinsupp_pairExp hi hj, xx, dite_eq_left ⟨hi, hj⟩, X, X, monomial_mul_monomial, one_mul,
    C_mul_monomial, mul_one]

theorem toFinsupp_nil (n : ℕ) : Mono.toFinsupp n [] = 0 := by
  ext l
  simp [Mono.toFinsupp_apply]

/-- A raw polynomial as a real polynomial, term by term. -/
theorem toPoly_eq (n : ℕ) (p : RawPoly) :
    p.toPoly n = (p.map fun t ↦ monomial (Mono.toFinsupp n t.1) (t.2 : ℝ)).sum := by
  rw [Poly.toPoly_eq_sum]
  congr 1
  exact List.map_congr_left fun t _ ↦ by rw [Poly.toFinsupp_expo]

/-- A pseudo-expectation of a raw polynomial, term by term. -/
theorem apply_toPoly {n ℓ : ℕ} (E : PseudoExpectation (Fin n) ℓ) (p : RawPoly) :
    E (p.toPoly n) = (p.map fun t ↦ (t.2 : ℝ) * E (monomial (Mono.toFinsupp n t.1) 1)).sum := by
  rw [toPoly_eq, map_list_sum E, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  simp only [Function.comp_apply]
  rw [show monomial (Mono.toFinsupp n t.1) (t.2 : ℝ) =
      C (t.2 : ℝ) * monomial (Mono.toFinsupp n t.1) 1 by rw [C_mul_monomial, mul_one],
    PseudoExpectation.map_C_mul]

theorem apply_const {n ℓ : ℕ} (E : PseudoExpectation (Fin n) ℓ) :
    E (monomial (Mono.toFinsupp n []) 1) = 1 := by
  rw [toFinsupp_nil, ← C_apply, map_one, PseudoExpectation.map_one]

theorem apply_pair {n ℓ : ℕ} (E : PseudoExpectation (Fin n) ℓ) {i j : ℕ} (hi : i < n)
    (hj : j < n) : E (monomial (Mono.toFinsupp n (pairExp n i j)) 1) = E (xx n i j) := by
  rw [monomial_pairExp hi hj, map_one, one_mul]

theorem ofPoint_xx {n ℓ : ℕ} (x : Fin n → ℝ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    PseudoExpectation.ofPoint ℓ x (xx n i j) = x ⟨i, hi⟩ * x ⟨j, hj⟩ := by
  rw [PseudoExpectation.ofPoint_apply, xx, dite_eq_left ⟨hi, hj⟩]
  simp

/-! ### The constraints at a pseudo-expectation -/

section Values

variable {n ℓ : ℕ} (E : PseudoExpectation (Fin n) ℓ)

theorem apply_sqC {i : ℕ} (hi : i < n) (s : ℚ) :
    E ((sqC n i s).toPoly n) = s * E (xx n i i) - s := by
  rw [apply_toPoly]
  simp only [sqC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    apply_pair E hi hi, apply_const]
  push_cast
  ring

theorem apply_triC {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (b b' : ℚ) :
    E ((triC n i j k b b').toPoly n) =
      1 - b * E (xx n i j) - b' * E (xx n i k) + b * b' * E (xx n j k) := by
  rw [apply_toPoly]
  simp only [triC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    apply_pair E hi hj, apply_pair E hi hk, apply_pair E hj hk, apply_const]
  push_cast
  ring

theorem apply_objective_aux (n : ℕ) (E : PseudoExpectation (Fin n) ℓ) (l : List Constraint)
    (hval : ∀ c ∈ l, c.1.1 < c.1.2 ∧ c.1.2 < n) :
    ((l.flatMap fun c ↦ [([], -(c.2.2 / 2)),
        (pairExp n c.1.1 c.1.2, -(c.2.2 * objective.bsignQ c.2.1 / 2))]).map
      fun t ↦ (t.2 : ℝ) * E (monomial (Mono.toFinsupp n t.1) 1)).sum =
      -(l.map fun c ↦ (c.2.2 : ℝ) * ((1 + bsign c.2.1 * E (xx n c.1.1 c.1.2)) / 2)).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rcases c with ⟨⟨i, j⟩, b, w⟩
    have hc' := hval ((i, j), b, w) List.mem_cons_self
    simp only at hc'
    obtain ⟨hij, hj⟩ := hc'
    have hi : i < n := hij.trans hj
    have ih' := ih fun c' hc'' ↦ hval c' (List.mem_cons_of_mem _ hc'')
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih', List.map_cons, List.sum_cons]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      apply_pair E hi hj, apply_const]
    cases b <;> simp [objective.bsignQ, bsign] <;> ring

theorem apply_objective {I : Instance} (hI : Valid I) (E : PseudoExpectation (Fin I.1) ℓ) :
    E ((objective I).toPoly I.1) =
      -(I.2.map fun c ↦ (c.2.2 : ℝ) * ((1 + bsign c.2.1 * E (xx I.1 c.1.1 c.1.2)) / 2)).sum := by
  rw [apply_toPoly, objective]
  exact apply_objective_aux I.1 E I.2 fun c hc ↦ by
    obtain ⟨h1, h2, -⟩ := hI.1 c hc
    exact ⟨h1, h2⟩

end Values

/-! ### Degrees and norms of raw polynomials -/

theorem list_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem totalDegree_toPoly_le {n d : ℕ} (p : RawPoly)
    (h : ∀ t ∈ p, (Mono.toFinsupp n t.1).degree ≤ d) : (p.toPoly n).totalDegree ≤ d := by
  rw [toPoly_eq]
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.map_cons, List.sum_cons]
    refine (totalDegree_add _ _).trans
      (max_le ?_ (ih fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')))
    exact (totalDegree_monomial_le _ _).trans (h t List.mem_cons_self)

theorem coeffNorm_toPoly_le (n : ℕ) (p : RawPoly) :
    coeffNorm (p.toPoly n) ≤ (p.map fun t ↦ |(t.2 : ℝ)|).sum := by
  rw [toPoly_eq]
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact (coeffNorm_add_le _ _).trans (add_le_add (by rw [coeffNorm_monomial]) ih)

theorem degree_pairExp_le (n i j : ℕ) : (Mono.toFinsupp n (pairExp n i j)).degree ≤ 2 := by
  rw [Mono.degree_toFinsupp (length_pairExp n i j), pairExp, List.sum_map_add, list_sum_range,
    list_sum_range, Finset.sum_ite_eq', Finset.sum_ite_eq']
  split_ifs <;> omega

theorem degree_nil (n : ℕ) : (Mono.toFinsupp n []).degree ≤ 2 := by
  rw [toFinsupp_nil]; simp

/-! ### The lists of constraints -/

theorem triples_mem {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ triples n) :
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n := by
  simp only [triples, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at ht
  obtain ⟨i, -, j, ⟨-, hij⟩, k, ⟨hk, hjk⟩, rfl⟩ := ht
  exact ⟨hij, hjk, hk⟩

theorem mem_triples {n i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < n) :
    (i, j, k) ∈ triples n := by
  simp only [triples, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  exact ⟨i, by omega, j, ⟨by omega, hij⟩, k, ⟨hk, hjk⟩, rfl⟩

theorem mem_signs {s : ℚ × ℚ} : s ∈ signs ↔ (s.1 = 1 ∨ s.1 = -1) ∧ (s.2 = 1 ∨ s.2 = -1) := by
  rcases s with ⟨b, b'⟩
  simp only [signs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (h | h | h | h) <;> simp [h]
  · rintro ⟨hb | hb, hb' | hb'⟩ <;> simp [hb, hb']

/-- Every inequality is `ballC` or a `triC` on a triple `i < j < k` with signs `±1`. -/
theorem mem_constraints {n : ℕ} {f : RawPoly} (hf : f ∈ constraints n) :
    f = ballC n ∨ ∃ t ∈ triples n, ∃ s ∈ signs, f = triC n t.1 t.2.1 t.2.2 s.1 s.2 := by
  simp only [constraints, List.mem_cons, List.mem_flatMap, List.mem_map] at hf
  rcases hf with rfl | ⟨t, ht, s, hs, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨t, ht, s, hs, rfl⟩

theorem mem_equalities {n : ℕ} {f : RawPoly} (hf : f ∈ equalities n) :
    ∃ i < n, f = sqC n i 1 := by
  simp only [equalities, List.mem_map, List.mem_range] at hf
  obtain ⟨i, hi, rfl⟩ := hf
  exact ⟨i, hi, rfl⟩

theorem degree_constraints {n : ℕ} {f : RawPoly} (hf : f ∈ constraints n) :
    ∀ t ∈ f, (Mono.toFinsupp n t.1).degree ≤ 2 := by
  rcases mem_constraints hf with rfl | ⟨t, -, s, -, rfl⟩
  · intro t ht
    simp only [ballC, List.mem_cons, List.mem_map, List.mem_range] at ht
    rcases ht with rfl | ⟨i, -, rfl⟩
    · exact degree_nil n
    · exact degree_pairExp_le n i i
  · intro t' ht
    simp only [triC, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact degree_nil n
    all_goals exact degree_pairExp_le n _ _

theorem degree_sqC (n i : ℕ) (s : ℚ) : ∀ t ∈ sqC n i s, (Mono.toFinsupp n t.1).degree ≤ 2 := by
  intro t ht
  simp only [sqC, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact degree_pairExp_le n i i
  · exact degree_nil n

theorem ballC_toPoly (n : ℕ) :
    (ballC n).toPoly n = C (n : ℝ) - ∑ i : Fin n, X i ^ 2 := by
  rw [toPoly_eq, ballC, List.map_cons, List.sum_cons, List.map_map, toFinsupp_nil, ← C_apply,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  rw [list_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply]
  rw [toFinsupp_pairExp i.isLt i.isLt, X, sq, monomial_mul_monomial, mul_one]
  simp only [Fin.eta]
  push_cast
  rw [show (-1 : ℝ) = -(1 : ℝ) from rfl, map_neg]

/-- The triangle polynomial, as a real polynomial. -/
theorem triC_toPoly {n i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (b b' : ℚ) :
    (triC n i j k b b').toPoly n =
      1 - C (b : ℝ) * xx n i j - C (b' : ℝ) * xx n i k + C ((b : ℝ) * b') * xx n j k := by
  rw [toPoly_eq]
  simp only [triC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    monomial_pairExp hi hj, monomial_pairExp hi hk, monomial_pairExp hj hk, toFinsupp_nil]
  rw [← C_apply]
  push_cast
  rw [map_neg, map_neg, map_one]
  ring

/-- The triangle inequality of `(i, k, j)` with the signs swapped is that of `(i, j, k)`. -/
theorem triC_swap {n i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (b b' : ℚ) :
    (triC n i j k b b').toPoly n = (triC n i k j b' b).toPoly n := by
  rw [triC_toPoly hi hj hk, triC_toPoly hi hk hj, xx_comm n k j]
  ring

/-- The triangle inequality of `(j, i, k)` with the signs `(b, -b b')` is that of `(i, j, k)`. -/
theorem triC_apex {n i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) {b : ℚ}
    (hb : b = 1 ∨ b = -1) (b' : ℚ) :
    (triC n i j k b b').toPoly n = (triC n j i k b (-(b * b'))).toPoly n := by
  have hC : C (b : ℝ) * C (b : ℝ) = (1 : MvPolynomial (Fin n) ℝ) := by
    rw [← map_mul, show (b : ℝ) * b = 1 by rcases hb with rfl | rfl <;> norm_num, map_one]
  rw [triC_toPoly hi hj hk, triC_toPoly hj hi hk, xx_comm n j i]
  push_cast
  simp only [map_mul, map_neg]
  linear_combination (C (b' : ℝ) * xx n i k) * hC

theorem sign_mul {b b' : ℚ} (hb : b = 1 ∨ b = -1) (hb' : b' = 1 ∨ b' = -1) :
    -(b * b') = 1 ∨ -(b * b') = -1 := by
  rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> norm_num

/-- **Every triangle inequality of a triple of distinct indices is in the system**, as a real
polynomial: it is one of the four of the sorted triple. -/
theorem triC_mem_toPoly {n i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) {b b' : ℚ} (hb : b = 1 ∨ b = -1) (hb' : b' = 1 ∨ b' = -1) :
    (triC n i j k b b').toPoly n ∈ (constraints n).map (RawPoly.toPoly n) := by
  -- A sorted triple with signs `±1` is listed.
  have canon : ∀ {a c d : ℕ} {s s' : ℚ}, a < c → c < d → d < n → (s = 1 ∨ s = -1) →
      (s' = 1 ∨ s' = -1) → (triC n a c d s s').toPoly n ∈ (constraints n).map (RawPoly.toPoly n) :=
    fun hac hcd hd hs hs' ↦ List.mem_map_of_mem (List.mem_cons_of_mem _
      (List.mem_flatMap.2 ⟨_, mem_triples hac hcd hd, List.mem_map.2 ⟨(_, _), mem_signs.2 ⟨hs, hs'⟩,
        rfl⟩⟩))
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hik with h2 | h2 <;>
    rcases lt_or_gt_of_ne hjk with h3 | h3
  · exact canon h1 h3 hk hb hb'
  · rw [triC_swap hi hj hk]; exact canon h2 h3 hj hb' hb
  · omega
  · rw [triC_swap hi hj hk, triC_apex hi hk hj hb']
    exact canon h2 h1 hj hb' (sign_mul hb' hb)
  · rw [triC_apex hi hj hk hb]; exact canon h1 h2 hk hb (sign_mul hb hb')
  · omega
  · rw [triC_apex hi hj hk hb, triC_swap hj hi hk]; exact canon h3 h2 hi (sign_mul hb hb') hb
  · rw [triC_swap hi hj hk, triC_apex hi hk hj hb', triC_swap hk hi hj]
    exact canon h3 h1 hi (sign_mul hb' hb) hb'

/-! ### Validity -/

theorem eval_nonneg_of_isSumSq {n : ℕ} (x : Fin n → ℝ) {h : MvPolynomial (Fin n) ℝ}
    (hh : IsSumSq h) : 0 ≤ eval x h := by
  induction hh with
  | zero => simp
  | sq_add a hs ih => rw [map_add, map_mul]; nlinarith [mul_self_nonneg (eval x a)]

theorem eval_triC {n i j k : ℕ} (x : Fin n → ℝ) (hi : i < n) (hj : j < n) (hk : k < n)
    (b b' : ℚ) : eval x ((triC n i j k b b').toPoly n) =
      1 - b * (x ⟨i, hi⟩ * x ⟨j, hj⟩) - b' * (x ⟨i, hi⟩ * x ⟨k, hk⟩) +
        b * b' * (x ⟨j, hj⟩ * x ⟨k, hk⟩) := by
  rw [← PseudoExpectation.ofPoint_apply (ℓ := 0), apply_triC _ hi hj hk, ofPoint_xx, ofPoint_xx,
    ofPoint_xx]

/-- At a point with `±1` coordinates, every inequality holds. -/
theorem eval_constraints_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ l, x l = 1 ∨ x l = -1)
    {f : RawPoly} (hf : f ∈ constraints n) : 0 ≤ eval x (f.toPoly n) := by
  have hsq : ∀ l, x l * x l = 1 := fun l ↦ by rcases hx l with h | h <;> rw [h] <;> norm_num
  rcases mem_constraints hf with rfl | ⟨t, ht, s, hs, rfl⟩
  · rw [ballC_toPoly]
    simp only [map_sub, eval_C, map_sum, map_pow, eval_X]
    have : ∑ i : Fin n, x i ^ 2 = n := by simp [sq, hsq]
    rw [this, sub_self]
  · obtain ⟨h12, h23, h3⟩ := triples_mem ht
    obtain ⟨hb, hb'⟩ := mem_signs.1 hs
    have h1 : t.1 < n := by omega
    have h2 : t.2.1 < n := by omega
    rw [eval_triC _ h1 h2 h3]
    have hfac : 1 - (s.1 : ℝ) * (x ⟨t.1, h1⟩ * x ⟨t.2.1, h2⟩) -
        s.2 * (x ⟨t.1, h1⟩ * x ⟨t.2.2, h3⟩) + s.1 * s.2 * (x ⟨t.2.1, h2⟩ * x ⟨t.2.2, h3⟩) =
        (1 - s.1 * (x ⟨t.1, h1⟩ * x ⟨t.2.1, h2⟩)) * (1 - s.2 * (x ⟨t.1, h1⟩ * x ⟨t.2.2, h3⟩)) := by
      have := hsq ⟨t.1, h1⟩
      linear_combination (-((s.1 : ℝ) * s.2) * (x ⟨t.2.1, h2⟩ * x ⟨t.2.2, h3⟩)) * this
    rw [hfac]
    have hf1 : ∀ c : ℚ, (c = 1 ∨ c = -1) → ∀ y z : ℝ, (y = 1 ∨ y = -1) → (z = 1 ∨ z = -1) →
        0 ≤ 1 - (c : ℝ) * (y * z) := by
      intro c hc y z hy hz
      rcases hc with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        norm_num
    exact mul_nonneg (hf1 _ hb _ _ (hx _) (hx _)) (hf1 _ hb' _ _ (hx _) (hx _))

/-- At a point with `±1` coordinates, every equality holds. -/
theorem eval_equalities_eq_zero {n : ℕ} {x : Fin n → ℝ} (hx : ∀ l, x l = 1 ∨ x l = -1)
    {f : RawPoly} (hf : f ∈ equalities n) : eval x (f.toPoly n) = 0 := by
  obtain ⟨i, hi, rfl⟩ := mem_equalities hf
  rw [← PseudoExpectation.ofPoint_apply (ℓ := 0), apply_sqC _ hi, ofPoint_xx _ hi hi]
  rcases hx ⟨i, hi⟩ with h | h <;> rw [h] <;> norm_num

/-- The point with coordinates `1` at `p` and `q` and `0` elsewhere. -/
noncomputable def pt (n p q : ℕ) : Fin n → ℝ := fun l ↦ if (l : ℕ) = p ∨ (l : ℕ) = q then 1 else 0

/-- At `pt n p q` with `p < q`, `xₐ xₑ` for `a < e` is `1` exactly when `(a, e) = (p, q)`. -/
theorem pt_mul_pt {n a e p q : ℕ} (ha : a < n) (he : e < n) (hae : a < e) (hpq : p < q) :
    pt n p q ⟨a, ha⟩ * pt n p q ⟨e, he⟩ = if a = p ∧ e = q then 1 else 0 := by
  simp only [pt]
  split_ifs <;> norm_num <;> omega

/-- A triangle inequality of a triple `i < j < k` at `pt n p q`, `p < q`. -/
theorem eval_triC_pt {n i j k p q : ℕ} (hij : i < j) (hjk : j < k) (hk : k < n) (hpq : p < q)
    (b c : ℚ) : eval (pt n p q) ((triC n i j k b c).toPoly n) =
      1 - b * (if i = p ∧ j = q then 1 else 0) - c * (if i = p ∧ k = q then 1 else 0) +
        b * c * (if j = p ∧ k = q then 1 else 0) := by
  rw [eval_triC _ (by omega) (by omega) hk, pt_mul_pt _ _ hij hpq, pt_mul_pt _ _ (by omega) hpq,
    pt_mul_pt _ _ hjk hpq]

/-- Two of the listed triangle inequalities that are equal as polynomials are the same. -/
theorem triC_inj {n : ℕ} {t t' : ℕ × ℕ × ℕ} (ht : t ∈ triples n) (ht' : t' ∈ triples n)
    {s s' : ℚ × ℚ} (hs : s ∈ signs) (hs' : s' ∈ signs)
    (h : (triC n t.1 t.2.1 t.2.2 s.1 s.2).toPoly n =
      (triC n t'.1 t'.2.1 t'.2.2 s'.1 s'.2).toPoly n) :
    t = t' ∧ s = s' := by
  rcases t with ⟨i, j, k⟩
  rcases t' with ⟨i', j', k'⟩
  rcases s with ⟨b, c⟩
  rcases s' with ⟨b', c'⟩
  obtain ⟨hij, hjk, hk⟩ := triples_mem ht
  obtain ⟨hij', hjk', hk'⟩ := triples_mem ht'
  obtain ⟨hb, hc⟩ := mem_signs.1 hs
  obtain ⟨hb', hc'⟩ := mem_signs.1 hs'
  simp only at hij hjk hk hij' hjk' hk' hb hc hb' hc' h ⊢
  -- The values at the points `pt n p q`, `p < q`, agree.
  have hv : ∀ p q, p < q → (1 : ℝ) - b * (if i = p ∧ j = q then 1 else 0) -
      c * (if i = p ∧ k = q then 1 else 0) + b * c * (if j = p ∧ k = q then 1 else 0) =
      1 - b' * (if i' = p ∧ j' = q then 1 else 0) - c' * (if i' = p ∧ k' = q then 1 else 0) +
        b' * c' * (if j' = p ∧ k' = q then 1 else 0) := fun p q hpq ↦ by
    have := congrArg (eval (pt n p q)) h
    rwa [eval_triC_pt hij hjk hk hpq, eval_triC_pt hij' hjk' hk' hpq] at this
  have hb0 : (b : ℝ) ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  have hc0 : (c : ℝ) ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hbc0 : (b : ℝ) * c ≠ 0 := mul_ne_zero hb0 hc0
  -- A value other than `1` at `pt n p q` makes `(p, q)` a pair of `(i', j', k')`.
  have pair : ∀ p q, p < q → ∀ v : ℝ, v ≠ 0 →
      (1 : ℝ) - v = 1 - b' * (if i' = p ∧ j' = q then 1 else 0) -
        c' * (if i' = p ∧ k' = q then 1 else 0) + b' * c' * (if j' = p ∧ k' = q then 1 else 0) →
      (i' = p ∧ j' = q) ∨ (i' = p ∧ k' = q) ∨ (j' = p ∧ k' = q) := by
    intro p q _ v hv0 hvq
    by_contra hn
    simp only [not_or] at hn
    rw [ite_eq_right hn.1, ite_eq_right hn.2.1, ite_eq_right hn.2.2] at hvq
    exact hv0 (by linarith)
  have p1 := pair i j hij b hb0 (by
    have := hv i j hij
    rwa [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega), ite_eq_right (by omega), mul_one,
      mul_zero, mul_zero, sub_zero, add_zero] at this)
  have p2 := pair i k (by omega) c hc0 (by
    have := hv i k (by omega)
    rwa [ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega), mul_one,
      mul_zero, mul_zero, sub_zero, add_zero] at this)
  have p3 := pair j k hjk (-(b * c)) (neg_ne_zero.2 hbc0) (by
    have := hv j k hjk
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, mul_one,
      mul_zero, mul_zero, sub_zero, sub_zero] at this
    linarith)
  have hii : i = i' := by omega
  have hjj : j = j' := by omega
  have hkk : k = k' := by omega
  subst hii hjj hkk
  have v1 := hv i j hij
  have v2 := hv i k (by omega)
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega), ite_eq_right (by omega)] at v1
  rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega)] at v2
  refine ⟨rfl, Prod.ext ?_ ?_⟩
  · exact_mod_cast (by linarith : (b : ℝ) = b')
  · exact_mod_cast (by linarith : (c : ℝ) = c')

theorem triples_nodup (n : ℕ) : (triples n).Nodup := by
  unfold triples
  refine List.nodup_flatMap.2 ⟨fun i _ ↦ List.nodup_flatMap.2 ⟨fun j _ ↦ ?_, ?_⟩, ?_⟩
  · exact ((List.nodup_range).filter _).map fun k k' h ↦ by simpa using h
  · refine ((List.nodup_range).filter _).pairwise_of_forall_ne fun j _ j' _ hjj' ↦ ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨k, -, rfl⟩ ⟨k', -, h⟩
    simp only [Prod.mk.injEq] at h
    exact hjj' h.2.1.symm
  · refine (List.nodup_range).pairwise_of_forall_ne fun i _ i' _ hii' ↦ ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_flatMap, List.mem_map]
    rintro _ ⟨j, -, k, -, rfl⟩ ⟨j', -, k', -, h⟩
    simp only [Prod.mk.injEq] at h
    exact hii' h.1.symm

/-- **No inequality is listed twice**, as a real polynomial. -/
theorem constraints_nodup (n : ℕ) : ((constraints n).map (RawPoly.toPoly n)).Nodup := by
  simp only [constraints, List.map_cons, List.nodup_cons]
  constructor
  · -- The bound is `n` at `0` and a triangle inequality `1`; triangles need `n ≥ 3`.
    intro hmem
    simp only [List.mem_map, List.mem_flatMap] at hmem
    obtain ⟨_, ⟨t, ht, s, -, rfl⟩, h⟩ := hmem
    obtain ⟨h12, h23, h3⟩ := triples_mem ht
    have := congrArg (eval (0 : Fin n → ℝ)) h
    rw [eval_triC _ (by omega) (by omega) h3, ballC_toPoly] at this
    simp only [Pi.zero_apply, mul_zero, sub_zero, add_zero, map_sub, eval_C, map_sum, map_pow,
      eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at this
    have : (n : ℝ) = 1 := this.symm
    norm_cast at this
    omega
  · rw [List.map_flatMap]
    refine List.nodup_flatMap.2 ⟨fun t ht ↦ ?_, ?_⟩
    · rw [List.map_map]
      refine List.Nodup.map_on (fun s hs s' hs' h ↦ (triC_inj ht ht hs hs' h).2) ?_
      norm_num [signs]
    · refine (triples_nodup n).pairwise_of_forall_ne fun t ht t' ht' htt' ↦ ?_
      simp only [Function.onFun, List.disjoint_left, List.mem_map]
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨_, ⟨s', hs', rfl⟩, h⟩
      exact htt' (triC_inj ht' ht hs' hs h).1.symm

/-- **The problem is valid** when there is at least one variable: degree `2`, an explicit bound,
no inequality listed twice, and constant terms `n` and `1`. -/
theorem problem_valid {I : Instance} (hn : 0 < I.1) : (problem I).Valid where
  even_degree := ⟨1, rfl⟩
  two_le_degree := le_rfl
  totalDegree_objective_le q hq := by
    simp only [problem, Problem.linearTerm, Problem.squaredTerms, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    subst hq
    refine totalDegree_toPoly_le _ fun t ht ↦ ?_
    simp only [objective, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨c, -, rfl | rfl⟩ := ht
    · exact degree_nil _
    · exact degree_pairExp_le _ _ _
  ball := ⟨I.1, by
    have hmem : (ballC I.1).toPoly I.1 ∈ (constraints I.1).map (RawPoly.toPoly I.1) :=
      List.mem_map_of_mem List.mem_cons_self
    rwa [ballC_toPoly] at hmem⟩
  nodup := constraints_nodup I.1
  const_nonneg f hf _ := by
    change f ∈ (constraints I.1).map (RawPoly.toPoly I.1) at hf
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.1 hf
    change 0 ≤ (raw.toPoly I.1).coeff 0
    rw [← constantCoeff_eq, ← eval_zero]
    rcases mem_constraints hraw with rfl | ⟨t, ht, s, -, rfl⟩
    · rw [ballC_toPoly]
      simp
    · obtain ⟨h12, h23, h3⟩ := triples_mem ht
      rw [eval_triC _ (by omega) (by omega) h3]
      simp
  numVars_pos := hn

/-! ### What the solver gives -/

/-- The moments `Mᵢⱼ = Ẽ[xᵢ xⱼ]`, read from the solver's output. -/
def momentsOf (n : ℕ) (out : RawPoly) (i j : ℕ) : ℚ := Poly.coeff n out (pairExp n i j)

theorem moment_eq {n ℓ : ℕ} {E : PseudoExpectation (Fin n) ℓ} {out : RawPoly}
    (hM : HasMoments E (out.toPoly n)) (hℓ : 2 ≤ ℓ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    E (xx n i j) = momentsOf n out i j := by
  rw [← apply_pair E hi hj, hM.1 _ ((degree_pairExp_le n i j).trans hℓ),
    Poly.coeff_toPoly _ (length_pairExp n i j), momentsOf]

theorem mem_system {I : Instance} {f : RawPoly} (hf : f ∈ constraints I.1) :
    f.toPoly I.1 ∈ (problem I).system.ineq :=
  List.mem_map_of_mem hf

theorem eq_mem_system {I : Instance} {f : RawPoly} (hf : f ∈ equalities I.1) :
    f.toPoly I.1 ∈ (problem I).system.eq :=
  List.mem_map_of_mem hf

theorem sqC_mem {n i : ℕ} (hi : i < n) : sqC n i 1 ∈ equalities n :=
  List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

theorem bsignQ_cases (b : Bool) : objective.bsignQ b = 1 ∨ objective.bsignQ b = -1 := by
  cases b <;> simp [objective.bsignQ]

theorem bsignQ_cast (b : Bool) : ((objective.bsignQ b : ℚ) : ℝ) = bsign b := by
  cases b <;> simp [objective.bsignQ, bsign]

/-- The satisfied weight of `y` is the SDP value of the `±1` point `bsign ∘ y`. -/
theorem satWeight_extend_eq {I : Instance} (hI : Valid I) (y : Fin I.1 → Bool) :
    satWeight I (BGHKLMM26.extend y) = (I.2.map fun c ↦ (c.2.2 : ℝ) *
      ((1 + bsign c.2.1 * (PseudoExpectation.ofPoint 2 (fun l ↦ bsign (y l))
        (xx I.1 c.1.1 c.1.2))) / 2)).sum := by
  unfold satWeight
  congr 1
  refine List.map_congr_left fun c hc ↦ ?_
  obtain ⟨hij, hj, -⟩ := hI.1 c hc
  have hi : c.1.1 < I.1 := hij.trans hj
  rw [ofPoint_xx _ hi hj]
  simp only [BGHKLMM26.extend, dite_eq_left hi, dite_eq_left hj]
  cases y ⟨c.1.1, hi⟩ <;> cases y ⟨c.1.2, hj⟩ <;> cases c.2.1 <;> simp [bsign]

/-- **The solver's output** [BGHKLMM26, Section 3]: the moments form a positive semidefinite
matrix with diagonal within `2(η + γ)` of `1`, satisfying the triangle inequalities up to
`4(η + γ)`, with SDP value at least `opt - γ`. -/
theorem correct_spec {I : Instance} (hI : Valid I) {η γ : ℚ} (hη : 0 < η) (hγ : 0 < γ)
    {out : RawPoly} (hc : Correct (problem I) η γ (some out)) :
    (∀ a : Fin I.1 → ℝ, 0 ≤ ∑ i, ∑ j, a i * a j * (momentsOf I.1 out i j : ℝ)) ∧
    (∀ i < I.1, |(momentsOf I.1 out i i : ℝ) - 1| ≤ 2 * ((η : ℝ) + γ)) ∧
    (∀ i j k, i < I.1 → j < I.1 → k < I.1 → i ≠ j → i ≠ k → j ≠ k → ∀ b b' : Bool,
      bsign b * (momentsOf I.1 out i j : ℝ) + bsign b' * momentsOf I.1 out i k - 1 -
        4 * ((η : ℝ) + γ) ≤ bsign b * bsign b' * momentsOf I.1 out j k) ∧
    opt I - γ ≤ (I.2.map fun c ↦ (c.2.2 : ℝ) *
      ((1 + bsign c.2.1 * momentsOf I.1 out c.1.1 c.1.2) / 2)).sum := by
  -- The guarantee, over the variables `Fin I.1` and in degree `2`.
  have hc' : ∃ E : PseudoExpectation (Fin I.1) 2, HasMoments E (out.toPoly I.1) ∧
      E.ApproxSatisfies (problem I).system ((η : ℝ) + γ) ∧
      ∀ E' : PseudoExpectation (Fin I.1) 2, E'.ApproxSatisfies (problem I).system η →
        E ((objective I).toPoly I.1) ≤ E' ((objective I).toPoly I.1) + γ := by
    obtain ⟨E, h1, h2, h3⟩ := hc
    refine ⟨E, h1, h2, fun E' hE' ↦ ?_⟩
    have := h3 E' hE'
    simp only [Problem.objective, Problem.linearPart, Problem.squaredTerms, problem,
      List.map_nil, List.sum_nil, add_zero] at this
    exact this
  clear hc
  obtain ⟨E, hM, happ, hopt⟩ := hc'
  have hm : ∀ {i j : ℕ}, i < I.1 → j < I.1 → E (xx I.1 i j) = momentsOf I.1 out i j :=
    fun hi hj ↦ moment_eq hM le_rfl hi hj
  set e : ℝ := (η : ℝ) + γ with hedef
  have he : 0 ≤ e := by positivity
  have happ' : ∀ f ∈ constraints I.1, -(e * coeffNorm (f.toPoly I.1)) ≤ E (f.toPoly I.1) :=
    fun f hf ↦ happ.neg_le_apply_of_mem (mem_system hf)
      (totalDegree_toPoly_le f (degree_constraints hf))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Positive semidefinite: `Ẽ[(∑ aᵢ xᵢ)²] ≥ 0`.
    intro a
    set f : MvPolynomial (Fin I.1) ℝ := ∑ i, C (a i) * X i
    have hdeg : 2 * f.totalDegree ≤ 2 := by
      have : f.totalDegree ≤ 1 := by
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
        refine (totalDegree_mul _ _).trans ?_
        simp
      omega
    have h := E.map_mul_self_nonneg hdeg
    have hexp : f * f = ∑ i, ∑ j, C (a i * a j) * xx I.1 i j := by
      simp only [f, Finset.sum_mul, Finset.mul_sum, xx, Fin.is_lt, and_self, dite_true,
        Fin.eta, C_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hexp, map_sum] at h
    convert h using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PseudoExpectation.map_C_mul, hm i.isLt j.isLt]
  · -- The diagonal, from the equality `xᵢ² - 1 = 0`.
    intro i hi
    have h := happ.2 _ (eq_mem_system (sqC_mem hi)) 1 (by
      simpa using totalDegree_toPoly_le _ (degree_sqC I.1 i 1))
    rw [one_mul, coeffNorm_one, mul_one, apply_sqC _ hi, hm hi hi] at h
    have hn : coeffNorm ((sqC I.1 i 1).toPoly I.1) ≤ 2 :=
      (coeffNorm_toPoly_le I.1 _).trans (by simp [sqC]; norm_num)
    have := mul_le_mul_of_nonneg_left hn he
    push_cast at h
    rw [show (1 : ℝ) * (momentsOf I.1 out i i : ℝ) - 1 = momentsOf I.1 out i i - 1 by ring] at h
    linarith
  · -- The triangle inequalities.
    intro i j k hi hj hk hij hik hjk b b'
    obtain ⟨f, hf, hfeq⟩ := List.mem_map.1 (triC_mem_toPoly hi hj hk hij hik hjk
      (bsignQ_cases b) (bsignQ_cases b'))
    have h := happ' f hf
    rw [hfeq, apply_triC _ hi hj hk, hm hi hj, hm hi hk, hm hj hk] at h
    have hn : coeffNorm ((triC I.1 i j k (objective.bsignQ b)
        (objective.bsignQ b')).toPoly I.1) ≤ 4 :=
      (coeffNorm_toPoly_le I.1 _).trans (by
        cases b <;> cases b' <;> simp [triC, objective.bsignQ] <;> norm_num)
    have := mul_le_mul_of_nonneg_left hn he
    rw [bsignQ_cast, bsignQ_cast] at h
    linarith
  · -- The value: every assignment is a competitor.
    obtain ⟨y, hy⟩ := exists_eq_ciSup_of_finite (f := fun y : Fin I.1 → Bool ↦
      satWeight I (BGHKLMM26.extend y))
    set x : Fin I.1 → ℝ := fun l ↦ bsign (y l)
    have hx : ∀ l, x l = 1 ∨ x l = -1 := fun l ↦ bsign_cases (y l)
    have hcomp : (PseudoExpectation.ofPoint 2 x).ApproxSatisfies (problem I).system η := by
      refine (PseudoExpectation.satisfies_ofPoint (fun p hp ↦ ?_) (fun h hh ↦ ?_)
        ).approxSatisfies.weaken (by positivity)
      · obtain ⟨raw, hraw, rfl⟩ := List.mem_map.1 hp
        exact eval_constraints_nonneg hx hraw
      · obtain ⟨raw, hraw, rfl⟩ := List.mem_map.1 hh
        exact eval_equalities_eq_zero hx hraw
    have hle := hopt _ hcomp
    rw [apply_objective hI, apply_objective hI] at hle
    have hval : opt I = satWeight I (BGHKLMM26.extend y) := by rw [hy]; rfl
    rw [hval, satWeight_extend_eq hI y]
    have heq : (I.2.map fun c ↦ (c.2.2 : ℝ) * ((1 + bsign c.2.1 * E (xx I.1 c.1.1 c.1.2)) / 2)) =
        I.2.map fun c ↦ (c.2.2 : ℝ) * ((1 + bsign c.2.1 * momentsOf I.1 out c.1.1 c.1.2) / 2) :=
      List.map_congr_left fun c hc ↦ by
        obtain ⟨hij, hj, -⟩ := hI.1 c hc
        rw [hm (hij.trans hj) hj]
    rw [heq] at hle
    linarith

/-- At the all-ones point every constraint holds, so it satisfies the system up to every `η ≥ 0`. -/
theorem ones_approxSatisfies (I : Instance) {η : ℝ} (hη : 0 ≤ η) :
    (PseudoExpectation.ofPoint (problem I).degree
      (fun _ : Fin (problem I).numVars ↦ (1 : ℝ))).ApproxSatisfies (problem I).system η := by
  refine (PseudoExpectation.satisfies_ofPoint (fun p hp ↦ ?_) (fun h hh ↦ ?_)
    ).approxSatisfies.weaken hη
  · obtain ⟨raw, hraw, rfl⟩ := List.mem_map.1 hp
    exact eval_constraints_nonneg (fun _ ↦ Or.inl rfl) hraw
  · obtain ⟨raw, hraw, rfl⟩ := List.mem_map.1 hh
    exact eval_equalities_eq_zero (fun _ ↦ Or.inl rfl) hraw

/-- **Without variables**, the moment `Ẽ[1] = 1` alone is a correct output: every
pseudo-expectation in no variables is the evaluation at the empty point. -/
theorem correct_zero {I : Instance} (hn : I.1 = 0) {η γ : ℚ} (hη : 0 ≤ η) (hγ : 0 ≤ γ) :
    Correct (problem I) η γ (some [([], 1)]) := by
  have : IsEmpty (Fin (problem I).numVars) := ⟨fun l ↦ by
    have := l.isLt
    simp only [problem, Problem.numVars, hn] at this
    omega⟩
  -- Every pseudo-expectation takes each polynomial to its constant coefficient.
  have hE : ∀ {ℓ : ℕ} (E : PseudoExpectation (Fin (problem I).numVars) ℓ) (p), E p = p.coeff 0 :=
    fun E p ↦ by rw [eq_C_of_isEmpty p, PseudoExpectation.map_C, coeff_C, ite_eq_left rfl]
  have hα : ∀ α : Fin (problem I).numVars →₀ ℕ, α = 0 := fun α ↦
    Finsupp.ext fun l ↦ (IsEmpty.false l).elim
  have hone : RawPoly.toPoly (problem I).numVars [([], 1)] = 1 := by
    rw [toPoly_eq]
    simp [toFinsupp_nil]
  refine ⟨PseudoExpectation.ofPoint _ fun _ ↦ 1, ⟨fun α _ ↦ ?_, fun α hα' ↦ ?_⟩,
    ones_approxSatisfies I (by positivity), fun E' _ ↦ ?_⟩
  · rw [hα α, hone, hE, coeff_monomial, ite_eq_left rfl, coeff_one, ite_eq_left rfl]
  · rw [hα α] at hα'
    simp at hα'
  · have hsq : (problem I).squaredTerms = [] := rfl
    simp only [Problem.objective, hsq, List.map_nil, List.sum_nil, add_zero, hE]
    linarith [(Rat.cast_nonneg (K := ℝ)).2 hγ]

end BGHKLMM26.SDP

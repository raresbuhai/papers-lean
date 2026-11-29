module

public import BKS23.Biclique
public import SumOfSquaresSolver.Spec
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# The clique program

The sum-of-squares program of [BKS23, Algorithm 5.2], as an input of the solver
(`SoS.Solver.Problem`): variables `w₀, …, wₙ₋₁`, degree `ℓ`, and the constraints

* the inequality `k - ∑ᵢ wᵢ² ≥ 0`, an explicit bound (which the others imply; the solver needs it
  written),
* the equalities `wᵢ² = wᵢ`, `∑ᵢ wᵢ = k`, and `wᵢ wⱼ = 0` for the listed non-edges `{i, j}`.

The objective is `∑ᵢ Ẽ[wᵢ]²` (`q₀ = 0`, `qᵢ = wᵢ`).

* `BKS23.Clique.problem n k ℓ L`: the problem, for a list `L` of non-edges.
* `BKS23.Clique.axioms`: its real system contains the biclique axioms of every bipartite graph
  between a set `U` and its complement that contains the edges of `G` across (so the
  certificates of `BKS23/Certificate.lean` are proofs from it).
* `BKS23.Clique.valid`: the problem is valid when there is a vertex and `ℓ` is even and at least
  `2`; the planted point satisfies it when `G` has a `k`-clique
  (`BKS23.Clique.satisfies_planted`).
* `BKS23.Clique.coeffNorm1_le`: every constraint has `‖·‖₁ ≤ n + k + 1`.

Polynomials are lists of terms with exponent lists over `0, …, n-1` (`SoS.Solver.RawPoly`).
-/

@[expose] public section

namespace BKS23.Clique

open SoS SoS.Solver MvPolynomial Finset

/-! ### Raw polynomials -/

/-- The exponents of `xᵢ^a`. -/
def single (n : ℕ) (i : Fin n) (a : ℕ) : List ℕ :=
  (List.finRange n).map fun j ↦ if j = i then a else 0

/-- The exponents of `xᵢ xⱼ`, for vertex numbers `i ≠ j`. -/
def pair (n i j : ℕ) : List ℕ :=
  (List.finRange n).map fun l : Fin n ↦ if (l : ℕ) = i ∨ (l : ℕ) = j then 1 else 0

/-- `xᵢ² - xᵢ`. -/
def boolPoly (n : ℕ) (i : Fin n) : RawPoly := [(single n i 2, 1), (single n i 1, -1)]

/-- `∑ᵢ xᵢ - k`. -/
def cardPoly (n k : ℕ) : RawPoly :=
  (List.finRange n).map (fun i ↦ (single n i 1, 1)) ++ [([], -(k : ℚ))]

/-- `xᵢ xⱼ`. -/
def edgePoly (n i j : ℕ) : RawPoly := [(pair n i j, 1)]

/-- `k - ∑ᵢ xᵢ²`. -/
def boundPoly (n k : ℕ) : RawPoly :=
  ([], (k : ℚ)) :: (List.finRange n).map fun i ↦ (single n i 2, -1)

/-- The inequalities: the bound `k - ∑ᵢ xᵢ² ≥ 0`. -/
def inequalities (n k : ℕ) : List RawPoly := [boundPoly n k]

/-- The equalities, for the non-edges `L`: `xᵢ² = xᵢ`, `∑ᵢ xᵢ = k`, and `xᵢ xⱼ = 0`. -/
def equalities (n k : ℕ) (L : List (ℕ × ℕ)) : List RawPoly :=
  (List.finRange n).map (boolPoly n) ++ cardPoly n k :: L.map fun e ↦ edgePoly n e.1 e.2

/-- The objective `∑ᵢ Ẽ[wᵢ]²`. -/
def objective (n : ℕ) : RawPoly × List RawPoly :=
  ([], (List.finRange n).map fun i ↦ [(single n i 1, 1)])

/-- **The clique program** for `n` vertices, clique size `k`, degree `ℓ` and non-edges `L`. -/
def problem (n k ℓ : ℕ) (L : List (ℕ × ℕ)) : Problem :=
  (n, ℓ, (inequalities n k, equalities n k L), objective n)

/-! ### The polynomials -/

section Poly

variable {n : ℕ}

theorem toPoly_nil : RawPoly.toPoly n [] = 0 := by simp [RawPoly.toPoly]

theorem toPoly_cons (t : List ℕ × ℚ) (p : RawPoly) :
    RawPoly.toPoly n (t :: p) =
      C (t.2 : ℝ) * (∏ i : Fin n, X i ^ t.1.getD i 0) + RawPoly.toPoly n p := by
  simp [RawPoly.toPoly]

theorem toPoly_append (p q : RawPoly) :
    RawPoly.toPoly n (p ++ q) = RawPoly.toPoly n p + RawPoly.toPoly n q := by
  simp [RawPoly.toPoly]

theorem getD_finRange_map (f : Fin n → ℕ) (j : Fin n) :
    ((List.finRange n).map f).getD j 0 = f j := by
  simp [List.getD_eq_getElem?_getD]

theorem prod_singleExp (i : Fin n) (a : ℕ) :
    ∏ j : Fin n, (X j : MvPolynomial (Fin n) ℝ) ^ (single n i a).getD j 0 = X i ^ a := by
  simp only [single, getD_finRange_map]
  rw [prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

theorem prod_nilExp :
    ∏ j : Fin n, (X j : MvPolynomial (Fin n) ℝ) ^ ([] : List ℕ).getD j 0 = 1 := by
  simp

theorem prod_pairExp {i j : Fin n} (hij : i ≠ j) :
    ∏ l : Fin n, (X l : MvPolynomial (Fin n) ℝ) ^ (pair n i j).getD l 0 = X i * X j := by
  have h : ∀ l : Fin n, (pair n i j).getD l 0 = if l = i ∨ l = j then 1 else 0 := fun l ↦ by
    rw [pair, getD_finRange_map]
    simp only [Fin.val_inj]
  simp_rw [h]
  rw [← prod_mul_prod_compl {i, j}, Finset.prod_pair hij, prod_eq_one fun l hl ↦ ?_]
  · simp
  · have : ¬ (l = i ∨ l = j) := by simpa [not_or] using hl
    simp [this]

theorem toPoly_unit (i : Fin n) : RawPoly.toPoly n [(single n i 1, 1)] = X i := by
  rw [toPoly_cons, prod_singleExp, toPoly_nil]
  simp

theorem toPoly_boolPoly (i : Fin n) : RawPoly.toPoly n (boolPoly n i) = X i ^ 2 - X i := by
  simp only [boolPoly, toPoly_cons, prod_singleExp, toPoly_nil]
  push_cast
  simp only [map_one, one_mul, pow_one, map_neg, neg_mul, add_zero]
  ring

theorem toPoly_cardPoly (k : ℕ) : RawPoly.toPoly n (cardPoly n k) = ∑ i, X i - C (k : ℝ) := by
  rw [cardPoly, toPoly_append, toPoly_cons, prod_nilExp, toPoly_nil]
  simp only [RawPoly.toPoly, List.map_map, Function.comp_def, prod_singleExp, Rat.cast_one,
    map_one, one_mul, pow_one, mul_one, Rat.cast_neg, Rat.cast_natCast, map_neg, add_zero]
  rw [← Fin.sum_univ_def]
  ring

theorem toPoly_edgePoly {i j : Fin n} (hij : i ≠ j) :
    RawPoly.toPoly n (edgePoly n i j) = X i * X j := by
  rw [edgePoly, toPoly_cons, prod_pairExp hij, toPoly_nil]
  simp

theorem toPoly_boundPoly (k : ℕ) :
    RawPoly.toPoly n (boundPoly n k) = C (k : ℝ) - ∑ i, X i ^ 2 := by
  rw [boundPoly, toPoly_cons, prod_nilExp]
  simp only [RawPoly.toPoly, List.map_map, Function.comp_def, prod_singleExp, Rat.cast_neg,
    Rat.cast_one, map_neg, map_one, neg_mul, one_mul, mul_one, Rat.cast_natCast]
  rw [← Fin.sum_univ_def, Finset.sum_neg_distrib]
  ring

end Poly

/-! ### The real system and the biclique axioms -/

variable {n k : ℕ} {L : List (ℕ × ℕ)}

/-- The constraints, as a system of real polynomials. -/
noncomputable abbrev realSystem (n k ℓ : ℕ) (L : List (ℕ × ℕ)) : System (Fin n) :=
  (problem n k ℓ L).system

theorem mem_ineq {ℓ : ℕ} {r : RawPoly} (hr : r ∈ inequalities n k) :
    RawPoly.toPoly n r ∈ (realSystem n k ℓ L).ineq :=
  List.mem_map_of_mem hr

theorem mem_eq {ℓ : ℕ} {r : RawPoly} (hr : r ∈ equalities n k L) :
    RawPoly.toPoly n r ∈ (realSystem n k ℓ L).eq :=
  List.mem_map_of_mem hr

theorem boundPoly_mem : boundPoly n k ∈ inequalities n k := List.mem_singleton_self _

theorem boolPoly_mem (i : Fin n) : boolPoly n i ∈ equalities n k L :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))

theorem cardPoly_mem : cardPoly n k ∈ equalities n k L :=
  List.mem_append_right _ List.mem_cons_self

theorem edgePoly_mem {e : ℕ × ℕ} (he : e ∈ L) : edgePoly n e.1 e.2 ∈ equalities n k L :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem he))

theorem mem_equalities {r : RawPoly} :
    r ∈ equalities n k L ↔ (∃ i, r = boolPoly n i) ∨ r = cardPoly n k ∨
      ∃ e ∈ L, r = edgePoly n e.1 e.2 := by
  simp only [equalities, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons]
  constructor
  · rintro (⟨i, rfl⟩ | rfl | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨e, he, rfl⟩)
  · rintro (⟨i, rfl⟩ | rfl | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨e, he, rfl⟩)

/-- `L` lists every non-edge `{u, v}` of `G`, as `(u, v)` with `u < v`. -/
def ListsNonEdges (G : SimpleGraph (Fin n)) (L : List (ℕ × ℕ)) : Prop :=
  ∀ u v : Fin n, u < v → ¬ G.Adj u v → ((u : ℕ), (v : ℕ)) ∈ L

/-- **The clique program contains the biclique axioms** of every bipartite graph `adj` between
`U` and its complement that contains the edges of `G` across. -/
theorem axioms {ℓ : ℕ} {G : SimpleGraph (Fin n)} (hL : ListsNonEdges G L) {U : Finset (Fin n)}
    {adj : Fin n → Fin n → Prop} (hadj : ∀ u ∈ U, ∀ v ∈ Uᶜ, G.Adj u v → adj u v) :
    Biclique.Axioms (realSystem n k ℓ L) U adj k where
  bool i := by
    have := mem_eq (ℓ := ℓ) (boolPoly_mem (k := k) (L := L) i)
    rwa [toPoly_boolPoly] at this
  card := by
    have := mem_eq (ℓ := ℓ) (cardPoly_mem (n := n) (k := k) (L := L))
    rwa [toPoly_cardPoly] at this
  edge u hu v hv huv := by
    have hne : u ≠ v := fun h ↦ (mem_compl.1 hv) (h ▸ hu)
    have hG : ¬ G.Adj u v := fun h ↦ huv (hadj u hu v hv h)
    rcases lt_or_gt_of_ne hne with h | h
    · have := mem_eq (ℓ := ℓ) (edgePoly_mem (n := n) (k := k) (hL u v h hG))
      rwa [toPoly_edgePoly hne] at this
    · have := mem_eq (ℓ := ℓ) (edgePoly_mem (n := n) (k := k) (hL v u h fun h' ↦ hG h'.symm))
      rwa [toPoly_edgePoly hne.symm, mul_comm] at this

/-! ### The planted point -/

/-- `L` lists only non-edges of `G`, between distinct vertices. -/
def OnlyNonEdges (G : SimpleGraph (Fin n)) (L : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ L, ∃ u v : Fin n, (u : ℕ) = e.1 ∧ (v : ℕ) = e.2 ∧ u ≠ v ∧ ¬ G.Adj u v

/-- The indicator of `S`. -/
noncomputable def planted (S : Finset (Fin n)) : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else 0

theorem planted_sq (S : Finset (Fin n)) (i : Fin n) : planted S i ^ 2 = planted S i := by
  unfold planted
  split_ifs <;> norm_num

theorem sum_planted (S : Finset (Fin n)) : ∑ i, planted S i = S.card := by
  simp [planted]

/-- The planted point satisfies every equality. -/
theorem eval_planted_eq {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hS : G.IsNClique k S)
    (hL : OnlyNonEdges G L) {r : RawPoly} (hr : r ∈ equalities n k L) :
    eval (planted S) (RawPoly.toPoly n r) = 0 := by
  have hcard : (S.card : ℝ) = k := by exact_mod_cast hS.card_eq
  rcases mem_equalities.1 hr with ⟨i, rfl⟩ | rfl | ⟨e, he, rfl⟩
  · simp [toPoly_boolPoly, planted_sq]
  · simp [toPoly_cardPoly, sum_planted, hcard]
  · obtain ⟨u, v, hu, hv, huv, hG⟩ := hL e he
    have hnot : ¬ (u ∈ S ∧ v ∈ S) := fun ⟨h₁, h₂⟩ ↦ hG (hS.isClique h₁ h₂ huv)
    rw [← hu, ← hv, toPoly_edgePoly huv]
    simp only [map_mul, eval_X, planted]
    split_ifs <;> simp_all

/-- The planted point satisfies the bound with equality. -/
theorem eval_planted_bound {S : Finset (Fin n)} (hS : S.card = k) :
    eval (planted S) (RawPoly.toPoly n (boundPoly n k)) = 0 := by
  have hcard : (S.card : ℝ) = k := by exact_mod_cast hS
  simp [toPoly_boundPoly, planted_sq, sum_planted, hcard]

/-- **The planted point satisfies the clique program** when `S` is a `k`-clique of `G`. -/
theorem satisfies_planted {ℓ : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hS : G.IsNClique k S) (hL : OnlyNonEdges G L) :
    (PseudoExpectation.ofPoint ℓ (planted S)).Satisfies (realSystem n k ℓ L) := by
  refine PseudoExpectation.satisfies_ofPoint (fun p hp ↦ ?_) (fun h hh ↦ ?_)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    change r ∈ inequalities n k at hr
    rw [List.mem_singleton.1 hr]
    change 0 ≤ eval (planted S) (RawPoly.toPoly n (boundPoly n k))
    rw [eval_planted_bound hS.card_eq]
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hh
    exact eval_planted_eq hS hL hr

/-! ### Validity -/

/-- **The clique program is valid** when there is a vertex and `ℓ` is even and at least `2`. -/
theorem valid {ℓ : ℕ} (hℓ : Even ℓ) (hℓ2 : 2 ≤ ℓ) (hn : 0 < n) : (problem n k ℓ L).Valid where
  even_degree := hℓ
  two_le_degree := hℓ2
  totalDegree_objective_le q hq := by
    simp only [problem, objective, Problem.linearTerm, Problem.squaredTerms, List.mem_cons,
      List.mem_map, List.mem_finRange, true_and] at hq
    change _ ≤ ℓ
    rcases hq with rfl | ⟨i, rfl⟩
    · simp [toPoly_nil]
    · change (RawPoly.toPoly n [(single n i 1, 1)]).totalDegree ≤ ℓ
      rw [toPoly_unit, totalDegree_X]
      omega
  ball := ⟨k, List.mem_map.2 ⟨boundPoly n k, boundPoly_mem, toPoly_boundPoly k⟩⟩
  nodup := List.nodup_singleton _
  const_nonneg f hf _ := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hf
    change r ∈ inequalities n k at hr
    rw [List.mem_singleton.1 hr]
    change 0 ≤ (RawPoly.toPoly n (boundPoly n k)).coeff 0
    rw [toPoly_boundPoly]
    simp only [AddMonoidAlgebra.coeff_sub_apply, coeff_C, coeff_sum, ite_true]
    have : ∀ i : Fin n, ((X i ^ 2 : MvPolynomial (Fin n) ℝ)).coeff 0 = 0 := fun i ↦ by
      rw [coeff_X_pow, ite_eq_right fun h ↦ by simpa using congrArg (· i) h]
    simp [this]
  numVars_pos := hn

/-! ### Sizes of the constraints -/

theorem coeffNorm1_toPoly_le (r : RawPoly) :
    coeffNorm1 (RawPoly.toPoly n r) ≤ (r.map fun t ↦ |(t.2 : ℝ)|).sum := by
  induction r with
  | nil => simp [toPoly_nil]
  | cons t r ih =>
    rw [toPoly_cons, List.map_cons, List.sum_cons]
    refine (coeffNorm1_add_le _ _).trans (add_le_add ?_ ih)
    refine (coeffNorm1_mul_le _ _).trans ?_
    have h2 : coeffNorm1 (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ t.1.getD i 0) ≤ 1 := by
      refine (coeffNorm1_prod_le _ _).trans ?_
      refine (prod_le_prod₀ (g := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ coeffNorm1_nonneg _)
        fun i _ ↦ ?_).trans (by simp)
      refine (coeffNorm1_pow_le _ _).trans ?_
      simp [coeffNorm1_X]
    rw [coeffNorm1_C]
    exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (by rw [mul_one])

/-- **Every constraint has `‖·‖₁ ≤ n + k + 1`.** -/
theorem coeffNorm1_le {r : RawPoly} (hr : r ∈ inequalities n k ∨ r ∈ equalities n k L) :
    coeffNorm1 (RawPoly.toPoly n r) ≤ n + k + 1 := by
  refine (coeffNorm1_toPoly_le r).trans ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases hr with hr | hr
  · rw [List.mem_singleton.1 hr]
    simp [boundPoly, List.map_map, Function.comp_def]
    linarith
  · rcases mem_equalities.1 hr with ⟨i, rfl⟩ | rfl | ⟨e, -, rfl⟩
    · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt i.isLt
      simp [boolPoly]; linarith
    · simp [cardPoly, List.map_map, Function.comp_def]
    · simp [edgePoly]; linarith

/-! ### The objective -/

/-- The objective of the clique program is `∑ᵢ Ẽ[wᵢ]²`. -/
theorem objective_eq {ℓ : ℕ} (E : PseudoExpectation (Fin n) ℓ) :
    (problem n k ℓ L).objective E = ∑ i, E (X i) ^ 2 := by
  change E (RawPoly.toPoly n []) + (((List.finRange n).map fun i : Fin n ↦
    [(single n i 1, 1)]).map fun q ↦ E (RawPoly.toPoly n q) ^ 2).sum = _
  rw [toPoly_nil, map_zero, zero_add, List.map_map, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, toPoly_unit]

end BKS23.Clique

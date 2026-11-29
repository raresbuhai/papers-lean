module

public import BMW26.Model
public import SumOfSquaresSolver.Algorithm.RawPoly

/-!
# The program, as an input of the solver

The degree-`4` sum-of-squares program of [BMW26, Section 6] for a graph on the vertices
`0, …, n - 1` with edge list `E`, as a `SoS.Solver.Problem` of sos-lean (`BMW26.Alg.problemOf`):
variables `f_0, …, f_{n-1}`, degree `4`, the inequalities

* the explicit bound `n - ∑ᵥ f_v² ≥ 0` (which the Boolean constraints imply; the solver needs it),
* the cut constraint `(2 + δ) · 2|E| - d ∑_{(u,v) ∈ E} (f_u - f_v)² ≥ 0`, which says
  `E_G(f)/p̂ ≤ (2 + δ) n` for the edge density `p̂ = 2|E| / (d n)`,

and the equalities `f_v² = 1` for every `v` and `∑ᵥ f_v = 0`.

The objective is `∑_{u,v} Ẽ[f_u f_v]²` (`q₀ = 0`, `qⱼ = f_u f_v`), to minimize: it spreads the
pseudo-distribution over the coordinate cuts.

Also: the edge list of an adjacency table (`BMW26.Alg.edgeList`), the second-moment table of the
solver's output (`BMW26.Alg.momentTable`), and the facts about these the analysis needs.
-/

@[expose] public section

namespace BMW26.Alg

open SoS SoS.Solver MvPolynomial

/-! ### Polynomials as lists of terms -/

/-- The exponent list of the monomial `f_u` over `n` variables. -/
def expo1 (n u : ℕ) : List ℕ := (List.range n).map fun i ↦ if i = u then 1 else 0

/-- The exponent list of the monomial `f_u f_v` over `n` variables. -/
def expo2 (n u v : ℕ) : List ℕ :=
  (List.range n).map fun i ↦ (if i = u then 1 else 0) + (if i = v then 1 else 0)

/-- The explicit bound `n - ∑ᵥ f_v²`. -/
def boundC (n : ℕ) : RawPoly := ([], (n : ℚ)) :: (List.range n).map fun u ↦ (expo2 n u u, -1)

/-- The Boolean constraint `f_u² - 1`. -/
def boolC (n u : ℕ) : RawPoly := [(expo2 n u u, 1), ([], -1)]

/-- The balance constraint `∑ᵥ f_v`. -/
def balC (n : ℕ) : RawPoly := (List.range n).map fun u ↦ (expo1 n u, 1)

/-- The cut constraint `(2 + δ) · 2|E| - d ∑_{(u,v) ∈ E} (f_u - f_v)²`. -/
def cutC (n d : ℕ) (δ : ℚ) (E : List (ℕ × ℕ)) : RawPoly :=
  ([], (2 + δ) * 2 * E.length) ::
    E.flatMap fun e ↦ [(expo2 n e.1 e.1, -(d : ℚ)), (expo2 n e.2 e.2, -(d : ℚ)),
      (expo2 n e.1 e.2, 2 * d)]

/-- The objective `∑_{u,v} Ẽ[f_u f_v]²`. -/
def objective (n : ℕ) : RawPoly × List RawPoly :=
  ([], (List.range n).flatMap fun u ↦ (List.range n).map fun v ↦ [(expo2 n u v, 1)])

/-- **The program** for `n` vertices, dimension `d`, slack `δ` and edge list `E`. -/
def problemOf (n d : ℕ) (δ : ℚ) (E : List (ℕ × ℕ)) : Problem :=
  (n, 4, ([boundC n, cutC n d δ E], (List.range n).map (boolC n) ++ [balC n]), objective n)

/-- The edges `(u, v)`, `u < v < n`, of the graph with adjacency table `adj` (row by row). -/
def edgeList (n : ℕ) (adj : List Bool) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u ↦
    ((List.range n).filter fun v ↦ decide (u < v) && adj.getD (u * n + v) false).map fun v ↦ (u, v)

/-- The coefficient of the monomial with exponent list `e` in a raw polynomial over `n` variables:
the sum of the coefficients of the terms whose exponents agree with `e` on `0, …, n - 1`. -/
def coeffAt (n : ℕ) (P : RawPoly) (e : List ℕ) : ℚ :=
  ((P.filter fun t ↦ (List.range n).all fun i ↦ t.1.getD i 0 == e.getD i 0).map Prod.snd).sum

/-- The second moments `Ẽ[f_u f_v]` listed by the solver's output, as a table of rows. -/
def momentTable (n : ℕ) (P : RawPoly) : List (List ℚ) :=
  (List.range n).map fun u ↦ (List.range n).map fun v ↦ coeffAt n P (expo2 n u v)

/-! ### What the analysis needs -/

/-- The cut constraint for a graph on `Fin n`, as a polynomial. -/
noncomputable def cutPolyFin {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (δ : ℚ) :
    MvPolynomial (Fin n) ℝ := by
  classical
  exact C ((2 + (δ : ℝ)) * 2 * G.edgeFinset.card) -
    C (d : ℝ) * ∑ u, ∑ v, if u < v ∧ G.Adj u v then (X u - X v) ^ 2 else 0

/-! ### Helpers: list sums and polynomials of lists of terms -/

namespace Prog

theorem sum_range_map {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

theorem sum_map_filter {α M : Type*} [AddCommMonoid M] (l : List α) (p : α → Bool) (f : α → M) :
    ((l.filter p).map f).sum = (l.map fun x ↦ if p x then f x else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem sum_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (g : α → List β)
    (f : β → M) : ((l.flatMap g).map f).sum = (l.map fun a ↦ ((g a).map f).sum).sum := by
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  rfl

theorem toPoly_nil (n : ℕ) : RawPoly.toPoly n [] = 0 := by
  simp [RawPoly.toPoly]

theorem toPoly_cons (n : ℕ) (t : List ℕ × ℚ) (p : RawPoly) :
    RawPoly.toPoly n (t :: p) = C (t.2 : ℝ) * ∏ i : Fin n, X i ^ t.1.getD i 0 +
      RawPoly.toPoly n p := by
  simp [RawPoly.toPoly]

theorem toPoly_append (n : ℕ) (p q : RawPoly) :
    RawPoly.toPoly n (p ++ q) = RawPoly.toPoly n p + RawPoly.toPoly n q := by
  simp [RawPoly.toPoly, List.sum_append]

theorem toPoly_flatMap {α : Type*} (n : ℕ) (l : List α) (g : α → RawPoly) :
    RawPoly.toPoly n (l.flatMap g) = (l.map fun a ↦ RawPoly.toPoly n (g a)).sum := by
  induction l with
  | nil => simp [toPoly_nil]
  | cons a l ih => rw [List.flatMap_cons, toPoly_append, ih, List.map_cons, List.sum_cons]

theorem toPoly_map {α : Type*} (n : ℕ) (l : List α) (g : α → List ℕ × ℚ) :
    RawPoly.toPoly n (l.map g) =
      (l.map fun a ↦ C ((g a).2 : ℝ) * ∏ i : Fin n, X i ^ (g a).1.getD i 0).sum := by
  simp only [RawPoly.toPoly, List.map_map]
  rfl

theorem prod_pow_nil (n : ℕ) :
    ∏ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ ([] : List ℕ).getD i 0 = 1 := by
  simp

theorem prod_pow_ite {n u : ℕ} (hu : u < n) :
    ∏ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ (if (i : ℕ) = u then 1 else 0) =
      X ⟨u, hu⟩ := by
  rw [Finset.prod_eq_single ⟨u, hu⟩
    (fun b _ hb ↦ by
      have : (b : ℕ) ≠ u := fun h ↦ hb (Fin.ext h)
      simp [this]) (by simp)]
  simp

theorem getD_expo1 {n u i : ℕ} (hi : i < n) : (expo1 n u).getD i 0 = if i = u then 1 else 0 := by
  simp [expo1, List.getD_eq_getElem?_getD, hi]

theorem getD_expo2 {n u v i : ℕ} (hi : i < n) :
    (expo2 n u v).getD i 0 = (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
  simp [expo2, List.getD_eq_getElem?_getD, hi]

theorem length_expo2 (n u v : ℕ) : (expo2 n u v).length = n := by
  simp [expo2]

theorem prod_expo1 {n u : ℕ} (hu : u < n) :
    ∏ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ (expo1 n u).getD i 0 = X ⟨u, hu⟩ := by
  rw [← prod_pow_ite hu]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [getD_expo1 i.isLt]

theorem prod_expo2 {n u v : ℕ} (hu : u < n) (hv : v < n) :
    ∏ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ (expo2 n u v).getD i 0 =
      X ⟨u, hu⟩ * X ⟨v, hv⟩ := by
  rw [← prod_pow_ite hu, ← prod_pow_ite hv, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [getD_expo2 i.isLt, pow_add]

/-! ### The edge list -/

theorem getD_adjTable_iff {n : ℕ} (G : SimpleGraph (Fin n)) {u v : ℕ} (hu : u < n)
    (hv : v < n) : (adjTable ⟨n, G⟩).getD (u * n + v) false = true ↔ G.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hk : u * n + v < n * n := by
    calc u * n + v < u * n + n := by omega
      _ = (u + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right _ hu
  have heq : finProdFinEquiv.symm (⟨u * n + v, hk⟩ : Fin (n * n)) = (⟨u, hu⟩, ⟨v, hv⟩) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp only [finProdFinEquiv_apply_val]
    ring
  rw [List.getD_eq_getElem _ _ (by simpa [adjTable] using hk)]
  simp only [adjTable, List.getElem_ofFn, decide_eq_true_eq]
  rw [heq]

theorem sum_map_edgeList {M : Type*} [AddCommMonoid M] (n : ℕ) (adj : List Bool)
    (g : ℕ × ℕ → M) :
    ((edgeList n adj).map g).sum = ∑ u : Fin n, ∑ v : Fin n,
      if (decide ((u : ℕ) < v) && adj.getD (u * n + v) false) = true then g (u, v) else 0 := by
  rw [edgeList, sum_flatMap, sum_range_map]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [List.map_map, sum_map_filter, sum_range_map]
  rfl

theorem length_edgeList_le (n : ℕ) (adj : List Bool) : (edgeList n adj).length ≤ n * n := by
  rw [edgeList, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ n fun x hx ↦ ?_).trans (by simp)
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
  simpa using List.length_filter_le _ (List.range n)

end Prog

open Prog

/-- The edge list of the adjacency table of a graph lists its edges `(u, v)`, `u < v`, each once. -/
theorem edgeList_adjTable {n : ℕ} (G : SimpleGraph (Fin n)) :
    (edgeList n (adjTable ⟨n, G⟩)).Nodup ∧
      ∀ u v : ℕ, (u, v) ∈ edgeList n (adjTable ⟨n, G⟩) ↔
        ∃ (hu : u < n) (hv : v < n), u < v ∧ G.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  refine ⟨?_, fun u v ↦ ?_⟩
  · rw [edgeList, List.nodup_flatMap]
    refine ⟨fun u _ ↦ (List.nodup_range.filter _).map fun a b h ↦ (Prod.mk.inj h).2, ?_⟩
    refine List.nodup_range.imp fun {a b} hab x hxa hxb ↦ hab ?_
    obtain ⟨a', -, rfl⟩ := List.mem_map.1 hxa
    obtain ⟨b', -, hb⟩ := List.mem_map.1 hxb
    exact (Prod.mk.inj hb).1.symm
  · simp only [edgeList, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, b, ⟨hb, hab, hadj⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨ha, hb, hab, (getD_adjTable_iff G ha hb).1 hadj⟩
    · rintro ⟨hu, hv, huv, hadj⟩
      exact ⟨u, hu, v, ⟨hv, huv, (getD_adjTable_iff G hu hv).2 hadj⟩, rfl⟩

namespace Prog

theorem length_edgeList {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    (edgeList n (adjTable ⟨n, G⟩)).length = G.edgeFinset.card := by
  classical
  obtain ⟨hnd, hmem⟩ := edgeList_adjTable G
  rw [← List.toFinset_card_of_nodup hnd]
  have hb : ∀ p ∈ (edgeList n (adjTable ⟨n, G⟩)).toFinset, p.1 < n ∧ p.2 < n := fun p hp ↦ by
    obtain ⟨hu, hv, -⟩ := (hmem p.1 p.2).1 (List.mem_toFinset.1 hp)
    exact ⟨hu, hv⟩
  refine Finset.card_bij (fun p hp ↦ s(⟨p.1, (hb p hp).1⟩, ⟨p.2, (hb p hp).2⟩)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hu, hv, -, hadj⟩ := (hmem p.1 p.2).1 (List.mem_toFinset.1 hp)
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hadj
  · intro p hp q hq h
    obtain ⟨-, -, hp1, -⟩ := (hmem p.1 p.2).1 (List.mem_toFinset.1 hp)
    obtain ⟨-, -, hq1, -⟩ := (hmem q.1 q.2).1 (List.mem_toFinset.1 hq)
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2)
    · have h1' := congrArg Fin.val h1
      have h2' := congrArg Fin.val h2
      simp only at h1' h2'
      omega
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases lt_or_gt_of_ne he.ne with h | h
      · exact ⟨((a : ℕ), (b : ℕ)), List.mem_toFinset.2 ((hmem _ _).2 ⟨a.isLt, b.isLt, h, he⟩), rfl⟩
      · exact ⟨((b : ℕ), (a : ℕ)), List.mem_toFinset.2 ((hmem _ _).2 ⟨b.isLt, a.isLt, h, he.symm⟩),
          Sym2.eq_swap⟩

theorem toPoly_boundC (n : ℕ) : (boundC n).toPoly n = C (n : ℝ) - ∑ v, X v ^ 2 := by
  rw [boundC, toPoly_cons, toPoly_map, sum_range_map, prod_pow_nil, mul_one, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [prod_expo2 u.isLt u.isLt]
  simp [sq]

theorem toPoly_boolC {n u : ℕ} (hu : u < n) :
    RawPoly.toPoly n (boolC n u) = X ⟨u, hu⟩ ^ 2 - 1 := by
  rw [boolC, toPoly_cons, toPoly_cons, toPoly_nil, prod_expo2 hu hu, prod_pow_nil]
  simp only [Rat.cast_one, Rat.cast_neg, map_one, map_neg, mul_one, add_zero]
  ring

theorem toPoly_balC (n : ℕ) : RawPoly.toPoly n (balC n) = ∑ v, X v := by
  rw [balC, toPoly_map, sum_range_map]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [prod_expo1 u.isLt]
  simp

theorem toPoly_cutTerm {n d u v : ℕ} (hu : u < n) (hv : v < n) :
    RawPoly.toPoly n [(expo2 n u u, -(d : ℚ)), (expo2 n v v, -(d : ℚ)), (expo2 n u v, 2 * d)] =
      -(C (d : ℝ) * (X ⟨u, hu⟩ - X ⟨v, hv⟩) ^ 2) := by
  rw [toPoly_cons, toPoly_cons, toPoly_cons, toPoly_nil, prod_expo2 hu hu, prod_expo2 hv hv,
    prod_expo2 hu hv]
  simp only [Rat.cast_neg, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, map_neg, map_mul,
    map_ofNat, add_zero]
  ring

theorem toPoly_cutC {n d : ℕ} (δ : ℚ) (G : SimpleGraph (Fin n)) :
    (cutC n d δ (edgeList n (adjTable ⟨n, G⟩))).toPoly n = cutPolyFin G d δ := by
  classical
  rw [cutC, toPoly_cons, toPoly_flatMap, sum_map_edgeList, cutPolyFin, prod_pow_nil, mul_one,
    sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  · rw [length_edgeList]
    push_cast
    rfl
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hc : (decide ((u : ℕ) < v) && (adjTable ⟨n, G⟩).getD (u * n + v) false) = true ↔
      u < v ∧ G.Adj u v := by
    rw [Bool.and_eq_true, decide_eq_true_eq, getD_adjTable_iff G u.isLt v.isLt, Fin.lt_def]
  by_cases h : u < v ∧ G.Adj u v
  · simp only [hc.2 h, h, ↓reduceIte, and_self]
    rw [toPoly_cutTerm u.isLt v.isLt]
  · have h' : ¬ (decide ((u : ℕ) < v) && (adjTable ⟨n, G⟩).getD (u * n + v) false) = true :=
      mt hc.1 h
    simp only [h', h, ↓reduceIte, Bool.false_eq_true, mul_zero, neg_zero]

theorem mem_ineqs {n d : ℕ} {δ : ℚ} {E : List (ℕ × ℕ)} {p : RawPoly} :
    p ∈ (problemOf n d δ E).ineqs ↔ p = boundC n ∨ p = cutC n d δ E := by
  simp [problemOf, Problem.ineqs]

theorem mem_eqs {n d : ℕ} {δ : ℚ} {E : List (ℕ × ℕ)} {p : RawPoly} :
    p ∈ (problemOf n d δ E).eqs ↔ (∃ u < n, p = boolC n u) ∨ p = balC n := by
  simp only [problemOf, Problem.eqs, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton]
  constructor
  · rintro (⟨u, hu, rfl⟩ | rfl)
    exacts [Or.inl ⟨u, hu, rfl⟩, Or.inr rfl]
  · rintro (⟨u, hu, rfl⟩ | rfl)
    exacts [Or.inl ⟨u, hu, rfl⟩, Or.inr rfl]

end Prog

/-- **The inequalities of the program**, read as polynomials: the explicit bound and the cut
constraint. -/
theorem mem_ineq_iff {n d : ℕ} (δ : ℚ) (G : SimpleGraph (Fin n)) (f : MvPolynomial (Fin n) ℝ) :
    f ∈ (problemOf n d δ (edgeList n (adjTable ⟨n, G⟩))).system.ineq ↔
      f = C (n : ℝ) - ∑ v, X v ^ 2 ∨ f = cutPolyFin G d δ := by
  change f ∈ List.map (RawPoly.toPoly n) (problemOf n d δ (edgeList n (adjTable ⟨n, G⟩))).ineqs ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases mem_ineqs.1 hp with rfl | rfl
    · exact Or.inl (toPoly_boundC n)
    · exact Or.inr (toPoly_cutC δ G)
  · rintro (rfl | rfl)
    · exact ⟨_, mem_ineqs.2 (Or.inl rfl), toPoly_boundC n⟩
    · exact ⟨_, mem_ineqs.2 (Or.inr rfl), toPoly_cutC δ G⟩

/-- **The equalities of the program**, read as polynomials: the Boolean constraints and the
balance constraint. -/
theorem mem_eq_iff {n d : ℕ} (δ : ℚ) (E : List (ℕ × ℕ)) (f : MvPolynomial (Fin n) ℝ) :
    f ∈ (problemOf n d δ E).system.eq ↔ (∃ v, f = X v ^ 2 - 1) ∨ f = ∑ v, X v := by
  change f ∈ List.map (RawPoly.toPoly n) (problemOf n d δ E).eqs ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases mem_eqs.1 hp with ⟨u, hu, rfl⟩ | rfl
    · exact Or.inl ⟨⟨u, hu⟩, toPoly_boolC hu⟩
    · exact Or.inr (toPoly_balC n)
  · rintro (⟨v, rfl⟩ | rfl)
    · exact ⟨_, mem_eqs.2 (Or.inl ⟨v, v.isLt, rfl⟩), toPoly_boolC v.isLt⟩
    · exact ⟨_, mem_eqs.2 (Or.inr rfl), toPoly_balC n⟩

namespace Prog

theorem objective_aux (n : ℕ) {ℓ : ℕ} (E : PseudoExpectation (Fin n) ℓ) :
    E ((objective n).1.toPoly n) + ((objective n).2.map fun q ↦ E (q.toPoly n) ^ 2).sum =
      ∑ u : Fin n, ∑ v : Fin n, E (X u * X v) ^ 2 := by
  simp only [objective]
  rw [toPoly_nil, sum_flatMap, sum_range_map]
  simp only [map_zero, zero_add]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [List.map_map, sum_range_map]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Function.comp_apply, toPoly_cons, toPoly_nil, prod_expo2 u.isLt v.isLt, Rat.cast_one,
    map_one, one_mul, add_zero]

end Prog

/-- The objective of the program at a pseudo-expectation. -/
theorem objective_eq {n d : ℕ} (δ : ℚ) (L : List (ℕ × ℕ)) {ℓ : ℕ}
    (E : PseudoExpectation (Fin (problemOf n d δ L).numVars) ℓ) :
    (problemOf n d δ L).objective E = ∑ u : Fin n, ∑ v : Fin n, E (X u * X v) ^ 2 := by
  exact objective_aux n E

/-- A constant polynomial that is nonnegative at a point has a nonnegative constant. -/
theorem Prog.coeff_zero_nonneg {σ : Type*} {f : MvPolynomial σ ℝ} (y : σ → ℝ)
    (h : 0 ≤ eval y f) (hf0 : f.totalDegree = 0) : 0 ≤ f.coeff 0 := by
  rwa [totalDegree_eq_zero_iff_eq_C.1 hf0, eval_C] at h

/-- **Validity**: the program is valid as soon as there is a variable and some real point
satisfies its inequalities. -/
theorem valid_of_feasible {n d : ℕ} (hn : 0 < n) (δ : ℚ) (G : SimpleGraph (Fin n))
    (y : Fin n → ℝ) (hy : ∀ f ∈ (problemOf n d δ (edgeList n (adjTable ⟨n, G⟩))).system.ineq,
      0 ≤ eval y f) :
    (problemOf n d δ (edgeList n (adjTable ⟨n, G⟩))).Valid where
  even_degree := ⟨2, rfl⟩
  two_le_degree := show 2 ≤ 4 by norm_num
  totalDegree_objective_le q hq := by
    change q ∈ (objective n).1 :: (objective n).2 at hq
    change (q.toPoly n).totalDegree ≤ 4
    rcases List.mem_cons.1 hq with rfl | hq
    · simp [objective, toPoly_nil]
    · simp only [objective, List.mem_flatMap, List.mem_map, List.mem_range] at hq
      obtain ⟨u, hu, v, hv, rfl⟩ := hq
      rw [toPoly_cons, toPoly_nil, prod_expo2 hu hv, Rat.cast_one, map_one, one_mul, add_zero]
      exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  ball := ⟨n, (mem_ineq_iff δ G _).2 (Or.inl rfl)⟩
  nodup := by
    -- The bound is `n` at `0` and `0` at the all-ones point; the cut constraint takes the same
    -- value, its constant, at both.
    change [(boundC n).toPoly n, (cutC n d δ (edgeList n (adjTable ⟨n, G⟩))).toPoly n].Nodup
    rw [toPoly_boundC, toPoly_cutC]
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    intro h
    have h0 := congrArg (eval (fun _ ↦ (0 : ℝ))) h
    have h1 := congrArg (eval (fun _ ↦ (1 : ℝ))) h
    simp only [cutPolyFin, map_sub, map_mul, map_sum, map_pow, eval_C, eval_X, sub_self,
      apply_ite (eval _), map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, sub_zero, ite_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, one_pow, mul_one] at h0 h1
    have : (n : ℝ) = 0 := by linarith
    exact absurd (Nat.cast_eq_zero.1 this) hn.ne'
  const_nonneg f hf hf0 := Prog.coeff_zero_nonneg y (hy f hf) hf0
  numVars_pos := hn

namespace Prog

theorem expo_eq_iff {n : ℕ} {e m : List ℕ} (hm : m.length = n) :
    Poly.expo n e = m ↔ ∀ i < n, e.getD i 0 = m.getD i 0 := by
  constructor
  · rintro rfl i hi
    rw [Poly.getD_expo _ hi]
  · intro h
    refine List.ext_getElem (by simp [hm]) fun i h1 h2 ↦ ?_
    have hi : i < n := by simpa using h1
    have := h i hi
    rw [← Poly.getD_expo e hi, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
    exact this

end Prog

/-- The entries of the moment table are the coefficients of the monomials `f_u f_v`. -/
theorem entry_momentTable {n : ℕ} (P : RawPoly) (u v : Fin n) :
    (((momentTable n P).getD u []).getD v 0 : ℝ) =
      (P.toPoly n).coeff (Finsupp.single u 1 + Finsupp.single v 1) := by
  have hm : ((momentTable n P).getD u []).getD v 0 = coeffAt n P (expo2 n u v) := by
    simp [momentTable, List.getD_eq_getElem?_getD]
  have hs : Finsupp.single u 1 + Finsupp.single v 1 = Mono.toFinsupp n (expo2 n u v) := by
    ext i
    rw [Finsupp.add_apply, Mono.toFinsupp_apply, getD_expo2 i.isLt]
    simp [Finsupp.single_apply, Fin.ext_iff, eq_comm]
  rw [hm, hs, Poly.coeff_toPoly P (length_expo2 n u v), Poly.coeff, coeffAt]
  congr 3
  refine List.filter_congr fun t _ ↦ ?_
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, expo_eq_iff (length_expo2 n u v)]
  simp [List.mem_range]

end BMW26.Alg

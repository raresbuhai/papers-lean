module

public import ABBKS26.Rounding.Raw
public import ABBKS26.Rounding.DetRound

/-! Exact finite-variable transport for represented nested systems. -/

@[expose] public section

namespace ABBKS26.Rounding.RawTransport

open Common Matrix MvPolynomial
open SoS.Solver (Problem RawPoly)

noncomputable section

/-- The members of the solver lists, renamed to the variables `ℕ`. -/
private theorem rename_mem_ineqs (I : RawInput) (P : Problem) (hP : RawRep I P)
    {f : MvPolynomial (Fin P.numVars) ℝ} (hf : f ∈ P.ineqList) :
    rename Fin.val f ∈ nestedIneqs I.family.real I.degree I.ball := by
  rw [← hP.2.2.1]
  exact List.mem_map_of_mem hf

private theorem rename_mem_eqs (I : RawInput) (P : Problem) (hP : RawRep I P)
    {f : MvPolynomial (Fin P.numVars) ℝ} (hf : f ∈ P.eqList) :
    rename Fin.val f ∈ nestedEqs I.family.real I.degree I.epsilon := by
  rw [← hP.2.2.2]
  exact List.mem_map_of_mem hf

/-- A point satisfying the nested system satisfies the solver problem. -/
theorem satisfiesProblem_of_satisfies (I : RawInput) (P : Problem) (hP : RawRep I P)
    (y : ℕ → ℝ) (hs : SatisfiesNested I.family.real I.degree I.epsilon I.ball y) :
    SatisfiesProblem P (fun i ↦ y i.val) := by
  refine ⟨fun f hf ↦ ?_, fun h hh ↦ ?_⟩
  · have hm := mem_nestedSystem_of_ineq (ε := I.epsilon) (rename_mem_ineqs I P hP hf)
    simpa only [eval_rename, Function.comp_def] using hs _ hm
  · obtain ⟨h₁, h₂⟩ := mem_nestedSystem_of_eq (Bd := I.ball) (rename_mem_eqs I P hP hh)
    have e₁ := hs _ h₁
    have e₂ := hs _ h₂
    simp only [eval_rename, Function.comp_def, map_neg] at e₁ e₂
    linarith

/-- A finite solver point is obtained by restricting the same analytic nested witness. -/
theorem target_of_satisfies (I : RawInput) (P : Problem) (hP : RawRep I P)
    (γ : ℚ) (r : ℕ) (M : ℚ) (v : Vec I.family.dimension)
    (hv : sqnorm v = 1) (y : ℕ → ℝ)
    (hy : ∀ i : Fin I.family.dimension, y i.val = v i)
    (hs : SatisfiesNested I.family.real I.degree I.epsilon I.ball y) :
    (RoundInput.mk P I.family.dimension γ r M).Target v :=
  ⟨hv, (fun i ↦ y i.val), fun i _ ↦ hy i, satisfiesProblem_of_satisfies I P hP y hs⟩

private def restrictVars (n i : ℕ) : MvPolynomial (Fin n) ℝ :=
  if h : i < n then X ⟨i, h⟩ else 0

private theorem restrict_degree (n i : ℕ) : (restrictVars n i).totalDegree ≤ 1 := by
  unfold restrictVars
  split <;> simp

private theorem restrict_norm (n i : ℕ) : SoS.coeffNorm1 (restrictVars n i) ≤ 1 := by
  unfold restrictVars
  split <;> simp [SoS.coeffNorm1_X, SoS.coeffNorm1_zero]

private theorem restrict_rename (n : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    aeval (restrictVars n) (rename Fin.val f) = f := by
  rw [aeval_rename]
  have he : restrictVars n ∘ (Fin.val : Fin n → ℕ) = X := by
    funext i
    simp only [Function.comp_apply, restrictVars, i.isLt, dite_true]
  rw [he]
  exact aeval_X_left_apply f

private theorem restrict_prefix {n m : ℕ} (h : m ≤ n) (f : MvPolynomial (Fin m) ℝ) :
    aeval (restrictVars n) (rename Fin.val f) = rename (Fin.castLEEmb h) f := by
  rw [aeval_rename, rename_eq_aeval]
  have he : restrictVars n ∘ (Fin.val : Fin m → ℕ) = X ∘ Fin.castLEEmb h := by
    funext i
    simp only [Function.comp_apply, restrictVars, i.isLt.trans_le h, dite_true]
    rfl
  rw [he]

/-- The solver lists are the restrictions of the nested lists. -/
private theorem ineqList_eq (I : RawInput) (P : Problem) (hP : RawRep I P) :
    P.ineqList = (nestedIneqs I.family.real I.degree I.ball).map
      (aeval (restrictVars P.numVars)) := by
  rw [← hP.2.2.1, List.map_map]
  conv_lhs => rw [← List.map_id P.ineqList]
  exact List.map_congr_left fun f _ ↦ (restrict_rename P.numVars f).symm

private theorem eqList_eq (I : RawInput) (P : Problem) (hP : RawRep I P) :
    P.eqList = (nestedEqs I.family.real I.degree I.epsilon).map
      (aeval (restrictVars P.numVars)) := by
  rw [← hP.2.2.2, List.map_map]
  conv_lhs => rw [← List.map_id P.eqList]
  exact List.map_congr_left fun f _ ↦ (restrict_rename P.numVars f).symm

/-- Every restricted constraint of the nested list is an inequality of the problem, or it or
its negation an equality. -/
private theorem restrict_mem (I : RawInput) (P : Problem) (hP : RawRep I P)
    {f : MvPolynomial (Fin P.numVars) ℝ}
    (hf : f ∈ (nestedSystem I.family.real I.degree I.epsilon I.ball).map
      (aeval (restrictVars P.numVars))) :
    f ∈ P.system.ineq ∨ f ∈ P.system.eq ∨ -f ∈ P.system.eq := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  change _ ∈ P.ineqList ∨ _ ∈ P.eqList ∨ _ ∈ P.eqList
  rw [ineqList_eq I P hP, eqList_eq I P hP]
  rcases mem_nestedSystem hg with h | h | h
  · exact Or.inl (List.mem_map_of_mem h)
  · exact Or.inr (Or.inl (List.mem_map_of_mem h))
  · have h' := List.mem_map_of_mem (f := aeval (restrictVars P.numVars)) h
    rw [map_neg] at h'
    exact Or.inr (Or.inr h')

private theorem sum_flatMap_pair {α : Type*} (l : List α) (F : α → ℝ) :
    (l.flatMap fun a ↦ [F a, F a]).sum = 2 * (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih,
      List.sum_nil]
    ring

/-- Each restricted constraint enters the nested list at most twice. -/
private theorem restrict_norm_sum (I : RawInput) (P : Problem) (hP : RawRep I P) :
    (((nestedSystem I.family.real I.degree I.epsilon I.ball).map
      (aeval (restrictVars P.numVars))).map SoS.coeffNorm1).sum ≤
      2 * ((P.ineqList ++ P.eqList).map SoS.coeffNorm1).sum := by
  rw [ineqList_eq I P hP, eqList_eq I P hP]
  simp only [nestedSystem, nestedIneqs, nestedEqs, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.map_flatMap,
    map_neg, SoS.coeffNorm1_neg, List.map_map, Function.comp_def]
  rw [sum_flatMap_pair]
  have hn : SoS.coeffNorm1 (aeval (restrictVars P.numVars)
      (1 - ∑ i : Fin I.family.dimension, (X i.val : NPoly) ^ 2)) =
      SoS.coeffNorm1 (aeval (restrictVars P.numVars)
        (∑ i : Fin I.family.dimension, (X i.val : NPoly) ^ 2 - 1)) := by
    rw [← neg_sub, map_neg, SoS.coeffNorm1_neg]
  rw [hn]
  have := SoS.coeffNorm1_nonneg (aeval (restrictVars P.numVars)
    ((C (I.ball : ℝ) : NPoly) - ∑ i ∈ Finset.range (nestedVars I.family.real I.degree),
      X i ^ 2))
  linarith

/-- Reification transports the complement concentration certificate: the multipliers keep
their norm, and the certificate becomes a proof of width `1` from the problem's system. -/
theorem concentrated_of_complement (I : RawInput) (P : Problem) (hP : RawRep I P)
    (hA : I.family.real.Valid I.degree) (hv : P.Valid)
    (hy : ∃ y, SatisfiesProblem P y)
    (γ : ℚ) (r : ℕ) (B : ℚ) (M : ℝ) (R : Mat I.family.dimension)
    (hR : Projection R) (hr : R.rank ≤ r)
    (hε : 0 < I.epsilon) (hε1 : I.epsilon ≤ 1)
    (hcomp : I.family.real.FeasibleComplement R M)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hr1 : 1 ≤ r) (hB : 1 ≤ B)
    (hsmall : 2 * Real.sqrt (I.epsilon : ℝ) ≤ (γ : ℝ) ^ 4 / 160000)
    (hbound : nestedNorm I.family.real I.degree I.epsilon M ≤ B) :
    (RoundInput.mk P I.family.dimension γ r B).Concentrated := by
  have hd : I.family.dimension ≤ P.numVars := by
    rw [hP.1]
    exact RawAux.dimension_le_vars I.family.real I.degree
  let e := Fin.castLEEmb hd
  have hsphere : rename e (nsq - 1 : RPoly I.family.dimension) ∈ P.system.eq := by
    change _ ∈ P.eqList
    rw [eqList_eq I P hP, ← restrict_prefix hd]
    refine List.mem_map_of_mem ?_
    simp only [nestedEqs, nsq, map_sub, map_sum, map_pow, rename_X, map_one]
    exact List.mem_cons_self
  have hc := nested_concentration I.family.real I.degree I.epsilon I.ball M R
    hA hR (by exact_mod_cast hε) (by exact_mod_cast hε1) hcomp
  have hc' := hc.aeval (restrictVars P.numVars)
    (restrict_degree P.numVars) le_rfl (restrict_norm P.numVars)
  have hD := hc'.derives fun f hf ↦ restrict_mem I P hP hf
  simp only [mul_one, one_pow, map_sub, aeval_C, restrict_prefix hd] at hD
  rw [← hP.2.1] at hD
  have hsum := restrict_norm_sum I P hP
  have hM : 0 ≤ nestedNorm I.family.real I.degree I.epsilon M := hc.nonneg
  refine ⟨hd, hv, hγ, hγ1, hr1, hB, hy, R, 2 * Real.sqrt (I.epsilon : ℝ),
    hR, hr, by positivity, hsmall, e, (fun _ ↦ rfl), hsphere, ?_⟩
  refine (hD.mono_size ?_).congr (by simp only [e, algebraMap_eq, map_sub])
  change _ ≤ (B : ℝ) * (1 + 2 * ((P.ineqList ++ P.eqList).map SoS.coeffNorm1).sum)
  have hs0 : 0 ≤ ((P.ineqList ++ P.eqList).map SoS.coeffNorm1).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hx
      exact SoS.coeffNorm1_nonneg f
  have hs1 : 0 ≤ (((nestedSystem I.family.real I.degree I.epsilon I.ball).map
      (aeval (restrictVars P.numVars))).map SoS.coeffNorm1).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hx
      exact SoS.coeffNorm1_nonneg f
  calc _ ≤ nestedNorm I.family.real I.degree I.epsilon M *
        (1 + 2 * ((P.ineqList ++ P.eqList).map SoS.coeffNorm1).sum) :=
        mul_le_mul_of_nonneg_left (by linarith) hM
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (by linarith)

/-- A satisfying analytic point makes the normalized reification a valid solver problem. -/
theorem valid_of_rep (I : RawInput) (P : Problem) (hP : RawRep I P)
    (hobj : ∀ f ∈ P.linearTerm :: P.squaredTerms,
      (f.toPoly P.numVars).totalDegree ≤ P.degree)
    (hy : ∃ y : ℕ → ℝ,
      SatisfiesNested I.family.real I.degree I.epsilon I.ball y) :
    P.Valid := by
  obtain ⟨y, hy⟩ := hy
  have hsat := satisfiesProblem_of_satisfies I P hP y hy
  have hineq : P.ineqList = [C (I.ball : ℝ) - ∑ i : Fin P.numVars, X i ^ 2] := by
    rw [ineqList_eq I P hP]
    simp only [nestedIneqs, List.map_cons, List.map_nil, map_sub, aeval_C, algebraMap_eq,
      map_sum, map_pow, aeval_X]
    congr 2
    rw [← hP.1, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [restrictVars]
  have hpos : 0 < P.numVars := by
    by_contra h0
    have h0 : P.numVars = 0 := by omega
    have hd : I.family.dimension = 0 := by
      have := RawAux.dimension_le_vars I.family.real I.degree
      rw [← hP.1] at this
      omega
    have h₁ := hy _ (show (∑ i : Fin I.family.dimension, (X i.val : NPoly) ^ 2) - 1 ∈
      nestedSystem I.family.real I.degree I.epsilon I.ball by simp [nestedSystem])
    have hz : (∑ i : Fin I.family.dimension, (X i.val : NPoly) ^ 2) = 0 := by
      rw [Finset.sum_eq_zero]
      intro i _
      exact absurd i.isLt (by omega)
    rw [hz] at h₁
    norm_num at h₁
  refine ⟨?_, ?_, hobj, ⟨I.ball, by rw [hineq]; exact List.mem_singleton_self _⟩,
    by rw [hineq]; exact List.nodup_singleton _, ?_, hpos⟩
  · rw [hP.2.1]
    exact even_two.mul_right _
  · rw [hP.2.1]
    unfold solverDegree outerDegree
    omega
  · intro f hf hf0
    have h := hsat.1 f hf
    rw [totalDegree_eq_zero_iff_eq_C.1 hf0, eval_C] at h
    exact h

end

end ABBKS26.Rounding.RawTransport

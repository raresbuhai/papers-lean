module

public import ABBKS26.SoS.Linear

/-!
# Instances of family constraints

Constraint families indexed by auxiliary vectors, as the Hessian constraint of [ABBKS26,
Definition 5.9], instantiated at finitely many vectors; linear certificates transfer to the
instances.
-/

@[expose] public section

namespace ABBKS26.Rounding

noncomputable section


open Matrix

open Common MvPolynomial Matrix
open scoped BigOperators
variable {d : ℕ}

structure FamilySystem (d : ℕ) where
  plain : List (RPoly d)
  families : List (BiPoly d)
  slots : List (Fin families.length)

noncomputable def FamilySystem.instances (A : FamilySystem d)
    (Ξ : Fin A.slots.length → Mat d) : List (RPoly d) :=
  A.plain ++ List.ofFn (fun a ↦ inst (A.families[A.slots[a]]) (Ξ a))

/-- The position of a family slot in the instantiated constraint list. -/
def FamilySystem.slotIndex (A : FamilySystem d)
    (Ξ : Fin A.slots.length → Mat d) (a : Fin A.slots.length) :
    Fin (A.instances Ξ).length :=
  ⟨A.plain.length + a, by simp [FamilySystem.instances]⟩

/-- Linear certificates (`ABBKS26.LinCert`) from the instances, with multipliers of norm at most
`M`, in which the instance of each family slot keeps the degree of the family before
instantiation. -/
def FamilySystem.DerivesAt (A : FamilySystem d)
    (Ξ : Fin A.slots.length → Mat d) (deg : ℕ) (M : ℝ) (g : RPoly d) : Prop :=
  ∃ P : LinCert (A.instances Ξ) deg g,
    (SoS.coeffNorm1 P.mult0 ≤ M ∧ ∀ i, SoS.coeffNorm1 (P.mult i) ≤ M) ∧
    ∀ a, P.mult (A.slotIndex Ξ a) ≠ 0 →
      (P.mult (A.slotIndex Ξ a)).totalDegree + A.families[A.slots[a]].totalDegree ≤ deg

def FamilySystem.Derives (A : FamilySystem d) (deg : ℕ) (M X : ℝ)
    (g : RPoly d) : Prop :=
  ∃ Ξ : Fin A.slots.length → Mat d,
    (∀ a, frobSq (Ξ a) ≤ X ^ 2) ∧ A.DerivesAt Ξ deg M g

namespace FamilySystem.DerivesAt

variable {A : FamilySystem d} {Ξ : Fin A.slots.length → Mat d}
  {deg : ℕ} {M M' : ℝ} {g g' : RPoly d}

theorem linDerives (h : A.DerivesAt Ξ deg M g) : LinDerives (A.instances Ξ) deg M g := by
  obtain ⟨P, hn, _⟩ := h
  exact ⟨P, hn⟩

theorem mono (h : A.DerivesAt Ξ deg M g) (hM : M ≤ M') :
    A.DerivesAt Ξ deg M' g := by
  obtain ⟨P, hn, hd⟩ := h
  exact ⟨P, ⟨hn.1.trans hM, fun i ↦ (hn.2 i).trans hM⟩, hd⟩

theorem congr (h : A.DerivesAt Ξ deg M g) (he : g = g') :
    A.DerivesAt Ξ deg M g' := he ▸ h

theorem add (h : A.DerivesAt Ξ deg M g) (h' : A.DerivesAt Ξ deg M' g') :
    A.DerivesAt Ξ deg (M + M') (g + g') := by
  obtain ⟨P, hn, hd⟩ := h
  obtain ⟨P', hn', hd'⟩ := h'
  refine ⟨P.add P', ⟨(SoS.coeffNorm1_add_le _ _).trans (add_le_add hn.1 hn'.1),
    fun i ↦ (SoS.coeffNorm1_add_le _ _).trans (add_le_add (hn.2 i) (hn'.2 i))⟩, ?_⟩
  intro a ha
  change P.mult _ + P'.mult _ ≠ 0 at ha
  change (P.mult _ + P'.mult _).totalDegree + _ ≤ _
  by_cases hz : P.mult (A.slotIndex Ξ a) = 0
  · simpa [hz] using hd' a (by simpa [hz] using ha)
  by_cases hz' : P'.mult (A.slotIndex Ξ a) = 0
  · simpa [hz'] using hd a hz
  have := hd a hz
  have := hd' a hz'
  have := totalDegree_add (P.mult (A.slotIndex Ξ a)) (P'.mult (A.slotIndex Ξ a))
  omega

theorem smul {c : ℝ} (h : A.DerivesAt Ξ deg M g) (hc : 0 ≤ c) :
    A.DerivesAt Ξ deg (c * M) (C c * g) := by
  obtain ⟨P, hn, hd⟩ := h
  have hm : ∀ q : RPoly d, SoS.coeffNorm1 q ≤ M → SoS.coeffNorm1 (C c * q) ≤ c * M :=
    fun q hq ↦ by
      rw [SoS.coeffNorm1_C_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left hq hc
  refine ⟨(P.mulLeft (SoS.isSumSq_C hc)).weaken (by simp), ⟨hm _ hn.1, fun i ↦ hm _ (hn.2 i)⟩,
    ?_⟩
  intro a ha
  change C c * P.mult _ ≠ 0 at ha
  change (C c * P.mult _).totalDegree + _ ≤ _
  have hz : P.mult (A.slotIndex Ξ a) ≠ 0 := fun hz ↦ ha (by rw [hz, mul_zero])
  have hdeg := hd a hz
  have hm := totalDegree_mul (C c) (P.mult (A.slotIndex Ξ a))
  simp only [totalDegree_C, zero_add] at hm
  exact (Nat.add_le_add_right hm _).trans hdeg

theorem of_isSumSq (A : FamilySystem d) (Ξ : Fin A.slots.length → Mat d)
    {p : RPoly d} (hp : IsSumSq p) (hd : p.totalDegree ≤ deg)
    (hn : SoS.coeffNorm1 p ≤ M) : A.DerivesAt Ξ deg M p :=
  ⟨LinCert.ofIsSumSq (A.instances Ξ) hp hd,
    ⟨hn, fun _ ↦ by simpa [LinCert.ofIsSumSq] using (SoS.coeffNorm1_nonneg p).trans hn⟩,
    fun a ha ↦ by simp [LinCert.ofIsSumSq] at ha⟩

theorem of_plain {f : RPoly d} (hf : f ∈ A.plain) (hd : f.totalDegree ≤ deg) :
    A.DerivesAt Ξ deg 1 f := by
  classical
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hf
  let i : Fin (A.instances Ξ).length := ⟨j, by
    simp [FamilySystem.instances]; omega⟩
  have he : (A.instances Ξ).get i = A.plain.get j := by
    simp [i, FamilySystem.instances, List.getElem_append_left j.isLt]
  rw [← he] at hd ⊢
  refine ⟨LinCert.ofMem i hd, ⟨by simp [LinCert.ofMem], fun i' ↦ ?_⟩, ?_⟩
  · by_cases h : i' = i <;> simp [LinCert.ofMem, h]
  · intro a ha
    have hs : A.slotIndex Ξ a ≠ i := by
      intro hs
      have hv := congrArg Fin.val hs
      dsimp [FamilySystem.slotIndex, i] at hv
      omega
    simp [LinCert.ofMem, hs] at ha

end FamilySystem.DerivesAt

def FamilySystem.FeasibleComplement (A : FamilySystem d) (R : Mat d) (M : ℝ) : Prop :=
  (∀ f ∈ A.plain, LinDerives ball f.totalDegree M (subst (1 - R) f)) ∧
  (∀ F ∈ A.families, LinDerives [1 - liftV nsq] F.totalDegree M
    (substV (1 - R) F))

def FamilySystem.Valid (A : FamilySystem d) (deg : ℕ) : Prop :=
  1 - nsq ∈ A.plain ∧ (∀ f ∈ A.plain, f.totalDegree ≤ deg) ∧
    (∀ F ∈ A.families, F.totalDegree ≤ deg)

def plainSystem (A : List (RPoly d)) : FamilySystem d := ⟨A, [], []⟩


/-- Substitution preserves the family transfer certificate. -/
theorem instance_sos
    (F G : BiPoly d) (κ : ℝ) (Ξ : Mat d) (h : IsSumSq (G - C κ * F)) :
    IsSumSq (inst G Ξ - C κ * inst F Ξ) := by
  simpa only [inst, map_sub, map_mul, aeval_C, algebraMap_eq] using
    h.map (aeval (Sum.elim (fun i ↦ lin (Ξ i)) X))

end

end ABBKS26.Rounding

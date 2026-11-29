module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
public import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant

/-!
# Iterating a state map a unary number of times

From a state `s` and a unary count `n`, a machine computes `finish (step^[n] s)` within time
and space `O((n + 1) · (U + 1))`, where `U` bounds, for every state `step^[i] s` with `i ≤ n`, the
time and space of `step` and `finish` on it and its encoded length. Each round is charged only its
own cost: this is cslib-frontier's streaming loop
(`Turing.MultiTapeTM.ComputableInTimeAndSpace.iterate_unary_stream_sum`), which reads the
count from the input one bit per round, with nothing emitted during the rounds.
-/

@[expose] public section

namespace BHJK25.Machine.Loop

open Turing.MultiTapeTM

/-- A machine for `f` computes `g` too, if `g` has the same encoded outputs. -/
theorem computableInTimeAndSpace_of_enc_eq {α β γ : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {f : α → β} {g : α → γ} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encB t s) (hg : ∀ a, encC (g a) = encB (f a)) :
    ComputableInTimeAndSpace g encIn encC t s := by
  obtain ⟨k, State, hfin, tm, htm⟩ := h
  exact ⟨k, State, hfin, tm, fun a => hg a ▸ htm a⟩

/-- **Iterating a state map `n` times, then finishing.** The bound `U` may be any function of the
input `(s, n)`, as long as it dominates the costs of `step` and `finish` and the encoded length on
the states `step^[i] s` with `i ≤ n`. -/
theorem iterate_finish {σ β : Type} {encS : σ ↪ List Bool} {encOut : β ↪ List Bool}
    {step : σ → σ} {finish : σ → β} {tN sN tF sF : σ → ℕ}
    (hstep : ComputableInTimeAndSpace step encS encS tN sN)
    (hfinish : ComputableInTimeAndSpace finish encS encOut tF sF) (U : σ × ℕ → ℕ)
    (hU : ∀ x : σ × ℕ, ∀ i ≤ x.2, tN (step^[i] x.1) + sN (step^[i] x.1) + tF (step^[i] x.1) +
      sF (step^[i] x.1) + (encS (step^[i] x.1)).length ≤ U x) :
    ComputableInO (fun x : σ × ℕ => finish (step^[x.2] x.1)) (encPair encS encUnary)
      encOut (fun x => (x.2 + 1) * (U x + 1)) (fun x => (x.2 + 1) * (U x + 1)) := by
  obtain ⟨ce, he⟩ := computableInTimeAndSpace_of_const (α := σ) (encIn := encS)
    (encOut := encBits) ([] : List Bool)
  have hfin' : ComputableInTimeAndSpace (fun s => encOut (finish s)) encS encBits tF sF :=
    computableInTimeAndSpace_of_enc_eq hfinish fun _ => rfl
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum hstep
    he hfin'
    (R := fun x _ => 3 * U x + 2 * ce + 3) (Q := U) (B := U)
    (fun x i hi => by
      have h₀ := hU x i hi.le
      have h₁ := hU x (i + 1) hi
      omega)
    (fun x i hi => by
      have h₀ := hU x i hi.le
      omega)
    (fun x i hi => by
      have h₀ := hU x i hi
      omega)
  have hout (x : σ × ℕ) : encOut (finish (step^[x.2] x.1)) =
      encBits ((((List.range x.2).map fun i => Function.const σ ([] : List Bool)
        (step^[i] x.1)).flatten ++ encOut (finish (step^[x.2] x.1)))) := by
    simp [encBits]
  refine ComputableInO.of_bounds (computableInTimeAndSpace_of_enc_eq h hout) (c * (2 * ce + 6) + 1)
    (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · have hn := hU x x.2 le_rfl
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h₁ : tF (step^[x.2] x.1) + x.2 * (3 * U x + 2 * ce + 3) + U x + 1 ≤
        (2 * ce + 6) * ((x.2 + 1) * (U x + 1)) := by
      nlinarith [Nat.zero_le (ce * x.2 * U x), Nat.zero_le (ce * U x), Nat.zero_le (x.2 * U x),
        Nat.zero_le (ce * x.2)]
    calc c * (tF (step^[x.2] x.1) + x.2 * (3 * U x + 2 * ce + 3) + U x + 1)
        ≤ c * ((2 * ce + 6) * ((x.2 + 1) * (U x + 1))) := Nat.mul_le_mul_left c h₁
      _ ≤ (c * (2 * ce + 6) + 1) * ((x.2 + 1) * (U x + 1) + 1) := by nlinarith
  · have hn := hU x x.2 le_rfl
    have h₁ : sF (step^[x.2] x.1) + U x + U x + 1 ≤ (2 * ce + 6) * ((x.2 + 1) * (U x + 1)) := by
      nlinarith [Nat.zero_le (ce * x.2 * U x), Nat.zero_le (ce * U x), Nat.zero_le (x.2 * U x),
        Nat.zero_le (ce * x.2)]
    calc c * (sF (step^[x.2] x.1) + U x + U x + 1)
        ≤ c * ((2 * ce + 6) * ((x.2 + 1) * (U x + 1))) := Nat.mul_le_mul_left c h₁
      _ ≤ (c * (2 * ce + 6) + 1) * ((x.2 + 1) * (U x + 1) + 1) := by nlinarith
  · have hn := hU x x.2 le_rfl
    have hl := hfinish.length_le (step^[x.2] x.1)
    have h₁ : U x ≤ (x.2 + 1) * (U x + 1) + 1 := by nlinarith
    exact (hl.trans (by omega)).trans
      (h₁.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

end BHJK25.Machine.Loop

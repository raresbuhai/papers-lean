module

public import BS23.SmallRadius.Alg
public import BS23.SmallRadius.Feasible
public import BS23.SmallRadius.RoundTable
public import BS23.SmallRadius.IdentRules

/-!
# The facts of one round, from the solver

One round of the algorithm of [BS23, Theorem 1.3] (`BS23.SmallRadius.srRound`) runs the solver on
the program of the round and reads `Mwᵢ = Ẽ[wᵢ]` and `Mwwᵢᵢ' = Ẽ[wᵢ wᵢ']` off its output, for a
pseudo-expectation `Ẽ` with the properties of `BS23.SmallRadius.RoundPE`. This
file shows that these tables, with the true clusters `ℓ (Rem[i])` of the points
(`BS23.SmallRadius.roundData`), satisfy the hypotheses `BS23.SmallRadius.RoundData.Hyp` of the
abstract rounding lemma of [RoundTable.lean](RoundTable.lean).

**`BS23.SmallRadius.round_hyp`.** On a good frame, for remaining points `Rem` without repetitions
and a cluster `c` attaining `τ* = max_j |S_j ∩ Rem|` with `|S_c| ≤ 2 τ*`, the program of the round
with the parameters of `BS23.SmallRadius.SRFrame.Good.solvable_problem` (`s`, `t`, `m = t / s`,
`K = (256 s)^t`, `Bd = 2^(4n²)`, the coefficients `b = bOf z t Lb` and a budget that cuts nothing),
the tables of every `Ẽ` with `RoundPE` satisfy `Hyp τ* γ ε err` with

* the objective slack `γ = η`, the accuracy of the solver (`BS23.SmallRadius.roundAcc`);
* the soundness error `err = 2^{-n}` (`n = Q.ne`);
* any bound `ε` on the cross mass `∑_{ℓ(Rem[i]) ≠ ℓ(Rem[i'])} Ẽ[wᵢ wᵢ']` (a hypothesis here; it
  comes from identifiability).

The fields:

* (F2) `Ẽ[wᵢ wᵢ'] ≥ -err` and `Ẽ[wᵢ] - Ẽ[wᵢ wᵢ'] = Ẽ[wᵢ (1 - wᵢ')] ≥ -err`: the proofs
  `BS23.SmallRadius.w_mul_w` and `BS23.SmallRadius.w_mul_one_sub_w` in degree `4` and size at most
  `14`, from the Boolean constraints (`BS23.SmallRadius.bool_mem`), and approximate soundness
  (`SoS.Derives.neg_le_apply`) at the accuracy `2η` of `Ẽ`. The error `2η · 14` is at most
  `2^{-n}` (`BS23.SmallRadius.soundErr_le`), as `η = 2^{-(n + |P| + 2)²}`.
* (F1) `∑ Ẽ[wᵢ] ≥ τ* - η`: optimality of `Ẽ` against the point evaluation
  (`SoS.PseudoExpectation.ofPoint`) at the feasible point of the cluster `T = S_c ∩ Rem`
  (`wᵢ = 1_T(i)`), which satisfies the constraints exactly
  (`BS23.SmallRadius.SRFrame.Good.exists_feasible_point`), with objective `τ*`.
* (F3) `(∑ Ẽ[wᵢ])² ≤ ∑ᵢ ∑ᵢ' Ẽ[wᵢ wᵢ']`: `Ẽ (W - Ẽ W)² ≥ 0` for `W = ∑ wᵢ`
  (`BS23.SmallRadius.sq_sum_le_sum_sum`), exact positivity in degree `2`.
* (F5) `|S_j ∩ Rem| ≤ τ*` for every `j` (`τ*` is the maximum), `0 ≤ η ≤ τ*/2` (as `τ* ≥ 1` and
  `η ≤ 1/2`), `err ≥ 0` and `τ* ≤ |Rem|`.

`BS23.SmallRadius.RoundPE.mem_srRound_iff` restates the output of the round as the set
`roundSet` of the tables, for the pivot `BS23.SmallRadius.pivotE`, which is picked with the weights
`max (mw i) 0` of the tables (`BS23.SmallRadius.pivotE_eq_pick`).
-/

@[expose] public section

namespace BS23.SmallRadius

open MvPolynomial Finset SoS SoS.Solver Matrix
open BS23.Separating (lin lin_add isHomogeneous_lin coeffNorm1_lin_le eval_lin)

/-! ### Feasible points -/

section Feasible

variable {n d k : ℕ} {F : SRFrame n d k} {w R Csep : ℝ} {s t : ℕ}

namespace SRFrame.Good

/-- **The feasible point of a cluster, for the program of a round** on the points of a list `Rem`
without repetitions, with the parameters of `solvable_problem`: a real point at which every
constraint holds and whose weights are `wᵢ = 1_T(i)`, `T = S_c ∩ Rem`, when
`|S_c| ≤ 2 |S_c ∩ Rem|`. -/
theorem exists_feasible_roundProb (hF : F.Good w R Csep s t) {Q : RoundPar} (hQs : Q.s = s)
    (hQt : Q.t = t) (hQm : Q.m = t / s) (hQK : Q.K = (((256 * s) ^ t : ℕ) : ℚ))
    (hQBd : Q.Bd = ((ballBd n : ℕ) : ℚ)) (hfit : Fits d s t (t / s) Q.Lb) {Rem : List (Fin n)}
    (hRem : Rem.Nodup) (c : Fin k)
    (hT : (cluster F.ℓ c).card ≤ 2 * (cluster F.ℓ c ∩ Rem.toFinset).card) :
    ∃ y : Fin (remLay Q Rem d).N → ℝ,
      (∀ ℓ, (PseudoExpectation.ofPoint ℓ y).Satisfies
        (roundProb Q F.z (bOf F.z t Q.Lb) Rem).system) ∧
      ∀ i, y ((remLay Q Rem d).wv i) = if F.ℓ (Rem.get i) = c then 1 else 0 := by
  obtain ⟨s', t', m', K', Bd', Lb, nb, ne⟩ := Q
  dsimp only at hQs hQt hQm hQK hQBd hfit
  subst hQs hQt hQm hQK hQBd
  exact hF.exists_feasible_point hfit Rem.get (List.nodup_iff_injective_get.1 hRem) c
    (by rwa [card_filter_get_eq hRem])

end SRFrame.Good

end Feasible

/-! ### The soundness error -/

section Err

theorem accOf_cast (ne : ℕ) (P : Problem) :
    (accOf ne P : ℝ) = 1 / 2 ^ accExp ne (encProblem P).length := by
  rw [accOf]
  push_cast
  rfl

/-- The accuracy `2^{-(n + |P| + 2)²}` is at most `1/2`. -/
theorem accOf_le_half (ne : ℕ) (P : Problem) : (accOf ne P : ℝ) ≤ 1 / 2 := by
  have he : 1 ≤ accExp ne (encProblem P).length := Nat.one_le_pow _ _ (by omega)
  have h2 : (2 : ℝ) ≤ 2 ^ accExp ne (encProblem P).length :=
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
  rw [accOf_cast]
  exact one_div_le_one_div_of_le two_pos h2

/-- **The soundness error is at most `2^{-n}`**: for the accuracy `η = 2^{-(n + |P| + 2)²}`,
`2η · 14 ≤ 2^{-n}` (the error of `SoS.Derives.neg_le_apply` for a proof of size `14` at the
accuracy `2η`). -/
theorem soundErr_le (P : Problem) (ne : ℕ) :
    ((accOf ne P : ℝ) + accOf ne P) * 14 ≤ 1 / 2 ^ ne := by
  set L := (encProblem P).length with hL
  have hacc : (accOf ne P : ℝ) = 1 / 2 ^ ((ne + L + 2) ^ 2) := by
    rw [accOf_cast, accExp]
  have hL1 : 1 ≤ L := by
    rw [hL, Correctness.length_encProblem]
    omega
  have hexp : 5 + ne ≤ (ne + L + 2) ^ 2 := by nlinarith
  have key : (2 : ℝ) ^ 5 * 2 ^ ne ≤ 2 ^ ((ne + L + 2) ^ 2) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hexp
  rw [hacc, ← add_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num at key ⊢
  have : (0 : ℝ) ≤ 2 ^ ne := by positivity
  linarith

end Err

/-! ### The facts of one round -/

section RoundFacts

variable {n d : ℕ} {Q : RoundPar} {z : Fin n → Fin d → ℚ} {b : List ℕ → ℚ} {Rem : List (Fin n)}
  {E : PseudoExpectation (Fin (remLay Q Rem d).N) (64 * Q.t)}

theorem roundAcc_cast_nonneg : (0 : ℝ) ≤ (roundAcc Q z b Rem : ℝ) + roundAcc Q z b Rem := by
  have h : (0 : ℝ) < roundAcc Q z b Rem := by exact_mod_cast roundAcc_pos Q z b Rem
  linarith

/-- **(F2)** `Ẽ[wᵢ wᵢ'] ≥ -2^{-n}`: `wᵢ wᵢ' ≥ 0` (`w_mul_w`) and approximate soundness. -/
theorem RoundPE.mww_ge (hE : RoundPE Q z b Rem E) (ht : 1 ≤ Q.t) (i i' : Fin Rem.length) :
    -(1 / 2 ^ Q.ne : ℝ) ≤ E (X ((remLay Q Rem d).wv i) * X ((remLay Q Rem d).wv i')) := by
  have hb := fun j => bool_mem (z := remPts z Rem) (b := b) (s := Q.s) (t := Q.t) (m := Q.m)
    (K := Q.K) (Bd := Q.Bd) (Lb := Q.Lb) j
  have h := ((w_mul_w hb i i').mono_size (by norm_num : (5 : ℝ) ≤ 14)).neg_le_apply
    roundAcc_cast_nonneg hE.approx (by omega : 4 ≤ 64 * Q.t)
  exact le_trans (neg_le_neg (soundErr_le (roundProb Q z b Rem) Q.ne)) h

/-- **(F2)** `Ẽ[wᵢ] - Ẽ[wᵢ wᵢ'] ≥ -2^{-n}`: `wᵢ (1 - wᵢ') ≥ 0` (`w_mul_one_sub_w`) and
approximate soundness. -/
theorem RoundPE.sub_ge (hE : RoundPE Q z b Rem E) (ht : 1 ≤ Q.t) (i i' : Fin Rem.length) :
    -(1 / 2 ^ Q.ne : ℝ) ≤
      E (X ((remLay Q Rem d).wv i)) -
        E (X ((remLay Q Rem d).wv i) * X ((remLay Q Rem d).wv i')) := by
  have hb := fun j => bool_mem (z := remPts z Rem) (b := b) (s := Q.s) (t := Q.t) (m := Q.m)
    (K := Q.K) (Bd := Q.Bd) (Lb := Q.Lb) j
  have h := (w_mul_one_sub_w hb i i').neg_le_apply roundAcc_cast_nonneg hE.approx
    (by omega : 4 ≤ 64 * Q.t)
  have he : E (X ((remLay Q Rem d).wv i) * (1 - X ((remLay Q Rem d).wv i'))) =
      E (X ((remLay Q Rem d).wv i)) -
        E (X ((remLay Q Rem d).wv i) * X ((remLay Q Rem d).wv i')) := by
    rw [mul_sub, mul_one, map_sub]
  rw [← he]
  exact le_trans (neg_le_neg (soundErr_le (roundProb Q z b Rem) Q.ne)) h

/-- **(F3) Cauchy–Schwarz**, exact: `(∑ Ẽ[x_{vᵢ}])² ≤ ∑ᵢ ∑ᵢ' Ẽ[x_{vᵢ} x_{vᵢ'}]`, from
`Ẽ (W - Ẽ W)² ≥ 0` for `W = ∑ x_{vᵢ}`, in degree `2`. -/
theorem sq_sum_le_sum_sum {σ : Type*} {ℓ : ℕ} (E : PseudoExpectation σ ℓ) (hℓ : 2 ≤ ℓ)
    {ι : Type*} (S : Finset ι) (v : ι → σ) :
    (∑ i ∈ S, E (X (v i))) ^ 2 ≤ ∑ i ∈ S, ∑ i' ∈ S, E (X (v i) * X (v i')) := by
  set W : MvPolynomial σ ℝ := ∑ i ∈ S, X (v i) with hWdef
  set c := ∑ i ∈ S, E (X (v i)) with hc
  have hW : E W = c := map_sum E _ _
  have hdeg : (W - C c).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_finsetSum_le fun i _ => (totalDegree_X _).le)
      (by rw [totalDegree_C]; omega))
  have h0 := E.map_mul_self_nonneg (f := W - C c) (by omega)
  have hexp : (W - C c) * (W - C c) = W * W - C c * W - C c * W + C c * C c := by ring
  rw [hexp, map_add, map_sub, map_sub,
    PseudoExpectation.map_C_mul, PseudoExpectation.map_C_mul, PseudoExpectation.map_C, hW] at h0
  have hWW : E (W * W) = ∑ i ∈ S, ∑ i' ∈ S, E (X (v i) * X (v i')) := by
    rw [hWdef, Finset.sum_mul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_sum _ _ _
  rw [← hWW, sq]
  linarith

/-- **(F1) Optimality** against a point: if the point evaluation at `y` satisfies the program, then
`∑ Ẽ[wᵢ] ≥ ∑ yᵢ - η`. -/
theorem RoundPE.obj_ge (hE : RoundPE Q z b Rem E) {y : Fin (remLay Q Rem d).N → ℝ}
    (hy : (PseudoExpectation.ofPoint (64 * Q.t) y).Satisfies (roundProb Q z b Rem).system) :
    ∑ i, y ((remLay Q Rem d).wv i) - roundAcc Q z b Rem ≤ ∑ i, E (X ((remLay Q Rem d).wv i)) := by
  have hη : (0 : ℝ) ≤ roundAcc Q z b Rem := by exact_mod_cast (roundAcc_pos Q z b Rem).le
  have h := hE.opt (PseudoExpectation.ofPoint (64 * Q.t) y) (hy.approxSatisfies.weaken hη)
  simp only [PseudoExpectation.ofPoint_apply, eval_X] at h
  linarith

/-- **The tables of a round**: the true cluster `lab (Rem[i])` of each remaining point,
`mw i = Ẽ[wᵢ]` and `mww i i' = Ẽ[wᵢ wᵢ']`. -/
noncomputable def roundData {k : ℕ} (lab : Fin n → Fin k) (Q : RoundPar) (Rem : List (Fin n))
    {L : ℕ} (E : PseudoExpectation (Fin (remLay Q Rem d).N) L) : RoundData Rem.length k where
  cl i := lab (Rem.get i)
  mw i := E (X ((remLay Q Rem d).wv i))
  mww i i' := E (X ((remLay Q Rem d).wv i) * X ((remLay Q Rem d).wv i'))

/-- The pivot of the round is picked with the weights `max (mw i) 0` of the tables. -/
theorem pivotE_eq_pick {k : ℕ} (lab : Fin n → Fin k) [NeZero Rem.length] {L : ℕ}
    (E : PseudoExpectation (Fin (remLay Q Rem d).N) L) (u : ℕ) :
    pivotE Q Rem E u = pick (fun i => max ((roundData lab Q Rem E).mw i) 0) Q.nb u := rfl

/-- **The output of the round is the set `roundSet` of the tables** for the pivot `pivotE`. -/
theorem RoundPE.mem_srRound_iff (hE : RoundPE Q z b Rem E) [NeZero Rem.length]
    (hnd : Rem.Nodup) {k : ℕ} (lab : Fin n → Fin k) (u : ℕ) (i : Fin Rem.length) :
    Rem.get i ∈ srRound Q z b Rem u ↔ i ∈ (roundData lab Q Rem E).roundSet (pivotE Q Rem E u) := by
  rw [hE.mem_srRound hnd u i, RoundData.mem_roundSet]
  rfl

end RoundFacts

/-! ### The hypotheses of the rounding lemma -/

section RoundHyp

variable {n d k : ℕ} {F : SRFrame n d k} {w R Csep : ℝ} {s t : ℕ}

/-- **The tables of a round satisfy the hypotheses of the rounding lemma**.

Let the frame be good, let `Rem` be the remaining points (without repetitions) and let the cluster
`c` attain `τ* = max_j |S_j ∩ Rem|`, with `|S_c| ≤ 2 τ*`. Let the parameters of the round be
those of `solvable_problem` (`s`, `t`, `m = t / s`, `K = (256 s)^t`, `Bd = 2^(4n²)`,
`b = bOf z t Lb`, a budget that cuts nothing), and let `Ẽ` be a pseudo-expectation behind the round
(`RoundPE`, from `exists_roundPE`). Then for every bound `ε` on the cross mass
`∑_{ℓ(Rem[i]) ≠ ℓ(Rem[i'])} Ẽ[wᵢ wᵢ']`, the tables `roundData F.ℓ Q Rem Ẽ` satisfy
`Hyp τ* η ε 2^{-n}`, with `η` the accuracy of the solver and `n = Q.ne`. -/
theorem round_hyp (hF : F.Good w R Csep s t) {Q : RoundPar} (hQs : Q.s = s) (hQt : Q.t = t)
    (hQm : Q.m = t / s) (hQK : Q.K = (((256 * s) ^ t : ℕ) : ℚ))
    (hQBd : Q.Bd = ((ballBd n : ℕ) : ℚ)) (hfit : Fits d s t (t / s) Q.Lb) {Rem : List (Fin n)}
    (hRem : Rem.Nodup) {c : Fin k}
    (hT : (cluster F.ℓ c).card ≤ 2 * (cluster F.ℓ c ∩ Rem.toFinset).card)
    (hmax : ∀ j, (cluster F.ℓ j ∩ Rem.toFinset).card ≤ (cluster F.ℓ c ∩ Rem.toFinset).card)
    {E : PseudoExpectation (Fin (remLay Q Rem d).N) (64 * Q.t)}
    (hE : RoundPE Q F.z (bOf F.z t Q.Lb) Rem E) {ε : ℝ}
    (hcross : ∑ i, ∑ i' with F.ℓ (Rem.get i) ≠ F.ℓ (Rem.get i'),
      E (X ((remLay Q Rem d).wv i) * X ((remLay Q Rem d).wv i')) ≤ ε) :
    (roundData F.ℓ Q Rem E).Hyp ((cluster F.ℓ c ∩ Rem.toFinset).card)
      (roundAcc Q F.z (bOf F.z t Q.Lb) Rem) ε (1 / 2 ^ Q.ne) := by
  have ht : 1 ≤ Q.t := by rw [hQt]; exact hF.params.t_pos
  obtain ⟨y, hy, hyw⟩ := hF.exists_feasible_roundProb hQs hQt hQm hQK hQBd hfit hRem c hT
  have hτ : ∑ i, y ((remLay Q Rem d).wv i) = ((cluster F.ℓ c ∩ Rem.toFinset).card : ℝ) := by
    simp only [hyw]
    rw [Finset.sum_boole]
    exact_mod_cast SRFrame.Good.card_filter_get_eq hRem F.ℓ c
  have hc1 : 0 < (cluster F.ℓ c).card := by
    have h := hF.w_mul_le_card c
    have h0 : (0 : ℝ) < w * n / 2 := div_pos (mul_pos hF.w_pos hF.n_pos_real) two_pos
    exact_mod_cast h0.trans_le h
  have hτ1 : 1 ≤ (cluster F.ℓ c ∩ Rem.toFinset).card := by omega
  refine ⟨fun i i' => hE.mww_ge ht i i', fun i i' => hE.sub_ge ht i i', ?_, ?_, hcross, ?_,
    ⟨?_, ?_⟩, by positivity, ?_⟩
  · have h := hE.obj_ge (hy _)
    rw [hτ] at h
    exact h
  · exact sq_sum_le_sum_sum E (by omega) univ _
  · intro c'
    have h1 : (roundData F.ℓ Q Rem E).csize c' = (cluster F.ℓ c' ∩ Rem.toFinset).card :=
      SRFrame.Good.card_filter_get_eq hRem F.ℓ c'
    rw [h1]
    exact_mod_cast hmax c'
  · exact_mod_cast (roundAcc_pos Q F.z (bOf F.z t Q.Lb) Rem).le
  · have h1 := accOf_le_half Q.ne (roundProb Q F.z (bOf F.z t Q.Lb) Rem)
    have h2 : (1 : ℝ) ≤ (cluster F.ℓ c ∩ Rem.toFinset).card := by exact_mod_cast hτ1
    change (accOf Q.ne (roundProb Q F.z (bOf F.z t Q.Lb) Rem) : ℝ) ≤ _
    linarith
  · exact_mod_cast (card_le_card inter_subset_right).trans (List.toFinset_card_le Rem)

end RoundHyp

end BS23.SmallRadius

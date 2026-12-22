module

public import CycleMergingSharpness.P25_EJP1456.Conjectures
public import CycleMergingSharpness.Lib.FinGraph.DoubleBarbellPotential
public import CycleMergingSharpness.Lib.FinGraph.DoubleBarbellOccupation
public import CycleMergingSharpness.Lib.FinGraph.DoubleBarbellAntipodeOccupation
public import CycleMergingSharpness.Lib.FinGraph.DoubleBarbellSmallN
public import CycleMergingSharpness.Lib.Probability.TotalVariation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open scoped BigOperators

public section

namespace CycleMergingSharpness.P25_EJP1456

open CycleMergingSharpness.Lib.FinGraph.Cycle
open CycleMergingSharpness.Lib.Probability

/-!
# Lower bound for Question 2.4 via the double-barbell family

This file assembles the drift and occupation estimates into total-variation lower
bounds for the chains started at `0` and `N / 2`: the asymptotic theorem with
explicit constants (`question_2_4_sharp_asymptotic`), its all-`N ≥ 2` corollary
(`question_2_4_sharp`), and the paper-normalization scaling corollary
(`question_2_4_sharp_paper_normalization`). The `(log N)^(1/(1-α))` factor of the
paper's upper bound and the `η → 0` dependence remain open.
-/

/-- The cut potential vanishes at the origin. -/
theorem barbellPot_origin {N : ℕ} [NeZero N] (hN : 12 ≤ N) :
    barbellPot N (0 : ZMod N) = 0 := by
  apply barbellPot_eq_zero_of_lt
  rw [ZMod.val_zero]
  omega

/-- The cut potential equals one at the antipode `N / 2`. -/
theorem barbellPot_antipode {N : ℕ} [NeZero N] (hN : 12 ≤ N) :
    barbellPot N ((N / 2 : ℕ) : ZMod N) = 1 := by
  have hNpos : 0 < N := by omega
  have hlt : N / 2 < N := by omega
  apply barbellPot_eq_one_of_mem hN
  · rw [ZMod.val_natCast_of_lt hlt]
    omega
  · rw [ZMod.val_natCast_of_lt hlt]
    omega

/-- **Potential gap gives distance.** If the potential expectation is at most `delta`
from the origin and at least `1 - delta` from the antipode, then the two laws are more
than `1/4` apart in total variation, provided `delta < 1/4`. -/
theorem tvDist_gt_quarter_of_pot {N : ℕ} [NeZero N] (hN : 12 ≤ N)
    (c : CondFamily N) (T : ℕ) (delta : ℝ) (hdelta : delta < 1 / 4)
    (h0 : ∑ u, lawAt c T 0 u * barbellPot N u ≤ delta)
    (h1 : 1 - delta ≤ ∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u) :
    1 / 4 < tvDist (lawAt c T 0) (lawAt c T ((N / 2 : ℕ) : ZMod N)) := by
  have hb0 : ∀ u, 0 ≤ barbellPot N u := fun u => barbellPot_nonneg N u
  have hb1 : ∀ u, barbellPot N u ≤ 1 := fun u => barbellPot_le_one hN u
  have hbridge := abs_sum_mul_sub_le_two_tvDist
    (lawAt c T 0) (lawAt c T ((N / 2 : ℕ) : ZMod N)) (barbellPot N) hb0 hb1
  have hdiff : 1 - 2 * delta ≤
      |(∑ u, lawAt c T 0 u * barbellPot N u) -
        ∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u| := by
    have hsub : 1 - 2 * delta ≤
        (∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u) -
          ∑ u, lawAt c T 0 u * barbellPot N u := by linarith
    calc 1 - 2 * delta ≤
        (∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u) -
          ∑ u, lawAt c T 0 u * barbellPot N u := hsub
      _ = -((∑ u, lawAt c T 0 u * barbellPot N u) -
            ∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u) := by
            rw [neg_sub]
      _ ≤ |(∑ u, lawAt c T 0 u * barbellPot N u) -
            ∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u| :=
            neg_le_abs _
  linarith

/-- Unified drift upper bound for `N ≥ 192`, `0 < α < 1`, `T < b * N ^ (2 / (1 - α))`,
and `(192 / (1 - α)) ^ (1 / α) ≤ N`. -/
private theorem doubleBarbell_delta_lt_quarter {N : ℕ} (hN : 192 ≤ N)
    {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {b : ℝ} (hb0 : 0 < b) (hb_le : b ≤ ((1 - alpha) / (32 * 96)) ^ (1 / (1 - alpha)))
    (hN_alpha : (192 / (1 - alpha)) ^ (1 / alpha) ≤ (N : ℝ))
    {T : ℕ} (hT : (T : ℝ) < b * (N : ℝ) ^ (2 / (1 - alpha))) :
    (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
        ((1 + ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
          ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) +
          (2 / ((N / 4 - 1 : ℕ) : ℝ)) * (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha))) < 1 / 4 ∧
      (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
        ((1 + ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
          ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) +
          (2 / ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ)) *
            (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha))) < 1 / 4 := by
  have h1α : 0 < 1 - alpha := sub_pos.mpr halpha1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : (0 : ℝ) < (((N / 4) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < (N / 4) / 2)
  have hmpos : (0 : ℝ) < ((N / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 4)
  have hm'pos : (0 : ℝ) < ((N / 4 - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < N / 4 - 1)
  have hm₂pos : (0 : ℝ) < ((3 * (N / 4) - N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 3 * (N / 4) - N / 2)
  have hm₂'pos : (0 : ℝ) < ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 3 * (N / 4) - 1 - N / 2)
  have hL_ge : (N : ℝ) ≤ 12 * (((N / 4) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 12 * ((N / 4) / 2))
  have hm_le : ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N / 4 ≤ N)
  have hm₂_le : ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (by omega : 3 * (N / 4) - N / 2 ≤ N)
  have hm'_ge : (N : ℝ) ≤ 8 * ((N / 4 - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N ≤ 8 * (N / 4 - 1))
  have hm₂'_ge : (N : ℝ) ≤ 8 * ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N ≤ 8 * (3 * (N / 4) - 1 - N / 2))
  have hinvL : 1 / (2 * (((N / 4) / 2 : ℕ) : ℝ)) ≤ 6 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hNpos]
    linarith
  have hinv_m' : 2 / ((N / 4 - 1 : ℕ) : ℝ) ≤ 16 / (N : ℝ) := by
    rw [div_le_div_iff₀ hm'pos hNpos]
    linarith
  have hinv_m₂' : 2 / ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) ≤ 16 / (N : ℝ) := by
    rw [div_le_div_iff₀ hm₂'pos hNpos]
    linarith
  have hm_rpow : ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) ≤ (N : ℝ) ^ (1 - alpha) :=
    Real.rpow_le_rpow hmpos.le hm_le h1α.le
  have hm₂_rpow : ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) ≤ (N : ℝ) ^ (1 - alpha) :=
    Real.rpow_le_rpow hm₂pos.le hm₂_le h1α.le
  have hT_rpow : (T : ℝ) ^ (1 - alpha) ≤ b ^ (1 - alpha) * (N : ℝ) ^ 2 := by
    have h1 : (T : ℝ) ^ (1 - alpha) ≤ (b * (N : ℝ) ^ (2 / (1 - alpha))) ^ (1 - alpha) :=
      Real.rpow_le_rpow (by positivity) hT.le h1α.le
    rw [Real.mul_rpow hb0.le (by positivity), ← Real.rpow_mul hNpos.le] at h1
    have hexp : 2 / (1 - alpha) * (1 - alpha) = 2 := by field_simp
    rw [hexp, Real.rpow_two] at h1
    exact h1
  have hb_rpow : b ^ (1 - alpha) ≤ (1 - alpha) / (32 * 96) := by
    have h1 : b ^ (1 - alpha) ≤ (((1 - alpha) / (32 * 96)) ^ (1 / (1 - alpha))) ^ (1 - alpha) :=
      Real.rpow_le_rpow hb0.le hb_le h1α.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one] at h1
  have hN_rpow : 192 / (1 - alpha) ≤ (N : ℝ) ^ alpha := by
    have h1 := Real.rpow_le_rpow (by positivity) hN_alpha halpha0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel halpha0.ne', Real.rpow_one] at h1
  have hN_neg_rpow : (N : ℝ) ^ (-alpha) ≤ (1 - alpha) / 192 := by
    rw [Real.rpow_neg hNpos.le, inv_eq_one_div]
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos alpha) (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left hN_rpow h1α.le
    rw [mul_div_cancel₀ _ h1α.ne'] at hmul
    linarith
  have hN_neg_rpow' : (N : ℝ) ^ (-alpha) ≤ 1 / 192 := by
    refine le_trans hN_neg_rpow ?_
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have hmain : (6 / (N : ℝ)) *
      ((1 + (N : ℝ) ^ (1 - alpha) / (1 - alpha)) + (N : ℝ) ^ (1 - alpha) +
        (16 / (N : ℝ)) * (1 + (b ^ (1 - alpha) * (N : ℝ) ^ 2) / (1 - alpha))) < 1 / 4 := by
    have hsplit : (6 / (N : ℝ)) *
        ((1 + (N : ℝ) ^ (1 - alpha) / (1 - alpha)) + (N : ℝ) ^ (1 - alpha) +
          (16 / (N : ℝ)) * (1 + (b ^ (1 - alpha) * (N : ℝ) ^ 2) / (1 - alpha))) =
        6 / (N : ℝ) +
          6 * ((N : ℝ) ^ (-alpha)) / (1 - alpha) +
          6 * ((N : ℝ) ^ (-alpha)) +
          96 / (N : ℝ) ^ 2 +
          96 * b ^ (1 - alpha) / (1 - alpha) := by
      have hpow_mul : (N : ℝ) ^ (1 - alpha) / (N : ℝ) = (N : ℝ) ^ (-alpha) := by
        rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
        field_simp
      calc (6 / (N : ℝ)) *
            ((1 + (N : ℝ) ^ (1 - alpha) / (1 - alpha)) + (N : ℝ) ^ (1 - alpha) +
              (16 / (N : ℝ)) * (1 + (b ^ (1 - alpha) * (N : ℝ) ^ 2) / (1 - alpha)))
          = 6 / (N : ℝ) + 6 * ((N : ℝ) ^ (1 - alpha) / (N : ℝ)) / (1 - alpha) +
              6 * ((N : ℝ) ^ (1 - alpha) / (N : ℝ)) + 96 / (N : ℝ) ^ 2 +
              96 * b ^ (1 - alpha) / (1 - alpha) := by
            field_simp; ring
        _ = 6 / (N : ℝ) + 6 * ((N : ℝ) ^ (-alpha)) / (1 - alpha) +
              6 * ((N : ℝ) ^ (-alpha)) + 96 / (N : ℝ) ^ 2 +
              96 * b ^ (1 - alpha) / (1 - alpha) := by
            rw [hpow_mul]
    have ht1 : 6 / (N : ℝ) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ hNpos (by norm_num)]
      have : (192 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have ht2 : 6 * ((N : ℝ) ^ (-alpha)) / (1 - alpha) ≤ 1 / 32 := by
      rw [div_le_iff₀ h1α]
      calc 6 * (N : ℝ) ^ (-alpha) ≤ 6 * ((1 - alpha) / 192) := by linarith [hN_neg_rpow]
        _ = (1 / 32) * (1 - alpha) := by ring
    have ht3 : 6 * ((N : ℝ) ^ (-alpha)) ≤ 1 / 32 := by linarith [hN_neg_rpow']
    have ht4 : 96 / (N : ℝ) ^ 2 ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (192 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have ht5 : 96 * b ^ (1 - alpha) / (1 - alpha) ≤ 1 / 32 := by
      rw [div_le_iff₀ h1α]
      calc 96 * b ^ (1 - alpha) ≤ 96 * ((1 - alpha) / (32 * 96)) := by linarith [hb_rpow]
        _ = (1 / 32) * (1 - alpha) := by ring
    linarith
  have hleft_le : (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
      ((1 + ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
        ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) +
        (2 / ((N / 4 - 1 : ℕ) : ℝ)) * (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha))) ≤
      (6 / (N : ℝ)) *
        ((1 + (N : ℝ) ^ (1 - alpha) / (1 - alpha)) + (N : ℝ) ^ (1 - alpha) +
          (16 / (N : ℝ)) * (1 + (b ^ (1 - alpha) * (N : ℝ) ^ 2) / (1 - alpha))) := by
    refine mul_le_mul hinvL ?_ (by positivity) (by positivity)
    refine add_le_add (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hm_rpow h1α.le))
      hm_rpow) ?_
    exact mul_le_mul hinv_m' (add_le_add le_rfl (div_le_div_of_nonneg_right hT_rpow h1α.le))
      (by positivity) (by positivity)
  have hright_le : (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
      ((1 + ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
        ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) +
        (2 / ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ)) *
          (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha))) ≤
      (6 / (N : ℝ)) *
        ((1 + (N : ℝ) ^ (1 - alpha) / (1 - alpha)) + (N : ℝ) ^ (1 - alpha) +
          (16 / (N : ℝ)) * (1 + (b ^ (1 - alpha) * (N : ℝ) ^ 2) / (1 - alpha))) := by
    refine mul_le_mul hinvL ?_ (by positivity) (by positivity)
    refine add_le_add (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hm₂_rpow h1α.le))
      hm₂_rpow) ?_
    exact mul_le_mul hinv_m₂' (add_le_add le_rfl (div_le_div_of_nonneg_right hT_rpow h1α.le))
      (by positivity) (by positivity)
  exact ⟨lt_of_le_of_lt hleft_le hmain, lt_of_le_of_lt hright_le hmain⟩

/-- **Polynomial-exponent lower bound for Question 2.4** (Moumeni, EJP 31 (2026), paper 6,
p. 12), all-$N \ge 2$ form: at the fixed threshold $\eta = 1/4$, for every
$\alpha \in (0, 1)$ there is $b > 0$ such that for all $N \ge 2$ there exists a
non-decreasing symmetric edge-supported conductance family on $\mathbb{Z}/N\mathbb{Z}$
with edge floor $1/2$ and mass growth $t^\alpha$ whose merging time at level $1/4$
is at least $b N^{2/(1-\alpha)}$. The main asymptotic form with explicit
$N_0(\alpha)$ and $b_0(\alpha)$ is `question_2_4_sharp_asymptotic` below. The
$(\log N)^{1/(1-\alpha)}$ factor of Theorem 1.8 and the $\eta \to 0$ dependence
remain open; $b$ is not sharp. -/
theorem question_2_4_sharp : Question_2_4_sharp := by
  intro alpha halpha0 halpha1
  have h1α : 0 < 1 - alpha := sub_pos.mpr halpha1
  let N₀ : ℕ := max 192 (Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) + 1)
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  let b₀ : ℝ := ((1 - alpha) / (32 * 96)) ^ (1 / (1 - alpha))
  let b : ℝ := min b₀ ((N₀ : ℝ) ^ (-(2 / (1 - alpha))))
  have hb₀ : 0 < b₀ := Real.rpow_pos_of_pos (by positivity) _
  have hb : 0 < b := lt_min hb₀ (Real.rpow_pos_of_pos hN₀_pos _)
  refine ⟨b, hb, fun N _ hN => ?_⟩
  by_cases hlarge : N₀ ≤ N
  · have hN12 : 12 ≤ N := by omega
    have hN24 : 24 ≤ N := by omega
    have hN192 : 192 ≤ N := by omega
    refine ⟨doubleBarbell N alpha, doubleBarbell_nonnegative N alpha,
      doubleBarbell_edgeLowerBound N alpha, doubleBarbell_symmetric N alpha,
      doubleBarbell_edgeSupported N alpha, doubleBarbell_nondecreasing N alpha halpha0.le,
      fun t ht => doubleBarbell_growth hN12 ht halpha0.le,
      0, ((N / 2 : ℕ) : ZMod N), fun T hT => ?_⟩
    rw [not_mergesBy_iff]
    have hN_alpha : (192 / (1 - alpha)) ^ (1 / alpha) ≤ (N : ℝ) := by
      have hceil : (192 / (1 - alpha)) ^ (1 / alpha) ≤
          (Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) + 1 ≤ N := by omega
      have hleR : (Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) ≤ N)
      exact le_trans hceil hleR
    obtain ⟨hd1, hd2⟩ := doubleBarbell_delta_lt_quarter hN192 halpha0 halpha1 hb
      (min_le_left _ _) hN_alpha hT
    set delta₁ : ℝ := (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
        ((1 + ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
          ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) +
          (2 / ((N / 4 - 1 : ℕ) : ℝ)) * (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha)))
    set delta₂ : ℝ := (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
        ((1 + ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
          ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) +
          (2 / ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ)) *
            (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha)))
    set delta : ℝ := max delta₁ delta₂
    have hdelta : delta < 1 / 4 := max_lt hd1 hd2
    have h0 : ∑ u, lawAt (doubleBarbell N alpha) T 0 u * barbellPot N u ≤ delta := by
      have hpot := lawAt_doubleBarbell_pot_le hN12 alpha 0 T
      rw [barbellPot_origin hN12, zero_add] at hpot
      have hocc := doubleBarbell_boundary_occupation_le hN12 halpha0 halpha1 0 T
      have hsum_eq : ∑ t ∈ Finset.range T,
            (lawAt (doubleBarbell N alpha) t 0 0 +
              lawAt (doubleBarbell N alpha) t 0 ((N / 4 - 1 : ℕ) : ZMod N)) /
              (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight (t + 1) alpha + 1)) =
          (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
            ∑ t ∈ Finset.range T,
              (lawAt (doubleBarbell N alpha) t 0 0 +
                lawAt (doubleBarbell N alpha) t 0 ((N / 4 - 1 : ℕ) : ZMod N)) /
                (heavyWeight (t + 1) alpha + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        field_simp
      rw [hsum_eq] at hpot
      have hle1 : ∑ u, lawAt (doubleBarbell N alpha) T 0 u * barbellPot N u ≤ delta₁ :=
        le_trans hpot (mul_le_mul_of_nonneg_left hocc (by positivity))
      exact le_trans hle1 (le_max_left _ _)
    have h1 : 1 - delta ≤
        ∑ u, lawAt (doubleBarbell N alpha) T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u := by
      have hge := lawAt_doubleBarbell_antipode_pot_ge hN24 halpha0 halpha1 T
      have hle : delta₂ ≤ delta := le_max_right _ _
      linarith
    exact tvDist_gt_quarter_of_pot hN12 (doubleBarbell N alpha) T delta hdelta h0 h1
  · obtain ⟨c, hnn, hlow, hsym, hsupp, hnd, hgr⟩ := smallN_condFamily_exists hN halpha0.le
    refine ⟨c, hnn, hlow, hsym, hsupp, hnd, hgr, 0, 1, fun T hT => ?_⟩
    rw [not_mergesBy_iff]
    have hB : b * (N : ℝ) ^ (2 / (1 - alpha)) ≤ 1 := by
      have hb_le : b ≤ (N₀ : ℝ) ^ (-(2 / (1 - alpha))) := min_le_right _ _
      have hN_le : (N : ℝ) ^ (2 / (1 - alpha)) ≤ (N₀ : ℝ) ^ (2 / (1 - alpha)) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : N ≤ N₀)) (by positivity)
      calc b * (N : ℝ) ^ (2 / (1 - alpha))
          ≤ (N₀ : ℝ) ^ (-(2 / (1 - alpha))) * (N₀ : ℝ) ^ (2 / (1 - alpha)) :=
            mul_le_mul hb_le hN_le (by positivity) (by positivity)
        _ = (N₀ : ℝ) ^ (-(2 / (1 - alpha)) + (2 / (1 - alpha))) := by
            rw [← Real.rpow_add hN₀_pos]
        _ = 1 := by simp
    exact smallN_not_merges_of_le_one hN c hB T hT

/-- The explicit large-$N$ threshold
$N_0(\alpha) = \max\{192, \lceil(192/(1-\alpha))^{1/\alpha}\rceil + 1\}$. -/
@[expose] noncomputable def sharpThresholdN (alpha : ℝ) : ℕ :=
  max 192 (Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) + 1)

/-- The explicit large-$N$ constant
$b_0(\alpha) = ((1-\alpha)/(32\cdot 96))^{1/(1-\alpha)}$. -/
@[expose] noncomputable def sharpConstantB (alpha : ℝ) : ℝ :=
  ((1 - alpha) / (32 * 96)) ^ (1 / (1 - alpha))

/-- **Main asymptotic lower bound for Question 2.4** (Moumeni, EJP 31 (2026), paper 6,
p. 12): at the fixed threshold $\eta = 1/4$, for every $\alpha \in (0, 1)$, with
explicit
$N_0(\alpha) = \max\{192, \lceil(192/(1-\alpha))^{1/\alpha}\rceil + 1\}$ and
$b_0(\alpha) = ((1-\alpha)/(32\cdot 96))^{1/(1-\alpha)}$, for every $N \ge N_0(\alpha)$
there is a non-decreasing symmetric edge-supported conductance family on
$\mathbb{Z}/N\mathbb{Z}$ with edge floor $1/2$ and mass growth $t^\alpha$ whose
merging time at level $1/4$ is at least $b_0(\alpha) N^{2/(1-\alpha)}$. Thus the
polynomial exponent is attained at fixed $\eta = 1/4$; the
$(\log N)^{1/(1-\alpha)}$ factor of Theorem 1.8 and the $\eta \to 0$ dependence
remain open, and $b_0(\alpha)$ is not sharp. -/
theorem question_2_4_sharp_asymptotic (alpha : ℝ) (halpha0 : 0 < alpha)
    (halpha1 : alpha < 1) :
    0 < sharpConstantB alpha ∧
      ∀ (N : ℕ) [NeZero N], sharpThresholdN alpha ≤ N →
        ∃ c : CondFamily N,
          Nonnegative c ∧ EdgeLowerBound c (1 / 2) ∧ Symmetric c ∧
            EdgeSupported c ∧ Nondecreasing c ∧
            (∀ t : ℕ, 1 ≤ t → (∀ x, mass c t x ≤ (t : ℝ) ^ alpha) ∧
              ∃ x, mass c t x = (t : ℝ) ^ alpha) ∧
            ∃ x y : ZMod N, ∀ t : ℕ,
              (t : ℝ) < sharpConstantB alpha * (N : ℝ) ^ (2 / (1 - alpha)) →
                ¬ MergesBy c t x y (1 / 4) := by
  let b₀ : ℝ := sharpConstantB alpha
  have hb₀ : 0 < b₀ := by
    dsimp [b₀, sharpConstantB]
    exact Real.rpow_pos_of_pos (div_pos (sub_pos.mpr halpha1) (by norm_num)) _
  have hb_le : b₀ ≤ ((1 - alpha) / (32 * 96)) ^ (1 / (1 - alpha)) := by
    dsimp [b₀, sharpConstantB]
    exact le_rfl
  refine ⟨hb₀, fun N _ hN => ?_⟩
  have hN192 : 192 ≤ N := by
    have hmax : 192 ≤ sharpThresholdN alpha := by
      dsimp [sharpThresholdN]
      exact le_max_left _ _
    exact le_trans hmax hN
  have hN12 : 12 ≤ N := by omega
  have hN24 : 24 ≤ N := by omega
  refine ⟨doubleBarbell N alpha, doubleBarbell_nonnegative N alpha,
    doubleBarbell_edgeLowerBound N alpha, doubleBarbell_symmetric N alpha,
    doubleBarbell_edgeSupported N alpha, doubleBarbell_nondecreasing N alpha halpha0.le,
    fun t ht => doubleBarbell_growth hN12 ht halpha0.le,
    0, ((N / 2 : ℕ) : ZMod N), fun T hT => ?_⟩
  rw [not_mergesBy_iff]
  have hN_alpha : (192 / (1 - alpha)) ^ (1 / alpha) ≤ (N : ℝ) := by
    have hceil : (192 / (1 - alpha)) ^ (1 / alpha) ≤
        (Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) + 1 ≤ N := by
      have hmaxle : sharpThresholdN alpha ≤ N := hN
      unfold sharpThresholdN at hmaxle
      omega
    have hleR : (Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) ≤ N)
    exact le_trans hceil hleR
  have hT₀ : (T : ℝ) < b₀ * (N : ℝ) ^ (2 / (1 - alpha)) := hT
  obtain ⟨hd1, hd2⟩ := doubleBarbell_delta_lt_quarter hN192 halpha0 halpha1 hb₀
    hb_le hN_alpha hT₀
  set delta₁ : ℝ := (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
      ((1 + ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
        ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) +
        (2 / ((N / 4 - 1 : ℕ) : ℝ)) * (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha)))
  set delta₂ : ℝ := (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
      ((1 + ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
        ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) +
        (2 / ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ)) *
          (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha)))
  set delta : ℝ := max delta₁ delta₂
  have hdelta : delta < 1 / 4 := max_lt hd1 hd2
  have h0 : ∑ u, lawAt (doubleBarbell N alpha) T 0 u * barbellPot N u ≤ delta := by
    have hpot := lawAt_doubleBarbell_pot_le hN12 alpha 0 T
    rw [barbellPot_origin hN12, zero_add] at hpot
    have hocc := doubleBarbell_boundary_occupation_le hN12 halpha0 halpha1 0 T
    have hsum_eq : ∑ t ∈ Finset.range T,
          (lawAt (doubleBarbell N alpha) t 0 0 +
            lawAt (doubleBarbell N alpha) t 0 ((N / 4 - 1 : ℕ) : ZMod N)) /
            (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight (t + 1) alpha + 1)) =
        (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
          ∑ t ∈ Finset.range T,
            (lawAt (doubleBarbell N alpha) t 0 0 +
              lawAt (doubleBarbell N alpha) t 0 ((N / 4 - 1 : ℕ) : ZMod N)) /
              (heavyWeight (t + 1) alpha + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp
    rw [hsum_eq] at hpot
    have hle1 : ∑ u, lawAt (doubleBarbell N alpha) T 0 u * barbellPot N u ≤ delta₁ :=
      le_trans hpot (mul_le_mul_of_nonneg_left hocc (by positivity))
    exact le_trans hle1 (le_max_left _ _)
  have h1 : 1 - delta ≤
      ∑ u, lawAt (doubleBarbell N alpha) T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u := by
    have hge := lawAt_doubleBarbell_antipode_pot_ge hN24 halpha0 halpha1 T
    have hle : delta₂ ≤ delta := le_max_right _ _
    linarith
  exact tvDist_gt_quarter_of_pot hN12 (doubleBarbell N alpha) T delta hdelta h0 h1

/-- Rescale every conductance in a family by a scalar `a`. -/
@[expose] def scaleCond {N : ℕ} (a : ℝ) (c : CondFamily N) : CondFamily N :=
  fun t x y => a * c t x y

theorem mass_scaleCond {N : ℕ} [NeZero N] (a : ℝ) (c : CondFamily N) (t : ℕ)
    (x : ZMod N) : mass (scaleCond a c) t x = a * mass c t x := by
  unfold mass scaleCond
  rw [Finset.mul_sum]

theorem lazyKernel_scaleCond {N : ℕ} [NeZero N] {a : ℝ} (ha : a ≠ 0)
    (c : CondFamily N) (t : ℕ) (x y : ZMod N) :
    lazyKernel (scaleCond a c) t x y = lazyKernel c t x y := by
  unfold lazyKernel
  rw [mass_scaleCond a c t x]
  have hval : scaleCond a c t x y = a * c t x y := rfl
  rw [hval]
  congr 1
  field_simp [ha]

theorem lawAt_scaleCond {N : ℕ} [NeZero N] {a : ℝ} (ha : a ≠ 0) (c : CondFamily N) :
    lawAt (scaleCond a c) = lawAt c := by
  have hfun : (fun s : ℕ => lazyKernel (scaleCond a c) (s + 1)) =
      (fun s : ℕ => lazyKernel c (s + 1)) := by
    funext s u v
    exact lazyKernel_scaleCond ha c (s + 1) u v
  unfold lawAt
  rw [hfun]

theorem mergesBy_scaleCond {N : ℕ} [NeZero N] {a : ℝ} (ha : a ≠ 0) (c : CondFamily N)
    (t : ℕ) (x y : ZMod N) (eta : ℝ) :
    MergesBy (scaleCond a c) t x y eta ↔ MergesBy c t x y eta := by
  unfold MergesBy
  rw [lawAt_scaleCond ha c]

/-- **Paper-faithful normalization corollary.** Under the paper's edge floor `c_t ≥ 1`
with `φ(t) = 2t^α` (the `c ↦ 2c` rescaling of `question_2_4_sharp_asymptotic`),
the same asymptotic lower bound holds with explicit `N_0(α)` and `b_0(α)`, and the
lazy laws and merging event are unchanged by the scaling. -/
theorem question_2_4_sharp_paper_normalization (alpha : ℝ) (halpha0 : 0 < alpha)
    (halpha1 : alpha < 1) :
    0 < sharpConstantB alpha ∧
      ∀ (N : ℕ) [NeZero N], sharpThresholdN alpha ≤ N →
        ∃ c : CondFamily N,
          Nonnegative c ∧ EdgeLowerBound c 1 ∧ Symmetric c ∧
            EdgeSupported c ∧ Nondecreasing c ∧
            (∀ t : ℕ, 1 ≤ t → (∀ x, mass c t x ≤ 2 * (t : ℝ) ^ alpha) ∧
              ∃ x, mass c t x = 2 * (t : ℝ) ^ alpha) ∧
            ∃ x y : ZMod N, ∀ t : ℕ,
              (t : ℝ) < sharpConstantB alpha * (N : ℝ) ^ (2 / (1 - alpha)) →
                ¬ MergesBy c t x y (1 / 4) := by
  obtain ⟨hb, hmain⟩ := question_2_4_sharp_asymptotic alpha halpha0 halpha1
  refine ⟨hb, fun N _ hN => ?_⟩
  obtain ⟨c, hnn, hlow, hsym, hsupp, hnd, hgr, x, y, hsep⟩ := hmain N hN
  refine ⟨scaleCond (2 : ℝ) c, ?_, ?_, ?_, ?_, ?_, ?_, x, y, fun t hT hmerge => ?_⟩
  · intro t u v
    exact mul_nonneg (by norm_num) (hnn t u v)
  · intro t u v hadj
    have hle := hlow t u v hadj
    dsimp [scaleCond]
    linarith
  · intro t u v
    dsimp [scaleCond]
    rw [hsym t u v]
  · intro t u v hne
    apply hsupp t u v
    intro hzero
    apply hne
    dsimp [scaleCond]
    rw [hzero, mul_zero]
  · intro t u v
    dsimp [scaleCond]
    exact mul_le_mul_of_nonneg_left (hnd t u v) (by norm_num)
  · intro t ht
    obtain ⟨hle, heq⟩ := hgr t ht
    constructor
    · intro u
      rw [mass_scaleCond (2 : ℝ) c t u]
      have := hle u
      linarith
    · obtain ⟨u, hu⟩ := heq
      refine ⟨u, ?_⟩
      rw [mass_scaleCond (2 : ℝ) c t u, hu]
  · exact hsep t hT ((mergesBy_scaleCond (by norm_num : (2 : ℝ) ≠ 0) c t x y (1 / 4)).mp hmerge)

end CycleMergingSharpness.P25_EJP1456

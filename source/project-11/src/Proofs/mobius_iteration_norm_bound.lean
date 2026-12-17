import Proofs.height_transformation_bounds
import Proofs.height_one_valuation_bound
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds

section

noncomputable section

namespace multivariate_polynomial_homogeneous.weil_height_bounds_2

open NumberField Module

section Complex

private theorem norm_of_mobius_formula (z : ℂ) : ‖harmonic_mean_like z‖ = 4 * ‖z‖ / ‖1 + z‖ ^ 2 := by
  simp [harmonic_mean_like]

private theorem mobius_norm_bound_large {z : ℂ} (hz : 2 ≤ ‖z‖) : ‖harmonic_mean_like z‖ * ‖z‖ ≤ 16 := by
  have h : ‖z‖ ≤ ‖1 + z‖ + 1 := by simpa using norm_sub_le (1 + z) 1
  rw [norm_of_mobius_formula, div_mul_eq_mul_div, div_le_iff₀ (by nlinarith)]
  nlinarith

private theorem mobius_norm_bound_small {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖harmonic_mean_like z‖ ≤ 16 * ‖z‖ := by
  have h : 1 ≤ ‖1 + z‖ + ‖z‖ := by simpa using norm_sub_le (1 + z) z
  rw [norm_of_mobius_formula, div_le_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg (norm_nonneg z) (mul_nonneg (by linarith : 0 ≤ 2 * ‖1 + z‖ - 1)
    (by linarith : 0 ≤ 2 * ‖1 + z‖ + 1))]

private theorem iterate_norm_growth_bound_weil_height_bounds {d : ℕ} {z : ℂ} (hz : 2 * 16 ^ d < ‖z‖) :
    ∀ m < d, ‖harmonic_mean_like^[m + 1] z‖ * ‖z‖ ≤ 16 ^ (m + 1) := by
  have pow_k_eq_16 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero => intro _; simpa using mobius_norm_bound_large (by linarith)
  | succ m ih =>
    intro hm
    have decay_bounds := ih (by omega)
    have house_pow_le_pow_house : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hm
    have h_j_bound_2 : ‖harmonic_mean_like^[m + 1] z‖ ≤ 1 / 2 := by
      by_contra! hc
      nlinarith
    rw [Function.iterate_succ_apply']
    calc ‖harmonic_mean_like (harmonic_mean_like^[m + 1] z)‖ * ‖z‖ ≤ 16 * ‖harmonic_mean_like^[m + 1] z‖ * ‖z‖ := by
          gcongr; exact mobius_norm_bound_small h_j_bound_2
      _ ≤ 16 * 16 ^ (m + 1) := by rw [mul_assoc]; gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

private theorem iterate_norm_decay_bound {d i j : ℕ} {z : ℂ} (hij : i < j) (h_j_def : j ≤ i + d)
    (hi : 2 * 16 ^ d < ‖harmonic_mean_like^[i] z‖) : ‖harmonic_mean_like^[j] z‖ ≤ 2 * 16 ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + i := ⟨j - i - 1, by omega⟩
  rw [Function.iterate_add_apply]
  have hb := iterate_norm_growth_bound_weil_height_bounds hi m (by omega)
  have house_pow_le_pow_house : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
  have pow_k_eq_16 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  by_contra! hc
  nlinarith

end Complex

private theorem power_sixteen_exp_bound (d : ℕ) :
    (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (16 : ℝ) ≤ Real.exp 1 ^ 3 :=
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  calc (2 : ℝ) * 16 ^ d ≤ Real.exp 1 * (Real.exp 1 ^ 3) ^ d := by
        gcongr; linarith
    _ = Real.exp (3 * d + 1) := by
        rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf

private theorem mobius_semiconjugate_ring_hom {K L : Type} [Field K] [Field L] (φ : K →+* L) :
    Function.Semiconj φ harmonic_mean_like harmonic_mean_like := fun X => by
  simp [harmonic_mean_like, map_ofNat]

section Field

variable {F : Type} [Field F]

private theorem place_of_iterate_equals_norm_embedding (w : InfinitePlace F) (k : ℕ) (x : F) :
    w (harmonic_mean_like^[k] x) = ‖harmonic_mean_like^[k] (w.embedding x)‖ := by
  rw [← InfinitePlace.norm_embedding_eq, (mobius_semiconjugate_ring_hom w.embedding).iterate_right k x]

variable [NumberField F]

private theorem height_ge_five_implies_nontrivial {X : F} (h : 5 ≤ diophantine_approximation_height_bounds.ht X) :
    X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> unfold diophantine_approximation_height_bounds.ht at h <;>
    norm_num [Height.logHeight₁_neg] at h

private theorem card_infinite_places_bound_weil_height_bounds : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

private theorem exists_bounded_iterate (x : F) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    w (harmonic_mean_like^[k] x) ≤ 2 * 16 ^ finrank ℚ F := by
  by_contra! h
  choose g hg using fun k : Fin (finrank ℚ F + 1) => h k (Nat.lt_succ_iff.mp k.isLt)
  obtain ⟨i, j, kernel_nonzero, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    simpa using Nat.lt_succ_of_le (card_infinite_places_bound_weil_height_bounds (F := F)))
  wlog hij : i < j generalizing i j
  · exact this j i kernel_nonzero.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij) kernel_nonzero.symm)
  have hi := hg i
  have hj := hg j
  rw [place_of_iterate_equals_norm_embedding] at hi hj
  rw [← heq] at hj
  exact (iterate_norm_decay_bound (Fin.lt_def.mp hij) (by omega) hi).not_gt hj

private theorem iterate_height_bounds (x : F) (hx : 5 ≤ diophantine_approximation_height_bounds.ht x) (k : ℕ) :
    diophantine_approximation_height_bounds.ht x ≤ diophantine_approximation_height_bounds.ht (harmonic_mean_like^[k] x) ∧
      diophantine_approximation_height_bounds.ht (harmonic_mean_like^[k] x) + 5 ≤ 2 ^ k * (diophantine_approximation_height_bounds.ht x + 5) ∧
      diophantine_approximation_height_bounds.ht x - diophantine_approximation_height_bounds.normalized_varying_places_height x - 7 * k ≤
        diophantine_approximation_height_bounds.ht (harmonic_mean_like^[k] x) - diophantine_approximation_height_bounds.normalized_varying_places_height (harmonic_mean_like^[k] x) := by
  induction k with
  | zero =>
    dsimp only [Function.iterate_zero, id]
    rw [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨hle, bound_monotone_exponent, sieve_nonzero_cond⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := height_ge_five_implies_nontrivial (hx.trans hle)
    have hH := height_transformation_bounds _ hm1
    have hN := height_bound_for_transformed_element _ h0 h1 hm1
    rw [Function.iterate_succ_apply', pow_succ, Nat.cast_succ]
    refine ⟨by linarith [hH.1], by linarith [hH.2], by linarith [hH.1]⟩

end Field

private theorem height_difference_inequality {d k : ℕ} (hk : k ≤ d) {δ h n H N : ℝ} (h_delta_nonneg : 0 ≤ δ)
    (hh : 5 ≤ h) (hn : n ≤ (1 - δ) * h) (hH : H + 5 ≤ 2 ^ k * (h + 5))
    (sieve_nonzero_cond : h - n - 7 * k ≤ H - N) : δ / 2 ^ (d + 2) * H - (7 * d + 5) ≤ H - N := by
  have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
  have two_pow_k_bound : (2 : ℝ) ^ k ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hk
  have h_diff_on_ball : H ≤ 2 ^ d * (h + 5) := by
    nlinarith [mul_le_mul_of_nonneg_right two_pow_k_bound (by linarith : (0 : ℝ) ≤ h + 5)]
  have hc : δ / 2 ^ (d + 2) * H ≤ δ * (h + 5) / 4 :=
    calc _ ≤ δ / 2 ^ (d + 2) * (2 ^ d * (h + 5)) := by gcongr
      _ = δ * (h + 5) / 4 := by rw [pow_add]; field_simp; ring
  nlinarith [mul_nonneg h_delta_nonneg (by linarith : 0 ≤ h)]

theorem exists_good_element_weil_height_bounds {F : Type} [Field F] [NumberField F] (x : F) (δ : ℝ)
    (h_delta_nonneg : 0 ≤ δ) (h_delta_le_one : δ ≤ 1) (delta_bound_hypothesis : diophantine_approximation_height_bounds.normalized_varying_places_height x ≤ (1 - δ) * diophantine_approximation_height_bounds.ht x)
    (hx : 5 ≤ diophantine_approximation_height_bounds.ht x) :
    ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
      diophantine_approximation_height_bounds.ht x ≤ diophantine_approximation_height_bounds.ht X ∧
      δ / 2 ^ (finrank ℚ F + 2) * diophantine_approximation_height_bounds.ht X - (7 * finrank ℚ F + 5) ≤
        diophantine_approximation_height_bounds.ht X - diophantine_approximation_height_bounds.normalized_varying_places_height X := by
  obtain ⟨k, hk, hw⟩ := exists_bounded_iterate x
  obtain ⟨hle, bound_monotone_exponent, sieve_nonzero_cond⟩ := iterate_height_bounds x hx k
  obtain ⟨h0, h1, -⟩ := height_ge_five_implies_nontrivial (hx.trans hle)
  exact ⟨harmonic_mean_like^[k] x, h0, h1, fun w => (hw w).trans (power_sixteen_exp_bound _), hle,
    height_difference_inequality hk h_delta_nonneg hx delta_bound_hypothesis bound_monotone_exponent sieve_nonzero_cond⟩

end multivariate_polynomial_homogeneous.weil_height_bounds_2

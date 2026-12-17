module
public import Proofs.formal_group_weierstrass

public section

namespace valuation_height_bounds_4

open PowerSeries

variable {A : Type} [CommRing A]

private noncomputable def weierstrass_formal_cubic (W : WeierstrassCurve A) (t w : A⟦X⟧) : A⟦X⟧ :=
  t ^ 3 + C W.a₁ * t * w + C W.a₂ * t ^ 2 * w + C W.a₃ * w ^ 2 + C W.a₄ * t * w ^ 2 +
    C W.a₆ * w ^ 3

private lemma weierstrass_formal_cubic_zero_constant (W : WeierstrassCurve A) {t w : A⟦X⟧}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) :
    constantCoeff (weierstrass_formal_cubic W t w) = 0 := by
  simp [weierstrass_formal_cubic, ht, hw]

private lemma weierstrass_formal_cubic_lipschitz (W : WeierstrassCurve A) {t w w' : A⟦X⟧} {n : ℕ}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (h : X ^ n ∣ w - w') : X ^ (n + 1) ∣ weierstrass_formal_cubic W t w - weierstrass_formal_cubic W t w' := by
  have hg : X ∣ C W.a₁ * t + C W.a₂ * t ^ 2 + C W.a₃ * (w + w') + C W.a₄ * t * (w + w') +
      C W.a₆ * (w ^ 2 + w * w' + w' ^ 2) := by
    rw [X_dvd_iff]
    simp [ht, hw, hw']
  have he : weierstrass_formal_cubic W t w - weierstrass_formal_cubic W t w' = (w - w') * (C W.a₁ * t + C W.a₂ * t ^ 2 +
      C W.a₃ * (w + w') + C W.a₄ * t * (w + w') + C W.a₆ * (w ^ 2 + w * w' + w' ^ 2)) := by
    simp only [weierstrass_formal_cubic]
    ring
  rw [he, pow_succ]
  exact mul_dvd_mul h hg

private lemma power_series_divisible_by_all_powers_of_X_is_zero {φ : A⟦X⟧} (h : ∀ n : ℕ, X ^ n ∣ φ) : φ = 0 := by
  ext m
  rw [map_zero]
  exact (X_pow_dvd_iff.mp (h (m + 1))) m (Nat.lt_succ_self m)

private lemma iterate_cubic_zero_constant (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) : constantCoeff ((weierstrass_formal_cubic W t)^[k] 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact weierstrass_formal_cubic_zero_constant W ht ih

private lemma iterate_cubic_consecutive_difference_divisibility (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) :
    X ^ k ∣ (weierstrass_formal_cubic W t)^[k + 1] 0 - (weierstrass_formal_cubic W t)^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := weierstrass_formal_cubic_lipschitz W ht (iterate_cubic_zero_constant W ht (k + 1))
      (iterate_cubic_zero_constant W ht k) ih
    simpa only [Function.iterate_succ_apply'] using h

private lemma iterate_cubic_tail_divisibility (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) {k m : ℕ} (final_assembly_result : k ≤ m) :
    X ^ k ∣ (weierstrass_formal_cubic W t)^[m] 0 - (weierstrass_formal_cubic W t)^[k] 0 := by
  induction m, final_assembly_result using Nat.le_induction with
  | base => simp
  | succ m final_assembly_result ih =>
    have hs : (weierstrass_formal_cubic W t)^[m + 1] 0 - (weierstrass_formal_cubic W t)^[k] 0 =
        ((weierstrass_formal_cubic W t)^[m + 1] 0 - (weierstrass_formal_cubic W t)^[m] 0) +
          ((weierstrass_formal_cubic W t)^[m] 0 - (weierstrass_formal_cubic W t)^[k] 0) := by ring
    rw [hs]
    exact dvd_add ((pow_dvd_pow X final_assembly_result).trans (iterate_cubic_consecutive_difference_divisibility W ht m)) ih

private noncomputable def formal_logarithm_coefficient_sequence (W : WeierstrassCurve A) (t : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n => coeff n ((weierstrass_formal_cubic W t)^[n + 1] 0)

private lemma formal_log_approximates_iterates (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) :
    X ^ k ∣ formal_logarithm_coefficient_sequence W t - (weierstrass_formal_cubic W t)^[k] 0 := by
  rw [X_pow_dvd_iff]
  intro m hm
  have h := X_pow_dvd_iff.mp (iterate_cubic_tail_divisibility W ht (Nat.succ_le_of_lt hm)) m
    (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at h
  rw [map_sub, formal_logarithm_coefficient_sequence, coeff_mk, ← h, sub_self]

private lemma formal_log_zero_constant (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) : constantCoeff (formal_logarithm_coefficient_sequence W t) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, formal_logarithm_coefficient_sequence, coeff_mk,
    coeff_zero_eq_constantCoeff_apply]
  exact iterate_cubic_zero_constant W ht 1

private lemma formal_log_is_fixed_point (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) : weierstrass_formal_cubic W t (formal_logarithm_coefficient_sequence W t) = formal_logarithm_coefficient_sequence W t := by
  rw [← sub_eq_zero]
  refine power_series_divisible_by_all_powers_of_X_is_zero fun n => ?_
  have h₁ := weierstrass_formal_cubic_lipschitz W ht (formal_log_zero_constant W ht)
    (iterate_cubic_zero_constant W ht n) (formal_log_approximates_iterates W ht n)
  have h₂ := formal_log_approximates_iterates W ht (n + 1)
  rw [Function.iterate_succ_apply'] at h₂
  have hs : weierstrass_formal_cubic W t (formal_logarithm_coefficient_sequence W t) - formal_logarithm_coefficient_sequence W t =
      (weierstrass_formal_cubic W t (formal_logarithm_coefficient_sequence W t) - weierstrass_formal_cubic W t ((weierstrass_formal_cubic W t)^[n] 0)) -
        (formal_logarithm_coefficient_sequence W t - weierstrass_formal_cubic W t ((weierstrass_formal_cubic W t)^[n] 0)) := by ring
  rw [hs]
  exact (pow_dvd_pow X (Nat.le_succ n)).trans (dvd_sub h₁ h₂)

private lemma formal_log_unique_fixed_point (W : WeierstrassCurve A) {t w w' : A⟦X⟧}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (hf : w = weierstrass_formal_cubic W t w) (hf' : w' = weierstrass_formal_cubic W t w') : w = w' := by
  rw [← sub_eq_zero]
  refine power_series_divisible_by_all_powers_of_X_is_zero fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have h := weierstrass_formal_cubic_lipschitz W ht hw hw' ih
    rwa [← hf, ← hf'] at h

theorem formal_group_existence_uniqueness_2 : formal_group_existence_uniqueness := by
  intro A _ W t ht
  refine ⟨formal_logarithm_coefficient_sequence W t, ⟨ht, formal_log_zero_constant W ht,
    (formal_log_is_fixed_point W ht).symm⟩, ?_⟩
  rintro w ⟨-, hw, hf⟩
  exact formal_log_unique_fixed_point W ht hw (formal_log_zero_constant W ht) hf
    (formal_log_is_fixed_point W ht).symm

end valuation_height_bounds_4

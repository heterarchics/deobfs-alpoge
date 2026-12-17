import Mathlib
import Proofs.theta_series_modular_2
set_option autoImplicit false

namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

theorem determinant_identity_from_hypothesis_symmetric_matrix_foundation_2 : determinant_identity_from_hypothesis_symmetric_matrix_foundation_3 := by
  intro hA2 g M 𝒯 hL
  obtain ⟨hstab, -, -, kernel_nonzero, -⟩ := hA2 g M 𝒯 hL
  obtain ⟨hM, -, _, _, _, -, -, -, -, -, hB⟩ := hL
  refine ⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (extended_index_type_sieve_bilinear_intersection_axioms g M)),
    Nat.mul_pos (by positivity) Fintype.card_pos, ?_⟩
  intro γ hγ τ hτ i
  obtain ⟨s', place_pos, hs'⟩ := (hstab γ).1 hγ τ hτ
  obtain ⟨π, ζ, hζ, -, hmono⟩ := hB.mono γ
  obtain ⟨s, hs, hπ⟩ := hmono τ hτ
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (kernel_nonzero τ hτ)
  have step : ∀ j, rational_theta_series M τ (π j) ^ (8 * M ^ 2) = (s / s') ^ (8 * M ^ 2) * rational_theta_series M τ j ^ (8 * M ^ 2) := by
    intro j
    have h1 := hπ j
    rw [hs'] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 : rational_theta_series M τ (π j) = s / s' * ζ j * rational_theta_series M τ j := by
      field_simp
      linear_combination h1
    rw [h2, mul_pow, mul_pow, hζ j, mul_one]
  have iter : ∀ k : ℕ, rational_theta_series M τ ((π ^ k) i₀) ^ (8 * M ^ 2) =
      ((s / s') ^ (8 * M ^ 2)) ^ k * rational_theta_series M τ i₀ ^ (8 * M ^ 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, step, ih]; ring
  have hr : ((s / s') ^ (8 * M ^ 2)) ^ Fintype.card (Equiv.Perm (extended_index_type_sieve_bilinear_intersection_axioms g M)) = 1 := by
    have h := iter (Fintype.card (Equiv.Perm (extended_index_type_sieve_bilinear_intersection_axioms g M)))
    rw [pow_card_eq_one, Equiv.Perm.one_apply] at h
    exact mul_right_cancel₀ (pow_ne_zero _ hi₀) (h.symm.trans (one_mul _).symm)
  have hss : s ^ (8 * M ^ 2 * Fintype.card (Equiv.Perm (extended_index_type_sieve_bilinear_intersection_axioms g M))) =
      s' ^ (8 * M ^ 2 * Fintype.card (Equiv.Perm (extended_index_type_sieve_bilinear_intersection_axioms g M))) := by
    rw [← pow_mul, div_pow] at hr
    exact (div_eq_one_iff_eq (pow_ne_zero _ place_pos)).1 hr
  have det_bound_divisibility : s' ^ (2 * (8 * M ^ 2 * Fintype.card (Equiv.Perm (extended_index_type_sieve_bilinear_intersection_axioms g M)))) =
      (den γ.1 τ).det ^ (8 * M ^ 2 * Fintype.card (Equiv.Perm (extended_index_type_sieve_bilinear_intersection_axioms g M))) := by
    calc s' ^ (2 * (8 * M ^ 2 * Fintype.card (Equiv.Perm (extended_index_type_sieve_bilinear_intersection_axioms g M))))
        = (s ^ (8 * M ^ 2 * Fintype.card (Equiv.Perm (extended_index_type_sieve_bilinear_intersection_axioms g M)))) ^ 2 := by
          rw [hss, ← pow_mul, mul_comm]
      _ = (s ^ (16 * M ^ 2)) ^ Fintype.card (Equiv.Perm (extended_index_type_sieve_bilinear_intersection_axioms g M)) := by
          rw [← pow_mul, ← pow_mul]; ring_nf
      _ = _ := by rw [hs, ← pow_mul]
  rw [hs']
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_pow, det_bound_divisibility]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses

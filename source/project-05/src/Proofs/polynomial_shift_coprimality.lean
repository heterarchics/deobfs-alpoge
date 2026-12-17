module
public import Proofs.computable_height_bound_params
public import Proofs.separable_shifted_resultants

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial bounded_height_framework.squarefree_value_density_3

namespace separable_discriminant_shift

theorem aeval_comp_shift_eq_shift_aeval (f : ℤ[X]) (c : ℚ) (z : ℂ) :
    aeval z ((f.map (Int.castRingHom ℚ)).comp (X + C c)) = aeval (z + (c : ℂ)) f := by
  rw [aeval_comp]
  have e : f.map (Int.castRingHom ℚ) = f.map (algebraMap ℤ ℚ) := rfl
  rw [e, aeval_map_algebraMap]
  simp

theorem coprime_shifted_polynomials_polynomial_shift_coprimality (hR : root_norm_le_coeff_bound) {f : ℤ[X]} {H : ℕ} (hf : f ≠ 0)
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) {s t : ℤ} (hst : ((2 * H + 2 : ℕ) : ℤ) < |s - t|) :
    IsCoprime ((f.map (Int.castRingHom ℚ)).comp (X + C (s : ℚ)))
      ((f.map (Int.castRingHom ℚ)).comp (X + C (t : ℚ))) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra h
  push Not at h
  rw [aeval_comp_shift_eq_shift_aeval, aeval_comp_shift_eq_shift_aeval] at h
  have hs := hR f H hf hH _ h.1
  have ht := hR f H hf hH _ h.2
  have e : (z + (((s : ℚ)) : ℂ)) - (z + (((t : ℚ)) : ℂ)) = ((s - t : ℤ) : ℂ) := by push_cast; ring
  have hle : ‖((s - t : ℤ) : ℂ)‖ ≤ 2 * (H : ℝ) + 2 := by
    rw [← e]
    calc _ ≤ ‖z + (((s : ℚ)) : ℂ)‖ + ‖z + (((t : ℚ)) : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [Complex.norm_intCast] at hle
  have hst' : (2 * (H : ℝ) + 2) < |((s - t : ℤ) : ℝ)| := by exact_mod_cast hst
  linarith

end separable_discriminant_shift

theorem holds_computable_height_bound_parameters (hR : root_norm_le_coeff_bound) : separable_discriminant_shift := by
  intro f H hf hH S hS
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  rw [root_separation_coprimality.integer_resultant_map_to_rat]
  exact separable_prod' (fun s hs t ht kernel_nonzero => separable_discriminant_shift.coprime_shifted_polynomials_polynomial_shift_coprimality hR rational_in_zmultiples_implies_zero hH (hS s hs t ht kernel_nonzero))
    (fun s _ => root_separation_coprimality.separable_translation_invariant hf _)

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

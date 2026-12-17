module
public import Proofs.gaussian_theta_kernel_transfer
import Proofs.gauss_summability_theta_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MeasureTheory Matrix

private def affine_map_from_matrix {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (scaled_rational_vector_pair : (Fin g → ℝ) × (Fin g → ℝ)) : Fin g → ℂ :=
  (fun j => (scaled_rational_vector_pair.1 j : ℂ)) + τ *ᵥ fun j => (scaled_rational_vector_pair.2 j : ℂ)

private theorem affine_map_continuous {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (affine_map_from_matrix τ) := by
  unfold affine_map_from_matrix
  refine (continuous_pi fun j => Complex.continuous_ofReal.comp
    ((continuous_apply j).comp continuous_fst)).add
    (continuous_const.matrix_mulVec (continuous_pi fun j => Complex.continuous_ofReal.comp
      ((continuous_apply j).comp continuous_snd)))

private theorem affine_map_image_covers_box {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) :
    shifted_box_set τ r ⊆ affine_map_from_matrix τ ''
      (Set.Icc (0 : Fin g → ℝ) (fun _ => r) ×ˢ Set.Icc (0 : Fin g → ℝ) (fun _ => r)) := by
  rintro z ⟨p, q, hpq, rfl⟩
  refine ⟨(p, q), ⟨⟨fun j => (hpq j).1.1, fun j => (hpq j).1.2.le⟩,
    ⟨fun j => (hpq j).2.1, fun j => (hpq j).2.2.le⟩⟩, rfl⟩

theorem shifted_box_has_finite_measure : finite_measure_condition := by
  intro g τ r hτ
  refine ⟨gaussian_integral_analysis.set_is_measurable_gaussian_integral_analysis hτ r, ?_⟩
  have hK : IsCompact (affine_map_from_matrix τ ''
      (Set.Icc (0 : Fin g → ℝ) (fun _ => r) ×ˢ Set.Icc (0 : Fin g → ℝ) (fun _ => r))) :=
    (isCompact_Icc.prod isCompact_Icc).image (affine_map_continuous τ)
  exact (measure_mono (affine_map_image_covers_box τ r)).trans_lt hK.measure_lt_top

end bounded_height_framework.gaussian_theta_transformations

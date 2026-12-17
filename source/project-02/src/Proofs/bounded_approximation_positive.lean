import Proofs.minkowski_lattice_existence

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module NumberField.mixedEmbedding

private lemma approximation_constant_positive (F : Type) [Field F] [NumberField F] : 0 < approximation_constant F := by
  unfold approximation_constant
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

theorem bounded_approximation_secondary_result : bounded_approximation_property_algebraic_number_theory_minkowski := by
  intro F _ _ I N hI hN hnorm
  set μ := approximation_constant F
  have hμ : 0 < μ := approximation_constant_positive F
  obtain ⟨u, hu, h_approx_bound_7⟩ := main_result_approximation_property F I N hI hN hnorm
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
  refine ⟨u, hu, fun w => ?_⟩
  have hx : normAtPlace w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w)) = 2 * μ * N w :=
    normAtPlace_mixedSpaceOfRealSpace (by have := hN w; positivity)
  have hu' : normAtPlace w (mixedEmbedding F u) = w u := normAtPlace_apply w u
  have h1 := normAtPlace_add_le w
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u) (mixedEmbedding F u)
  have h2 := normAtPlace_add_le w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
    (-(mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u))
  rw [sub_add_cancel, hx, hu'] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hx, normAtPlace_neg, hu'] at h2
  have := h_approx_bound_7 w
  constructor <;> linarith

end bounded_height_framework.algebraic_number_theory_minkowski

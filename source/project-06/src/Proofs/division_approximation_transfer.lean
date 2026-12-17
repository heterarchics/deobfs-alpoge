import Proofs.minkowski_lattice_existence

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module

theorem division_approximation_from_opaque : division_approximation_property_algebraic_number_theory_minkowski := by
  intro F _ _ a u hu
  have hu' : (u : F) ≠ 0 := by exact_mod_cast hu
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (u : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, w (u : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, boolean_component_weight, h_approx_bound_5⟩ := main_result_approximation_property F I (fun w => w (u : F)) hI0 hN hnorm (mixedEmbedding F (a : F))
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp boolean_component_weight
  refine ⟨c, fun w => ?_⟩
  have h := h_approx_bound_5 w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  simpa [Algebra.smul_def] using h

end bounded_height_framework.algebraic_number_theory_minkowski

module

public import Proofs.weighted_sum_construction_2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : main_structure_spectral_character_approximation L}

def u₀ (F : E.filtration_data_diophantine_approximation_main_10) : E.w.W.M.F :=
  E.product_construction_diophantine_approximation_main_10 (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j)

def def_field_element_decay_and_sum_identities (F : E.filtration_data_diophantine_approximation_main_10) : E.w.W.M.F := (E.A)⁻¹ • weighted_sum_of_corrected_maps F

theorem u_expansion (F : E.filtration_data_diophantine_approximation_main_10) : F.u = E.A • u₀ F := rfl

theorem main_structure_A_nonzero (E : main_structure_spectral_character_approximation L) : E.A ≠ 0 := by
  have hb : 0 < E.g.β := E.g.beta_pos_x
  have one_point_weighted_sum_probabilistic_independence_bounds : (0 : ℝ) < E.Z := by linarith [E.lower_bound_z]
  intro h
  have h' := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  simp only [main_structure_spectral_character_approximation.A, NNReal.coe_zero, Real.coe_toNNReal _ (mul_pos hb one_point_weighted_sum_probabilistic_independence_bounds).le] at h'
  exact (mul_pos hb one_point_weighted_sum_probabilistic_independence_bounds).ne' h'

theorem A_times_sum_identity (F : E.filtration_data_diophantine_approximation_main_10) : E.A • (u₀ F ⊞₂ def_field_element_decay_and_sum_identities F) = F.u ⊞₂ weighted_sum_of_corrected_maps F := by
  rw [normed_smul_metric_space.smul_dist_add, def_field_element_decay_and_sum_identities, smul_smul, mul_inv_cancel₀ (main_structure_A_nonzero E), one_smul, u_expansion]

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities

end

module
public import Proofs.vojta_integral_functional
public import Proofs.matrix_map_height_identities
public import Proofs.energy_quadratic_form_bounds
public import Proofs.step_projection_volume
public import Proofs.bounded_step_function_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant
namespace unipotent_transfer
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem unipotent_transfer_identity {k : ℕ} (E : h.matrix_family_structure k) {Q : ℕ} (hQ : 1 ≤ Q)
    (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) :
    h.conductor_sum (E.box_sum_over_finite_set ((Q : L), 1)) =
      ∑ j ∈ Finset.range (2 * E.is_real_vector), -h.normalized_degree ((E.box_sum_over_finite_set ((Q : L), 1)).step ((E.is_real_vector : ℝ) - j)) := by
  have hoff := energy_lower_bounds_and_inequality_chains.holds_for_positive_Q h E hg hQ
  have hI : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.box_sum_over_finite_set ((Q : L), 1)) E.is_real_vector := by
    rw [← E.tomatrix_step_function_data_structure.step_id_on_valid hoff]
    exact E.tomatrix_step_function_data_structure.bound_at_infinity hoff.1
  show -∫ a, h.normalized_degree ((E.box_sum_over_finite_set ((Q : L), 1)).step a) = _
  rw [hI.integral_equals_finite_sum (fun S => h.normalized_degree S) h.height_bot_submodule_zero h.height_top_submodule_zero, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_bij' (fun i _ => ((E.is_real_vector : ℤ) - i).toNat) (fun j _ => (E.is_real_vector : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have hz : ((((E.is_real_vector : ℤ) - i).toNat : ℤ) : ℝ) = (((E.is_real_vector : ℤ) - i : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have h2 : (E.is_real_vector : ℝ) - (((E.is_real_vector : ℤ) - i).toNat : ℝ) = (i : ℝ) := by
      push_cast at hz
      linarith
    rw [h2]

end unipotent_transfer
end additive_combinatorics_sieve.Field

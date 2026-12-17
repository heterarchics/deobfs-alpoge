import Mathlib
import Proofs.normalized_log_height
import Proofs.height_field_extension
import Proofs.hilbert_irreducibility_height_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_degree_product

open IntermediateField

noncomputable section

theorem algebraic_degree_product_bound (u v : ℂ) (hu : IsAlgebraic ℚ u) (boolean_component_weight : IsAlgebraic ℚ v) :
    elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (u * v) ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u + elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation v := by
  have hu' : IsIntegral ℚ u := isAlgebraic_iff_isIntegral.mp hu
  have hv' : IsIntegral ℚ v := isAlgebraic_iff_isIntegral.mp boolean_component_weight
  have h_weight_bound : ∀ x ∈ ({u, v} : Set ℂ), IsIntegral ℚ x := by
    intro x hx
    rcases hx with rfl | hx
    · exact hu'
    · rw [Set.mem_singleton_iff.mp hx]; exact hv'
  haveI : Finite ({u, v} : Set ℂ) := ((Set.finite_singleton v).insert u).to_subtype
  haveI : FiniteDimensional ℚ (adjoin ℚ ({u, v} : Set ℂ)) := finiteDimensional_adjoin h_weight_bound
  haveI : NumberField (adjoin ℚ ({u, v} : Set ℂ)) := {}
  let u' : adjoin ℚ ({u, v} : Set ℂ) := ⟨u, subset_adjoin ℚ _ (Set.mem_insert u _)⟩
  let v' : adjoin ℚ ({u, v} : Set ℂ) :=
    ⟨v, subset_adjoin ℚ _ (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
  have h1 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u = Height.logHeight₁ u' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    elliptic_torsion_conjecture.G.height_field_extension.log_height_one_embedding_formula (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) u'
  have h2 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation v = Height.logHeight₁ v' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    elliptic_torsion_conjecture.G.height_field_extension.log_height_one_embedding_formula (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) v'
  have h3 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (u * v) = Height.logHeight₁ (u' * v') /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    elliptic_torsion_conjecture.G.height_field_extension.log_height_one_embedding_formula (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) (u' * v')
  have hd : (0 : ℝ) < (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  rw [h1, h2, h3, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le u' v') hd.le

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_degree_product

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds

theorem algebraic_degree_subadditive : ideal_geometry_conjectures.height_diophantine_ideal_bounds.height_multiplicative_bound :=
  fun u v hu boolean_component_weight => ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_degree_product.algebraic_degree_product_bound u v hu boolean_component_weight

end ideal_geometry_conjectures.height_diophantine_ideal_bounds

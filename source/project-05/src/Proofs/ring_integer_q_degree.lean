module
public import Proofs.homogenized_polynomial_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open NumberField

theorem ring_of_integers_Q_properties_squarefree_value_density_3_3 : ring_of_integers_Q_properties_squarefree_value_density_3_2 := by
  refine ⟨?_, fun b hb h => hb ?_⟩
  · simp [bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system]
  · have h' : ((b : 𝓞 ℚ) : ℚ) = 0 := by rw [h]; rfl
    exact_mod_cast h'

end bounded_height_framework.squarefree_value_density_3

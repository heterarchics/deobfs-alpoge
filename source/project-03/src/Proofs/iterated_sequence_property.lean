module
public import Proofs.valuation_size_bounds_2
public import Proofs.factorial_growth_bound
public import Proofs.uniform_height_bound_6

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding

theorem iterated_sequence_property_linear_recurrence_and_polynomial_bounds {G : ℕ → ℕ} (h : height_bound_auxiliary G) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    bounded_relation_property_linear_recurrence_and_polynomial_bounds g d (iterated_99_composition^[15] G (g + d) : ℕ) := by
  rw [show 15 = 6 + 9 from rfl, Function.iterate_add_apply]
  exact divisibility_property_of_iterated_G (h.1.iterate_f_omega_is_fast_growing 9) (iterated_map_property_nine h combined_properties_bundle_proof) hg d

theorem exists_computable_ramsey_bound {G : ℕ → ℕ} (hG : Computable G) (h : height_bound_auxiliary G) :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ g d, 2 ≤ g → bounded_relation_property_linear_recurrence_and_polynomial_bounds g d (A g d) :=
  ⟨fun g d => iterated_99_composition^[15] G (g + d), (computable_k_iterate hG 15).comp Primrec.nat_add.to_comp,
    fun _ d hg => iterated_sequence_property_linear_recurrence_and_polynomial_bounds h hg d⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

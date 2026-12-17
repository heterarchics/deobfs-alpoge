import Proofs.witt_vector_valuation_bounds

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open polynomial_variable_generators

theorem field_membership_propagation_holds : field_membership_propagation := by
  intro s r φ F _ P z q ⟨hx, hu, he⟩ l
  rcases l with l | ⟨l, k⟩ | a | _ | ⟨j, f, i, k⟩ | ⟨j, f, i⟩
  · exact (hx l).1
  · exact (hx l).2 k
  · exact (hu a).1
  · exact (hu true).2
  · exact he (some j) f (Sum.inr (some (i, k)))
  · exact he (some j) f (Sum.inl (Sum.inr (none, i)))

end bounded_height_framework_2.witt_vector_valuation_filtration

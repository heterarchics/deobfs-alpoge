import Proofs.valuation_dichotomy_height
import Proofs.height_bound_transfer_2

set_option autoImplicit false
namespace derivation_frame_existence

theorem auxiliary_fraction_ring_property_holds : bounded_solvability_iteration := fun k E J _ _ _ _ _ _ p A _ τ κ _ a b hA h => by
  obtain ⟨q, z, M, X, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := surjection_and_height_transfer.from_avg k E J (Fin (p + 1)) A (one_2 τ) κ a b hA h
  have ne : ∀ i, (X i : E) ≠ 0 := fun i => by simpa using h1 i
  exact ⟨q, z, ⟨M, fun i => (X i : E) / X 0, div_self (ne 0), fun i => div_ne_zero (ne i) (ne 0), h2⟩, X, h3, h4, fun _ => rfl, fun W _ => h5 W, reduction_coordinate_height_dichotomy⟩

end derivation_frame_existence

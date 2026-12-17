import Proofs.lie_adjugation_intertwining_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix
open W (irreducibility_and_nonzero)
open almost_complex_lattice_automorphic.Lie (commutator_x)
def charpoly_transfer_property : Prop := T_valuation_property_template fun {n} L K _ I => ∀ w_exists, ∀ a ∈ I, ∀ h witness_lie, reduction_data_lie_adjugation_intertwining L I w_exists a h witness_lie → ∀ b ∈ w_exists, ∃ x ∈ is_rat_of L I a, ∀ (m : ℕ)
  (ρ : vec_2 n K →ₗ[K] sq_matrix m K), (∀ u v, ρ (commutator_x L K u v) = ρ u * ρ v - ρ v * ρ u) → (ρ b).charpoly = (ρ x).charpoly
def pairing_condition_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime] (ε : sq_matrix D.n (def_null_condition l)) w_exists, ∀ a ∈ LinearMap.range ε.mulVecLin, ∀ h witness_lie, ∀ y ∈ D.X,
  irreducibility_and_nonzero D → (¬ ∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure D.L D.y₀ g m)) → unit_coefficient_in_valuation_ring D ε → reduction_data_lie_adjugation_intertwining D.L (LinearMap.range ε.mulVecLin) w_exists a h witness_lie →
  p_adic_approximation_condition D y ε w_exists → Pair D.L (LinearMap.range ε.mulVecLin) a witness_lie
end almost_complex_lattice_automorphic.lie_adjugation_intertwining

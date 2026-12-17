import Proofs.nilpotent_exponential_lattice
import Proofs.galois_descent_valuation_6

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (OpSubgroupStructure is_clearable_by_scaling)
open uniform_diophantine_structural_data (germ_data_structure)

def commutator_conjugation_property : Prop := ∀ n₀ : ℕ, uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e c => ∀ (M N : ℕ) γ θ (ι : Type) (s : Finset ι) (P : ι → triplet_structure e)
  (a : ι → sq_matrix D.n (contraction_like_map p)), OpSubgroupStructure p M → (M * N * p) ^ c < s.card → θ ∈ transfer_structure_congruence D p → (∀ i ∈ s, normalized_ratio_power (P i) γ ∧ approximable_by_witness (P i) ((P i).mul_preservation θ) ∧
    a i ∈ transfer_structure_congruence D p ∧ (∀ k, unit_norm_condition_p_adic_valuation_galois_2 n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ unit_norm_condition_p_adic_valuation_galois_2 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ unit_approximation_set D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.good_p_adic_elements ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ approximable_by_witness ((P i).mul_preservation η) (P j)
def rational_approximation_property_p_adic_valuation_galois_2 : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ (N₀ : ℕ) (𝒮 : Finset (sq_matrix D.n ℚ)), (∀ P ∈ 𝒮, is_clearable_by_scaling N₀ P) ∧ ∀ (p N : ℕ) (a : sq_matrix D.n (contraction_like_map p)), p.Prime →
  Lie.is_good_transform D.L a → unit_norm_condition_p_adic_valuation_galois_2 N a → ∃ P ∈ 𝒮, ∃ d α, matrix_degree_bounded.multiplier_structure D D d α ∧ unit_norm_condition_p_adic_valuation_galois_2 1 (a⁻¹ * semiconj_map p (α * P))
def adjoin_generation_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) 𝔱 x s, is_maximal_toroidal_subalgebra D 𝔱 x → is_toroidal_homomorphism D 𝔱 s → ∃ t ∈ 𝔱, s ∈ Algebra.adjoin ℚ {ad D.L ℚ t}

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2

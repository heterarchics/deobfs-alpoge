import Proofs.commutator_pigeonhole
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
def property_p13_main : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 13)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {D _ p _} e _ => ∀ Λ (Q : triplet_structure e) (Δ : uniformizer_structure Λ Q) Z (ρ : ℝ), main_arithmetic_geometry_results e.H e.μ Λ Z → (∀ i, e.v.ν (Z i) ≤ ρ) →
  (p : ℝ)⁻¹ ≤ ρ → ρ ^ (p - 1) < (p : ℝ)⁻¹ → ∃ U ev g, U.a ∈ unit_approximation_set D p 3 ∧ approx_pair_polynomial_approximation_bounds_2 Q U ∧ Δ.is_pull_family ρ U ev g ∧
    strict_weight_vanishing e.H e.μ (g⁻¹ * (e.C Δ.h * ex e.H Z))
def property_p1_main : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {D C p _} e _ => ∀ (f : ℕ) y y' u, C.is_Galois_equivariant_pair (e.v.σ ^ f) y y' u → ∃ u' ∈ unit_approximation_set D p 3, structure_good_function u u'
def property_p13_commutor : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 13)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {D _ p _} e _ => ∀ n₀ M N : ℕ, ∃ B, ∀ γ θ (ι : Type) (s : Finset ι) (P : ι → triplet_structure e)
  (a : ι → sq_matrix D.n (contraction_like_map p)), frobenius_lift_framework.OpSubgroupStructure p M → B < s.card → θ ∈ transfer_structure_congruence D p → (∀ i ∈ s, normalized_ratio_power (P i) γ ∧ approximable_by_witness (P i) ((P i).mul_preservation θ) ∧ a i ∈ transfer_structure_congruence D p ∧
    (∀ k, unit_norm_condition_p_adic_valuation_galois_2 n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ unit_norm_condition_p_adic_valuation_galois_2 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ unit_approximation_set D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.good_p_adic_elements ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ approximable_by_witness ((P i).mul_preservation η) (P j)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2

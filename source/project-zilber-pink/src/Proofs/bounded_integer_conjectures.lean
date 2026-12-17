import Proofs.valuation_conditions
import Proofs.algebraic_transfer_localization

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.valuation_frobenius_approximation
open matrix_degree_bounded (transcendental_witness CoefficientData tale_data_structure good_cover_properties)
open valuation_lifting (linear_constraints weight_lattice_compatibility valuation_compatibility_structure)
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def frame_existence_statement_frame_derivation_lift : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R, bounded_integral_element_bounded_integrality D R → ∃ (s : CoefficientData) (l : ℕ) (H : almost_complex_lattice_automorphic.frobenius_lift_framework.graded_structure s.N l), ∃ ν 𝒬 E₀, fast_growing_bounds_algebraic.C.good_data_structure_localization_algebraic_transfer (F R) s H ν 𝒬 ∧ evaluation_subspace.class_preserves_equivalence D s E₀
def Ab_condition_def : Prop := matrix_polynomial_growth_bounded_type_annihilators S fun _ _ _ _ o m R => fast_growing_bounds_algebraic.C.theta_function_properties_trace_identities_and_valuation_bounds (F R) o m
def combined_map_def : Prop := forall_D_t_T_o_m_x_R S fun D 𝔱 _ o m x R => ∀ ε, linear_constraints (S.C D) o m ε → ∃ (s : CoefficientData) (l : ℕ) (H : almost_complex_lattice_automorphic.frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ)
  (N₀ : ℕ) (K : filtration_structure_filtration_weight_decomposition) (W : integral_extension_automorphism.arithmetic_data_bundle_integral_extension_automorphism D (S.C D) s K), weight_lattice_compatibility s H μ ∧ (choice_admissibility s.L (F R) ∧ N₀ ≤ F R ∧ K ≤ adjoin_set_from_b (F R) ∧ fast_growing_bounds_algebraic.C.valid_witness_condition (F R) W) ∧ R.factorial ∣ N₀ ∧
    adjoin_set_from_b R ≤ K ∧ W.main_axioms_valuation_subring_equivalence H N₀ ∧ W.global_condition N₀ ∧ W.germ_data_structure o m ε.symm ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ (v : transcendental_witness p) r m₀ δ,
      valuation_compatibility_structure (S.C D) 𝔱 o m x v K r m₀ δ → W.valuation_subring_properties N₀ v
def main_statement : Prop := forall_D_t_T_o_m_x_R S fun D 𝔱 _ o m x R => ∀ ε, linear_constraints (S.C D) o m ε → ∃ (s : CoefficientData) (l : ℕ) (H : almost_complex_lattice_automorphic.frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ)
  (N₀ : ℕ) (K : filtration_structure_filtration_weight_decomposition) (𝒢 : Set (tale_data_structure (S.C D) s K N₀)), weight_lattice_compatibility s H μ ∧ (choice_admissibility s.L (F R) ∧ N₀ ≤ F R ∧ K ≤ adjoin_set_from_b (F R) ∧ ∀ g ∈ 𝒢, fast_growing_bounds_algebraic.C.valuation_matrix_data (F R) g) ∧
    0 < N₀ ∧ R.factorial ∣ N₀ ∧ adjoin_set_from_b R ≤ K ∧ good_cover_properties (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ (v : transcendental_witness p) r m₀ δ,
      valuation_compatibility_structure (S.C D) 𝔱 o m x v K r m₀ δ → ∃ 𝒜, matrix_degree_bounded.compatible_family_truncated_gauge_approximation v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm

end fast_growing_bounds_algebraic.M

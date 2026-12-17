import Proofs.ackermann_iterate_monotone
import Proofs.bounded_approximation
import Proofs.master_hypotheses_bundle
import Proofs.bounded_monic_evaluation
import Proofs.algebraic_transfer_localization
import Proofs.bounded_witness_structure
import Proofs.independence_tower_height
import Proofs.witt_filtration_decomposition

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.X
open almost_complex_lattice_automorphic gl_scaling_invariance Matrix NumberField
open frobenius_lift_framework (rule_entry is_clearable_by_scaling)
open uniform_diophantine_structural_data (germ_data_structure theta_function_properties_trace_identities_and_valuation_bounds good_function_structure_probabilistic_independence_bounds structure_morphism)
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def bounded_existence_for_predicate (P : ℕ → ℕ → Prop) : Prop := ∀ n R, growth_param_conditions R → n ≤ R → ∃ c ≤ F R, P n c
def uniform_existence (P : data_bundle_almost_complex_lattice_automorphic → ℕ → Prop) : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → ∃ c ≤ F R, P D c
def inductive_statement (P : data_bundle_almost_complex_lattice_automorphic → ℕ → Prop) : Prop := ∀ D R, basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D → ∃ c ≤ F R, P D c

def auxiliary_condition_e : Prop := ∀ R, growth_param_conditions R → gl_scaling_invariance.covering_by_dependence R
def self_referential_bounded_existence_a := bounded_existence_for_predicate F fun n => extract_witness_from_existential_bounded_field_degree_framework fun h : matrix_determinant_diophantine_approximation.self_referential_bounded_existence_a => h n
def ackermann_growth_bounds_3 := bounded_existence_for_predicate F fun n => extract_witness_from_existential_bounded_field_degree_framework fun h : matrix_determinant_diophantine_approximation.ackermann_growth_bounds_3 => h n
def sum_decay_bound := bounded_existence_for_predicate F fun n => extract_witness_from_existential_bounded_field_degree_framework fun h : matrix_determinant_diophantine_approximation.sum_decay_bound => h n
def main_claim_30 := uniform_existence F fun D => extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.main_claim_30 => h D

def m_def_14 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R k, bounded_integral_element_bounded_integrality D R → (∀ i, D.symplectic_change_of_basis 3 k fun y => (S.C D).θ 3 y i) →
  ∃ ζ, vanishing_ideal_cone_geometry (F R) ζ ∧ extract_witness_from_existential_bounded_field_degree_framework (fun h : H.m_def_14 ∧ ∀ i, D.symplectic_change_of_basis 3 k fun y => (S.C D).θ 3 y i => h.1 D (S.C D) k h.2) ζ
def property_holds_coefficient_bounds_2 : Prop := ∀ D n R, basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D → n ≤ R → bounded_approximation_properties_2.condition_a_holds_bounded_approximation_properties_2 S D n (F R)
def property_holds_coefficient_bounds_3 : Prop := ∀ D n R, basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D → n ≤ R → bounded_approximation_properties_2.condition_b_holds S D n (F R)
def m_property : Prop := M.m_property F S fun b 𝒢 => ∀ g ∈ 𝒢, C.valuation_matrix_data b g
def existence_of_c_n : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → Top.is_zero_or_monomial D → ∃ c ≤ F R, ∃ n ≤ F R, apply_S_D_to_D S D c n

def commutant_of_lie_element {D : data_bundle_almost_complex_lattice_automorphic} (p E : ℕ) (γ : ℕ → sq_matrix D.n ℤ) (w : ℕ → gl_int D.n) (δ : sq_matrix D.n ℚ) : Prop :=
  (∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, is_clearable_by_scaling (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧ ∃ E', frobenius_lift_framework.commutant_of_lie_element p E' γ w δ
section
variable (D : data_bundle_almost_complex_lattice_automorphic) (r₀ : ℕ) [Fact r₀.Prime]
def algebraic_zeta_property (c c' : ℕ) (ζ : ℂ) : Prop := 0 < c ∧ IsAlgebraic ℚ ζ ∧ ∀ p (v : rule_entry p) y γ, diophantine_valuation_approximation.has_relatively_compact_range v → theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → congruent_mod_n r₀ (γ r₀) 1 → c' < p →
  v.σ ζ = ζ → good_function_structure_probabilistic_independence_bounds (S.C D) v y → (S.C D).is_Galois_equivariant_pair v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, germ_data_structure (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ frobenius_lift_framework.dvd_map c p ∧ commutant_of_lie_element p (p ^ c') γ w δ
def extract_S_D_r0_with_Lie_conditions (c c' : ℕ) : Prop := 0 < c ∧ ∀ y k η U (t : vec_2 D.n ℤ) (B : ℕ), theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η →
  filtration_structure_module_map_teichmuller_2.field_data D U t y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → (∀ i, |t i| ≤ B) →
  let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : rule_entry p) γ, diophantine_valuation_approximation.has_relatively_compact_range v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).is_Galois_equivariant_pair v.σ y y γ → congruent_mod_n r₀ (γ r₀) 1 → structure_morphism r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, germ_data_structure (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ frobenius_lift_framework.dvd_map c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧ bounded_approximation_properties_2.Sub c' p E U t y x γ w 𝔱
end
def existence_with_prime_r0 : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], bounded_integral_element_bounded_integrality D R → Top.is_zero_or_monomial D → 2 < r₀ → r₀ ≤ R →
  ∃ c, ∃ c' ≤ F R, ∃ ζ, vanishing_ideal_cone_geometry (F R) ζ ∧ algebraic_zeta_property S D r₀ c c' ζ
def existence_with_lie_condition : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], bounded_integral_element_bounded_integrality D R → Top.is_zero_or_monomial D → Lie.finite_dg_structure D.L → 2 < r₀ → r₀ ≤ R →
  ∃ c, ∃ c' ≤ F R, extract_S_D_r0_with_Lie_conditions S D r₀ c c'
structure monotone_predicate_le (D : data_bundle_almost_complex_lattice_automorphic) (U₀ : nat_le_mul_class D.n) (R : ℕ) : Prop where
  ite_choice : Top.good_subspace_with_prime_rank D U₀
  sz : gl_scaling_invariance.spectral_gap_data D R
  product_height : (S.C D).r 3 ≤ R ∧ vanishing_ideal_cone_geometry R ((S.C D).ζ 3)
  sc_implies : ∃ c ≤ R, ∃ n ≤ R, apply_S_D_to_D S D c n
  span_of_algebra_map_image : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ real_span_lie U₀ → theta_function_properties_trace_identities_and_valuation_bounds D r₀ y) ∧
    (∃ c, ∃ c' ≤ R, ∃ ζ, vanishing_ideal_cone_geometry R ζ ∧ algebraic_zeta_property S D r₀ c c' ζ) ∧ (matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D → ∃ c, ∃ c' ≤ R, extract_S_D_r0_with_Lie_conditions S D r₀ c c')
def inductive_hypothesis_condition : Prop := ∀ D U₀ R, basis_existence_decomposition.good_subspace_with_prime_rank R D U₀ → monotone_predicate_le S D U₀ (F R)

def prop_step_bound_10_to_30 := inductive_statement F fun D => extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.prop_step_bound_10_to_30 ∧ matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2
def main_claim_60_from := inductive_statement F fun D => extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.main_claim_60_from S ∧ matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2
def definition_coefficient_bounds_4 := uniform_existence F (master_hypotheses_and_witness_extraction.bounded_degree_property_via_witness_extraction S)
def power_of_p_decomposition : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → master_hypotheses_and_witness_extraction.conjunction_of_five_bounded_existentials S D (F R)
def condition_one_x : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → H.existence_of_zeta_m_c (F R) (S.C D)
def condition_two : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → H.monotone_predicate_le S D (F R)
end fast_growing_bounds_algebraic.X

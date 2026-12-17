import Proofs.diophantine_approximation_11
import Proofs.bounded_existence_chains

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.R
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H fast_growing_bounds_algebraic fast_growing_bounds_algebraic.gl_scaling_invariance
open fast_growing_bounds_algebraic.H (h_structure main_hypothesis_structure_hypothesis_chains_and_bounded_existence apply_to_D)
variable (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic)
def bounded_prime_divisibility_applied_to_D := extract_witness_from_existential_bounded_field_degree_framework fun h : automorphic_transfer_framework.bounded_prime_divisibility => h D
def h_apply_property_9 (c₀ : ℕ) (d : Type) [Fintype d] := extract_witness_from_existential_bounded_field_degree_framework fun h : automorphic_transfer_framework.R.finite_chart_decomposition => h D c₀ d
def apply_h_to_D_from_S2 := extract_witness_from_existential_bounded_field_degree_framework fun h : automorphic_transfer_framework.satisfies_height_bound S => h D
variable {D} (C : D.galois_descent_data_approximation_admissibility) (ζ : ℂ)
def lift_combined_hypothesis_mn_diophantine_approximation_lift (m n : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : automorphic_transfer_framework.R.theta_abelian_variety_heights ∧ is_admissible_algebraic_number C ζ ∧ H.bounded_truncation_existence C => h.1 D C ζ h.2.1 m n h.2.2
def lift_combined_hypothesis_m0mc1_diophantine_approximation_lift (m₀ m c₁ : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : automorphic_transfer_framework.R.list_extension_existence ∧ is_admissible_algebraic_number C ζ ∧ H.bounded_truncation_existence C ∧ H.existence_of_zeta_m_c C ζ m₀ ∧ commutativity_under_transfer C =>
  h.1 D C ζ h.2.1 m₀ m c₁ h.2.2.1 h.2.2.2.1 h.2.2.2.2
def reduction_step_6_lift (t : Bool) (m₀ : ℕ) := extract_witness_from_exists_bounded_complexity_and_field_extension fun h : automorphic_transfer_framework.R.def_family_of_subgroups t ∧ is_admissible_algebraic_number C ζ => h.1 D C ζ h.2 m₀
def main_statement_univ : Prop := ∀ D R c₀ (d : Type) [Fintype d], h_structure D R → c₀ ≤ R → ∃ c ≤ A 200 R, h_apply_property_9 D c₀ d c
def bounded_le_260_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) ζ R m n, main_hypothesis_structure_hypothesis_chains_and_bounded_existence R C ζ → m ≤ R → n ≤ R → ∃ c ≤ A 260 R, lift_combined_hypothesis_mn_diophantine_approximation_lift C ζ m n c
def bounded_le_320_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) ζ R m₀ m c₁, main_hypothesis_structure_hypothesis_chains_and_bounded_existence R C ζ → commutativity_under_transfer C → m₀ ≤ R → m ≤ R → c₁ ≤ R → (∃ c ≤ R, apply_to_D C ζ m₀ c) →
  ∃ c ≤ A 320 R, lift_combined_hypothesis_m0mc1_diophantine_approximation_lift C ζ m₀ m c₁ c
def main_spec_uniqueness (t : Bool) : Prop := uniform_predicate_hypothesis fun _ C ζ => ∀ m₀ R, bounded_growth_height_transcendence.main_hypothesis_structure_hypothesis_chains_and_bounded_existence C ζ R → m₀ ≤ R → ∃ m c, m ≤ A 9 R ∧ c ≤ A 9 R ∧ reduction_step_6_lift C ζ t m₀ m c
def statement_diophantine_approximation_lift_6 : Prop := ∀ (S : zeta_measure_structure) D ζ R m₀, main_hypothesis_structure_hypothesis_chains_and_bounded_existence R (S.C D) ζ → commutativity_under_transfer (S.C D) → m₀ ≤ R → (∃ c ≤ R, apply_to_D (S.C D) ζ m₀ c) →
  ∃ c ≤ A 360 R, apply_h_to_D_from_S2 S D c
end diophantine_approximation_bounds_7.R

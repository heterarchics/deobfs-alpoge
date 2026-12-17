import Proofs.fast_growing_bounds_algebraic
import Proofs.nilpotent_exponential_lattice

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 NumberField
open almost_complex_lattice_automorphic.frobenius_lift_framework (rule_entry is_clearable_by_scaling dvd_map map_int_to_rat)
open almost_complex_lattice_automorphic.uniform_diophantine_structural_data (germ_data_structure good_function_structure_probabilistic_independence_bounds structure_morphism)
def def_adjoin_integral_condition {D : data_bundle_almost_complex_lattice_automorphic} (p E : ℕ) (δ : sq_matrix D.n ℚ) : Prop :=
  (dedekind_zeta_nonvanishing → ∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, is_clearable_by_scaling (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧ True
def def_encard_bound_condition {D : data_bundle_almost_complex_lattice_automorphic} (m p E : ℕ) (t : vec_2 D.n ℤ) (γ : ℕ → sq_matrix D.n ℤ) (w : ℕ → gl_int D.n) (𝔱 : nat_le_mul_class D.n) : Prop := 0 < m ∧
  ∀ (N : ℕ) (g : sq_matrix D.n ℚ), frobenius_lift_framework.OpSubgroupStructure p N → D.Hom D g → g *ᵥ cast_vec_int_to_rat t = cast_vec_int_to_rat t → is_clearable_by_scaling N g → (∃ A, map_int_to_rat (γ (N ^ 2)) * g = g * map_int_to_rat A) →
    Set.encard {Λ : Set (sq_matrix D.n ℚ) | ∃ (s : sq_matrix D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ is_clearable_by_scaling d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : sq_matrix D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s ^ m * map_int_to_rat (w (N ^ 2))⁻¹.1 * g * map_int_to_rat A}} ≤ E
def def_combined_bound_and_membership {D : data_bundle_almost_complex_lattice_automorphic} (m p E : ℕ) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (y x : vec_2 D.n ℝ) (γ : ℕ → sq_matrix D.n ℤ) (w : ℕ → gl_int D.n) (𝔱 : nat_le_mul_class D.n) : Prop :=
  def_encard_bound_condition m p E t γ w 𝔱 ∧ x ∈ D.shifted_set U y ∧ 𝔱 ≤ U ∧ (∀ M, frobenius_lift_framework.OpSubgroupStructure p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, map_int_to_rat (w M).1 *ᵥ a ∈ U) ∧ True
def factorial_power_bound_inductive_growth_and_conjugacy_bounds (n : ℕ) : ℕ := ((n + 1) ^ n).factorial * n.factorial
variable (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) (R : ℕ)
section
variable (r₀ : ℕ) [Fact r₀.Prime]
def algebraic_zeta_property (c c' : ℕ) (ζ : ℂ) : Prop := 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : rule_entry p) y γ, diophantine_valuation_approximation.has_relatively_compact_range v → uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → congruent_mod_n r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → good_function_structure_probabilistic_independence_bounds (S.C D) v y →
    (S.C D).is_Galois_equivariant_pair v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, germ_data_structure (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ dvd_map c p ∧ def_adjoin_integral_condition p (p ^ c') δ
def extract_S_D_r0_with_Lie_conditions (c c' m : ℕ) : Prop := 0 < c ∧
  ∀ y k η U (t : vec_2 D.n ℤ) (B : ℕ), uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → field_data D U t y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : rule_entry p) γ, diophantine_valuation_approximation.has_relatively_compact_range v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).is_Galois_equivariant_pair v.σ y y γ → congruent_mod_n r₀ (γ r₀) 1 → structure_morphism r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, germ_data_structure (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ dvd_map c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        def_combined_bound_and_membership m p E U t y x γ w 𝔱
def main_conjunction_structure : Prop := (∃ c, ∃ c' ≤ R, ∃ ζ, vanishing_ideal_cone_geometry R ζ ∧ algebraic_zeta_property S D r₀ c c' ζ) ∧
  (Lie.finite_dg_structure D.L → ∃ c, ∃ c' ≤ R, extract_S_D_r0_with_Lie_conditions S D r₀ c c' (factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n))
end

end fast_growing_bounds_algebraic.bounded_field_degree_framework

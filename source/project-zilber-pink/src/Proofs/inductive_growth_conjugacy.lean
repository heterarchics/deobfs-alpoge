import Proofs.algebraic_integrality_conjugates
import Proofs.adic_approximation_units
import Proofs.bounded_integer_encoding
import Proofs.integral_adjoin_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open almost_complex_lattice_automorphic.L (parabolic_automorphism_structure)
open almost_complex_lattice_automorphic.frobenius_lift_framework (OpSubgroupStructure map_int_to_rat is_clearable_by_scaling)
def factorial_power_bound_inductive_growth_and_conjugacy_bounds (n : ℕ) : ℕ := ((n + 1) ^ n).factorial * n.factorial
def separable_element_conjugacy_bound : Prop := ∀ n (L : structure_alt_jac n) (q : ℕ) [Fact q.Prime] (x : (sq_matrix n ℚ_[q])ˣ), (transpose_relation L ℚ).det ≠ 0 → parabolic_automorphism_structure L x.1 →
  (∃ f : Polynomial ℚ_[q], f.Separable ∧ Polynomial.aeval x.1 f = 0) → ∃ τ : (sq_matrix n ℚ_[q])ˣ, τ.1 ∈ B.U L ℚ_[q] ∧
    (∀ η, Commute η x → Commute η τ) ∧ ∃ j : ℕ, ∀ (k : ℕ) a b, ‖((x ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds n * τ) ^ k).1 a b‖ ≤ q ^ j ∧ ‖((x ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds n * τ) ^ k)⁻¹.1 a b‖ ≤ q ^ j
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime]
def shift_le_x {X : Prop} {Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → ℕ → Prop} (_ : X = uniformly_eventually_holds_p_adic_valuation_galois_2 Q) (e : p_adic_data_structure D C p)
    (c : ℕ) : Prop := Q e c
def differential_matrix_data (e : p_adic_data_structure D C p) (c : ℕ) : Prop := ∀ P γ θ g N N₁ N₂ (T : Subgroup (U D.n p)), quaternion_structure e P γ θ g N N₁ → g.1 ∈ transfer_structure_congruence D p →
  (∀ t ∈ T, dual_basis_pair_for_submodule N₂ t ∧ ∀ η, η = θ ∨ definable_by_bounded_degree_polynomials e γ θ η → Commute η t) → ∀ (ι : Type) (s : Finset ι) (t : ι → U D.n p),
    (∀ i ∈ s, t i ∈ T ∧ (t i).1 ∈ transfer_structure_congruence D p) → (N * p) ^ c < s.card → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ dual_basis_pair_for_submodule 1 (g⁻¹ * ((t i)⁻¹ * t j) * g)
end
def is_pull_family (Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (p : ℕ) [Fact p.Prime] (e : p_adic_data_structure D C p), 3 < p → Q e
def property_with_bound : Prop := is_pull_family fun e => ∀ c₁ c₂ c₃ c₄ h_witness_32, shift_le_x (rfl : ring_structure_axiom = uniformly_eventually_holds_p_adic_valuation_galois_2 _) e c₁ → shift_le_x (rfl : filtration_structure_module_map_teichmuller_2.self_referential_property = uniformly_eventually_holds_p_adic_valuation_galois_2 _) e c₂ → shift_le_x (rfl : cross_domain_galois_bound = uniformly_eventually_holds_p_adic_valuation_galois_2 _) e c₃ →
  shift_le_x (rfl : telescoping_average_bound = uniformly_eventually_holds_p_adic_valuation_galois_2 _) e c₄ → shift_le_x (rfl : dense_matrix_existence = uniformly_eventually_holds_p_adic_valuation_galois_2 _) e h_witness_32 → differential_matrix_data e (2 * c₄ + h_witness_32 + 1)
def subgroup_construction_prop : Prop := is_pull_family fun {D C p _} e => ∀ c c₁ c₂ c₃, E.is_constructible_curve D → differential_matrix_data e c → shift_le_x (rfl : ring_structure_axiom = uniformly_eventually_holds_p_adic_valuation_galois_2 _) e c₁ → shift_le_x (rfl : filtration_structure_module_map_teichmuller_2.self_referential_property = uniformly_eventually_holds_p_adic_valuation_galois_2 _) e c₂ →
  0 < c₃ → shift_le_x (rfl : joint_property_prop = uniformly_eventually_holds_p_adic_valuation_galois_2 _) e c₃ → ∀ (P : triplet_structure e) b γ u t θ N (w : ℕ → gl_int D.n) w' 𝔱 U x, cartan_matrix_condition P b γ → C.is_Galois_equivariant_pair e.v.σ P.y P.y u → structure_good_function u γ →
    Nat.Coprime N p → filtration_structure_module_map_teichmuller_2.section_retraction_structure D t θ N → ad D.L ℝ P.y *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 → structure_good_function (fun M => (w M).1) w' → structure_main_conditions e γ θ w'⁻¹ 𝔱 →
    x ∈ D.shifted_set U P.y → (∀ z ∈ 𝔱, w' *ᵥ combined_param p z ∈ span_of_rational_lattice p U) → (∀ M, OpSubgroupStructure p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, map_int_to_rat (w M).1 *ᵥ a ∈ U) →
    ∀ c', c ≤ c' → bounded_field_degree_framework.def_combined_bound_and_membership (factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n) p ((N * p) ^ c') U t P.y x u w 𝔱
def vec_to_int (n : ℕ) : ℕ := (4 * evaluation_dense_subset.K n + 1) ^ n
def cast_vec_to_field (n k : ℕ) : ℕ := (n * (vec_to_int n * (4 * evaluation_dense_subset.K n) + 1) ^ (4 * evaluation_dense_subset.K n) + 1 + 1) * (4 * evaluation_dense_subset.K n) * vec_to_int n + n * (n * (k * (vec_to_int n * (4 * evaluation_dense_subset.K n))))
def recurrence_seq (n k : ℕ) : ℕ := ((2 * cast_vec_to_field n k + 3) * cast_vec_to_field n k * 2 * k + 1) * (n * n + 1)
def main_inductive_step_prop : Prop := is_pull_family fun {D C p _} e => ∀ c c₂ c₃ r₀ c₁ c', E.is_constructible_curve D → differential_matrix_data e c → shift_le_x (rfl : filtration_structure_module_map_teichmuller_2.self_referential_property = uniformly_eventually_holds_p_adic_valuation_galois_2 _) e c₂ → shift_le_x (rfl : joint_property_prop = uniformly_eventually_holds_p_adic_valuation_galois_2 _) e c₃ →
  0 < r₀ → c₁ + (1 + c + c₁) * (recurrence_seq D.n (factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n) + (recurrence_seq D.n (factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n) + 1) * recurrence_seq D.n (factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n)) ≤ c' →
  ∀ (P : triplet_structure e) b γ u E f x w 𝔱 δ₀ δ, cartan_matrix_condition P b γ → C.is_Galois_equivariant_pair e.v.σ P.y P.y u → structure_good_function u γ → uniform_diophantine_structural_data.germ_data_structure C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ →
    bounded_field_degree_framework.def_adjoin_integral_condition p (p ^ c') δ

end fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds

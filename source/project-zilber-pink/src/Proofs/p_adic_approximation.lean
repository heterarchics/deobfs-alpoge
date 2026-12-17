import Proofs.gl_modular_reduction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix NumberField
open L (parabolic_automorphism_structure left_mult_conjugation)
open frobenius_lift_framework (is_clearable_by_scaling)
open E (vector_field_and_frame_conditions)
open lie_adjugation_intertwining (complex_analytic_bound structure_lt_m scalar_congruence_on_submodule filtration_pair covering_by_dependence existence_large_set ad_invariant_submodule_filtration_weight_decomposition auxiliary_large_condition support_function_maximizer_membership reduction_and_galois_descent)
open matrix_determinant_diophantine_approximation (map_ofReal_formula evaluation_norm_bound)
open W (integrality_conditions_main over_morphism_component_properties)

def alternating_bilinear_trace_nondegenerate {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Type} [Group Γ] (ρ : Γ → ℕ → sq_matrix D.n ℤ) {l : ℕ} [Fact l.Prime] (ϱ : Γ →* degree_bound_transfer D.n l) : Prop :=
  ∀ g, ϱ g ∈ base_case_prop D.L l ∧ ∀ N : ℕ, 0 < N → lifting_condition_integrality_embedding_bounded (p_adic_val l) ‖(N : ℚ_[l])‖ ((ϱ g).1 - matrix_int_cast _ (ρ g N))
def parametric_extension_lemma : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (Γ : Type) [Group Γ] ρ (l : ℕ) [Fact l.Prime] (v : transcendental_witness l), structure_lt_m D ρ → ∃ ϱ : Γ →* degree_bound_transfer D.n l, alternating_bilinear_trace_nondegenerate ρ ϱ ∧
  ∀ g, rho_commutes_with_smul v (ϱ g) ∈ bounded_kernel_set D.L v.toVal 1 ∧ ∀ U, (scalar_congruence_on_submodule U (ρ g) → ∀ a ∈ cons_bit U, rho_commutes_with_smul v (ϱ g) ∈ of_lb_and a) ∧
    (perm_agreeing_below (ρ g) U U → ∀ a ∈ cons_bit U, (rho_commutes_with_smul v (ϱ g)).1 *ᵥ a ∈ cons_bit U) ∧ ∀ (D' : data_bundle_almost_complex_lattice_automorphic) ρ' (bound_3 : Γ →* degree_bound_transfer D'.n l) β, alternating_bilinear_trace_nondegenerate ρ' bound_3 →
      transfer_structure_congruence.matrix_congruence_compatibility (ρ g) (ρ' g) U β β → ∀ a ∈ cons_bit U, (rho_commutes_with_smul v (bound_3 g)).1 *ᵥ map_ofReal_formula β *ᵥ a = map_ofReal_formula β *ᵥ (rho_commutes_with_smul v (ϱ g)).1 *ᵥ a
def rep_pair_admissibility {D D' : data_bundle_almost_complex_lattice_automorphic} (i : monotone_predicate_le D D') {Γ : Type} [Group Γ] (ρ : Γ → ℕ → sq_matrix D.n ℤ) (ρ' : Γ → ℕ → sq_matrix D'.n ℤ) : Prop := structure_lt_m D ρ ∧
  ((∀ g, scalar_congruence_on_submodule i.𝔱 (ρ g)) ∨ (∀ g, scalar_congruence_on_submodule i.hecke_witness (ρ g)) ∨ (structure_lt_m D' ρ' ∧
    ∀ g, perm_agreeing_below (ρ g) i.U i.U ∧ scalar_congruence_on_submodule (complex_analytic_bound D i.U i.t) (ρ g) ∧ transfer_structure_congruence.matrix_congruence_compatibility (ρ g) (ρ' g) i.U i.β i.β))
def poly_p {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q : ℕ} {s : braid_structure i c q} (τ : auxiliary_data_weight_decomposition_proximity s) (l : e7_structure) : Subgroup (GL (Fin D.n) ℂ) :=
  G D.L ℂ ⊓ monotone_sub (Set.range fun σ : ℂ ≃+* ℂ => i.e.map σ) ⊓ (⨅ a ∈ cons_bit (complex_analytic_bound D i.U i.t), of_lb_and a) ⊓ peirce_condition D.L (τ.v l).toVal τ.h (τ.r l)
def index_bound_condition_weight_decomposition_proximity_3 : Prop := uniform_existence fun C D _ i _ _ s => ∀ τ : auxiliary_data_weight_decomposition_proximity s, ∀ l ∈ τ.𝓛, ∀ (Γ : Type) [Group Γ] ρ ρ' (ϱ : Γ →* degree_bound_transfer D.n l), rep_pair_admissibility i ρ ρ' →
  alternating_bilinear_trace_nondegenerate ρ ϱ → let Γ₁ := (poly_p τ l).comap ((rho_commutes_with_smul (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C
def local_membership_condition_weight_decomposition_proximity_3 : Prop := simplified_uniform_bound fun _ D _ _ _ _ _ τ _ C _ q₁ κ => ∀ l ∈ τ.𝓛, ∀ k ∈ bounded_kernel_set D.L (p_adic_val l) (l.1 ^ (C * q₁.factorization l))⁻¹,
  rho_commutes_with_smul (τ.v l) k ∈ poly_p τ l → ∀ k₁ ∈ G κ.D₁.L ℚ_[l], k₁.1 = κ.b.ext _ k.1 → k₁ ∈ κ.g.P l
def global_approximation_bound : Prop := ∀ C₃ : ℕ, simplified_uniform_bound fun k D _ i _ _ _ τ _ _ _ q₁ κ => ∃ 𝒢, (∀ R : Finset _, ↑R ⊆ κ.g.pure_shimura_bounds_composite_structure →
    (∀ q ∈ κ.g.pure_shimura_bounds_composite_structure, ∃ q' ∈ R, q'⁻¹ * q ∈ κ.g.Γ.map parameterized_level_map) → ad_invariant_submodule_filtration_weight_decomposition κ.g.Γ κ.M (κ.b.transpose_2 R) 𝒢) ∧
  ∀ (Γ : Type) [Group Γ] ρ, structure_lt_m D ρ → (∀ l ∈ τ.𝓛, ∀ ϱ : Γ →* degree_bound_transfer D.n l, alternating_bilinear_trace_nondegenerate ρ ϱ →
      let Γ₁ := (poly_p τ l).comap ((rho_commutes_with_smul (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C₃) → ∃ Γ₁ : Subgroup Γ, Γ₁.index ≠ 0 ∧
    Γ₁.index ≤ (q₁ * i.N.divisors.card) ^ k ∧ ∀ g ∈ Γ₁, (ρ g (κ.M ^ 3)).map (Int.cast : ℤ → ZMod (κ.M ^ 3)) ∈ 𝒢
def counting_bound_condition_weight_decomposition_proximity : Prop := uniform_bound_with_transfer fun {_ D₁ _ _ q} b => ∀ Γ (M n : ℕ) (R : Finset (algebraic_group_decomposition D₁.n)) (X : ℝ), D₁.n ≤ n → filtration_pair D₁ Γ M →
  (∀ a ∈ R, a ∈ Q D₁ ∧ is_clearable_by_scaling M a.1) → 2 ≤ X → q ≤ X → Real.log M ≤ X → Real.log R.card ≤ X → auxiliary_large_condition Γ M (b.transpose_2 R) n X

def has_transition (D : data_bundle_almost_complex_lattice_automorphic) (x : vec_2 D.n ℝ) (g : algebraic_group_decomposition D.n) : ℝ := (left_mult_conjugation D.L x * over_morphism_component_properties g⁻¹.1 * left_mult_conjugation D.L x * over_morphism_component_properties g.1).trace
def trace_norm_inequality : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (g : algebraic_group_decomposition D.n) (π π₀ θ : sq_matrix D.n ℂ), ∀ x ∈ D.X, parabolic_automorphism_structure D.L g.1 → θ = (left_mult_conjugation D.L x).map (↑) →
  (∀ a ∈ [π, π₀], a * a = a ∧ aᴴ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * a ∧ (θ * a = a ∨ θ * a = -a)) →
  let ξ := (π * map_ofReal_formula g.1 * π₀ * map_ofReal_formula g⁻¹.1).trace; ‖ξ‖ ≤ has_transition D x g ∧ (ξ = 0 → π * map_ofReal_formula g.1 * π₀ = 0)
def orbit_growth_bound : Prop := ∀ n, ∃ c : ℕ, ∀ D : data_bundle_almost_complex_lattice_automorphic, D.n ≤ n → ∀ y ∈ D.X, ∀ g : algebraic_group_decomposition D.n, D.Hom D g.1 →
  (evaluation_norm_bound D y (integrality_conditions_main g.1 y - y) ≤ 1 → ∀ j ≤ n, has_transition D y (g ^ j) ≤ c) ∧ ∀ Z : ℕ, g ∈ (D.tag_of 3).map parameterized_level_map →
    (Z + (transpose_relation D.L ℤ).det.natAbs + 2) ^ c * evaluation_norm_bound D y (integrality_conditions_main g.1 y - y) < 1 → ∃ a, IsNilpotent (ad D.L ℚ (cast_vec_int_to_rat a)) ∧
      ad D.L ℚ (cast_vec_int_to_rat a) ∈ Submodule.span ℚ {A | ∃ j ≤ n, A = (g ^ j).1} ∧ Z * evaluation_norm_bound D y (int_to_rat_coe (cast_vec_int_to_rat a)) < 1 ∧ (a = 0 → g = 1)
section
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q c₁ C C' q₁ : ℕ} {s : braid_structure i c q} {τ : auxiliary_data_weight_decomposition_proximity s} (κ : approximation_data_weight_decomposition_proximity τ c₁ C C' q₁)
def approximation_data_weight_decomposition_proximity.x' : vec_2 κ.D₁.n ℝ := integrality_conditions_main (matrix_int_cast ℚ κ.b.ι) i.x'
def approximation_data_weight_decomposition_proximity.structure_morphism_data (q₂ : ℕ) (a : algebraic_group_decomposition κ.D₁.n) : Prop := a ∈ Q κ.D₁ ∧ 0 < q₂ ∧ ∀ l : e7_structure, (l ∉ τ.𝓛 → shift_le_out (p_adic_val l) ‖(q₂ : ℚ_[l])‖⁻¹ (shifted_finsupp_construction l a)) ∧
  (l ∈ τ.𝓛 → ∃ k ∈ κ.g.P l, (k * κ.g.t l)⁻¹ * shifted_finsupp_construction l a ∈ κ.g.K' l)
def approximation_data_weight_decomposition_proximity.valuation_derivation_degree (A : sq_matrix κ.D₁.n ℚ) : Prop := ∀ j, ad D.L ℂ (s.R'.z j) * i.e ≠ 0 → ∀ a ∈ cons_bit i.hecke_witness,
  (s.R'.π j * κ.b.J' * map_ofReal_formula A * κ.b.J) *ᵥ a = 0
end
def trace_valuation_bound_weight_decomposition_proximity_3 : Prop := simplified_uniform_bound fun k D _ i _ _ s τ _ _ _ q₁ κ => ∀ q₂ a a', κ.structure_morphism_data q₂ a → κ.structure_morphism_data q₂ a' → ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
  ∀ l ∈ τ.𝓛, ∀ σ : ℂ ≃+* ℂ, let ξ := (τ.v l).ν (σ (s.R'.π j * κ.b.J' * map_ofReal_formula (a * a'⁻¹).1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' *
      map_ofReal_formula (a * a'⁻¹)⁻¹.1 * κ.b.J).trace * q₁ ^ k)
    ξ ≤ l.1 ^ (8 * τ.a l) ∧ ((¬ ∃ ρ, (τ.v l).direct_sum_decomposition ρ ∧ is_vanishing_on_set i.F σ ρ) → ξ ≤ 1 ∧
      (is_vanishing_on_set (s.L ⊔ s.L') σ (.refl ℂ) → ξ ≤ max (τ.r l) (l.1 ^ τ.a l)⁻¹))
def hat_predicate : Prop := simplified_uniform_bound fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (q₂ H : ℕ) a a', κ.structure_morphism_data q₂ a → κ.structure_morphism_data q₂ a' →
  has_transition κ.D₁ κ.x' (a * a'⁻¹) ≤ H → (q₁ + q₂ + H) ^ k < τ.N → κ.valuation_derivation_degree (a * a'⁻¹).1
def bounded_quadratic_form_condition_main_reduction_assembly : Prop := simplified_uniform_bound fun k _ _ i _ _ _ _ _ _ _ _ κ => ∀ N : ℕ, 0 < N →
  {A | ∃ d ∈ Q κ.D₁, is_clearable_by_scaling N d.1 ∧ κ.valuation_derivation_degree d.1 ∧ A = map_ofReal_formula d⁻¹.1 * κ.b.J * i.e}.encard ≤ ((2 * N.divisors.card) ^ k : ℕ)
def linear_recurrence_and_polynomial_bounds : Prop := simplified_uniform_bound fun k _ _ _ _ _ _ _ _ _ _ q₁ κ => ∀ (q₂ : ℕ) a y y', κ.structure_morphism_data q₂ a → y' = a.1 *ᵥ cast_vec_int_to_rat y →
  IsNilpotent (ad κ.D₁.L ℚ y') → κ.valuation_derivation_degree (ad κ.D₁.L ℚ y') → (q₁ + q₂) ^ k * evaluation_norm_bound κ.D₁ κ.x' (int_to_rat_coe y') < 1 → y = 0
def universal_equivalence_and_implication_subgroup_valuation_equivalence : Prop := simplified_uniform_bound fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (E Z r : ℕ) (R R' : Finset _), R' ⊆ R →
  κ.g.good_element_structure_valuation_integral_closure_convergence R' → (q₁ + E) ^ k < τ.N → (q₁ + E) ^ k ≤ Z → r * ((q₁ + E) * i.N.divisors.card) ^ k ≤ R'.card →
  existence_large_set κ.g.Γ κ.M (κ.b.transpose_2 R) i.p i.p' E Z r i.x'
def main_implication_chain_two_group_action_analytic_solution : Prop := ∀ S, matrix_determinant_diophantine_approximation.parametric_transfer_property S → existence_of_main_setup → N_bound_property → approximation_existence_weight_decomposition_proximity → main_covering_bound_weight_decomposition_proximity → specialized_covering_bound → counting_bound_condition_weight_decomposition_proximity → index_bound_condition_weight_decomposition_proximity_3 → global_approximation_bound → universal_equivalence_and_implication_subgroup_valuation_equivalence → divisor_function_power_bound → reduction_and_galois_descent
end almost_complex_lattice_automorphic.weight_decomposition_proximity

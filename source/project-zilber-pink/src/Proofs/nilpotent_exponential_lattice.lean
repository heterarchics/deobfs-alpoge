import Proofs.good_pair_p_adic_structure
import Proofs.p_adic_specialization_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic NumberField
open frobenius_lift_framework (rule_entry OpSubgroupStructure Eqv map_int_to_rat is_clearable_by_scaling dvd_map)
open uniform_diophantine_structural_data (germ_data_structure theta_function_properties_trace_identities_and_valuation_bounds structure_morphism)

variable {D : data_bundle_almost_complex_lattice_automorphic} {p : ℕ} [Fact p.Prime]
def nilpotent_exponential_membership {n : ℕ} (L : structure_alt_jac n) {F : Type} [Field F] [CharZero F] (g : sq_matrix n F) : Prop :=
  g.map (algebraMap F (AlgebraicClosure F)) ∈ Submonoid.closure
    {u | ∃ x, IsNilpotent (ad L (AlgebraicClosure F) x) ∧ u = IsNilpotent.exp (ad L (AlgebraicClosure F) x)}
def joint_property_prop : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e c => (∀ g ∈ e.good_p_adic_elements, ∀ q, nilpotent_exponential_membership D.L (g.map (· q))) ∧
  ∀ g ∈ transfer_structure_congruence D p, Lie.is_good_transform D.L g ∧ g ^ c ∈ e.good_p_adic_elements
def central_element_fixed_point : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) 𝔱 x, is_maximal_toroidal_subalgebra D 𝔱 x → (∀ δ, is_toroidal_homomorphism D 𝔱 δ → (∀ m : ℕ, 0 < m → ∀ a, δ ^ m *ᵥ a = a → a ∈ 𝔱) →
  ∀ (F : Type) [Field F] [CharZero F] (g : sq_matrix D.n F), nilpotent_exponential_membership D.L g → g * δ.map Rat.cast = δ.map Rat.cast * g →
    ∀ a ∈ 𝔱, (g *ᵥ fun i => (a i : F)) = fun i => (a i : F)) ∧
  ∃ t, cast_vec_int_to_rat t ∈ 𝔱 ∧ D.n ≤ (minpoly ℚ (ad D.L ℚ (cast_vec_int_to_rat t))).natDegree - 1 + Module.finrank ℚ 𝔱
def bounded_growth_subalgebra (a : sq_matrix D.n (contraction_like_map p)) (𝔱 : nat_le_mul_class D.n) (g : sq_matrix D.n (contraction_like_map p)) : Prop := ∀ x ∈ 𝔱, (a * g) *ᵥ a⁻¹ *ᵥ combined_param p x = combined_param p x
def structure_main_conditions {C : D.galois_descent_data_approximation_admissibility} (e : p_adic_data_structure D C p) (γ : sq_matrix D.n (contraction_like_map p)) (θ : sq_matrix D.n ℚ) (a : sq_matrix D.n (contraction_like_map p)) (𝔱 : nat_le_mul_class D.n) : Prop :=
  a ∈ unit_approximation_set D p 3 ∧ (∃ x, is_maximal_toroidal_subalgebra D 𝔱 x) ∧ ∀ g ∈ e.good_p_adic_elements, (g * γ = γ * g ∧ g * semiconj_map p θ = semiconj_map p θ * g ↔ bounded_growth_subalgebra a 𝔱 g) ∧
    ∀ g' ∈ e.good_p_adic_elements, bounded_growth_subalgebra a 𝔱 g → bounded_growth_subalgebra a 𝔱 g' → g * g' = g' * g
def span_of_rational_lattice (p : ℕ) (U : nat_le_mul_class D.n) : Submodule (contraction_like_map p) (vec_2 D.n (contraction_like_map p)) := Submodule.span (contraction_like_map p) (combined_param p '' (U : Set (vec_2 D.n ℚ)))
def main_structural_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D C p _} e _ => ∀ (r₀ : ℕ) U t y u γ θ N a 𝔱 x δ (f : ℕ), r₀.Prime → 2 < r₀ → r₀ ≠ p → field_data D U t y →
  C.is_Galois_equivariant_pair e.v.σ y y u → structure_good_function u γ → congruent_mod_n r₀ (u r₀) 1 → structure_morphism r₀ u t → section_retraction_structure D t θ N → a ∈ unit_approximation_set D p 3 → is_maximal_toroidal_subalgebra D 𝔱 x → bounded_growth_subalgebra a 𝔱 γ → 0 < f →
  is_toroidal_homomorphism D 𝔱 δ → semiconj_map p δ * a = a * γ ^ f → (∃ (m : ℕ) (θ' : sq_matrix D.n ℚ), 0 < m ∧ is_toroidal_homomorphism D 𝔱 θ' ∧ semiconj_map p θ' * a = a * semiconj_map p θ ^ m) →
  structure_main_conditions e γ θ a 𝔱 ∧ (∀ z ∈ 𝔱, a⁻¹ *ᵥ combined_param p z ∈ span_of_rational_lattice p U) ∧ ∀ g ∈ e.good_p_adic_elements, bounded_growth_subalgebra a 𝔱 g → g *ᵥ combined_param p (cast_vec_int_to_rat t) = combined_param p (cast_vec_int_to_rat t) ∧
    ∀ z ∈ U, g *ᵥ combined_param p z ∈ span_of_rational_lattice p U
def auxiliary_bound_prop_p_adic_valuation_galois_2 : Prop := dedekind_zeta_nonvanishing → uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e c => ∀ (P : triplet_structure e) b γ θ N a 𝔱 δ₀ (N₀ j : ℕ), cartan_matrix_condition P b γ → Nat.Coprime N p →
  matrix_degree_bounded.multiplier_structure D D N θ → matrix_degree_bounded.transpose_2 θ P.y = P.y → semiconj_map p θ * γ = γ * semiconj_map p θ → structure_main_conditions e γ θ a 𝔱 → is_toroidal_homomorphism D 𝔱 δ₀ → (∀ z, δ₀ *ᵥ z = z → z ∈ 𝔱) →
  0 < N₀ → IsIntegral ℤ ((N₀ : ℚ) • δ₀) → is_clearable_by_scaling (N₀ ^ j) δ₀ → ∃ η j' q, ∃ N' : ℕ, eigenvector_equation P γ η j' ∧ bounded_growth_subalgebra a 𝔱 η ∧ unit_norm_condition_p_adic_valuation_galois_2 N' η ∧
    (N' : ℝ) ≤ (N * p + Real.log N₀) ^ c ∧ orthogonality_at_prime_q D q η ∧
    ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1
def fixed_field_is_algebraic : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e c => ∀ Λ ϱ, ∀ j ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring, ∀ (E : symplectic_change_of_basis e) (δ : sq_matrix D.n ℚ) x (N : ℕ),
  e.toroidal_decomposition_data Λ ϱ → e.is_toroidal_homomorphism ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → E.rank = e.s.N → e.C j * E = E * matrix_degree_bounded.le_pow_base_bound δ →
  x ∈ D.X → matrix_degree_bounded.multiplier_structure D D N δ → matrix_degree_bounded.transpose_2 δ x = x → ∃ bound_3, ∃ B : ℕ, e.toroidal_decomposition_data Λ bound_3 ∧ (∀ g, e.is_toroidal_homomorphism ϱ g → e.is_toroidal_homomorphism bound_3 g) ∧
    p ^ B ≤ (N * p) ^ c ∧ ∀ i i', e.v.ν (bound_3 i i') ≤ p ^ B
def dense_matrix_existence : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e c => ∀ (P : triplet_structure e) b γ (S : Submonoid (sq_matrix D.n (contraction_like_map p))) (N : ℕ), cartan_matrix_condition P b γ →
  (∀ η ∈ S, η ∈ e.good_p_adic_elements ∧ approximable_by_witness P (P.mul_preservation η) ∧ η * γ = γ * η ∧ unit_norm_condition_p_adic_valuation_galois_2 N η) → (S : Set (sq_matrix D.n (contraction_like_map p))).encard ≤ p ^ c
def subgroup_construction_prop : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D C p _} e c => ∀ (P : triplet_structure e) b γ u t θ N (w : ℕ → gl_int D.n) w' 𝔱 U x, cartan_matrix_condition P b γ →
  C.is_Galois_equivariant_pair e.v.σ P.y P.y u → structure_good_function u γ → Nat.Coprime N p → section_retraction_structure D t θ N → ad D.L ℝ P.y *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 →
  structure_good_function (fun M => (w M).1) w' → structure_main_conditions e γ θ w'⁻¹ 𝔱 → x ∈ D.shifted_set U P.y → (∀ z ∈ 𝔱, w' *ᵥ combined_param p z ∈ span_of_rational_lattice p U) →
  (∀ M, OpSubgroupStructure p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, map_int_to_rat (w M).1 *ᵥ a ∈ U) → frobenius_lift_framework.Sub p ((N * p) ^ c) U t P.y x u w 𝔱
def main_inductive_step_prop : Prop := ∀ r₀ c₁ : ℕ, 0 < r₀ → 0 < c₁ → uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ C p _} e c => ∀ (P : triplet_structure e) b γ u E f x w 𝔱 δ₀ δ, cartan_matrix_condition P b γ →
  C.is_Galois_equivariant_pair e.v.σ P.y P.y u → structure_good_function u γ → germ_data_structure C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ → frobenius_lift_framework.commutant_of_lie_element p (p ^ c) u w δ
def nullstellensatz_closure : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ 𝔱 x δ₀ δ (N N' : ℕ), is_maximal_toroidal_subalgebra D 𝔱 x → is_toroidal_homomorphism D 𝔱 δ₀ → is_toroidal_homomorphism D 𝔱 δ → is_clearable_by_scaling N δ₀ →
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 → (minpoly ℚ δ₀).Separable ∧ (∀ a, δ₀ *ᵥ a = a ↔ a ∈ 𝔱) ∧
    (0 < N' → IsIntegral ℤ ((N' : ℚ) • δ) → ∃ d ≤ (N + 2) ^ c, is_clearable_by_scaling (d * N') δ)

def existence_with_lie_condition (S : zeta_measure_structure) : Prop := dedekind_zeta_nonvanishing → ∀ D, Top.is_zero_or_monomial D → Lie.finite_dg_structure D.L → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : vec_2 D.n ℤ) (B : ℕ), theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → field_data D U t y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : rule_entry p) γ, diophantine_valuation_approximation.has_relatively_compact_range v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).is_Galois_equivariant_pair v.σ y y γ → congruent_mod_n r₀ (γ r₀) 1 → structure_morphism r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, germ_data_structure (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ dvd_map c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        frobenius_lift_framework.Sub p E U t y x γ w 𝔱
def Core (S : zeta_measure_structure) : Prop := uniform_liftability S ∧ auxiliary_predicate_property S ∧ lift_decomposition_property ∧ main_existence_conjecture_p_adic_valuation_galois_2 ∧ ring_structure_axiom ∧ self_referential_property ∧ joint_property_prop ∧ divisibility_base_property ∧ cross_domain_galois_bound ∧ good_element_property ∧ operator_trace_invariance ∧ existence_x ∧ secondary_implication_prop ∧ tate_curve_property ∧ bounded_theta_existence_p_adic_valuation_galois_2 ∧
  central_element_fixed_point ∧ nullstellensatz_closure ∧ power_series_order_bound ∧ coherence_axiom ∧ ring_homomorphism_properties
def main_theorem_from_core : Prop := ∀ S, Core S → valuation_bound_existence_p_adic_valuation_galois_2 → main_inductive_step_prop → diophantine_valuation_approximation.existence_with_prime_r0 S
def auxiliary_theorem_from_core : Prop := ∀ S, Core S → global_field_bound S → ultrametric_germ_davenport S → weight_lattice_extension → main_structural_property → auxiliary_bound_prop_p_adic_valuation_galois_2 → fixed_field_is_algebraic → subgroup_construction_prop → existence_with_lie_condition S

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2

import Proofs.adic_lift_axioms

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry OpSubgroupStructure Eqv map_int_to_rat is_clearable_by_scaling)

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p}
def cartan_matrix_condition (P : triplet_structure e) (b : sq_matrix e.s.N e.K) (γ : sq_matrix D.n (contraction_like_map p)) : Prop :=
  P.a = 1 ∧ (∃ h ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring, IsUnit h ∧ strict_weight_vanishing e.H e.μ h ∧ structure_special_element_closure_congruence P h b) ∧ b.map e.σ = b ∧ γ ∈ unit_approximation_set D p 3 ∧
    compatible_data e.v.σ P (P.mul_preservation γ) ∧ ∃ k ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring, b = k * e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ
def separable_element {n : ℕ} {F : Type} [Field F] (g : sq_matrix n F) : Prop := (minpoly F g).Separable
def eigenvector_equation (P : triplet_structure e) (γ η : sq_matrix D.n (contraction_like_map p)) (j : sq_matrix e.s.N e.K) : Prop := good_tuple_structure_polynomial_representation_and_determinant_solvers P η j ∧ η * γ = γ * η ∧
  ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1
def combined_param {n : ℕ} (p : ℕ) (a : vec_2 n ℚ) : vec_2 n (contraction_like_map p) := fun i _ => (a i : ℚ_[_])
def orthogonality_at_prime_q (D : data_bundle_almost_complex_lattice_automorphic) (q : {q : Nat.Primes // q.1 ≠ p}) (η : sq_matrix D.n (contraction_like_map p)) : Prop := ∀ m : ℕ, 0 < m → ∀ a b,
  (η ^ m).map (· q) *ᵥ a = a → (η ^ m).map (· q) *ᵥ b = b → ad D.L _ a *ᵥ b = 0
def nilpotent_mod_p_condition {n : ℕ} (N : ℕ) (η : sq_matrix n (contraction_like_map p)) : Prop := 0 < N ∧ ∃ d : ℕ, 0 < d ∧ ∀ k, p_adic_approximation_p_adic_valuation_galois_2 1 ((d : contraction_like_map p) • ((N : contraction_like_map p) • η) ^ k) 0
def divisibility_base_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ C _ _} e _ => ∀ y u, uniform_diophantine_structural_data.good_function_structure_probabilistic_independence_bounds C e.v y → C.is_Galois_equivariant_pair e.v.σ y y u →
  ∃ E b γ, structure_good_function u γ ∧ cartan_matrix_condition (⟨y, 1, E⟩ : triplet_structure e) b γ
def cross_domain_galois_bound : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e c => ∀ (P : triplet_structure e) b γ, cartan_matrix_condition P b γ → normalized_ratio_power P γ ∧
  (∀ η j, good_tuple_structure_polynomial_representation_and_determinant_solvers P η j → (∀ η' j', good_tuple_structure_polynomial_representation_and_determinant_solvers P η' j' → good_tuple_structure_polynomial_representation_and_determinant_solvers P (η * η') (j * j') ∧ (η = η' ↔ j = j')) ∧ (η * γ = γ * η →
    j ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring ∧ j.map e.σ = j ∧ j * b = b * j ∧ ∃ m, 0 < m ∧ m ≤ p ^ c ∧ eigenvector_equation P γ (η ^ m) (j ^ m))) ∧
  ∀ η ∈ e.good_p_adic_elements, approximable_by_witness P (P.mul_preservation η) → ∃ j, good_tuple_structure_polynomial_representation_and_determinant_solvers P η j
def good_pair_implies_separability_p_adic_valuation_galois_2_2 : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => ∀ (P : triplet_structure e) b γ, cartan_matrix_condition P b γ → ∀ q, separable_element (γ.map (· q))
def good_element_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => ∀ (P : triplet_structure e) b γ, cartan_matrix_condition P b γ → separable_element b ∧ ∀ η j, eigenvector_equation P γ η j → separable_element j
def section_retraction_structure (D : data_bundle_almost_complex_lattice_automorphic) (t : vec_2 D.n ℤ) (θ : sq_matrix D.n ℚ) (N : ℕ) : Prop := matrix_degree_bounded.multiplier_structure D D N θ ∧ θ ∈ Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat t)} ∧
  ∀ m : ℕ, 0 < m → ad D.L ℚ (cast_vec_int_to_rat t) ∈ Algebra.adjoin ℚ {θ ^ m} ∧ ∀ a, θ ^ m *ᵥ a = a ↔ ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ a = 0
def bounded_theta_existence_p_adic_valuation_galois_2 : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y ∈ D.X, ∀ (t : vec_2 D.n ℤ) (B : ℕ), (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 →
  ∃ θ, ∃ N ≤ (B + 2) ^ c, section_retraction_structure D t θ N
def operator_trace_invariance : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D C p _} e c => ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (P : triplet_structure e) b γ u, 2 < q.1.1 → cartan_matrix_condition P b γ →
  C.is_Galois_equivariant_pair e.v.σ P.y P.y u → structure_good_function u γ → uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D q.1.1 P.y → congruent_mod_n q.1.1 (u q.1.1) 1 →
  (∃ η ∈ e.good_p_adic_elements, approximable_by_witness P (P.mul_preservation η) ∧ η * γ = γ * η ∧ orthogonality_at_prime_q D q η) ∧ ∀ t θ N, Nat.Coprime N p → section_retraction_structure D t θ N →
    ad D.L ℝ P.y *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 → uniform_diophantine_structural_data.structure_morphism q.1.1 u t → ∃ η ∈ e.good_p_adic_elements, approximable_by_witness P (P.mul_preservation η) ∧ η * γ = γ * η ∧ orthogonality_at_prime_q D q η ∧
      η *ᵥ combined_param p (cast_vec_int_to_rat t) = combined_param p (cast_vec_int_to_rat t) ∧ nilpotent_mod_p_condition ((q.1.1 * N) ^ (q.1.1 * N * p) ^ c) η ∧ ∃ j, unit_norm_condition_p_adic_valuation_galois_2 ((q.1.1 * N) ^ j) η
def existence_x : Prop := universal_property_over_primes fun e _ => ∀ (b : sq_matrix e.s.N e.K) (s : Finset (sq_matrix e.s.N e.K)), b ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ → separable_element b → b.map e.σ = b →
  (∀ j ∈ s, j ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring ∧ separable_element j ∧ j.map e.σ = j ∧ j * b = b * j ∧ (∀ j' ∈ s, j * j' = j' * j) ∧
    ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) → ∃ ϱ, e.toroidal_decomposition_data ⊤ ϱ ∧ e.is_toroidal_homomorphism ϱ b ∧ ∀ j ∈ s, e.is_toroidal_homomorphism ϱ j
structure frobenius_structure (Y : ℕ → triplet_structure e → sq_matrix e.s.N e.K → triplet_structure e → Prop) (c : ℕ) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l) (P : triplet_structure e) (b : sq_matrix e.s.N e.K)
    (γ : sq_matrix D.n (contraction_like_map p)) (ϱ : sq_matrix e.s.N ℂ) (N f : ℕ) (h₁ : sq_matrix e.s.N e.K) (Q Z : triplet_structure e) (Δ : uniformizer_structure Λ Q) : Prop where
  y : Y N P h₁ Q ∧ e.full_theorem_hypotheses_bundle Λ e.μ b h₁
  on : Z.a ∈ unit_approximation_set D p 3 ∧ ∃ ev g, Δ.is_pull_family (p ^ (-1 / c : ℝ)) Z ev g
  unit : ∃ c x h, shift_le_x Z c x h ∧ Lie.is_good_transform e.H.L h
  fix : ∀ η j, eigenvector_equation P γ η j → e.is_toroidal_homomorphism ϱ j → Eq (Z.mul_preservation η) (Z.apply_group_element_at_index j)
  frob : 0 < f ∧ f ≤ p ^ c ∧ f ∣ frobenius_lift_framework.dvd_map c p ∧ ∀ i, ∃ u u', C.is_Galois_equivariant_pair (e.v.σ ^ (f * i)) Z.y Z.y u ∧ structure_good_function u u' ∧
    u' * Z.a = Z.a * γ ^ (f * i)
def secondary_implication_prop : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e c => ∀ c₀ Y, approximation_scheme_axioms e c₀ Y → ∀ Λ P b γ ϱ (B : ℕ), cartan_matrix_condition P b γ → e.full_theorem_hypotheses_bundle Λ e.μ b 1 → e.toroidal_decomposition_data Λ ϱ →
  e.is_toroidal_homomorphism ϱ b → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ f h₁ Q Z Δ, frobenius_structure Y c Λ P b γ ϱ (c * (B + 1)) f h₁ Q Z Δ
def tate_curve_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ (Z : triplet_structure e) c x h η j q, shift_le_x Z c x h → Lie.is_good_transform e.H.L h → η ∈ e.good_p_adic_elements →
  j ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ → Eq (Z.mul_preservation η) (Z.apply_group_element_at_index j) →
  orthogonality_at_prime_q D q η → ∃ 𝔱 δ d, is_maximal_toroidal_subalgebra D 𝔱 Z.y ∧ is_toroidal_homomorphism D 𝔱 δ ∧ Nat.Coprime d p ∧ matrix_degree_bounded.multiplier_structure D D d δ ∧ semiconj_map p δ * Z.a = Z.a * η ∧
    e.C j * Z.E = Z.E * matrix_degree_bounded.le_pow_base_bound δ ∧ (∀ a, δ *ᵥ a = a → a ∈ 𝔱) ∧ D.n ≤ ((η - 1).map (· q)).rank + Module.finrank ℚ 𝔱 ∧
    (∀ g ∈ e.good_p_adic_elements, g * η = η * g → ∀ a ∈ 𝔱, (Z.a * g) *ᵥ Z.a⁻¹ *ᵥ combined_param p a = combined_param p a) ∧
    ∀ ϱ, e.toroidal_decomposition_data ⊤ ϱ → e.is_toroidal_homomorphism ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) ∧
      ∀ j' ∈ algebraic_group_decomposition.G e.H ⊤ ⊤, j'.map e.σ = j' → j' * j = j * j' → e.is_toroidal_homomorphism ϱ j'

def product_at_index_definition (D : data_bundle_almost_complex_lattice_automorphic) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (y : vec_2 D.n ℝ) : Set (vec_2 D.n ℂ) := {a | ad D.L ℂ (fun i => (t i : ℂ)) *ᵥ a = 0 ∧
  ∀ x ∈ D.shifted_set U y, D.pm x *ᵥ a ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie U : Set (vec_2 D.n ℝ)))}
def weight_support_condition_p_adic_valuation_galois_2 (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l) (P : triplet_structure e) : Prop :=
  P.E.mulVec '' product_at_index_definition D U t P.y = {a | ∀ i, a i ≠ 0 → e.H.wt i ∈ Λ}
def field_data (D : data_bundle_almost_complex_lattice_automorphic) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (y : vec_2 D.n ℝ) : Prop := D.good_sequence_properties U y ∧ cast_vec_int_to_rat t ∈ U ∧
  (∀ a ∈ U, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ a = 0) ∧ (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ b = 0 →
    ad D.L ℚ a *ᵥ b = 0) ∧ ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U
def global_field_bound (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → Lie.finite_dg_structure D.L → ∀ (g : local_data_structure_weight_decomposition_proximity D (S.C D)) (ζ : ℂ), IsAlgebraic ℚ ζ → ∃ c : ℕ,
  ∀ y k η U t (B : ℕ), (S.C D).monotone_predicate_le k y →
  (S.C D).bounded_growth_embeddings k y η → field_data D U t y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → (∀ i, |t i| ≤ B) → ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁),
    0 < r ∧ ζ ∈ k₁ ∧ Real.log r ≤ (Module.finrank ℚ k + η + B + 2) ^ c ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧ ∀ (p : ℕ) [Fact p.Prime] (e : p_adic_data_structure D (S.C D) p), e.tolocal_data_structure_weight_decomposition_proximity = g → ¬ p ∣ r →
      (∀ a ∈ k₁, e.v.σ a = a) → uniform_diophantine_structural_data.good_function_structure_probabilistic_independence_bounds (S.C D) e.v y ∧ ∀ (P : triplet_structure e) b γ, P.y = y → cartan_matrix_condition P b γ →
        ∃ E b' Λ, cartan_matrix_condition (⟨y, 1, E⟩ : triplet_structure e) b' γ ∧ weight_support_condition_p_adic_valuation_galois_2 U t Λ (⟨y, 1, E⟩ : triplet_structure e)
def weight_lattice_extension : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ U t Λ (P : triplet_structure e) b γ η j ϱ, field_data D U t P.y → weight_support_condition_p_adic_valuation_galois_2 U t Λ P → cartan_matrix_condition P b γ → eigenvector_equation P γ η j →
  η *ᵥ combined_param p (cast_vec_int_to_rat t) = combined_param p (cast_vec_int_to_rat t) → (∀ a ∈ U, η *ᵥ combined_param p a ∈ Submodule.span (contraction_like_map p) (combined_param p '' (U : Set (vec_2 D.n ℚ)))) →
  e.toroidal_decomposition_data ⊤ ϱ → e.is_toroidal_homomorphism ϱ b → e.is_toroidal_homomorphism ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) →
  (∃ k ∈ algebraic_group_decomposition.G e.H Λ e.W.toSubring, b = k * e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ) ∧ ∃ bound_3, e.toroidal_decomposition_data Λ bound_3 ∧ ∀ g, e.is_toroidal_homomorphism ϱ g → e.is_toroidal_homomorphism bound_3 g
def height_bound_condition_valuation_equivalence_asymptotics (C : D.galois_descent_data_approximation_admissibility) (v : rule_entry p) (j a : ℕ) : Prop := ∃ k : ℕ, (∀ i, D.symplectic_change_of_basis 3 k fun y => C.θ 3 y i) ∧ ∀ α, matrix_degree_bounded.multiplier_structure D D (p ^ j) α →
  ∀ y ∈ D.X, ∀ y' ∈ D.X, frobenius_lift_framework.trace_JAJA C v (matrix_degree_bounded.transpose_2 α y) * (v.ν (D.twisted_determinant (matrix_degree_bounded.le_pow_base_bound α) y') ^ k * frobenius_lift_framework.trace_JAJA C v y') ≤
    p ^ a * (frobenius_lift_framework.trace_JAJA C v (matrix_degree_bounded.transpose_2 α y') * (v.ν (D.twisted_determinant (matrix_degree_bounded.le_pow_base_bound α) y) ^ k * frobenius_lift_framework.trace_JAJA C v y))
def valuation_bound_existence_p_adic_valuation_galois_2 : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ C _ _} e _ => ∀ j, ∃ a, height_bound_condition_valuation_equivalence_asymptotics C e.v j a
def ultrametric_germ_davenport (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → Lie.finite_dg_structure D.L → ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (v : rule_entry p) j, c < p →
  height_bound_condition_valuation_equivalence_asymptotics (S.C D) v j ((j * p + 2) ^ c)
def power_series_order_bound : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D C p _} e c => ∀ c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a, 0 < c₀ → 0 < c₁ → approximation_scheme_axioms e c₀ Y →
  field_data D U t P.y → weight_support_condition_p_adic_valuation_galois_2 U t Λ P →
  cartan_matrix_condition P b γ → (∃ k ∈ algebraic_group_decomposition.G e.H Λ e.W.toSubring, b = k * e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ) → frobenius_structure Y c₁ Λ P b γ ϱ N f h₁ Q Z Δ → height_bound_condition_valuation_equivalence_asymptotics C e.v (2 * N) a →
  ∃ x ∈ D.shifted_set U P.y, ∃ (w : ℕ → gl_int D.n) (w' : sq_matrix D.n (contraction_like_map p)) (E : symplectic_change_of_basis e), w' ∈ unit_approximation_set D p 3 ∧ structure_good_function (fun M => (w M).1) w' ∧
    projector_pair_structure (p ^ (2 * N)) ⟨x, w'⁻¹, E⟩ Z ∧ ∀ M, OpSubgroupStructure p M → (w M ∈ D.tag_of 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, map_int_to_rat (w M).1 *ᵥ a ∈ U) ∧
      ∀ E', (c₀ * c₁ * (a + 1) * p ^ (N + 1)) ^ c ≤ E' →
        frobenius_lift_framework.matrix_reduction_relation C e.v E' M P.y (multiplicative_action_instance (w M) x) ∧ frobenius_lift_framework.matrix_reduction_relation C e.v E' M (multiplicative_action_instance (w M) x) P.y

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2

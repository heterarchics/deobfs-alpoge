import Proofs.frobenius_height_conjecture_2
import Proofs.nilpotent_exponential_lattice
import Proofs.matrix_determinant_diophantine
import Proofs.transfer_structure_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix Complex NumberField Filter Topology
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling Eqv OpSubgroupStructure integrated matrix_reduction_relation)
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero)
open matrix_determinant_diophantine_approximation (exists_good_decomposition_basis_existence_decomposition map_ofReal_formula)
open E hiding existence_of_c_n bounded_norm_at_origin_property def_conjecture_hypothesis_coercions_4 real_field_extension_bound reduction_existence Ext ext_implies_property_a main_implication_2_frobenius_height_conjectures main_implication_4_frobenius_height_conjectures predicate_a_implies_predicate_b main_implication_5_frobenius_height_conjectures vanishing_limit_property congruence_sequence_property construction_condition boolean_formula good_element_structure_valuation_integral_closure_convergence
open Top (is_zero_or_monomial good_subspace_with_prime_rank)
variable (S : zeta_measure_structure)

def existence_of_c_n : Prop := ∀ D, Top.is_zero_or_monomial D → ∃ c n : ℕ, ∀ y k η, (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).is_Galois_equivariant_pair σ y y u → congruent_mod_n N (u N) 1
def reduction_existence : Prop := ∀ D₁ : data_bundle_almost_complex_lattice_automorphic, irreducibility_and_nonzero D₁ → (¬ ∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure D₁.L D₁.y₀ g m)) →
  ∃ (D : data_bundle_almost_complex_lattice_automorphic) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ) (X : ℕ), good_subspace_with_prime_rank D (LinearMap.range ι.mulVecLin) ∧ exists_good_decomposition_basis_existence_decomposition D ∧ theta_functoriality D₁ D ι 1 X
def bounded_norm_at_origin_property : Prop := ∀ D, Top.is_zero_or_monomial D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧
  ∀ p (v : rule_entry p) y γ, diophantine_valuation_approximation.has_relatively_compact_range v → uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → congruent_mod_n r₀ (γ r₀) 1 → c < p → v.σ ζ = ζ →
  uniform_diophantine_structural_data.good_function_structure_probabilistic_independence_bounds (S.C D) v y → (S.C D).is_Galois_equivariant_pair v.σ y y γ → ∀ l : ℕ, l.Prime → ∃ (e q : ℕ) (w : ℕ → gl_int D.n) (δ η : sq_matrix D.n ℚ),
    0 < e ∧ q ≤ p ^ c ∧ (l ∣ q → l = p) ∧
    D.Hom D η ∧ (∃ x ∈ D.X, integrality_conditions_main η x = x) ∧ (∃ j, is_clearable_by_scaling (q * p ^ j) η) ∧ IsIntegral ℤ ((q : ℚ) • η) ∧ δ ∈ Algebra.adjoin ℚ {η} ∧ (minpoly ℚ η).Separable ∧
    (∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℚ, (∀ i : ℕ, MvPolynomial.eval (fun a => (δ ^ i) a.1 a.2) Q = 0) →
      MvPolynomial.eval (fun a => η a.1 a.2) Q = 0) ∧
    ∀ M, OpSubgroupStructure p M → w M ∈ D.tag_of 3 ∧ (∀ M', OpSubgroupStructure p M' → M ∣ M' → congruent_mod_n M (w M).1 (w M').1) ∧
      Eqv p M (map_int_to_rat (w M).1 * δ) (map_int_to_rat (γ M ^ e * (w M).1))
def def_conjecture_hypothesis_coercions_4 : Prop := ∀ D, exists_good_decomposition_basis_existence_decomposition D → ∃ c : ℕ, ∀ x δ N, D.Hom D δ → is_clearable_by_scaling N δ → x ∈ D.X → (∀ y ∈ D.X, integrality_conditions_main δ y = y ↔ y = x) →
  ∃ k, (S.C D).monotone_predicate_le k x ∧ Module.finrank ℚ k ≤ (N + 2) ^ c ∧ (S.C D).bounded_growth_embeddings k x ((N + 2) ^ c)
def real_field_extension_bound : Prop := ∀ D, exists_good_decomposition_basis_existence_decomposition D → ∃ c : ℕ, ∀ y k η U t x (B : ℕ), (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → D.stewart_theorem_identity U y →
  D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → transfer_relation_at_N D U → x ∈ D.shifted_set (D.exists_commute U) y → root_data_structure D (D.exists_commute U) t x → |t ⬝ᵥ transpose_relation D.L ℤ *ᵥ t| ≤ B →
  let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ k', k ≤ k' ∧ (Module.finrank ℚ k' : ℝ) ≤ X ∧ (S.C D).monotone_predicate_le k' x ∧ (S.C D).bounded_growth_embeddings k' x X ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) →
    (S.C D).is_Galois_equivariant_pair σ y y u → (S.C D).is_Galois_equivariant_pair σ x x u' → ∀ N : ℕ, 0 < N → ∀ a, cast_vec_int_to_rat a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i

def local_unipotent_approximation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y (l : ℕ) [Fact l.Prime] (M : ℕ) (Z : vec_2 D.n ℚ_[l]), D.stewart_theorem_identity U y → 0 < M → M.Coprime l →
  Z ∈ Submodule.span ℚ_[l] ((fun (x : vec_2 D.n ℚ) i => (x i : ℚ_[l])) '' (U : Set _)) → IsNilpotent (ad D.L ℚ_[l] Z) → ∀ ε > 0,
    ∃ α ∈ submodule_extension_structure D l M, (∀ a ∈ D.exists_commute U, α *ᵥ a = a) ∧ U.map α.mulVecLin = U ∧ approx_pair_polynomial_approximation_bounds_2 ε (theta_linear_map α) (IsNilpotent.exp (ad D.L ℚ_[l] Z))
structure Ext : Prop where
  lie : Lie.coefficient_valuation_transfer ∧ Lie.function_growth_property ∧ Lie.m_property ∧ Lie.main_inductive_step_property ∧ Lie.prop_canonical_bound ∧ main_lie_classification_prop ∧ domain_transfer_to
  ite_choice : reduction_existence ∧ homomorphism_degree_bound S ∧ minimal_subspace_transfer S ∧ Top.step_5_property
  span_of_algebra_map_image : uniform_diophantine_structural_data.prime_existence_in_cover ∧ diophantine_valuation_approximation.existence_with_prime_r0 S ∧ filtration_structure_module_map_teichmuller_2.existence_with_lie_condition S ∧ uniform_diophantine_structural_data.unipotent_approximation_property S ∧ uniform_diophantine_structural_data.valuation_subring_condition_uniform_diophantine_structural_data S ∧ existence_of_c_n S
  w : matrix_determinant_diophantine_approximation.parametric_transfer_property S ∧ matrix_determinant_diophantine_approximation.extension_rank_statement ∧ matrix_determinant_diophantine_approximation.transcendence_flatness_framework ∧ matrix_determinant_diophantine_approximation.algebraic_closure
  ar : dedekind_zeta_nonvanishing ∧ arc_relation_property ∧ discriminant_log_bound_frobenius_height_conjectures S ∧ base_data_existence_prop S ∧ p_adic_approximation_property_frobenius_height_conjectures_2 ∧ separable_minpoly_factorization ∧ nilpotent_exp_approximation ∧ local_unipotent_approximation

section
variable {l : ℕ} [Fact l.Prime] {D : data_bundle_almost_complex_lattice_automorphic}
def structure_good_function {n : ℕ} (u : ℕ → sq_matrix n ℤ) (g : sq_matrix n ℚ_[l]) : Prop := Tendsto (fun j => (u (l ^ j)).map (Int.cast : ℤ → ℚ_[l])) atTop (𝓝 g)
def auxiliary_structure_hypotheses_transcendence_flatness_framework {n : ℕ} (L : structure_alt_jac n) (g : sq_matrix n ℚ_[l]) (a : vec_2 n ℚ_[l]) : Prop := ∃ m : ℕ, 0 < m ∧
  Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (g ^ (m * l ^ j) - 1)) atTop (𝓝 (ad L ℚ_[l] a))
variable (l) in
def p_adic_span_submodule (C : D.galois_descent_data_approximation_admissibility) (k : vector_field_and_frame_conditions) (y : vec_2 D.n ℝ) : Submodule ℚ_[l] (vec_2 D.n ℚ_[l]) := Submodule.span ℚ_[l]
  {b | ∃ ω ∈ W.commutant_of_lie_element D, ∃ u g a, rep_pair_admissibility C k y u ∧ structure_good_function u g ∧ auxiliary_structure_hypotheses_transcendence_flatness_framework D.L g a ∧ b = theta_linear_map ω *ᵥ a}
end
def p_adic_membership_claim : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y k U, (S.C D).monotone_predicate_le k y → valuation_det_bounds D U y → ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U,
  (fun i => (x i : ℚ_[l])) ∈ p_adic_span_submodule l (S.C D) k y

section
variable (D : data_bundle_almost_complex_lattice_automorphic) (Γ : Subgroup (gl_int D.n))
def modular_form_transforms (k : ℕ) (f : vec_2 D.n ℝ → ℂ) : Prop := f ∈ D.tempered_analytic_functions ∧
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (multiplicative_action_instance γ y) = D.twisted_determinant (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def filtration_pair (M : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ D.tag_of M ≤ Γ ∧ Γ ≤ D.tag_of 3
def support_function_maximizer_membership (Z : ℕ) (Ξ : Finset (vec_2 D.n ℝ)) : Prop := ∀ y ∈ Ξ, y ∈ D.X ∧ ∀ y' ∈ Ξ, ∀ γ ∈ Γ,
  Z * ((multiplicative_action_instance γ y' - y) ⬝ᵥ D.real_quadratic_operator y *ᵥ (multiplicative_action_instance γ y' - y)) < 1 → γ = 1 ∧ y' = y
def torus_chart_compatibility (U : nat_le_mul_class D.n) (x : vec_2 D.n ℝ) (δ : ℕ) : Prop := D.compatible_tau_lie U x ∧ D.product_height U x < good_dim D.L D.y₀ ∧
  ∀ (k : ℕ) (f : Fin (δ * (k + 1) ^ D.product_height U x + 1) → vec_2 D.n ℝ → ℂ), (∀ i, modular_form_transforms D Γ k (f i)) →
    ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ D.shifted_set U x, ∑ i, a i * f i y = 0
def covering_by_dependence (Ξ : Set (vec_2 D.n ℝ)) (δ : ℕ) : Prop := ∃ (m : ℕ) (U : Fin m → nat_le_mul_class D.n) (x : Fin m → vec_2 D.n ℝ) (d : Fin m → ℕ),
  ∑ i, d i ≤ δ ∧ (∀ i, torus_chart_compatibility D Γ (U i) (x i) (d i)) ∧ ∀ y ∈ Ξ, ∃ i, y ∈ jet_universe_contains_special_set Γ (D.shifted_set (U i) (x i))
end

abbrev compatible_embedding_structure (D₀ D : data_bundle_almost_complex_lattice_automorphic) := Matrix (Fin D.n) (Fin D₀.n) ℚ
section
variable {D₀ D : data_bundle_almost_complex_lattice_automorphic} (Γ : Subgroup (gl_int D.n)) (M : ℕ) (A : Finset (compatible_embedding_structure D₀ D))
abbrev isomorphism_data_affine_map_intertwining (D₀ : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) := Submonoid (sq_matrix D₀.n (ZMod (M ^ 3)))
def ad_invariant_submodule_filtration_weight_decomposition (𝒢 : isomorphism_data_affine_map_intertwining D₀ M) : Prop := ∀ γ₀ ∈ D₀.tag_of 3, γ₀.1.map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢 →
  ∀ α ∈ A, ∃ β ∈ A, ∃ γ ∈ Γ, α * map_int_to_rat γ₀.1 = map_int_to_rat γ.1 * β
def auxiliary_large_condition (n : ℕ) (X : ℝ) : Prop := irreducibility_and_nonzero D ∧ D.n ≤ n ∧ filtration_pair D Γ M ∧ 2 ≤ X ∧ Real.log M ≤ X ∧ Real.log A.card ≤ X ∧
  ∃ (ι : compatible_embedding_structure D₀ D) (Y : ℕ), theta_functoriality D₀ D ι Y Y ∧ (Y : ℝ) ≤ X ∧ ∀ α ∈ A, theta_functoriality D₀ D α M Y ∧ (∀ i j, (α i j).den ∣ M) ∧
    (∀ ω ∈ W.commutant_of_lie_element D₀, ∃ ω' ∈ W.commutant_of_lie_element D, α * ω = ω' * α ∧ ι * ω = ω' * ι) ∧
    ∀ a, (M : ℚ) • cast_vec_int_to_rat a ∈ Submodule.span ℤ {v | ∃ z x, commutant_of_lie_element D ⊤ z ∧ v = map_int_to_rat z *ᵥ α *ᵥ cast_vec_int_to_rat x}
def complex_structure_data (𝒢 : isomorphism_data_affine_map_intertwining D₀ M) (k : vector_field_and_frame_conditions) (X : ℝ) (y : vec_2 D₀.n ℝ) : Prop := (S.C D₀).monotone_predicate_le k y ∧ (S.C D₀).bounded_growth_embeddings k y X ∧
  (Module.finrank ℚ k : ℝ) ≤ X ∧ ∀ u, rep_pair_admissibility (S.C D₀) k y u → (u (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
def existence_large_set (p p' E Z R : ℕ) (x : vec_2 D₀.n ℝ) : Prop := ∀ g : compatible_embedding_structure D₀ D → sq_matrix D₀.n ℚ, (∀ α, ∃ a b, p ^ a ≤ E ∧ p' ^ b ≤ E ∧
  D₀.Hom D₀ (g α) ∧ is_clearable_by_scaling (p ^ a * p' ^ b) (g α) ∧ Eqv (p * p') (M ^ 3) (g α) 1) →
    ∃ Ξ : Finset _, R ≤ Ξ.card ∧ support_function_maximizer_membership D Γ Z Ξ ∧ ∀ b ∈ Ξ, ∃ α ∈ A, b = integrality_conditions_main (α * g α) x
end
def prop_step_bound_20_to_40 : Prop := ∀ D₀, exists_good_decomposition_basis_existence_decomposition D₀ → ∀ n, ∃ c : ℕ, ∀ D X Γ M (A : Finset (compatible_embedding_structure D₀ D)) 𝒢 k x y x' p p' (v : rule_entry p) (v' : rule_entry p')
  (E Z δ R : ℕ), auxiliary_large_condition Γ M A n X → ad_invariant_submodule_filtration_weight_decomposition Γ M A 𝒢 → complex_structure_data S M 𝒢 k X x → complex_structure_data S M 𝒢 k X y → complex_structure_data S M 𝒢 k X x' → p ≠ p' →
  M.Coprime (p * p') → (E + Z + p + p' : ℝ) ≤ X → matrix_reduction_relation (S.C D₀) v E (M ^ 3) x y → matrix_reduction_relation (S.C D₀) v' E (M ^ 3) y x' →
  covering_by_dependence D Γ {b | ∃ α ∈ A, b = integrality_conditions_main α x} δ → existence_large_set Γ M A p p' E Z R x' → (R : ℝ) ≤ δ * X ^ c

def is_integer_matrix_integer_matrix_properties {ι : Type} (x : ι → ℂ) : Prop := ∀ i, IsIntegral ℤ (x i)
section
variable (D : data_bundle_almost_complex_lattice_automorphic)
def closure_transfer_across_spans (U : nat_le_mul_class D.n) : nat_le_mul_class D.n := Submodule.span ℚ {b | ∃ ω ∈ W.commutant_of_lie_element D, ∃ a ∈ U, b = ω *ᵥ a}
def complex_analytic_bound (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) : nat_le_mul_class D.n := D.exists_commute U ⊓ LinearMap.ker (ad D.L ℚ (cast_vec_int_to_rat t)).mulVecLin
structure height_growth_structure (y : vec_2 D.n ℝ) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (B : ℕ) : Prop where
  energy_minus_max_def : valuation_det_bounds D U y ∧ ∃ N ≤ B, D.valuation_divisibility_property_bounded_integer_matrix_constructions (closure_transfer_across_spans D U) N
  linear_form_in_ideal : root_data_structure D (D.exists_commute U) t y ∧ (∀ i, |t i| ≤ B) ∧ ∀ a ∈ complex_analytic_bound D U t, ∀ b, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0
def circuit_element (U : nat_le_mul_class D.n) (e : sq_matrix D.n ℂ) : Prop := e * e = e ∧ eᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * e ∧ Minimal (fun V : Submodule ℂ _ =>
  V ≠ ⊥ ∧ V ≤ cons_bit (closure_transfer_across_spans D U) ∧ ∀ a ∈ closure_transfer_across_spans D U, ∀ b ∈ V, map_ofReal_formula (ad D.L ℚ a) *ᵥ b ∈ V) (LinearMap.range e.mulVecLin)
structure toroidal_decomposition_data (y : vec_2 D.n ℝ) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (E : ℕ) (x : vec_2 D.n ℝ) (𝔱 : nat_le_mul_class D.n) (δ : sq_matrix D.n ℚ) : Prop where
  tor : D.good_sequence_properties 𝔱 x ∧ D.exists_commute 𝔱 = 𝔱 ∧ ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a
  reg : D.Hom D δ ∧ (∃ N ≤ E, is_clearable_by_scaling N δ) ∧ (minpoly ℚ δ).Separable ∧ D.n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱
  sub : x ∈ D.shifted_set (closure_transfer_across_spans D U) y ∧ 𝔱 ≤ closure_transfer_across_spans D U ⊔ complex_analytic_bound D U t
def irreducible_set_property (K : vector_field_and_frame_conditions) (e : sq_matrix D.n ℂ) (𝔱 : nat_le_mul_class D.n) : Prop := ∀ ν ∈ cons_bit 𝔱, e *ᵥ ν = ν → ν ≠ 0 →
  (∀ z ∈ spectrum ℂ (ad D.L ℂ ν), ∃ q : ℚ, z = q) → ∀ a ∈ cons_bit 𝔱,
    e *ᵥ a ∈ Submodule.span ℂ {b | ∃ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) ∧ b = σ ∘ ν}
def structure_lt_m {G : Type} [Group G] (ρ : G → ℕ → sq_matrix D.n ℤ) : Prop := ∀ g, congruent_mod_n 3 (ρ g 3) 1 ∧ ∀ N, 0 < N → congruent_mod_n N (ρ 1 N) 1 ∧
  (∀ N', N' ∣ N → congruent_mod_n N' (ρ g N') (ρ g N)) ∧ (∀ h, congruent_mod_n N (ρ (g * h) N) (ρ g N * ρ h N)) ∧
  (∀ a, congruent_mod_n N (ρ g N * ad D.L ℤ a) (ad D.L ℤ (ρ g N *ᵥ a) * ρ g N)) ∧ ∀ z, commutant_of_lie_element D ⊤ z → congruent_mod_n N (ρ g N * z) (z * ρ g N)
end
def scalar_congruence_on_submodule {n : ℕ} (V : nat_le_mul_class n) (u : ℕ → sq_matrix n ℤ) : Prop := ∀ N : ℕ, 0 < N → ∀ a, cast_vec_int_to_rat a ∈ V → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i
section
variable {D D' : data_bundle_almost_complex_lattice_automorphic} (ψ : Matrix (Fin D'.n) (Fin D.n) ℂ)
structure paired_relation_structure (U : nat_le_mul_class D.n) (U' : nat_le_mul_class D'.n) (β : compatible_embedding_structure D D') (e : sq_matrix D.n ℂ) (e' : sq_matrix D'.n ℂ) : Prop where
  fac : circuit_element D U e ∧ circuit_element D' U' e'
  iso : U.map β.mulVecLin = U' ∧ ∀ a ∈ U, (β *ᵥ a = 0 → a = 0) ∧ ∀ b ∈ U, β *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (β *ᵥ a) *ᵥ β *ᵥ b
  psi : ψ * e = ψ ∧ ∀ a ∈ cons_bit U, ψ *ᵥ a = e' *ᵥ map_ofReal_formula β *ᵥ a
def orthogonal_idempotent_decomposition_spectral_decomposition_core (p E : ℕ) (δ : sq_matrix D.n ℚ) : Prop := ∃ q ≤ E, 0 < q ∧ ∃ j : ℕ, ∀ π ∈ Algebra.adjoin ℂ {map_ofReal_formula δ}, π * π = π →
  ∀ a, is_integer_matrix_integer_matrix_properties (ψ *ᵥ a) → is_integer_matrix_integer_matrix_properties (((q * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ a)
def scaled_integrality (q N : ℕ) : Prop := 0 < N ∧ ∃ j : ℕ, ∀ i, is_integer_matrix_integer_matrix_properties ((((N * q ^ j : ℕ) : ℂ) • ψ) i)
end
def main_conclusion_scheme (Q : ℕ → ∀ {D D' : data_bundle_almost_complex_lattice_automorphic}, Matrix (Fin D'.n) (Fin D.n) ℂ → sq_matrix D.n ℂ → vec_2 D.n ℝ → nat_le_mul_class D.n → vec_2 D.n ℤ → ℝ → Prop) : Prop :=
  ∀ D U₀ D' h_u0_property, good_subspace_with_prime_rank D U₀ → exists_good_decomposition_basis_existence_decomposition D → good_subspace_with_prime_rank D' h_u0_property → ∃ c : ℕ, ∀ y ∈ real_span_lie U₀, ∀ y' ∈ real_span_lie h_u0_property, ∀ k η U U' t (B : ℕ) β e e' ψ,
    (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → (S.C D').monotone_predicate_le k y' → (S.C D').bounded_growth_embeddings k y' η → height_growth_structure D y U t B → valuation_det_bounds D' U' y' →
    (∃ N ≤ B, D'.valuation_divisibility_property_bounded_integer_matrix_constructions (closure_transfer_across_spans D' U') N) → paired_relation_structure ψ U U' β e e' → (∀ σ u u', (∀ a ∈ k, σ a = a) → (S.C D).is_Galois_equivariant_pair σ y y u →
      (S.C D').is_Galois_equivariant_pair σ y' y' u' → transfer_structure_congruence.matrix_congruence_compatibility u u' U β β) → Q c ψ e y U t (Module.finrank ℚ k + η + B + 2)
def proportional_to_algebraic : Prop := main_conclusion_scheme S fun c _ _ ψ _ _ _ _ X => ∃ N, scaled_integrality ψ 1 N ∧ (N : ℝ) ≤ X ^ c
def main_existence_statement_lie_adjugation_intertwining : Prop := ∀ f : ℕ, main_conclusion_scheme S fun c D _ ψ e y U t X => ∀ (K : vector_field_and_frame_conditions) [NumberField K] (r : ℕ), Module.finrank ℚ K ≤ f → 0 < r →
  ∃ (p : ℕ) (v : rule_entry p) (E : ℕ) (P : Polynomial ℚ), ¬ p ∣ r ∧ (p + E : ℝ) ≤ (X + Real.log |(discr K : ℝ)| + Real.log r) ^ c ∧
    ∀ M, OpSubgroupStructure p M → ∃ x 𝔱 δ, minpoly ℚ δ = P ∧ toroidal_decomposition_data D y U t E x 𝔱 δ ∧ orthogonal_idempotent_decomposition_spectral_decomposition_core ψ p E δ ∧ irreducible_set_property D K e 𝔱 ∧
      matrix_reduction_relation (S.C D) v E M x y ∧ matrix_reduction_relation (S.C D) v E M y x
def reduction_and_galois_descent : Prop := ∀ D D' : data_bundle_almost_complex_lattice_automorphic, exists_good_decomposition_basis_existence_decomposition D → ∃ n : ℕ, ∀ j : ℕ, ∃ c : ℕ, ∀ y y' U U' t (B : ℕ) β e e' ψ (P : Polynomial ℚ),
  height_growth_structure D y U t B → valuation_det_bounds D' U' y' → (∃ N ≤ B, D'.valuation_divisibility_property_bounded_integer_matrix_constructions (closure_transfer_across_spans D' U') N) → paired_relation_structure ψ U U' β e e' → ∃ (K : vector_field_and_frame_conditions) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ ∀ p (E : ℕ) x 𝔱 δ, p.Prime → minpoly ℚ δ = P → toroidal_decomposition_data D y U t E x 𝔱 δ → orthogonal_idempotent_decomposition_spectral_decomposition_core ψ p E δ →
    (discr K).natAbs ≤ (B + E + 2) ^ c ∧ ∀ p' x' hecke_witness δ' N, p'.Prime → p ≠ p' → (p * p').Coprime 3 → toroidal_decomposition_data D y U t E x' hecke_witness δ' →
    orthogonal_idempotent_decomposition_spectral_decomposition_core ψ p' E δ' → irreducible_set_property D K e hecke_witness → IsLeast {N | scaled_integrality ψ (p * p') N} N → N ≤ (B + E + p + p' + 2) ^ c ∨
      ∃ (D₁ : data_bundle_almost_complex_lattice_automorphic) (Γ : _) (M : ℕ) (A : Finset (compatible_embedding_structure D D₁)) (𝒢 : _) (Y d R : ℕ), auxiliary_large_condition Γ M A n Y ∧ ad_invariant_submodule_filtration_weight_decomposition Γ M A 𝒢 ∧
        M.Coprime (p * p') ∧ M ≤ N ^ c ∧
        B + E + p + p' ≤ Y ∧ d * Y ^ j < R ∧ covering_by_dependence D₁ Γ {b | ∃ α ∈ A, b = integrality_conditions_main α x} d ∧ existence_large_set Γ M A p p' E Y R x' ∧
        ∀ (G : Type) [Group G] ρ ρ', structure_lt_m D (G := G) ρ → ((∀ g, scalar_congruence_on_submodule 𝔱 (ρ g)) ∨ (∀ g, scalar_congruence_on_submodule hecke_witness (ρ g)) ∨ (structure_lt_m D' ρ' ∧
          ∀ g, perm_agreeing_below (ρ g) U U ∧ scalar_congruence_on_submodule (complex_analytic_bound D U t) (ρ g) ∧ transfer_structure_congruence.matrix_congruence_compatibility (ρ g) (ρ' g) U β β)) →
          ∃ G₁ : Subgroup G, G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
def bad_reduction_condition : Prop := ∀ D U₀, good_subspace_with_prime_rank D U₀ → ∃ c : ℕ, ∀ y ∈ real_span_lie U₀, ∀ k η U, (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → valuation_det_bounds D U y →
  ∃ N, D.valuation_divisibility_property_bounded_integer_matrix_constructions (closure_transfer_across_spans D U) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def eigenspace_decomposition_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y, valuation_det_bounds D U y → transfer_relation_at_N D (closure_transfer_across_spans D U) ∧ ∀ e V x 𝔱, circuit_element D U e → D.good_sequence_properties V y → (∀ a ∈ V, ∀ b ∈ closure_transfer_across_spans D U, ad D.L ℚ a *ᵥ b ∈ closure_transfer_across_spans D U) →
  x ∈ D.shifted_set V y → D.good_sequence_properties 𝔱 x → D.exists_commute 𝔱 = 𝔱 → 𝔱 ≤ V → let H := LinearMap.range e.mulVecLin
  let C := ⨅ a ∈ H, LinearMap.ker (ad D.L ℂ a).mulVecLin
  let w := fun a (z : ℂ) => Module.End.eigenspace (ad D.L ℂ a).mulVecLin z
  4 ≤ Module.finrank ℂ ↥(H ⊓ cons_bit 𝔱) ∧ ∃ (ε : sq_matrix D.n ℂ) (σ : ℂ ≃+* ℂ) (μ ν : _), ε * ε = ε ∧ ε * e = e ∧
    ε ∈ Submodule.span ℂ (map_ofReal_formula '' W.commutant_of_lie_element D) ∧ (∀ ω ∈ W.commutant_of_lie_element D, ∃ z : ℂ, ε * map_ofReal_formula ω = z • ε) ∧ μ = ε *ᵥ (σ ∘ (-I • unit_conjugate x)) ∧
    (∀ a b c, ε *ᵥ a = a → (∀ s ∈ cons_bit 𝔱, (∃ z, a ∈ w s z) ∧ ∃ z, b ∈ w s z) → a ∉ cons_bit 𝔱 → c = ad D.L ℂ a *ᵥ b → c ∉ cons_bit 𝔱 →
      ad D.L ℂ a *ᵥ c = 0) ∧ ν ∈ cons_bit 𝔱 ∧ ε *ᵥ ν = ν ∧ ⨆ i : ℤ, w ν i = ⊤ ∧
    Module.finrank ℂ ↥(C ⊓ w μ 1) < Module.finrank ℂ ↥(H ⊓ w μ 1) ∧ ((μ ∈ H ∧ ⨆ i : ℤ, w ν (2 * i) = H ⊔ C) ∨
      ((w ν 0).map ε.mulVecLin = H ⊔ (cons_bit 𝔱).map ε.mulVecLin ∧ Module.finrank ℂ ((cons_bit 𝔱).map ε.mulVecLin) ≤ 7))

def ext_implies_property_a : Prop := Ext S → bounded_norm_at_origin_property S
def ext_implies_eigenspace_condition : Prop := Ext S → eigenspace_decomposition_condition
def predicate_a_implies_predicate_b : Prop := matrix_determinant_diophantine_approximation.parametric_transfer_property S → real_field_extension_bound S
def predicate_b_implies_predicate_c : Prop := real_field_extension_bound S → def_conjecture_hypothesis_coercions_4 S
def ext_and_predicates_implies_lie_adjugation_intertwining_2 : Prop := Ext S → def_conjecture_hypothesis_coercions_4 S → eigenspace_decomposition_condition → p_adic_membership_claim S
def bounded_communicator_or_core_implication : Prop := Ext S → bounded_norm_at_origin_property S → p_adic_membership_claim S → eigenspace_decomposition_condition → bad_reduction_condition S
def hypothesis_chain_implies_final : Prop := Ext S → bounded_norm_at_origin_property S → p_adic_membership_claim S → eigenspace_decomposition_condition → main_existence_statement_lie_adjugation_intertwining S
def main_implication_chain_two_group_action_analytic_solution : Prop := Ext S → eigenspace_decomposition_condition → reduction_and_galois_descent
def ext_implies_lie_adjugation_intertwining : Prop := Ext S → prop_step_bound_20_to_40 S
def complex_vanishing_from_base : Prop := def_conjecture_hypothesis_coercions_4 S → main_existence_statement_lie_adjugation_intertwining S → reduction_and_galois_descent → prop_step_bound_20_to_40 S → proportional_to_algebraic S
def prop_field_property_one : Prop := Ext S → eigenspace_decomposition_condition → real_field_extension_bound S → bad_reduction_condition S → proportional_to_algebraic S → definition_coefficient_bounds_4 S
theorem iterated_f_main_conclusion (x : Ext S) (h1 : ext_implies_property_a S) (h2 : ext_implies_eigenspace_condition S) (h3 : predicate_a_implies_predicate_b S) (h4 : predicate_b_implies_predicate_c S) (h5 : ext_and_predicates_implies_lie_adjugation_intertwining_2 S) (reduction_coordinate_height_dichotomy : bounded_communicator_or_core_implication S)
    (h7 : hypothesis_chain_implies_final S) (z_sub_x_ne_zero : main_implication_chain_two_group_action_analytic_solution S) (h_sub_ne_zero : ext_implies_lie_adjugation_intertwining S) (eval_sum_result : complex_vanishing_from_base S) (hd_one_one : prop_field_property_one S) : definition_coefficient_bounds_4 S :=
  have r := h5 x (h4 (h3 x.w.1)) (h2 x)
  hd_one_one x (h2 x) (h3 x.w.1) (reduction_coordinate_height_dichotomy x (h1 x) r (h2 x)) (eval_sum_result (h4 (h3 x.w.1)) (h7 x (h1 x) r (h2 x)) (z_sub_x_ne_zero x (h2 x)) (h_sub_ne_zero x))
end almost_complex_lattice_automorphic.lie_adjugation_intertwining

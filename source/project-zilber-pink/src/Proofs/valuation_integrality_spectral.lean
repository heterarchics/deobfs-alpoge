import Proofs.integral_adjoin_bounds
import Proofs.bounded_approximation
import Proofs.lie_algebra_det_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix NumberField Module
open L (parabolic_automorphism_structure)
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure matrix_reduction_relation)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map transfer_relation_at_N arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness theta_function_properties_trace_identities_and_valuation_bounds analytic_path_structure weight_space_structure)
open matrix_determinant_diophantine_approximation (map_ofReal_formula exists_good_decomposition_basis_existence_decomposition)
open almost_complex_lattice_automorphic.Top (is_zero_or_monomial good_subspace_with_prime_rank)
def main_hypothesis_valuation_integrality_spectral (mm : ℕ) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (y : vec_2 D.n ℝ) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) {p : ℕ} (v : rule_entry p) (E : ℕ) (x : vec_2 D.n ℝ) (w : ℕ → gl_int D.n)
    (𝔱 : nat_le_mul_class D.n) (δ₀ : sq_matrix D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.is_Galois_equivariant_pair v.σ y y γ ∧ uniform_diophantine_structural_data.germ_data_structure C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  fast_growing_bounds_algebraic.bounded_field_degree_framework.def_combined_bound_and_membership mm p E (closure_transfer_across_spans D U ⊔ complex_analytic_bound D U t) t y x γ w 𝔱
def auxiliary_existence_property_valuation_integrality_spectral (mm : ℕ) : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ 𝔱 x B a f d, D.good_sequence_properties 𝔱 x → kernel_structure_data_valuation_integrality_spectral D 𝔱 B a f d → 0 < mm → ∃ d', 0 < d' ∧ d' ≤ (B + 2) ^ c ∧
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), ¬ l ∣ d' → 0 < N → N.Coprime l → ∃ (s : sq_matrix D.n ℚ) (q : ℕ) (A : sq_matrix D.n ℤ), D.Hom D s ∧
    (∀ b ∈ 𝔱, s *ᵥ b = b) ∧ q.Coprime (l * N) ∧ is_clearable_by_scaling q s ∧ (q : ℚ) • (s - 1) = (N : ℚ) • map_int_to_rat A ∧
      s ∈ Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat a)} ∧ respects_quadratic_scaling 0 ⊤ (global_lift_condition l 𝔱) (theta_linear_map (s ^ mm))
variable (S : zeta_measure_structure)
namespace form_preservation_diophantine.N
def good_data_existence {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (y : vec_2 D.n ℝ) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) {p : ℕ} (v : rule_entry p) (E : ℕ) (x : vec_2 D.n ℝ) (w : ℕ → gl_int D.n)
    (𝔱 : nat_le_mul_class D.n) (δ₀ : sq_matrix D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.is_Galois_equivariant_pair v.σ y y γ ∧ uniform_diophantine_structural_data.germ_data_structure C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  fast_growing_bounds_algebraic.bounded_approximation_properties_2.membership_and_invariance_condition p (closure_transfer_across_spans D U ⊔ complex_analytic_bound D U t) t y x w 𝔱
def local_data_structure_local_embedding_approximation_2 {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {k y} (R : galois_representation_structure_valuation_integrality_spectral C k y) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (e : sq_matrix D.n ℂ) (K : vector_field_and_frame_conditions) (N : ℕ) (s : bounded_chart_structure k) : Prop :=
  0 < N ∧ ∀ p (v : rule_entry p) (σ : bounded_chart_structure k) E x w 𝔱 δ₀, v.σ = σ → ¬ p ∣ N → R.differential_matrix_data N σ s → good_data_existence C y U t v E x w 𝔱 δ₀ → good_eta_pair D.L e (etale_and_subring e 𝔱) K
def spectral_character_approximation : Prop := T_valuation_property_template S fun _ D _ k _ R U t _ => ∀ e (K : vector_field_and_frame_conditions) (G₀ : Subgroup (bounded_chart_structure k)), circuit_element D U e → FiniteDimensional ℚ K → G₀.index ≠ 0 →
  ∃ N, ∃ s ∈ G₀, local_data_structure_local_embedding_approximation_2 R U t e K N s
def hypothesis_implies_e : Prop := arc_relation_property → p_adic_membership_claim S → eigenspace_decomposition_condition → spectral_character_approximation S
end form_preservation_diophantine.N
def field_extension_property_valuation_integrality_spectral (mm : ℕ) : Prop := ∀ D U₀, good_subspace_with_prime_rank D U₀ → exists_good_decomposition_basis_existence_decomposition D → ∃ c N₀ : ℕ, 0 < N₀ ∧ ∀ y ∈ real_span_lie U₀, ∀ k η U t (B : ℕ), (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η →
  height_growth_structure D y U t B → let X : ℝ := finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : vector_field_and_frame_conditions), 0 < r ∧ Real.log r ≤ X ^ c ∧ FiniteDimensional ℚ k₁ ∧ finrank ℚ ↥(k ⊔ k₁) ≤ c * finrank ℚ k ∧ ramification_controlled_set r (bounded_chart_structure k₁) ∧
    ∀ k' (R : galois_representation_structure_valuation_integrality_spectral (S.C D) k' y) p (v : rule_entry p) (σ : bounded_chart_structure k') d, k₁ ≤ k' → diophantine_valuation_approximation.has_relatively_compact_range v → v.σ = σ → ¬ p ∣ r → R.differential_matrix_data N₀ σ 1 → R.equidistribution_structure σ p d →
      ∃ E x w 𝔱 δ₀, main_hypothesis_valuation_integrality_spectral mm (S.C D) y U t v E x w 𝔱 δ₀ ∧ (E : ℝ) ≤ (X + p) ^ c
def divisibility_control_property (mm : ℕ) : Prop := T_valuation_property_template S fun c D C k y R U t B => ∀ p (v : rule_entry p) (σ : bounded_chart_structure k) E x w 𝔱 δ₀, v.σ = σ → main_hypothesis_valuation_integrality_spectral mm C y U t v E x w 𝔱 δ₀ →
  ∃ (d : ℕ) (𝓑 : Finset ℕ), 0 < d ∧ d ≤ (B + E + 2) ^ c ∧ 2 ^ 𝓑.card ≤ E ∧ ∀ (l : ℕ) [Fact l.Prime] W, ¬ l ∣ d * p → l ∉ 𝓑 →
    contraction_like_map p w W → respects_quadratic_scaling c (global_lift_condition l (closure_transfer_across_spans D U)) ((global_lift_condition l 𝔱).map W.mulVecLin) (R.ϱ l σ)
def number_field_bound_property_valuation_integrality_spectral (mm : ℕ) : Prop := ∀ f : ℕ, T_valuation_property_template S fun c D C k y R U t B => ∀ e (K : vector_field_and_frame_conditions) [NumberField K] p (v : rule_entry p) (σ : bounded_chart_structure k) (E : ℕ) x w 𝔱 δ₀, circuit_element D U e →
  finrank ℚ K ≤ f → v.σ = σ → main_hypothesis_valuation_integrality_spectral mm C y U t v E x w 𝔱 δ₀ → good_eta_pair D.L e (etale_and_subring e 𝔱) K →
  ∃ N, form_preservation_diophantine.N.local_data_structure_local_embedding_approximation_2 R U t e K N σ ∧ (N : ℝ) ≤ (B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2) ^ c
def transfer_property_valuation_integrality_spectral_3 (mm : ℕ) : Prop := ∀ D' : data_bundle_almost_complex_lattice_automorphic, T_valuation_property_template S fun c D C k y R U t _ => ∀ y' (R' : galois_representation_structure_valuation_integrality_spectral (S.C D') k y') U' β e e' ψ (K : vector_field_and_frame_conditions) p (v : rule_entry p) (σ : bounded_chart_structure k)
  (E d m : ℕ) x w 𝔱 δ₀, valuation_det_bounds D' U' y' → paired_relation_structure ψ U U' β e e' → v.σ = σ → main_hypothesis_valuation_integrality_spectral mm C y U t v E x w 𝔱 δ₀ → good_eta_pair D.L e (etale_and_subring e 𝔱) K → R'.equidistribution_structure σ p d →
  0 < m → (∀ (l : ℕ) [Fact l.Prime] (j : ℕ), ∀ a ∈ U, R'.ϱ l σ ^ (m * j) *ᵥ option_elim_nat (β *ᵥ a) = mod_p_map β *ᵥ R.ϱ l σ ^ (m * j) *ᵥ option_elim_nat a) →
  ∀ M, OpSubgroupStructure p M → ∃ x' hecke_witness δ, minpoly ℚ δ = minpoly ℚ δ₀ ∧ toroidal_decomposition_data D y U t ((E + d) ^ c) x' hecke_witness δ ∧ orthogonal_idempotent_decomposition_spectral_decomposition_core ψ p ((E + d) ^ c) δ ∧ irreducible_set_property D K e hecke_witness ∧
    matrix_reduction_relation C v ((E + d) ^ c) M x' y ∧ matrix_reduction_relation C v ((E + d) ^ c) M y x'
theorem main_hypothesis_valuation_integrality_spectral.exists_witness_bounded_search_witness {mm D C y U t p v E x w 𝔱 δ₀} (h : @main_hypothesis_valuation_integrality_spectral mm D C y U t p v E x w 𝔱 δ₀) : form_preservation_diophantine.N.good_data_existence C y U t v E x w 𝔱 δ₀ :=
  let ⟨two_pow_le_ack_three, r₀, γ, c, e, δ, a, k, s⟩ := h; ⟨two_pow_le_ack_three, r₀, γ, c, e, δ, a, k, s.2⟩
end almost_complex_lattice_automorphic.valuation_integrality_spectral
namespace fast_growing_bounds_algebraic.gl_scaling_invariance
open almost_complex_lattice_automorphic valuation_integrality_spectral
open almost_complex_lattice_automorphic.Top (good_subspace_with_prime_rank)
open matrix_determinant_diophantine_approximation (exists_good_decomposition_basis_existence_decomposition)
variable (S : zeta_measure_structure) (D D' : data_bundle_almost_complex_lattice_automorphic) (U₀ : nat_le_mul_class D.n) (m f R : ℕ)
def extract_field_extension := extract_witness_from_exists_bounded_complexity_and_field_extension fun h : field_extension_property_valuation_integrality_spectral S m ∧ good_subspace_with_prime_rank D U₀ ∧ exists_good_decomposition_basis_existence_decomposition D => h.1 D U₀ h.2.1 h.2.2
def specialize_auxiliary := extract_witness_from_existential_bounded_field_degree_framework fun h : auxiliary_existence_property_valuation_integrality_spectral m => h D
def specialize_divisibility := extract_witness_from_existential_bounded_field_degree_framework fun h : divisibility_control_property S m => h D
def specialize_number_field := extract_witness_from_existential_bounded_field_degree_framework fun h : number_field_bound_property_valuation_integrality_spectral S m => h f D
def specialize_transfer := extract_witness_from_existential_bounded_field_degree_framework fun h : transfer_property_valuation_integrality_spectral_3 S m => h D' D
structure setup_structure : Prop where
  ite_choice : good_subspace_with_prime_rank D U₀
  sz : spectral_gap_data D R
  product_height : (S.C D).r 3 ≤ R ∧ vanishing_ideal_cone_geometry R ((S.C D).ζ 3)
  sc_implies : ∃ c ≤ R, ∃ n ≤ R, apply_S_D_to_D S D c n
  span_of_algebra_map_image : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ real_span_lie U₀ → uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ y) ∧ bounded_field_degree_framework.main_conjunction_structure S D R r₀
def main_theorem_statement_lie_algebra_determinant_bounds : Prop := ∀ D U₀ R, covering_by_dependence R → setup_structure S D U₀ R → ∃ c ≤ A 300 R, two_pair_approximation S D U₀ c
def bounded_approximation_existence_lie_algebra_determinant_bounds : Prop := ∀ D D' U₀ h_u0_property f R, covering_by_dependence R → setup_structure S D U₀ R → alternative_combined_conditions D R → setup_structure S D' h_u0_property R → f ≤ R → ∃ c ≤ A 300 R, four_tuple_approximation S D D' U₀ h_u0_property f c
def main_theorem_conditional_lie_algebra_determinant_bounds : Prop := F.theta_abelian_variety_heights → F.gram_matrix_determinant → F.field_descent_valuation → F.axiom_equivariance → almost_complex_lattice_automorphic.self_referential_property → almost_complex_lattice_automorphic.def_integral_approximation_bound → transfer_structure_congruence.Ab_condition_def → diophantine_valuation_approximation.arith_frob_at_existence → matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n → bounded_approximation_properties_2.bounded_approximation_property_bounded_approximation_properties_2 →
  ∀ S, lie_adjugation_intertwining.Ext S → lie_adjugation_intertwining.p_adic_membership_claim S → lie_adjugation_intertwining.eigenspace_decomposition_condition → main_theorem_statement_lie_algebra_determinant_bounds S ∧ bounded_approximation_existence_lie_algebra_determinant_bounds S
end fast_growing_bounds_algebraic.gl_scaling_invariance

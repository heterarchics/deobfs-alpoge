import Proofs.number_theoretic_transfer
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def galois_descent_criterion_number_theoretic_transfer : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (K : Subfield ℂ), Countable K →
  (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → ∀ p ∈ X, ∃ p', F.filtered_module_data X θ σ p p') → F.homogeneous_span_condition θ K X
def h_zero_set_characterization : Prop := ∀ g M, OpSubgroupStructure g M → ∀ c₀ : separating_model_data g M, ∃ 𝓔 : Finset (MvPolynomial (Option (separating_model_data g M)) ℤ),
  (∀ τ ∈ symm_implies g, rational_theta_series M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    MvPolynomial.aeval (fun o : Option (separating_model_data g M) => o.elim (ex (1 / (8 * M ^ 2))) (growth_factor_growth_sequence_moments M c₀ τ)) f = 0) ∧
  ∀ x : separating_model_data g M → ℂ, (∀ f ∈ 𝓔, MvPolynomial.aeval (fun o : Option (separating_model_data g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, covering_set_property T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ symm_implies g, rational_theta_series M τ c₀ ≠ 0 ∧ growth_factor_growth_sequence_moments M c₀ τ = x
def definable_lattice_transfer : Prop := ∀ m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, integer_matrix_properties f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def inductive_vanishing_transfer : Prop := ∀ g M m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : index_data_structure g M m) t, presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → Is I X S t → Is I X ξ t
def definable_set_for_groups : Prop := ∀ n q : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ lattice_reindexing_linear_maps T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ linear_recurrence_and_polynomial_bounds.degree_2 T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : good_uniformization_hypotheses.bezout_coprime_data (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    integer_matrix_properties J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = int_to_complex_polynomial (rename_polynomial_with_factor J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : integral_closure_with_rationals T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      good_uniformization_hypotheses.eval_mod_p (Q.P k) (matrix_to_complex fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[kernel_sub T] L) k, σ (b k) ≠ b k → ∃ x ∈ integral_closure_with_rationals T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * eval_ring_hom_transcendence_valuation_bounds_3 T J) ^ i
def embedding_continuity : Prop := ∀ (σ κ : Type) [Fintype σ] [Fintype κ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (ξ : κ → L) (φ₀ : integral_closure_with_rationals T →+* ℂ), (∀ k, ξ k ∈ integral_closure_with_rationals T) → ∀ W ∈ 𝓝 fun k => val φ₀ (ξ k),
    ∀ᶠ w in 𝓝 fun i => val φ₀ (T i), ∃ φ : integral_closure_with_rationals T →+* ℂ, (∀ i, val φ (T i) = w i) ∧ (fun k => val φ (ξ k)) ∈ W
def function_growth_property : Prop := ∀ g M m n, OpSubgroupStructure g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, quaternion_structure I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    auxiliary_structure_for_height_bound I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = matrix_to_complex (fun i => val ev (T i)) ∧ sum_deriv_f_eval p.2 = τ ∧ auxiliary_main p.2 = τ' ∧ p.2.2 = S
def degree_bound_or_galois : Prop := ∀ g M m n, OpSubgroupStructure g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  presentation_data_descent_data_frobenius_lifting (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → auxiliary_structure_for_height_bound I c₀ T ξ Y J 𝒮 Γ ρ → growth_and_diophantine_condition c Y 𝒮
def intermediate_field_generation : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : field_data g L), presentation_data_descent_data_frobenius_lifting (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.base_change_data I c₀ l ξ →
  (∀ k, G.ζ k ∈ over_element_in_subring T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ over_element_in_subring T ∧ 2 ^ g * N * G.U' a ∈ over_element_in_subring T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (kernel_sub T) (Set.range x) ∧ ∀ i, lattice_reindexing_linear_maps T (x i) (X ^ c) (2 ^ X ^ c)
def compatible_embedding_predicate {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : field_data g L) (c₀ : separating_model_data g M) (l : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (φ : L → ℂ) (p : spectral_decomposition_core g n m) : Prop :=
  p.1 = matrix_to_complex (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.compat_2 c₀ l φ (sum_deriv_f_eval p.2) (auxiliary_main p.2)
def tate_curve_property : Prop := ∀ g M m n, OpSubgroupStructure g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ integral_closure_with_rationals T) → auxiliary_structure_for_height_bound I c₀ T ξ Y J 𝒮 Γ ρ → Odd l → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 →
  ∃ G : field_data g L, G.base_change_data I c₀ l ξ ∧ compatible_embedding_predicate G c₀ l T ξ G.j p₀ ∧ (∀ p ∈ 𝒮, ∃ φ : integral_closure_with_rationals T →+* ℂ, compatible_embedding_predicate G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) ∧
    ∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[kernel_sub T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧
      compatible_embedding_predicate G c₀ l T ξ (fun a => G.j (σ a)) p
def galois_orbit_coverage : Prop := ∀ g M m n, OpSubgroupStructure g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ) (G : field_data g L),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ integral_closure_with_rationals T) → (∀ a, G.U a ∈ integral_closure_with_rationals T ∧ G.U' a ∈ integral_closure_with_rationals T) → auxiliary_structure_for_height_bound I c₀ T ξ Y J 𝒮 Γ ρ →
  0 < l → G.base_change_data I c₀ l ξ → (∀ p ∈ 𝒮, ∃ φ : integral_closure_with_rationals T →+* ℂ, compatible_embedding_predicate G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) →
  ∀ σ : L ≃ₐ[kernel_sub T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, compatible_embedding_predicate G c₀ l T ξ (fun a => G.j (σ a)) p
open Classical in
def valuation_embedding_counting : Prop := ∀ (n : ℕ) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (E : IntermediateField (kernel_sub T) L) [FiniteDimensional (kernel_sub T) E] (O : ValuationSubring L) (I₀ : Finset (E →ₐ[kernel_sub T] L)),
  linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O →
  (∀ ι, ι ∈ I₀ ↔ ∃ σ : L ≃ₐ[kernel_sub T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = lift_zmod_equidistribution_approximation E σ) →
  (∀ ι : E →ₐ[kernel_sub T] L, ∃ ι₀ ∈ I₀, ∀ a, ι a ∈ O ↔ ι₀ a ∈ O) ∧
  ∀ B, truncation_cone_approximation O B → B.card * I₀.card = (B ∩ I₀).card * Module.finrank (kernel_sub T) E
def analytic_function_algebraic_dependence {d : Type} (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ) : Prop := AnalyticOnNhd ℂ f bounded_coefficient_condition_bounded_growth_radical ∧
  ∃ P : Polynomial (MvPolynomial (Option d) ℚ), P.Monic ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical,
    P.eval₂ (MvPolynomial.aeval (zero_t r y u) : MvPolynomial (Option d) ℚ →ₐ[ℚ] ℂ).toRingHom (f u) = 0
def exponential_growth_rate (f : ℂ → ℂ) (ρ : ℚ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun u => f u / ex (ρ * u)) (comap im atTop) (𝓝 c)
def analytic_growth_rate_existence : Prop := ∀ (d : Type) [Fintype d] (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ), analytic_function_algebraic_dependence r y f → (∃ u ∈ bounded_coefficient_condition_bounded_growth_radical, f u ≠ 0) →
  ∃ ρ : ℚ, 0 ≤ ρ ∧ exponential_growth_rate f ρ
def valuation_growth_ordering : Prop := ∀ (n : ℕ) (r : ℝ) (y : Fin n → ℂ), 0 < r → AlgebraicIndependent ℚ y → ∃ u₀,
  AlgebraicIndependent ℚ (zero_t r y u₀) ∧ ∃ O : ValuationSubring ℂ,
    linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 fun i => zero_t r y u₀ (finSuccEquiv n i)) (MvPolynomial.X 0) O ∧ u₀ ∈ bounded_coefficient_condition_bounded_growth_radical ∧
    (∀ f, analytic_function_algebraic_dependence r y f → f u₀ = 0 → ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, f u = 0) ∧ ∀ f f' ρ ρ', analytic_function_algebraic_dependence r y f → analytic_function_algebraic_dependence r y f' → exponential_growth_rate f ρ → exponential_growth_rate f' ρ' →
      (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def field_automorphism_transfer : Prop := ∀ g M, OpSubgroupStructure g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : separating_model_data g M), ∀ τ ∈ symm_implies g, ∀ τ' ∈ symm_implies g, rational_theta_series M τ c₀ ≠ 0 →
  σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)) → (∀ c, σ (growth_factor_growth_sequence_moments M c₀ τ c) = growth_factor_growth_sequence_moments M c₀ τ' c) →
  ∃ u, is_Galois_equivariant_pair σ τ τ' u ∧ approx_mod_integer (2 * M) (u (2 * M)) 1 ∧ ∃ k : ℕ, ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
    σ (pair_well_formed l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * pair_well_formed l c₀ τ' (u N *ᵥ a)
def cocycle_vanishing : Prop := ∀ g M m n, OpSubgroupStructure g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : field_data g L), presentation_data_descent_data_frobenius_lifting (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.base_change_data I c₀ l ξ →
  FiniteDimensional (kernel_sub T) (G.K T ξ) ∧ Module.finrank (kernel_sub T) (G.K T ξ) ≤ (X + l) ^ c
def solution_space_is_ideal : Prop := ∀ g M m n, OpSubgroupStructure g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  Y J 𝒮 Γ ρ (l : ℕ) (G : field_data g L), quaternion_structure I c₀ t τ τ' S X Z T ξ ev N → auxiliary_structure_for_height_bound I c₀ T ξ Y J 𝒮 Γ ρ → l.Prime → Odd l →
  G.base_change_data I c₀ l ξ → good_element_structure_valuation_integral_closure_convergence T (G.K T ξ) (T 0 * MvPolynomial.aeval T J)
def derivative_properties : Prop := ∀ g M m n, OpSubgroupStructure g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ r y β,
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ integral_closure_with_rationals T) → auxiliary_structure_for_height_bound I c₀ T ξ Y J 𝒮 Γ ρ → analytic_section_into_set 𝒮 r y β →
  (∀ i, analytic_function_algebraic_dependence r y fun u => (β u).2 i) ∧ ∀ l : ℕ, 0 < l → ∀ a,
    analytic_function_algebraic_dependence r y (fun u => pair_well_formed l c₀ (sum_deriv_f_eval (β u)) a) ∧ analytic_function_algebraic_dependence r y fun u => pair_well_formed l c₀ (auxiliary_main (β u)) a
def parametric_extension_lemma : Prop := ∀ g M m n, OpSubgroupStructure g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (Y : ℕ) J 𝒮 Γ ρ r y k β affine_transform R, quaternion_structure I c₀ t τ τ' S X Z T ξ ev N → auxiliary_structure_for_height_bound I c₀ T ξ Y J 𝒮 Γ ρ →
  hypothesis_data (int_to_complex_polynomial (rename_polynomial_with_factor J)) 𝒮 Γ ρ Y r y k β affine_transform R → ∀ i, (∃ s, 0 < s ∧ exponential_growth_rate (fun u => (β i u).2 I.z) s) →
  (t.isLeft → ∃ κ ∈ lift_matrix_invariance g M, approx_mod_integer 32 κ.1 1 ∧ ∃ b, rational_theta_series M (sym b) c₀ ≠ 0 ∧ structure_good_function (fun u => extract_bool_block false (β i u).1) b ∧
    structure_good_function (fun u => extract_bool_block true (β i u).1) (extend_action κ b)) ∧ (t.isRight → ρ false (R i) ≠ 1)
def cardinality_bound_via_normal_subgroup : Prop := ∀ (G Ω : Type) [Group G] [Finite Ω] (π : G → Ω) (lam : G → Prop) (B : Set Ω) (K c : ℕ)
  (H : Subgroup G) [H.Normal] [H.FiniteIndex], (∀ a b x, π a = π b → π (x * a) = π (x * b)) →
  (∀ a, ∀ h ∈ H, π (h * a) = π a) → (∀ a, π a ∈ B → lam a) → fraction_ring_embedding K c lam →
  (B ∩ Set.range π).ncard * K ≤ c * (Set.range π).ncard
def periodic_coefficient_divisibility : Prop := ∀ g M, OpSubgroupStructure g M → ∀ (c₀ : separating_model_data g M) (τ : ℂ → triplet_structure g) (z : ℂ → ℂ) (R : multiplicative_submultiplicative g) (e l : ℕ) (s₀ : ℚ) (N : matrix_over g ℤ)
  (s : ℤ), l.Prime → M < l → 0 < e → R ∈ lift_matrix_invariance g M → approx_mod_integer 4 R.1 1 → (R.1 - 1) * (R.1 - 1) = 0 → anti_commutes_with_J (R.1 - 1) →
  (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, τ u ∈ symm_implies g ∧ rational_theta_series M (τ u) c₀ ≠ 0 ∧ τ (u + e) = multiplicative_action_instance R.1 (τ u) ∧ z (u + e) = z u) →
  exponential_growth_rate z s₀ → p_adic_valuation_bound_spectral_decomposition_core l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) →
  (∀ a, ∃ (η : lie_algebra_basis_structure g) (D k : ℕ) (q : ℚ), 0 < D ∧ exponential_growth_rate (fun u => pair_well_formed l c₀ (τ u) ((4 : ℤ) • a + (2 * l : ℤ) • η)) q ∧
    D * q = k * s₀ ∧ Q_symmetric l N s a D k) → ∃ b : ℤ, p_adic_valuation_bound_spectral_decomposition_core l (s • (R.1 - 1) - b • N)
def theta_norm_determinant_power_relation : Prop := ∀ g (y : fin_g_coproduct g → ℚ), AnalyticOnNhd ℂ (fun v : upper_triangle_function g => coefficient_true_branch (sym v) y) (good_uniformization_hypotheses.transcendence_flatness_framework g)
def galois_height_theory : Prop := ∀ g M, OpSubgroupStructure g M → ∀ (c₀ : separating_model_data g M) (γ : multiplicative_submultiplicative g), γ ∈ lift_matrix_invariance g M → approx_mod_integer 4 γ.1 1 → approx_mod_integer (2 * M) γ.1 1 ∧
  ∃ k : ℕ, ∀ τ ∈ symm_implies g, rational_theta_series M τ c₀ ≠ 0 → rational_theta_series M (multiplicative_action_instance γ.1 τ) c₀ ≠ 0 ∧ growth_factor_growth_sequence_moments M c₀ (multiplicative_action_instance γ.1 τ) = growth_factor_growth_sequence_moments M c₀ τ ∧
    ∀ l : ℕ, 0 < l → (∀ a, pair_well_formed l c₀ τ a = ex (1 / (8 * M ^ 2)) ^ k * pair_well_formed l c₀ (multiplicative_action_instance γ.1 τ) (γ.1 *ᵥ a)) ∧
      (approx_mod_integer (32 * l ^ 2 * M ^ 2) γ.1 1 → pair_well_formed l c₀ (multiplicative_action_instance γ.1 τ) = pair_well_formed l c₀ τ)
def arith_frob_at_existence : Prop := ∀ g M (E F : Type) [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) l v v' (ω z : E)
  (U U' : lie_algebra_basis_structure g → E) (t : weight_decomposition_data g M), ((O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧
  (etale_mod_p_lifting ω U U' (O.comap ι) ↔ etale_mod_p_lifting (ι ω) (ι ∘ U) (ι ∘ U') O) ∧
  (matroid_structure_entropy_decomposition_determinant_4 l v v' ω z U U' (O.comap ι) t ↔ matroid_structure_entropy_decomposition_determinant_4 l v v' (ι ω) (ι z) (ι ∘ U) (ι ∘ U') O t)
def integrated {n : ℕ} (r : ℝ) (y : Fin n → ℂ) (u₀ : ℂ) (O : ValuationSubring ℂ) : Prop := u₀ ∈ bounded_coefficient_condition_bounded_growth_radical ∧
  (∀ f, analytic_function_algebraic_dependence r y f → f u₀ = 0 → ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, f u = 0) ∧ ∀ f f' ρ ρ', analytic_function_algebraic_dependence r y f → analytic_function_algebraic_dependence r y f' → exponential_growth_rate f ρ → exponential_growth_rate f' ρ' →
    (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def lam {g M : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* multiplicative_submultiplicative g) (l : ℕ) (v v' : indexed_function g ℤ) (κ : multiplicative_submultiplicative g) (R : Γ) (γ : Γ) :
    weight_decomposition_data g M → Prop
  | .inl _ => p_adic_valuation_bound_spectral_decomposition_core l (kronecker_conjugation_matrix (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * kronecker_conjugation_matrix (ρ true γ * κ * (ρ false γ)⁻¹))
  | .inr _ => p_adic_valuation_bound_spectral_decomposition_core l (commutator_kronecker ((ρ false (γ * R * γ⁻¹)).1 - 1) * v - v * commutator_kronecker ((ρ false (γ * R * γ⁻¹)).1 - 1))
def nilpotent_monodromy_condition : Prop := ∀ g M m n, OpSubgroupStructure g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ t X (T : Fin (n + 1) → L) ξ
  (Y : ℕ) J 𝒮 (Γ : Subgroup (multiplicative_submultiplicative (g + g))) ρ r y β (e l : ℕ) (R γ : Γ) (κ : multiplicative_submultiplicative g) u₀ O v v', IsTranscendenceBasis ℚ T →
  (∀ i, ξ i ∈ integral_closure_with_rationals T) → Is I X ξ t → ξ I.z ≠ 0 → auxiliary_structure_for_height_bound I c₀ T ξ Y J 𝒮 Γ ρ → analytic_section_into_set 𝒮 r y β → integrated r y u₀ O →
  (β u₀).2 I.z ≠ 0 → l.Prime → M < l → 0 < e → (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + e) = fiber_action_on_point R.1 (β u)) →
  ((ρ false R).1 - 1) * ((ρ false R).1 - 1) = 0 → anti_commutes_with_J ((ρ false R).1 - 1) →
  (t.isLeft → κ ∈ lift_matrix_invariance g M ∧ approx_mod_integer 32 κ.1 1 ∧ ∃ b, rational_theta_series M (sym b) c₀ ≠ 0 ∧ structure_good_function (fun u => extract_bool_block false (β u).1) b ∧
    structure_good_function (fun u => extract_bool_block true (β u).1) (extend_action κ b)) →
  (t.isLeft → etale_mod_p_lifting ((β u₀).2 I.ζ) (pair_well_formed l c₀ (sum_deriv_f_eval (fiber_action_on_point γ.1 (β u₀)))) (pair_well_formed l c₀ (auxiliary_main (fiber_action_on_point γ.1 (β u₀)))) O) ∧
  (matroid_structure_entropy_decomposition_determinant_4 l v v' ((β u₀).2 I.ζ) ((β u₀).2 I.z) (pair_well_formed l c₀ (sum_deriv_f_eval (fiber_action_on_point γ.1 (β u₀)))) (pair_well_formed l c₀ (auxiliary_main (fiber_action_on_point γ.1 (β u₀)))) O t →
    lam ρ l v v' κ R γ t)
def cardinality_bound_union_of_parts_number_theoretic_transfer : Prop := ∀ (Ω : Type) [Finite Ω] (k K c : ℕ) (A : Fin k → Set Ω) (B : Set Ω),
  (∀ i i', A i = A i' ∨ Disjoint (A i) (A i')) → (∀ i, (B ∩ A i).ncard * K ≤ c * (A i).ncard) →
  (B ∩ ⋃ i, A i).ncard * K ≤ c * (⋃ i, A i).ncard
end matrix_quadratic_form_bounds.number_theoretic_transfer

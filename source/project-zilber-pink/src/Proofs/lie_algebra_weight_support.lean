import Proofs.lattice_frame_cone
import Proofs.modular_forms_vanishing

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 Filter Topology
open frobenius_lift_framework (rule_entry OpSubgroupStructure)
open W (bounded_integral_element_conjecture_hypothesis_coercions)

def topologically_nilpotent_approx (s : approx_condition_A) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure s.l) (a : vec_2 s.s.N ℂ) : Prop := ∀ Z, main_arithmetic_geometry_results s.H s.μ Λ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 →
  (ex s.H (-Z) *ᵥ a) i ≠ 0 → s.H.wt i ∈ Λ
def uniform_existence_over_group : Prop := universal_frame_implication fun D s E y => ∀ U t, field_data D U t y → ∃ q ∈ algebraic_group_decomposition.G s.H ⊤ ⊤, strict_weight_vanishing s.H s.μ q ∧ ∃ Λ, cone_image_property s U t y Λ (q * E)
def membership_characterization_field_extension_approximation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) s U t y Λ (E : period_domain_seminorm_axiom_bundle s D), cone_image_property s U t y Λ E → ∀ a, a ∈ weight_support_set s Λ ↔
  ad s.H.L ℂ (E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ∧ topologically_nilpotent_approx s Λ a
def lie_algebra_propagation : Prop := ∀ (s : approx_condition_A) Λ q (T : Set (vec_2 s.s.N ℂ)), Lie.is_good_transform s.H.L q → (∀ Z ∈ T, main_arithmetic_geometry_results s.H s.μ Λ Z ∧ ∃ Z', main_arithmetic_geometry_results s.H s.μ Λ Z' ∧
    strict_weight_vanishing s.H s.μ (ex s.H (-Z') * q * ex s.H Z)) → (∀ P : MvPolynomial _ ℂ, (∀ Z ∈ T, MvPolynomial.eval Z P = 0) →
    ∀ Z, main_arithmetic_geometry_results s.H s.μ Λ Z → MvPolynomial.eval Z P = 0) → ∀ a, q *ᵥ a ∈ weight_support_set s Λ → topologically_nilpotent_approx s Λ a

def prime_coprime_eigenvalue_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (p : ℕ), p.Prime → ∀ y ∈ D.X, ∀ t : vec_2 D.n ℤ, transfer_structure_congruence.spectral_sl2_analytic D y (cast_vec_int_to_rat t) → ∃ θ N, Nat.Coprime N p ∧ matrix_degree_bounded.multiplier_structure D D N θ ∧
  θ ∈ Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat t)} ∧ ∀ m : ℕ, 0 < m → ∀ a, θ ^ m *ᵥ a = a ↔ ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ a = 0
def eigenvector_kernel_equivalence : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ (P : triplet_structure e) b γ η j (t : vec_2 D.n ℤ), cartan_matrix_condition P b γ → eigenvector_equation P γ η j → transfer_structure_congruence.spectral_sl2_analytic D P.y (cast_vec_int_to_rat t) →
  η *ᵥ combined_param p (cast_vec_int_to_rat t) = combined_param p (cast_vec_int_to_rat t) → ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔
    ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ e.C j *ᵥ a = 0
def lipschitz_polynomial_coincidence : Prop := ∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (ι ι' κ : Type) [Fintype ι] [Fintype ι'] [Fintype κ]
  (G : (ι → 𝕜) × (ι' → 𝕜) → κ → 𝕜) G' (φ : ℕ → (ι → 𝕜) → ι' → 𝕜) (ε : ℕ → NNReal) (r : ℝ), 0 < r → HasStrictFDerivAt (𝕜 := 𝕜) G G' 0 →
  Function.Injective G' → Tendsto ε atTop (𝓝 0) → (∀ n, LipschitzOnWith (ε n) (φ n) (Metric.ball 0 r) ∧ ‖φ n 0‖ ≤ ε n) →
  (∀ I : Option ι → κ, ∃ R : MvPolynomial (Option ι) 𝕜, R ≠ 0 ∧ ∀ n, ∀ z ∈ Metric.ball 0 r,
    MvPolynomial.eval (G (z, φ n z) ∘ I) R = 0) → ∃ n n', n ≠ n' ∧ ∃ z ∈ Metric.ball 0 r, φ n =ᶠ[𝓝 z] φ n'
def bounded_approximation_scheme : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ C p _} e _ => ∀ (P : triplet_structure e) h, morphism_data_spectral_diophantine_framework P h → ∃ (i : _) (G : Fin (C.r 3) → MvPowerSeries (Fin e.s.m) e.w.V),
  Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec ∧
  ∀ (ev : MvPowerSeries (Fin e.s.m) e.w.V →ₐ[e.w.V] e.w.V) Q y E,
    transcendence_setup_transcendence_approximation_main P h (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1) Q → lie_algebra_data 3 1 Q y E →
      C.θ 3 y i ≠ 0 ∧ ∀ a, matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i y a = (ev (G a)).1
def chart_data_axioms : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ U t Λ (P : triplet_structure e) b γ η j, field_data D U t P.y → weight_support_condition_p_adic_valuation_galois_2 U t Λ P → cartan_matrix_condition P b γ → eigenvector_equation P γ η j →
  η *ᵥ combined_param p (cast_vec_int_to_rat t) = combined_param p (cast_vec_int_to_rat t) → (∀ a ∈ U, η *ᵥ combined_param p a ∈ Submodule.span (contraction_like_map p) (combined_param p '' (U : Set (vec_2 D.n ℚ)))) →
  ∃ n : ℕ, 0 < n ∧ ∀ a, e.C j ^ n *ᵥ a ∈ weight_support_set e.toapprox_condition_A Λ → topologically_nilpotent_approx e.toapprox_condition_A Λ a
def main_hypothesis_conjunction_field_extension_approximation : Prop := ring_structure_axiom → cross_domain_galois_bound → coherence_axiom → parametric_solver_property → exponential_map_uniqueness_condition → orbit_local_density_condition → function_space_approximation_property → multivariate_evaluation_existence_and_valuation_bound → antitone_cone_extension → auxiliary_linear_relation → bounded_approximation_scheme → lipschitz_polynomial_coincidence → lie_algebra_propagation → chart_data_axioms
def gaussian_lipschitz_bound : Prop := universal_property_over_primes fun e _ => ∀ Λ b j ϱ (n : ℕ), 0 < n → (∃ k ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring, b = k * e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ) → e.toroidal_decomposition_data ⊤ ϱ →
  e.is_toroidal_homomorphism ϱ b → e.is_toroidal_homomorphism ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → (∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) →
  (∀ a, e.C j ^ n *ᵥ a ∈ weight_support_set e.toapprox_condition_A Λ → a ∈ weight_support_set e.toapprox_condition_A Λ) →
  (∃ k ∈ algebraic_group_decomposition.G e.H Λ e.W.toSubring, b = k * e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ) ∧ ∃ bound_3, e.toroidal_decomposition_data Λ bound_3 ∧ ∀ g, e.is_toroidal_homomorphism ϱ g → e.is_toroidal_homomorphism bound_3 g
def main_hypotheses_chain_field_extension_approximation : Prop := algebraic_group_decomposition.definable_lattice_transfer → antitone_cone_extension → membership_characterization_field_extension_approximation → eigenvector_kernel_equivalence → chart_data_axioms → gaussian_lipschitz_bound → weight_lattice_extension

def bounded_rational_scaling (B : ℝ) (x : ℂ) : Prop := ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions B d ∧ bounded_integral_element_conjecture_hypothesis_coercions B (d * x)
def lie_algebra_valuation_implication : Prop := ∀ D, Top.is_zero_or_monomial D → Lie.finite_dg_structure D.L → matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D
def galois_equivariance_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (s : approx_condition_A) K N (g : matrix_degree_bounded.tale_data_structure C s.s K N) x y E (σ : ℂ ≃+* ℂ) u M S Z w w', Top.is_zero_or_monomial D → 0 < M →
  3 ∣ M → g.is_pull_family x y E → (∀ r, σ (x r) = x r) → σ (C.ζ 3) = C.ζ 3 → C.is_Galois_equivariant_pair σ y y u → transfer_structure_congruence.compatible_subring_structure D M S →
  structure_factorization_bound s E Z w → structure_factorization_bound s E (σ ∘ Z) w' →
  (∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ S) → ∀ᶠ z in 𝓝 (0 : ℂ), w' z ∈ matrix_quadratic_form_bounds.F.g_S_bound (C.transfer_relation_at_N σ u M) S
def galois_stability_of_solution_set_field_extension_approximation (S : zeta_measure_structure) : Prop := ∀ D (g : local_data_structure_weight_decomposition_proximity D (S.C D)), Top.is_zero_or_monomial D → ∀ a ∈ g.𝒢, ∀ x y E U t (σ : ℂ ≃+* ℂ), a.is_pull_family x y E → field_data D U t y →
  (∀ r, σ (x r) = x r) → ∀ z ∈ E.mulVec '' product_at_index_definition D U t y, σ ∘ z ∈ E.mulVec '' product_at_index_definition D U t y
def coefficient_integrality_bound : Prop := ∀ d J : ℕ, ∃ c : ℕ, ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
  2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, bounded_integral_element_conjecture_hypothesis_coercions X (P.coeff μ)) → (∀ i, bounded_rational_scaling X (τ i)) →
  MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 →
  ∀ ν : _ →₀ ℕ, ν.degree ≤ J → bounded_rational_scaling (X ^ c) (φ.coeff ν)
structure power_series_solution_structure {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} (s : approx_condition_A) {K N} (g : matrix_degree_bounded.tale_data_structure C s.s K N) (x : g.R →+* ℂ) {d : ℕ}
    (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : vec_2 s.s.N (MvPowerSeries (Fin d) ℂ)) : Prop where
  pt : (∀ r, (ψ r).constantCoeff = x r) ∧ ∀ a, ψ (g.o a) = .C (x (g.o a))
  low : main_arithmetic_geometry_results s.H s.μ ⊤ W ∧ ∀ i, (W i).constantCoeff = 0
  ode_submodule_invariance : ∃ Y : sq_matrix s.s.N (MvPowerSeries (Fin d) ℂ), Y.map MvPowerSeries.constantCoeff = 1 ∧ strict_weight_vanishing s.H s.μ (Y * ex s.H W) ∧
    ∀ δ : Derivation ℂ (MvPowerSeries (Fin d) ℂ) (MvPowerSeries (Fin d) ℂ),
      Y.map δ = ad s.H.L _ (∑ j, δ (ψ (g.t j)) • fun c => ψ (g.A j c)) * Y
def existence_of_power_series_solutions : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (s : approx_condition_A) K N (g : matrix_degree_bounded.tale_data_structure C s.s K N) x y E Λ (q c : sq_matrix s.s.N ℂ) n δ, g.is_pull_family x y E → Lie.is_good_transform s.H.L q →
  strict_weight_vanishing s.H s.μ q → matrix_degree_bounded.multiplier_structure D D n δ → matrix_degree_bounded.transpose_2 δ y = y → E * matrix_degree_bounded.le_pow_base_bound δ = c * E → ∃ (I : Fin (evaluate_group_homomorphism_at_point s Λ) → _) (ψ ψ' : _)
    (W W' Z : vec_2 s.s.N (MvPowerSeries (Fin (evaluate_group_homomorphism_at_point s Λ)) ℂ)),
    power_series_solution_structure s g x ψ W ∧ power_series_solution_structure s g x ψ' W' ∧ (∀ i, ψ (g.f (I i)) = .C (x (g.f (I i))) + .X i) ∧ main_arithmetic_geometry_results s.H s.μ Λ Z ∧
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec ∧
    strict_weight_vanishing s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ strict_weight_vanishing s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
    ∀ R : MvPolynomial (Fin (C.r 3) ⊕ Fin (C.r 3)) ℂ, isomorphism_data_affine_map_intertwining s Λ (q * E) {z | MvPolynomial.eval (Sum.elim (matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) g.i z)
      (matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) g.i (matrix_degree_bounded.transpose_2 δ z))) R = 0} → MvPolynomial.aeval (Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f)) R = 0
def weight_bound_on_solution_coefficients : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (s : approx_condition_A) K N (g : matrix_degree_bounded.tale_data_structure C s.s K N) (d J : ℕ), FiniteDimensional ℚ K → ∃ c : ℕ,
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : vec_2 s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → power_series_solution_structure (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → bounded_rational_scaling X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → bounded_rational_scaling (X ^ c) ((W i).coeff ν)
def linear_relation_integrality_bound : Prop := ∀ s : approx_condition_A, (∀ a : vec_2 s.s.N ℂ, (∀ Z, main_arithmetic_geometry_results s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) → a = 0) →
  ∃ c : ℕ, ∀ (X : ℝ) Λ (q : sq_matrix s.s.N ℂ) (W Z : vec_2 s.s.N (MvPowerSeries (Fin (evaluate_group_homomorphism_at_point s Λ)) ℂ)), 2 ≤ X → Lie.is_good_transform s.H.L q → main_arithmetic_geometry_results s.H s.μ ⊤ W →
    main_arithmetic_geometry_results s.H s.μ Λ Z → (∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0) →
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec →
    strict_weight_vanishing s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → bounded_rational_scaling X ((W i).coeff ν)) →
    (∃ L : sq_matrix s.s.N ℂ, (∀ i j, bounded_rational_scaling (X ^ c) (L i j)) ∧ ∀ a, topologically_nilpotent_approx s Λ (q *ᵥ a) ↔ L *ᵥ a = 0) ∧
      (Λ = ⊤ → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → bounded_rational_scaling X ((Z i).coeff ν)) → ∀ i j, bounded_rational_scaling (X ^ c) (q i j))
def solution_set_linear_encoding (S : zeta_measure_structure) : Prop := ∀ D (g : local_data_structure_weight_decomposition_proximity D (S.C D)), Top.is_zero_or_monomial D → matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D → ∃ c : ℕ, ∀ a ∈ g.𝒢, ∀ x y E k η U t (B : ℕ), a.is_pull_family x y E →
  (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → field_data D U t y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → (∀ i, |t i| ≤ B) → ∃ L : Fin 2 → sq_matrix g.s.N ℂ,
    (∀ l i j, bounded_rational_scaling ((Module.finrank ℚ k + η + B + 2) ^ c) (L l i j)) ∧ ∀ z, z ∈ E.mulVec '' product_at_index_definition D U t y ↔ ∀ l, L l *ᵥ z = 0
def main_theorem_statement_field_extension_approximation_2 : Prop := ∀ S, lie_adjugation_intertwining.main_claim_60_from S → lie_adjugation_intertwining.prop_step_bound_10_to_30 → bounded_theta_existence_p_adic_valuation_galois_2 → exponential_map_uniqueness_condition → orbit_local_density_condition → uniform_existence_over_group → membership_characterization_field_extension_approximation → coefficient_integrality_bound → existence_of_power_series_solutions → weight_bound_on_solution_coefficients → linear_relation_integrality_bound → solution_set_linear_encoding S
def field_extension_degree_bound_field_extension_approximation : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)), ∃ c : ℕ, ∀ (x : κ → ℂ) (k : H.vector_field_and_frame_conditions) (X : ℝ),
  FiniteDimensional ℚ k → 2 ≤ X → (∀ i, x i ∈ k ∧ bounded_rational_scaling X (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0) →
  ∃ (z : κ' → ℂ) (k' : H.vector_field_and_frame_conditions), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
    (∀ i, z i ∈ k' ∧ bounded_rational_scaling ((Module.finrank ℚ k + X) ^ c) (z i)) ∧ ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0
def rational_point_approximation_bound : Prop := ∀ s : approx_condition_A, ∃ c r : ℕ, ∀ (k : H.vector_field_and_frame_conditions) (X : ℝ) (L : Fin 2 → sq_matrix s.s.N ℂ) Λ, ∀ q ∈ algebraic_group_decomposition.G s.H ⊤ (⊤ : Subring ℂ), FiniteDimensional ℚ k →
  2 ≤ X → (∀ l i j, bounded_rational_scaling X (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
  strict_weight_vanishing s.H s.μ q → (∀ z, q *ᵥ z ∈ weight_support_set s Λ ↔ ∀ l, L l *ᵥ z = 0) → ∃ (k' : H.vector_field_and_frame_conditions) (b : Fin r → ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (∀ i, b i ∈ k' ∧ bounded_rational_scaling ((Module.finrank ℚ k + X) ^ c) (b i)) ∧
    ∃ q' ∈ algebraic_group_decomposition.G s.H ⊤ (Subring.closure (Set.range b)), strict_weight_vanishing s.H s.μ q' ∧ ∀ z, q' *ᵥ z ∈ weight_support_set s Λ ↔ ∀ l, L l *ᵥ z = 0
def discriminant_and_approximation_bound : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (k : H.vector_field_and_frame_conditions) (X : ℝ) (b : Fin n → ℂ), FiniteDimensional ℚ k → 2 ≤ X → (∀ i, b i ∈ k ∧ bounded_rational_scaling X (b i)) →
  ∃ (r : ℕ) (_ : NumberField (IntermediateField.adjoin ℚ (Set.range b))), 0 < r ∧ Real.log r ≤ (Module.finrank ℚ k + X) ^ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr (IntermediateField.adjoin ℚ (Set.range b)) → q ∣ r) ∧
    ∀ p (v : rule_entry p), ¬ p ∣ r → (∀ i, v.ν (b i) ≤ 1) ∧ ((∀ i, v.σ (b i) = b i) →
      ∀ a ∈ IntermediateField.adjoin ℚ (Set.range b), ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε)
def comprehensive_global_field_bound_implication : Prop := ∀ S, Top.pushout_property → algebraic_group_decomposition.definable_lattice_transfer → loc_global_hypotheses → lift_uniqueness_condition → frobenius_lift_theta_axioms_bundle → filtration_structure_module_map_teichmuller_2.self_referential_property → coherence_axiom → equivariant_polynomial_functor_property → lie_algebra_valuation_implication → uniform_existence_over_group → galois_stability_of_solution_set_field_extension_approximation S → solution_set_linear_encoding S → rational_point_approximation_bound → discriminant_and_approximation_bound → global_field_bound S
def algebraic_element_prop : Prop := ∀ S, matrix_determinant_diophantine_approximation.parametric_transfer_property S → H.m_def_14 → homomorphism_compatibility → lie_algebra_valuation_implication → function_space_approximation_property → ultrametric_germ_davenport S

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining

import Proofs.derivation_frame_existence
import Proofs.homogeneous_substitution_finiteness
import Proofs.tensor_decomposition_cover
import Proofs.schneider_transcendence_height

noncomputable section

open MvPolynomial Metric bounded_height_framework_2 bounded_height_framework_2.V.extended_scheme_height_properties bounded_height_framework_2.main_multivariable_approximation

namespace derivation_frame_existence

def homogeneous_valuation_dichotomy : Prop := ∀ (n d N s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (x : Fin N → K)
  (g : Fin s → MvPolynomial (Fin N) k) (F : MvPolynomial (Fin n) K), 3 ≤ d → x ≠ 0 → (∀ l, (g l).IsHomogeneous e) →
  F.IsHomogeneous d → nondegenerate_polynomial F → (∀ O : ValuationSubring K, Over k O → cone_bound_implication_chain.bounded_evaluation_condition_cone_bound_implication_chain g e x O → generic_integral_reduction O F) →
    (∃ h : GL (Fin n) (AlgebraicClosure K), ∀ α,
      IsAlgebraic k ((subst h.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      is_proportional_family k p m (fun i => schneider_transcendence_height.shifted_n k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), Over k O → cone_bound_implication_chain.tensor_decomposition_cone_bound_implication_chain g e x O (schneider_transcendence_height.shifted_n k m τ (f i))

def is_regular_at_valuation_homogeneous_polynomials_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K) (f : K),
  (AlgebraicIndependent k τ → f ≠ 0 → is_proportional_family k p m fun i => schneider_transcendence_height.shifted_n k m τ (f * one_2 τ i)) ∧
  ∀ (O : ValuationSubring K) (Z : Set K) (ρ : K), Over k O → Frame k O Z τ ρ → f * ρ ^ m ∈ O →
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧ (∀ a e i, z a e i ≠ 0 ∧ z a e i ∈ Z) ∧
      schneider_transcendence_height.shifted_n k m τ f =
        ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => kaehler_differential_wedge k p (z a e) : tensor_exterior_power k K p m)

def auxiliary_height_bound_property_derivation_frame_existence : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ), IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∃ l, aeval x (ψ l) ≠ 0) →
  ∃ (Y : cone_data_transcendence_cone_existence ℚ K) (Δ : schneider_transcendence_height.delta_structure Y) (j : Fin Δ.count) (π : Fin (Y.M + 1) → MvPolynomial ι ℚ),
    π 0 = 1 ∧ (∀ b, Y.x b = aeval x (π b)) ∧ Δ.weight j = 0 ∧
    (∀ O : ValuationSubring K, Over ℚ O → ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) ∨
      ∃ w, Δ.good_polynomial_structure_valuation_extension_main_theorems O j w ∧ O.valuation w < 1) ∧
    (∀ (F : Type) [Field F] [CharZero F] (T : Finset F) (y : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        Δ.valuation_subring_condition_schneider_transcendence_height T fun b => aeval y (π b)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (N : ℕ), 0 < N →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      (∀ O : ValuationSubring F, O.valuation (N : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        Δ.bad_valuation_sum (fun b => aeval y (π b)) ≤ Module.finrank ℚ F * Real.log N

def auxiliary_derivations_analytic_property : Prop := ∀ (k E ι : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Finite ι] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (ξ : Fin p → E) (u : ι → E),
  Nonempty (cone_data_transcendence_cone_existence k E) → A.FG → IsTranscendenceBasis k (fun i => (τ i : E)) →
  (∀ i j, δ i (τ j) = if i = j then 1 else 0) → (∀ i, ∃ D : Derivation k E E, ∀ x : A, (δ i x : E) = D x) →
  IsTranscendenceBasis k ξ →
  ∃ (t : E) (Δ : MvPolynomial (Fin p) k) (Z : abelian_variety_data p) (R : Subalgebra k E) (h : A ≤ R) (ev : complex_vector_main_multivariable_approximation p × ℂ → R →ₐ[k] ℂ),
    complex_analytic_data_condition ξ t Δ Z ∧ (∀ i, u i ∈ R ∧ ∃ S : Polynomial (MvPolynomial (Fin p) k), eval_mv_poly_at_transcendence_basis ξ t S = aeval ξ Δ * u i) ∧
    (∀ S : Polynomial (MvPolynomial (Fin p) k), ∃ hS : eval_mv_poly_at_transcendence_basis ξ t S ∈ R,
      ∀ q ∈ Z.matrix_factorization_consequence, ev q ⟨_, hS⟩ = ring_hom_from_pq (map_polynomial_to_complex S) q) ∧
    ∀ U σ, Z.valid_local_branch U σ → (∀ a, AnalyticOnNhd ℂ (fun y => ev (y, σ y) a) U) ∧
      ∃ V : complex_vector_main_multivariable_approximation p → Matrix (Fin p) (Fin p) ℂ, ContinuousOn V U ∧ ∀ y ∈ U, (V y).det ≠ 0 ∧ ∀ (a : A) j,
        fderiv ℂ (fun y' => ev (y', σ y') (Subalgebra.inclusion h a)) y (pigeonhole_large_coordinate j) =
          ∑ i, V y j i * ev (y, σ y) (Subalgebra.inclusion h (δ i a))

def analytic_log_convexity_condition : Prop := ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (p : ℕ)
  (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) (U : Set (complex_vector_main_multivariable_approximation p)) (Φ : complex_vector_main_multivariable_approximation p → A →ₐ[k] ℂ) (g : complex_vector_main_multivariable_approximation p → ℂ)
  (V : complex_vector_main_multivariable_approximation p → Matrix (Fin p) (Fin p) ℂ), 0 < p → positive_continuous_weight δ W → IsOpen U →
  (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) → AnalyticOnNhd ℂ g U → ContinuousOn V U →
  (∀ y ∈ U, g y ≠ 0 ∧ (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (pigeonhole_large_coordinate j) = ∑ i, V y j i * Φ y (δ i a)) →
    usc_locally_bounded_below U (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) ∧
      ∀ y ∈ U, ∃ r > 0, ∃ c > 0, fully_nonlinear_subsolution (ball y r) c fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)

def number_field_p_adic_transfer : Prop := ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p M m j r : ℕ)
  (x : Fin M → E) (ξ : Fin p → E) (t : E) (Δ : MvPolynomial (Fin p) k) (Z : abelian_variety_data p)
  (X : Fin M → Polynomial (MvPolynomial (Fin p) k)) (S : Fin r → Polynomial (MvPolynomial (Fin p) ℂ)),
  complex_analytic_data_condition ξ t Δ Z → (∀ b, eval_mv_poly_at_transcendence_basis ξ t (X b) = aeval ξ Δ * x b) → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ q ∈ Z.matrix_factorization_consequence,
    ‖ring_hom_from_pq (S i) q‖ ^ 2 * squared_norm_vector (Z.boltzmann_factor (fun b => map_polynomial_to_complex (X b)) 1 q) ^ m ≤ B * (1 + squared_norm_vector q.1) ^ j) →
      ∃ w : Fin r → E, LinearIndependent k w ∧ ∀ a, periodic_eigenform_structure k x ξ m j (w a)

def equiv_structure : Prop := ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ) (Y : cone_data_transcendence_cone_existence k E)
  (ξ : Fin p → E) (t : E) (Δ : MvPolynomial (Fin p) k) (Z : abelian_variety_data p)
  (X : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin p) k)) (w : complex_vector_main_multivariable_approximation p × ℂ → ℝ) (B : ℝ), 0 < p →
  IsTranscendenceBasis k ξ → complex_analytic_data_condition ξ t Δ Z → X 0 = Polynomial.C Δ → (∀ b, eval_mv_poly_at_transcendence_basis ξ t (X b) = aeval ξ Δ * Y.x b) →
  Z.admissible_weight_local_bound w →
  (∀ q ∈ Z.matrix_factorization_consequence, w q ≤ B + Real.log (1 + squared_norm_vector q.1) - Real.log (squared_norm_vector (Z.boltzmann_factor (fun b => map_polynomial_to_complex (X b)) 1 q))) →
    ∃ (m : ℕ) (s : E), s ≠ 0 ∧ periodic_eigenform_structure k Y.x ξ (m + 1) m s

def bounded_solvability_iteration : Prop := ∀ (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Fintype J] [Nonempty J] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (κ : J → Type) [∀ j, Fintype (κ j)] (a : ∀ j, κ j → A)
  (b : J → A), A.FG → (∀ j, b j ≠ 0 ∧ ∃ β, a j β ≠ 0) →
  ∃ (q : ℕ) (z : Fin (q + 1) → A) (Y : cone_data_transcendence_cone_existence k E) (X : Fin (Y.M + 1) → A), z 0 ≠ 0 ∧
    IntermediateField.adjoin k (Set.range fun i => (z i : E) / z 0) = ⊤ ∧ (∀ i, Y.x i = (X i : E) / X 0) ∧
    (∀ W : (A →ₐ[k] ℂ) → ℝ, (∀ φ, 0 ≤ W φ) → (∀ j, ∃ B : ℝ, ∀ φ, W φ * ‖φ (b j)‖ ^ 2 ≤ B * ∑ β, ‖φ (a j β)‖ ^ 2) →
      ∃ B : ℝ, ∀ φ, W φ * ∑ i, ‖φ (X i)‖ ^ 2 ≤ B * ∑ i, ‖φ (z i)‖ ^ 2) ∧
    ∀ (O : ValuationSubring E) (m : ℕ) (s : E), (∀ i, ∃ i', O.valuation (s * (X i : E) ^ (m + 1)) ≤
      O.valuation (z i' : E) ^ m) → ∀ i j, ∃ β,
        O.valuation (s * (z 0 : E) * (one_2 τ i : A) * (b j : E) ^ (m + 1)) ≤ O.valuation (a j β : E) ^ (m + 1)

structure bounded_height_framework : Prop where
  finite_cover_val_subring : schneider_transcendence_height.ax_finite_valuation_cover → finite_cover_valuation_subring
  log_deriv_decomp : schneider_transcendence_height.alg_closed_kahler_algebraic → logarithmic_derivative_decomposition
  derivation_stabilizing_submodule : cone_bound_implication_chain.existence_smooth_transcendence_witness → derivation_axioms → existence_of_good_subalgebras
  reg : schneider_transcendence_height.char_p_evaluation_identity → derivation_axioms → is_regular_at_valuation_homogeneous_polynomials_3
  aux_height_bound : auxiliary_height_bound_property_derivation_frame_existence
  h_height_specialization : schneider_transcendence_height.main_height_inequality_schneider_transcendence_height_3 → is_regular_at_valuation_homogeneous_polynomials_3 → auxiliary_height_bound_property_derivation_frame_existence → height_bound_algebraic_independent_specialization_derivation_frame_existence_3
  wedge_well_defined : symbolic_dynamics_data → cauchy_integral_torus → covering_space_lift_exists → derivation_compatibility_with_analytic_ratio_main_multivariable_approximation_3 → derivation_axioms → auxiliary_derivations_analytic_property
  deriv_to_log_convex : second_derivative_axioms → analytic_log_convexity_condition
  bounded_degree_polynomial_representation_height_integrality_etal : linear_independence_from_norm_bound → number_field_p_adic_transfer
  below : linear_independence_with_weighted_bound → bounded_linear_independence_degree → number_field_p_adic_transfer → equiv_structure
  candidate_solution_finset_solution_search_encoding_3 : bounded_solvability_iteration
  valuation_bound_derivation : matrix_shift_integrality → bounded_ratio_of_polynomial_evaluations → auxiliary_derivations_analytic_property → analytic_log_convexity_condition → equiv_structure → bounded_solvability_iteration → valuation_bound_with_derivations_derivation_frame_existence
  hilbert_irreducibility_criterion_applied : main_frame_existence_theorem → is_regular_at_valuation_homogeneous_polynomials_3 → homogeneous_valuation_dichotomy
  h_finiteness : schneider_transcendence_height.finite_solution_set_property_schneider_transcendence_height_2 → is_regular_at_valuation_homogeneous_polynomials_3 → auxiliary_height_bound_property_derivation_frame_existence → valuation_frame_finiteness_property

structure main_assumptions_bundle : Prop where
  compactness : schneider_transcendence_height.ax_finite_valuation_cover
  h_aeval_inj_height : schneider_transcendence_height.alg_closed_kahler_algebraic
  evaluation : schneider_transcendence_height.char_p_evaluation_identity
  main_height_inequality_schneider_transcendence_height_2 : schneider_transcendence_height.main_height_inequality_schneider_transcendence_height_3
  subalg_deriv_stability : cone_bound_implication_chain.existence_smooth_transcendence_witness
  analytic_solution_set : symbolic_dynamics_data
  cauchy_integral_torus_2 : cauchy_integral_torus
  analytic_solution_data : covering_space_lift_exists
  deriv_compat_2 : derivation_compatibility_with_analytic_ratio_main_multivariable_approximation_3
  second_derivative_axioms_2 : second_derivative_axioms
  lin_indep_from_norm : linear_independence_from_norm_bound
  bounded_ratio_impl : bounded_ratio_of_polynomial_evaluations
  lin_indep_weighted_bound : linear_independence_with_weighted_bound
  bounded_lin_indep : bounded_linear_independence_degree
  span_to_transcendence_basis_existence_main : matrix_shift_integrality
  finite_solution_set_property_schneider_transcendence_height_3 : schneider_transcendence_height.finite_solution_set_property_schneider_transcendence_height_2

theorem bounded_height_main (hm : height_bounds_and_homogenization) (l : main_axiom_structure) (g : second_branch_implication_chain) (x : bounded_height_framework) (a : main_assumptions_bundle) :
    (finite_witness_bounded_limit ∧ computable_height_bound_exists_computable_height_bounds_4 ∧ computable_integer_coefficient_bound_exists_computable_height_bounds_4 ∧ height_bound_theorem ∧ computable_enumeration_number_fields) ∧ homogeneous_valuation_dichotomy ∧ finite_homogeneous_substitution_property_derivation_frame_existence_3 :=
  have m_theorem := x.reg a.evaluation l.derivation_axioms_2
  have anticommuting_kernel_product : auxiliary_prop_structure := ⟨x.finite_cover_val_subring a.compactness, x.log_deriv_decomp a.h_aeval_inj_height,
    x.h_height_specialization a.main_height_inequality_schneider_transcendence_height_2 m_theorem x.aux_height_bound, x.derivation_stabilizing_submodule a.subalg_deriv_stability l.derivation_axioms_2,
    x.valuation_bound_derivation a.span_to_transcendence_basis_existence_main a.bounded_ratio_impl
      (x.wedge_well_defined a.analytic_solution_set a.cauchy_integral_torus_2 a.analytic_solution_data a.deriv_compat_2 l.derivation_axioms_2) (x.deriv_to_log_convex a.second_derivative_axioms_2)
      (x.below a.lin_indep_weighted_bound a.bounded_lin_indep (x.bounded_degree_polynomial_representation_height_integrality_etal a.lin_indep_from_norm)) x.candidate_solution_finset_solution_search_encoding_3⟩
  ⟨main_composite_bound hm l anticommuting_kernel_product, x.hilbert_irreducibility_criterion_applied (main_result_derivation_frame_existence hm l anticommuting_kernel_product) m_theorem,
    main_finiteness_conclusion g l.nullstellensatz_exists l.operational_identities (l.h_subst_implies_integral l.operational_identities) (main_result_derivation_frame_existence hm l anticommuting_kernel_product)
      (x.h_finiteness a.finite_solution_set_property_schneider_transcendence_height_3 m_theorem x.aux_height_bound)⟩

end derivation_frame_existence

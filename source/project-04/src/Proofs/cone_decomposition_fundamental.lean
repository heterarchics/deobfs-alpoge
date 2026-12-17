import Proofs.cone_valuation_inequality_3
import Proofs.hypothesis_chain_props
import Proofs.monodromy_covering_lift

noncomputable section

open Set Module bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation valuation_dominance_condition_main_multivariable_approximation)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k K n) in
abbrev cone_type : Type := covering_data_divisor_valuation_covering_data k (![0, 1] : Fin (0 + 2) → K) n

def cone_data_cone_fundamental_theory.cone_membership_condition_cone_fundamental_theory (P : cone_data_cone_fundamental_theory K) (S : Set K) (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len) : Prop :=
  (∀ i, P.w i (l i) ≠ 0 ∧ ∀ j, P.w i j / P.w i (l i) ∈ S) ∧ (P.w 4 (l 4) ∈ S ∨ (P.w 4 (l 4))⁻¹ ∈ S) ∧
    P.w 3 (l 3) / P.w 2 (l 2) / ∏ i, z i ^ a i ∈ S ∧ (∏ i, z i ^ a i) / (P.w 3 (l 3) / P.w 2 (l 2)) ∈ S

def cone_ring_condition (A : cone_type k K n) (c : ℕ) (ω : Fin A.N → K) : Prop :=
  ∀ b, ω b ≠ 0 ∧ ∀ b', (A.σ b / A.σ b') ^ c * (ω b / ω b') ∈ A.ring b'

def cone_weight_ratio (A : cone_type k K n) (a : Fin A.N → Fin n → ℕ) (b : Fin A.N) : K := A.atom_2 b / grid_point (a b) (A.z b)

def cone_smooth_existence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : cone_data_cone_fundamental_theory K),
  Nonempty (presentation_data_descent_data_frobenius_lifting k K) → has_transcendence_basis k K n → (∀ i, ∃ l, P.w i l ≠ 0) → (∀ l, valuation_dominance_condition_main_multivariable_approximation k (P.w 2) (P.w 3 l)) →
  ∃ Y : presentation_data_descent_data_frobenius_lifting k K, ∀ b, Algebra.FormallySmooth k (Y.invert_coordinate b) ∧ ∀ q : PrimeSpectrum (Y.invert_coordinate b), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len), formally_smooth_data_structure k ![0, 1] (subalgebra_localization_denominators (Y.invert_coordinate b) q) z 0 ∧
      P.cone_membership_condition_cone_fundamental_theory (subalgebra_localization_denominators (Y.invert_coordinate b) q) z a l

def cone_decomposition_existence_cone_fundamental_theory : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : cone_data_cone_fundamental_theory K),
  Nonempty (presentation_data_descent_data_frobenius_lifting k K) → has_transcendence_basis k K n → (∀ i, ∃ l, P.w i l ≠ 0) → (∀ l, valuation_dominance_condition_main_multivariable_approximation k (P.w 2) (P.w 3 l)) →
    ∃ (A : cone_type k K n) (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len),
      ∀ b, P.cone_membership_condition_cone_fundamental_theory (A.ring b) (A.z b) (a b) (l b)

def cone_ring_condition_transfer_cone_fundamental_theory_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : cone_data_cone_fundamental_theory K)
  (A : cone_type k K n) (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len),
  (∀ b, P.cone_membership_condition_cone_fundamental_theory (A.ring b) (A.z b) (a b) (l b)) → ∃ c, A.property_decomposition_potential_bounds_2 c ∧
    cone_ring_condition A c (cone_weight_ratio A a) ∧ cone_ring_condition A c fun b => P.w 0 (l b 0) / P.w 1 (l b 1)

def derivation_valuation_bound_cone_fundamental_theory : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (z : Fin n → K) (a : Fin n → ℕ)
  (D : Fin n → Derivation k K K) (O : ValuationSubring K), (∀ i, z i ∈ O ∧ z i ≠ 0) → ∃ u : Fin n → K,
    (1 ≤ O.valuation (∏ i, z i ^ a i) → ∀ i, O.valuation (u i) = 1) ∧
      O.valuation (multiplicity_limsup D u) = O.valuation (witness_determinant D z / grid_point a z)

def cone_uniform_bound : Prop := induction_scheme_discriminant_height_main fun {n _ _ _} _ U _ _ T c => ∀ Λ, U.HasGoodLimit Λ → (∀ γ, (T γ).has_log_norm_bound Λ) →
  U.compatible_shift_sequences Λ (c * (n + 2))

def cone_exponential_integrability : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (T : Fin N → local_data_structure_discriminant_height_main X n)
  (θ κ : X → ℝ) (a : Fin N → Fin n → ℕ), U.connected_branch_chart → locally_factorable U T → ContinuousOn θ U.Ω → ContinuousOn κ U.Ω →
  (∀ γ, ((T γ).filtration_isomorphic θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) ∧ (T γ).filtration_isomorphic κ fun ζ => (T γ).J ((T γ).ι ζ) / grid_point (a γ) ζ) →
    ∀ ε > (0 : ℝ), U.top_val (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤

def cone_le_relation_axioms : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (φ φ' : X → ℝ),
  (∀ (T : local_data_structure_discriminant_height_main X n) (l l' : complex_vector_main_multivariable_approximation n → ℂ) (e : ℤ), T.filtration_isomorphic φ l → T.filtration_isomorphic φ' l' →
    T.filtration_isomorphic (φ + (e : ℝ) • φ') fun ζ => l ζ * l' ζ ^ e) ∧
  (∀ (T : local_data_structure_discriminant_height_main X n) (e : ℤ), T.has_log_norm_bound 0 ∧ (T.has_log_norm_bound φ → T.has_log_norm_bound φ' → T.has_log_norm_bound (φ + (e : ℝ) • φ'))) ∧
  (∀ (N : ℕ) (T : Fin N → local_data_structure_discriminant_height_main X n), U.connected_branch_chart → locally_factorable U T → ContinuousOn φ U.Ω → ContinuousOn φ' U.Ω →
    (∀ γ, ∃ l, (T γ).filtration_isomorphic φ l ∧ (T γ).filtration_isomorphic φ' l) → U.Le φ φ') ∧
  (U.Le φ φ' → U.cauchy_bounded_distance φ ⊆ U.cauchy_bounded_distance φ' ∧ (U.algebraic_independence_bounding φ → U.algebraic_independence_bounding φ') ∧
    (U.Le φ' φ → ∀ A : dynamical_system_data X, A.meromorphic_order_bound U φ → A.meromorphic_order_bound U φ'))

def cone_closure_additivity : Prop := ∀ (n e a b : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (φ φ' B : X → ℝ), U.connected_branch_chart →
  (∀ ε > (0 : ℝ), U.algebraic_independence_bounding (φ + ε • U.α)) → (∀ ε > (0 : ℝ), U.algebraic_independence_bounding (φ' + ε • U.α)) → U.Le 0 B →
    U.algebraic_independence_bounding ((e : ℝ) • B - U.α) → U.algebraic_independence_bounding ((a : ℝ) • φ + (b : ℝ) • φ' + B)

def cone_log_nonvanishing : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (y : Fin r → X → ℂ)
  (b : Fin n → Fin r) (Λ : X → ℝ), U.connected_branch_chart → (∀ i, U.polynomial_growth_holomorphic (y i)) → U.Indep (y ∘ b) 1 → ContinuousOn Λ U.Ω →
    U.algebraic_independence_bounding Λ → ∃ g ∈ U.adjoin_element_reduction_mod_p (Λ + (n + 1 : ℝ) • fun x => Real.log (1 + le_sq_bound y x)), g ≠ 0

def cone_support_inclusion : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (A : dynamical_system_data X) (κ Λ : X → ℝ),
  U.valid_branch_chart → A.sublevel_set_inclusion U κ Λ → U.adjoin_element_reduction_mod_p Λ ⊆ U.cauchy_bounded_distance (κ + Λ)

variable [Algebra k ℂ]

def cone_log_valuation_cone_fundamental_theory (A : cone_type k K n) {R : Subalgebra k K} (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n) (c : ℕ) (ω : Fin A.N → K) (φ : complex_points_of_subalgebra R) : ℝ :=
  Real.log (squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp fun b => A.σ b ^ c * ω b)) - c * U.α φ

def cone_data_cone_fundamental_theory.sigma_tendsto_at_top (P : cone_data_cone_fundamental_theory K) {R : Subalgebra k K} (φ : complex_points_of_subalgebra R) : ℝ := Real.log (1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (P.w 4)))

def cone_valuation_differentiability : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n c : ℕ) (A : cone_type k K n)
  (R : Subalgebra k K) (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n), A.property_decomposition_potential_bounds_2 c → A.tendsto_cubic_bound R → main_hypotheses_bundle_discriminant_height_main U A.next_w A.D →
  (∀ ω, cone_ring_condition A c ω → (∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) → U.vertical_independent (cone_log_valuation_cone_fundamental_theory A U c ω + (c : ℝ) • U.α) ∧
    ∀ b T, A.local_chart_compatibility b T → T.is_valid_path U → T.filtration_isomorphic (cone_log_valuation_cone_fundamental_theory A U c ω) (complex_points_of_subalgebra.val (ω b) ∘ T.ι)) ∧
  ∀ b T, A.local_chart_compatibility b T → T.is_valid_path U → (∀ s ∈ R, DifferentiableOn ℂ (complex_points_of_subalgebra.val s ∘ T.ι) T.base_preimage) ∧
    ∀ (r : ℕ) (w : Fin r → K) (s : K), s ≠ 0 → s ∈ R → s⁻¹ ∈ R → (∀ j, w j / s ∈ A.ring b) → (∃ j, s / w j ∈ A.ring b ∧
      w j ≠ 0) → T.filtration_isomorphic (fun φ => Real.log (squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp w))) (complex_points_of_subalgebra.val s ∘ T.ι)

def cone_property_scheme (Q : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {R : Subalgebra k K}
    (A : cone_type k K n), cone_data_cone_fundamental_theory K → (Fin A.N → Fin n → ℕ) → structure_with_polynomial_data (complex_points_of_subalgebra R) n → ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n c : ℕ) (P : cone_data_cone_fundamental_theory K) (A : cone_type k K n)
    (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len) (R : Subalgebra k K) (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n), (∀ b, P.cone_membership_condition_cone_fundamental_theory (A.ring b) (A.z b) (a b) (l b)) →
    A.property_decomposition_potential_bounds_2 c → cone_ring_condition A c (cone_weight_ratio A a) → (cone_ring_condition A c fun b => P.w 0 (l b 0) / P.w 1 (l b 1)) → A.tendsto_cubic_bound R →
    (∀ i j, P.w i j ∈ R ∧ (P.w i j)⁻¹ ∈ R) → main_hypotheses_bundle_discriminant_height_main U A.next_w A.D → 0 < P.m → Q A P a U c

def cone_main_closure_property : Prop := cone_property_scheme fun A P a U c => (∀ i, U.vertical_independent (P.trdeg_eq_via_adjoin_embedding i)) ∧ U.vertical_independent P.sigma_tendsto_at_top ∧
  ∃ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → local_data_structure_discriminant_height_main _ _) (infinite_place_coefficient_data ψ : _ → ℝ) (σ : _) (a₀ : _),
    U.is_admissible_tuple (complex_points_of_subalgebra.to_int_finsupp ![0, 1]) ∧ good_data_structure_discriminant_height_main U (complex_points_of_subalgebra.to_int_finsupp ![0, 1]) infinite_place_coefficient_data T σ a₀ c ∧ U.Le ψ P.ψ ∧ U.Le P.ψ ψ ∧ U.Le 0 P.θ ∧
    U.vertical_independent ((P.m : ℝ) • ψ + (c : ℝ) • U.α) ∧ U.vertical_independent (cone_log_valuation_cone_fundamental_theory A U c (cone_weight_ratio A a) + (c : ℝ) • U.α) ∧ ∀ γ,
      ((T γ).filtration_isomorphic P.θ fun ζ => (∏ i, ζ i ^ a (b γ) i)⁻¹) ∧
      ((T γ).filtration_isomorphic (cone_log_valuation_cone_fundamental_theory A U c (cone_weight_ratio A a)) fun ζ => (T γ).J ((T γ).ι ζ) / grid_point (a (b γ)) ζ) ∧
      (T γ).has_log_norm_bound U.α ∧ (T γ).has_log_norm_bound ((P.m : ℝ) • ψ) ∧ (T γ).has_log_norm_bound (cone_log_valuation_cone_fundamental_theory A U c (cone_weight_ratio A a)) ∧
      (T γ).has_log_norm_bound P.sigma_tendsto_at_top ∧ ∀ i, (T γ).has_log_norm_bound (P.trdeg_eq_via_adjoin_embedding i)

def target (A : cone_type k K n) (P : cone_data_cone_fundamental_theory K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K} (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n)
    (c M j e r : ℕ) : complex_points_of_subalgebra R → ℝ :=
  (M : ℝ) • cone_log_valuation_cone_fundamental_theory A U c (cone_weight_ratio A a) - (j : ℝ) • (P.trdeg_eq_via_adjoin_embedding 0 - P.trdeg_eq_via_adjoin_embedding 1) - (e : ℝ) • P.trdeg_eq_via_adjoin_embedding 4 + (r : ℝ) • P.sigma_tendsto_at_top

def cone_target_support_growth : Prop := cone_property_scheme fun {_ _} _ _ _ _ {n _} A P a U c => ∀ B : dynamical_system_data _, 0 < n → B.meromorphic_order_bound U P.ψ →
  B.trivial_order_condition U P.θ → U.boundedness_uniqueness P.θ → (∀ ε > (0 : ℝ), U.algebraic_independence_bounding (cone_log_valuation_cone_fundamental_theory A U c (cone_weight_ratio A a) - P.ψ + ε • U.α)) ∧ ∀ M j e r,
    ContinuousOn (target A P a U c M j e r) U.Ω ∧
      U.adjoin_element_reduction_mod_p (target A P a U c M j e r) ⊆ U.cauchy_bounded_distance (target A P a U c (M + 1) j e r)

def cone_valuation_bound : Prop := cone_property_scheme fun {_ K} _ _ _ _ {_ _} A P a U c => ∀ M j e r,
  (∃ h ∈ U.cauchy_bounded_distance (target A P a U c M j e r), h ≠ 0) → ∃ f ≠ (0 : K), ∀ (O : ValuationSubring K) b,
    (∀ x ∈ A.ring b, x ∈ O) → ∀ B, 1 ≤ B → (∀ p, O.valuation (P.w 4 p) ≤ B) → ∀ l p, ∃ l',
      O.valuation (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤ O.valuation (P.w 1 l') ^ j * B ^ r * O.valuation (cone_weight_ratio A a b) ^ M

structure cone_hypotheses : Prop where
  f_is_additive : entropy_admissibility
  point : bump_function_estimate
  subalg_deriv_stability : main_multivariable_approximation.cone_bound_implication_chain.subalgebra_stability_under_derivations
  exact_transcendence_degree_integrality : main_multivariable_approximation.matrix_shift_integrality
  shift_deriv : axiom_jacobian_criterion
  away : property_localization
  lift_to_QD : property_localization_existence
  disc_height_prop : property_discriminant_height_main_2
  two : property_discriminant_height_main_3
  glue : field_structure_main_convergence
  sigma_tendsto_at_top : growth_param_conditions
  existence_of_subalgebra_and_chart_height_bound_conjectures_3 : existence_of_subalgebra_and_chart_discriminant_height_main
  projection : chart_refinement_with_valuation_condition
  weighted_tree_extension : finite_decomposition_property_discriminant_height_main
  chart_compatibility_with_indexed_data_2 : chart_compatibility_with_indexed_data
  common : pullback_covering_property
  lintegral_tsum_ite_eq_change_of_vars : main_pointwise_bound_discriminant_height_main_2
  cover : integral_finiteness_from_charts
  integral : monomial_integral_finite
  limit : closure_limit_property
  level : dual_subfield_closure
  bound : nevanlinna_main_theorem
  order_triviality : order_triviality_main
  over_set_definition : step_finite_decomposition.tube_covering_divisor_property
  norm_bound_term : step_finite_decomposition.tube_covering_kappa_Lambda_property
  positive : main_theorem_statement_height_bound_conjectures_3_2

def cone_smooth_existence_from_independence_data : Prop := cone_hypotheses → cone_smooth_existence
def cone_decomposition_from_smooth_existence : Prop := cone_hypotheses → cone_smooth_existence → cone_decomposition_existence_cone_fundamental_theory
def cone_ring_condition_transfer_cone_fundamental_theory_3 : Prop := cone_hypotheses → cone_ring_condition_transfer_cone_fundamental_theory_2
def cone_le_relation_axioms_from_independence_data : Prop := cone_hypotheses → cone_le_relation_axioms
def cone_exactness_condition_chain : Prop := cone_hypotheses → cone_le_relation_axioms → cone_uniform_bound
def cone_finiteness_condition : Prop := cone_hypotheses → cone_exponential_integrability
def cone_sum_condition : Prop := cone_hypotheses → cone_closure_additivity
def cone_adjoint_condition : Prop := cone_hypotheses → cone_log_nonvanishing
def cone_base_condition : Prop := cone_hypotheses → cone_support_inclusion
def cone_weights_condition : Prop := cone_hypotheses → cone_valuation_differentiability
def cone_combined_condition_1 : Prop := cone_hypotheses → cone_le_relation_axioms → cone_valuation_differentiability → cone_main_closure_property
def cone_combined_condition_2 : Prop := cone_hypotheses → cone_le_relation_axioms → cone_uniform_bound → cone_exponential_integrability → cone_support_inclusion → cone_main_closure_property → cone_target_support_growth
def cone_form_condition : Prop := cone_hypotheses → cone_main_closure_property → cone_valuation_bound
def cone_main_hypothesis_bundle : Prop := cone_hypotheses → cone_decomposition_existence_cone_fundamental_theory → cone_ring_condition_transfer_cone_fundamental_theory_2 → derivation_valuation_bound_cone_fundamental_theory → cone_closure_additivity → cone_log_nonvanishing → cone_target_support_growth →
  cone_valuation_bound → cone_valuation_inequality_cone_fundamental_theory_3
def cone_conclusion_condition : Prop := cone_valuation_inequality_cone_fundamental_theory_3 → cone_implies_main

theorem cone_main_theorem_cone_fundamental_theory_2 (loc : cone_smooth_existence_from_independence_data) (atlas : cone_decomposition_from_smooth_existence) (cocycles : cone_ring_condition_transfer_cone_fundamental_theory_3) (frame : derivation_valuation_bound_cone_fundamental_theory)
    (principal : cone_le_relation_axioms_from_independence_data) (exact : cone_exactness_condition_chain) (finite : cone_finiteness_condition) (sum : cone_sum_condition)
    (adjoint : cone_adjoint_condition) (base : cone_base_condition) (weights : cone_weights_condition) (weighted_tree_extension : cone_combined_condition_1)
    (lift_growth_bounds_height_bound_implication_chain : cone_combined_condition_2) (form : cone_form_condition) (triple_from_pair : cone_main_hypothesis_bundle) (h : cone_hypotheses) : cone_valuation_inequality_cone_fundamental_theory_3 :=
  have hd := weighted_tree_extension h (principal h) (weights h)
  triple_from_pair h (atlas h (loc h)) (cocycles h) frame (sum h) (adjoint h)
    (lift_growth_bounds_height_bound_implication_chain h (principal h) (exact h (principal h)) (finite h) (base h) hd) (form h hd)

end bounded_height_framework.height_bound_conjectures_2.Cone

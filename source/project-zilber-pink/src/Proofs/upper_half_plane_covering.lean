import Mathlib
import Proofs.trilinear_bound_growth
import Proofs.periodic_holomorphic_extension
import Proofs.sl2_mobius_differentiability
import Proofs.mobius_upper_half_plane
import Proofs.coordinate_axis_decomposition
import Proofs.sl2z_push_action
import Proofs.place_weight_vanishing
import Proofs.weierstrass_j_invariant_lattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I.trilinear_bound_growth_estimates

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

theorem differentiable_rational_function {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    Differentiable ℂ (fun z : Fin n → ℂ => pairing_with_nu_definition θ (z i) (z k)) := by
  simp only [pairing_with_nu_definition, quadratic_evaluation, linear_map_extension, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fun_prop

theorem differentiable_on_rational_function {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    DifferentiableOn ℂ (fun z : Fin n → ℂ => epsilon_lift θ (z i) (z k)) (product_set_definition n) := by
  have hD : DifferentiableOn ℂ discriminant_at_z bounded_coefficient_condition_bounded_growth_radical := abc_analytic_foundation.J.bad_event_condition_holds.1.2
  have hi : DifferentiableOn ℂ (fun z : Fin n → ℂ => discriminant_at_z (z i)) (product_set_definition n) :=
    hD.comp (differentiable_apply i).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz i)
  have hk : DifferentiableOn ℂ (fun z : Fin n → ℂ => discriminant_at_z (z k)) (product_set_definition n) :=
    hD.comp (differentiable_apply k).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz k)
  exact (((differentiable_rational_function θ i k).differentiableOn.pow 6).mul hi).mul hk


theorem evaluation_independent_of_gamma {n : ℕ} (X : mirror_pair_structure n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0) (hik : i ≠ k)
    (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (commutator_in_r : ∀ p r, θ (commutator_x p r) = commutator_x (θ p) (θ r))
    (hθ : ∀ ξ ∈ lie_algebra_subspace X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : analytic_data_structure n) (γ γ' : Fin n → SL(2, ℤ)) (hg : good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path γ P))
    (hg' : good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path γ' P)) {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) :
    theta_composed_with_alpha θ i k (apply_gamma_to_path γ' P) u = theta_composed_with_alpha θ i k (apply_gamma_to_path γ P) u := by
  have hcomp : ∀ v ∈ bounded_coefficient_condition_bounded_growth_radical, multiplicative_action_instance (γ' * γ⁻¹) (apply_gamma_to_path γ P v) = apply_gamma_to_path γ' P v := by
    intro v boolean_component_weight
    rw [cross_product_quadratic_form_action.multicomposition (γ' * γ⁻¹) γ P boolean_component_weight, inv_mul_cancel_right]
  have cone_satisfaction : good_function_structure_probabilistic_independence_bounds X.α0 (fun v => multiplicative_action_instance (γ' * γ⁻¹) (apply_gamma_to_path γ P v)) :=
    cross_product_quadratic_form_action.root_system_agreement X.α0 hg' (fun v boolean_component_weight => (hcomp v boolean_component_weight).symm)
  have hΓ : preserves_vanishing_under_gamma X.α0 (γ' * γ⁻¹) := vanishing_implies_gamma_invariance_theta_vanishing_modular_invariance_3 n X.α0 (γ' * γ⁻¹) (apply_gamma_to_path γ P) hg cone_satisfaction
  have five_d_le_result := implication_b_2 coordinate_axis_decomposition_instance n X i hi k hk hik θ commutator_in_r hθ (γ' * γ⁻¹) hΓ
  have h_theta_invariance_push := theta_invariance_under_push_reverse θ.toLinearMap ((γ' * γ⁻¹) i) ((γ' * γ⁻¹) k) (fun p => five_d_le_result p)
  have hz := abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology.implies_range_in_ball γ P hu
  show epsilon_lift θ (apply_gamma_to_path γ' P u i) (apply_gamma_to_path γ' P u k) = epsilon_lift θ (apply_gamma_to_path γ P u i) (apply_gamma_to_path γ P u k)
  rw [← hcomp u hu]
  exact h_theta_invariance_push _ (Set.mem_univ_pi.1 hz i) _ (Set.mem_univ_pi.1 hz k)

theorem evaluation_periodic_shift {n : ℕ} (X : mirror_pair_structure n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0)
    (hik : i ≠ k) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (commutator_in_r : ∀ p r, θ (commutator_x p r) = commutator_x (θ p) (θ r))
    (hθ : ∀ ξ ∈ lie_algebra_subspace X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : analytic_data_structure n) (γ : Fin n → SL(2, ℤ)) (hg : good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path γ P)) {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) :
    theta_composed_with_alpha θ i k (apply_gamma_to_path γ P) (u + 1) = theta_composed_with_alpha θ i k (apply_gamma_to_path γ P) u := by
  have hg1 := twist_by_modular_T_preserves_vanishing_theta_vanishing_modular_invariance_3 n X.α0 γ P hg
  rw [← evaluation_independent_of_gamma X hi hk hik θ commutator_in_r hθ P γ _ hg hg1 hu]
  simp only [theta_composed_with_alpha, abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology.action_shift_by_one]

def diophantine_triple_conditions {n : ℕ} (α0 : analytic_data_structure n) (𝓑 : Set (analytic_data_structure n)) (α : ℂ → Fin n → ℂ) : Set ℂ :=
  {u | u ∈ bounded_coefficient_condition_bounded_growth_radical ∧ ¬ ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), good_function_structure_probabilistic_independence_bounds α0 (apply_gamma_to_path γ' β) ∧
    ∃ u' ∈ R, α u = apply_gamma_to_path γ' β u'}

theorem fiber_countable_trilinear_bound_growth_estimates (c : ℂ) : {w | w ∈ bounded_coefficient_condition_bounded_growth_radical ∧ upper_half_part w = c}.Countable := by
  by_cases h : {w | w ∈ bounded_coefficient_condition_bounded_growth_radical ∧ upper_half_part w = c}.Nonempty
  · obtain ⟨w_is_grade_zero, hw0, hj0⟩ := h
    have := abc_analytic_foundation.I.frechet_derivative_ideal_properties.sl2z_countable_frechet_derivative_ideal_properties
    refine (Set.countable_range fun g : SL(2, ℤ) => gamma_order_equiv g w_is_grade_zero).mono ?_
    rintro w ⟨hw, hj⟩
    have j_eq_j_prime : j_invariant_abc_analytic_foundation (⟨w_is_grade_zero, hw0⟩ : UpperHalfPlane) = j_invariant_abc_analytic_foundation ⟨w, hw⟩ := by
      rw [← j_invariant_coeq, ← j_invariant_coeq]
      exact hj0.trans hj.symm
    obtain ⟨g, hg⟩ := abc_analytic_foundation.J.j_invariant_fundamental_domain_alt _ _ j_eq_j_prime
    refine ⟨g, ?_⟩
    show gamma_order_equiv g ((⟨w_is_grade_zero, hw0⟩ : UpperHalfPlane) : ℂ) = w
    rw [abc_analytic_foundation.I.sl2z_action_compat_coe, ← hg]
  · rw [Set.not_nonempty_iff_eq_empty.1 h]
    exact Set.countable_empty

theorem tov_nonempty {n : ℕ} (C : step_function_structure_matrix_step_filtration_foundations n) (𝓑 : Set (analytic_data_structure n)) (kernel_vanishes_on_range_complement : Set (Fin n → ℂ))
    (hcov : C.V ⊆ kernel_vanishes_on_range_complement ∪ ⋃ β ∈ 𝓑, componentwise_lift '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n)
    (hP : Over P C) {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) (hW : apply_gamma_to_path γ P u ∉
      {z : Fin n → ℂ | (∀ j, z j ∈ bounded_coefficient_condition_bounded_growth_radical) ∧ componentwise_lift z ∈ kernel_vanishes_on_range_complement}) :
    ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), ∃ u' ∈ R, apply_gamma_to_path γ P u = apply_gamma_to_path γ' β u' := by
  have hz : ∀ j, apply_gamma_to_path γ P u j ∈ bounded_coefficient_condition_bounded_growth_radical := Set.mem_univ_pi.1 (abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology.implies_range_in_ball γ P hu)
  have hV : componentwise_lift (apply_gamma_to_path γ P u) ∈ C.V := by
    have e : componentwise_lift (apply_gamma_to_path γ P u) = componentwise_lift (P.β u) :=
      abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.product_j_invariant abc_analytic_foundation.J.bad_event_condition_holds γ (fun j => abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P hu j)
    rw [e]
    exact hP.1 u hu
  have hV0 : componentwise_lift (apply_gamma_to_path γ P u) ∉ kernel_vanishes_on_range_complement := fun h => hW ⟨hz, h⟩
  rcases hcov hV with h | h
  · exact absurd h hV0
  · simp only [Set.mem_iUnion, Set.mem_image] at h
    obtain ⟨β, hβ, x, ⟨u', exists_decomp, rfl⟩, hx⟩ := h
    have hypothesis_name : ∀ j, ∃ g : SL(2, ℤ), apply_gamma_to_path γ P u j = gamma_order_equiv g (β.β u' j) := by
      intro j
      have hb := abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane β (R_subset exists_decomp) j
      have j_eq_j_prime : j_invariant_abc_analytic_foundation (⟨β.β u' j, hb⟩ : UpperHalfPlane) = j_invariant_abc_analytic_foundation ⟨apply_gamma_to_path γ P u j, hz j⟩ := by
        rw [← j_invariant_coeq, ← j_invariant_coeq]
        exact congrFun hx j
      obtain ⟨g, hg⟩ := abc_analytic_foundation.J.j_invariant_fundamental_domain_alt _ _ j_eq_j_prime
      refine ⟨g, ?_⟩
      show apply_gamma_to_path γ P u j = gamma_order_equiv g ((⟨β.β u' j, hb⟩ : UpperHalfPlane) : ℂ)
      rw [abc_analytic_foundation.I.sl2z_action_compat_coe, ← hg]
    choose γ' hγ' using hypothesis_name
    exact ⟨β, hβ, γ', u', exists_decomp, funext hγ'⟩

theorem bad_set_countable {n : ℕ} (X : mirror_pair_structure n) (𝓑 : Set (analytic_data_structure n)) (h_cover_7 : 𝓑.Finite)
    (prime_spec_base_iff : ∀ β ∈ 𝓑, Over β X.C) (kernel_vanishes_on_range_complement : Set (Fin n → ℂ)) (hV0 : kernel_vanishes_on_range_complement.Finite)
    (hcov : X.C.V ⊆ kernel_vanishes_on_range_complement ∪ ⋃ β ∈ 𝓑, componentwise_lift '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n)
    (hP : Over P X.C) (hg : good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path γ P)) : (diophantine_triple_conditions X.α0 𝓑 (apply_gamma_to_path γ P)).Countable := by
  classical
  have := abc_analytic_foundation.I.frechet_derivative_ideal_properties.sl2z_countable_frechet_derivative_ideal_properties
  have : Countable 𝓑 := h_cover_7.countable.to_subtype
  set W : Set (Fin n → ℂ) := {z | (∀ j, z j ∈ bounded_coefficient_condition_bounded_growth_radical) ∧ componentwise_lift z ∈ kernel_vanishes_on_range_complement} with h_span
  have hW : W.Countable := by
    refine (hV0.countable.biUnion fun v _ =>
      Set.countable_pi (fun j => fiber_countable_trilinear_bound_growth_estimates (v j))).mono ?_
    rintro z ⟨hz, hzV⟩
    simp only [Set.mem_iUnion]
    exact ⟨componentwise_lift z, hzV, fun j => ⟨hz j, rfl⟩⟩
  let ι : Type := Option ((Fin n → SL(2, ℤ)) × 𝓑)
  let A : ι → ℂ → Fin n → ℂ := fun m => Option.elim m (apply_gamma_to_path γ P) (fun p => apply_gamma_to_path p.1 p.2.1)
  have hA : ∀ m, is_gamma_transform_of X.C (A m) := by
    intro m
    rcases m with _ | p
    · exact ⟨γ, P, hP, rfl⟩
    · exact ⟨p.1, p.2.1, prime_spec_base_iff _ p.2.2, rfl⟩
  let root_system_parameters : ℂ → Prop := fun u => ∃ p : (Fin n → SL(2, ℤ)) × 𝓑, ∃ v ∈ R,
    apply_gamma_to_path γ P u = apply_gamma_to_path p.1 p.2.1 v
  have h_poly_comb_prop : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, apply_gamma_to_path γ P u ∉ W → root_system_parameters u := by
    intro u hu hW'
    obtain ⟨β, hβ, γ', u', exists_decomp, he⟩ := tov_nonempty X.C 𝓑 kernel_vanishes_on_range_complement hcov γ P hP hu hW'
    exact ⟨(γ', ⟨β, hβ⟩), u', exists_decomp, he⟩
  let pick : ℂ → ι := fun u => if h : root_system_parameters u then some (Classical.choose h) else none
  have pick_choose : ∀ u, (h : root_system_parameters u) → pick u = some (Classical.choose h) := by
    intro u h
    simp only [pick, dif_pos h]
  have approx_z_exists : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, apply_gamma_to_path γ P u ∉ W → ∃ v ∈ bounded_coefficient_condition_bounded_growth_radical, A (pick u) v = apply_gamma_to_path γ P u := by
    intro u hu hW'
    have h := h_poly_comb_prop u hu hW'
    obtain ⟨v, eval_eq_value, boolean_component_weight⟩ := Classical.choose_spec h
    refine ⟨v, R_subset eval_eq_value, ?_⟩
    rw [pick_choose u h]
    exact boolean_component_weight.symm
  have hS : X.C.S.Nonempty := X.s0_nonempty.mono X.s0_subset_cs
  have hc := countable_exception_set_theta_vanishing_modular_invariance_3 n X.C X.α0 (apply_gamma_to_path γ P) hS ⟨γ, P, hP, rfl⟩ hg ι A hA W bounded_coefficient_condition_bounded_growth_radical pick hW
    subset_rfl approx_z_exists
  refine hc.mono ?_
  rintro u ⟨hu, hnot⟩
  refine ⟨hu, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hW', cone_satisfaction⟩ := hcon
  have h := h_poly_comb_prop u hu hW'
  obtain ⟨v, eval_eq_value, boolean_component_weight⟩ := Classical.choose_spec h
  rw [pick_choose u h] at cone_satisfaction
  exact hnot ⟨(Classical.choose h).2.1, (Classical.choose h).2.2, (Classical.choose h).1, cone_satisfaction,
    v, eval_eq_value, boolean_component_weight⟩


theorem main_theorem_wrapper_trilinear_bound_growth_estimates (hC : periodic_holomorphic_extension_to_ball) : abc_analytic_foundation.I.theta_vanishing_on_family_theta_vanishing_modular_invariance_3 := by
  intro n X i hi k hk hik θ commutator_in_r hθ
  classical
  have hS : X.C.S.Nonempty := X.s0_nonempty.mono X.s0_subset_cs
  obtain ⟨𝓑, h_cover_9, prime_spec_base_iff, kernel_vanishes_on_range_complement, hV0, hcov⟩ := abc_analytic_foundation.P.distinct_embeddings_close_at_prime_holds n X.C hS
  set G : Set (analytic_data_structure n) := {β | β ∈ 𝓑 ∧ ∃ γ, good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path γ β)} with h_zero_2
  have hGf : G.Finite := h_cover_9.subset fun β h => h.1
  let witness_2 : analytic_data_structure n → Fin n → SL(2, ℤ) := fun β =>
    if h : ∃ γ, good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path γ β) then Classical.choose h else 1
  have hγs : ∀ β ∈ G, good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path (witness_2 β) β) := by
    intro β hβ
    simp only [witness_2, dif_pos hβ.2]
    exact Classical.choose_spec hβ.2
  have lifting_existence : ∀ β ∈ G, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, g (exp_decay_factor u) = theta_composed_with_alpha θ i k (apply_gamma_to_path (witness_2 β) β) u := by
    intro β hβ
    obtain ⟨K, hK, -⟩ := bounded_and_exponential_decay θ i k (witness_2 β) β
    exact hC _ K (abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology.monotone_in_Y_valuation_and_factorization_assembly ⟨_, β, prime_spec_base_iff β hβ.1, rfl⟩ (differentiable_on_rational_function θ i k))
      (fun u hu => evaluation_periodic_shift X hi hk hik θ commutator_in_r hθ β (witness_2 β) (hγs β hβ) hu) hK
  choose! g hgd independent_on_Z using lifting_existence
  set r : ℝ := Real.exp (-2 * Real.pi) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi < 0 by linarith only [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hmax : ∀ β ∈ G, ∃ q ∈ closedBall (0 : ℂ) r, IsMaxOn (norm ∘ g β) (closedBall 0 r) q :=
    fun β hβ => (isCompact_closedBall 0 r).exists_isMaxOn (nonempty_closedBall.2 hr0)
      ((hgd β hβ).continuousOn.mono (closedBall_subset_ball hr1)).norm
  choose! q hq hq_max using hmax
  have h_continuous_on_2 : ¬ bounded_coefficient_condition_bounded_growth_radical.Countable :=
    abc_analytic_foundation.I.frechet_derivative_ideal_properties.open_nonempty_not_countable abc_analytic_foundation.I.frechet_derivative_ideal_properties.upper_half_plane_is_open_polynomial_evaluation_and_upper_half_plane ⟨Complex.I, by simp [bounded_coefficient_condition_bounded_growth_radical]⟩
  have h_result_8 : good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path 1 X.α0) := by rw [beta_projection_identity]; exact beta_satisfies X.α0
  have gz_nonzero : G.Nonempty := by
    have hc := bad_set_countable X 𝓑 h_cover_9 prime_spec_base_iff kernel_vanishes_on_range_complement hV0 hcov 1 X.α0 X.over_field h_result_8
    have hns : ¬ bounded_coefficient_condition_bounded_growth_radical ⊆ diophantine_triple_conditions X.α0 𝓑 (apply_gamma_to_path 1 X.α0) := fun h => h_continuous_on_2 (hc.mono h)
    rw [Set.not_subset] at hns
    obtain ⟨u, hu, select_local_pick_structure⟩ := hns
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path γ' β) ∧
        ∃ u' ∈ R, apply_gamma_to_path 1 X.α0 u = apply_gamma_to_path γ' β u' := by
      by_contra hcon
      exact select_local_pick_structure ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', -⟩ := this
    exact ⟨β, hβ, γ', hg'⟩
  obtain ⟨h_beta_le_iterate, one_le_exp_beta, max_image_witness_2⟩ := Set.exists_max_image G (fun β => ‖g β (q β)‖) hGf gz_nonzero
  set M : ℝ := ‖g h_beta_le_iterate (q h_beta_le_iterate)‖ with hM
  have hbound_scaled : ∀ β ∈ G, ∀ u' ∈ R, ‖theta_composed_with_alpha θ i k (apply_gamma_to_path (witness_2 β) β) u'‖ ≤ M := by
    intro β hβ u' hu'
    rw [← independent_on_Z β hβ u' (R_subset hu')]
    have hq' : exp_decay_factor u' ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, q_param_norm_formula, hr]
      apply Real.exp_le_exp.mpr
      have : 1 ≤ u'.im := hu'.2.2
      nlinarith only [this, Real.pi_pos]
    exact (hq_max β hβ hq').trans (max_image_witness_2 β hβ)
  have h_bounded_growth_5 : ∀ (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n), ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical,
      u ∉ diophantine_triple_conditions X.α0 𝓑 (apply_gamma_to_path γ P) → ‖theta_composed_with_alpha θ i k (apply_gamma_to_path γ P) u‖ ≤ M := by
    intro γ P u hu select_local_pick_structure
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path γ' β) ∧
        ∃ u' ∈ R, apply_gamma_to_path γ P u = apply_gamma_to_path γ' β u' := by
      by_contra hcon
      exact select_local_pick_structure ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', u', exists_decomp, he⟩ := this
    have h_beta_in_g : β ∈ G := ⟨hβ, γ', hg'⟩
    have e1 : theta_composed_with_alpha θ i k (apply_gamma_to_path γ P) u = theta_composed_with_alpha θ i k (apply_gamma_to_path γ' β) u' := by
      simp only [theta_composed_with_alpha, he]
    rw [e1, evaluation_independent_of_gamma X hi hk hik θ commutator_in_r hθ β (witness_2 β) γ' (hγs β h_beta_in_g) hg' (R_subset exists_decomp)]
    exact hbound_scaled β h_beta_in_g u' exists_decomp
  have ht_result := bad_set_countable X 𝓑 h_cover_9 prime_spec_base_iff kernel_vanishes_on_range_complement hV0 hcov (witness_2 h_beta_le_iterate) h_beta_le_iterate (prime_spec_base_iff h_beta_le_iterate one_le_exp_beta.1) (hγs h_beta_le_iterate one_le_exp_beta)
  have hball : ∀ q0 ∈ ball (0 : ℂ) 1, ‖g h_beta_le_iterate q0‖ ≤ M := by
    intro q0 zero_character_bounded_denominator
    by_contra hlt
    push Not at hlt
    have h_b_ne_zero : ({0} ∪ exp_decay_factor '' diophantine_triple_conditions X.α0 𝓑 (apply_gamma_to_path (witness_2 h_beta_le_iterate) h_beta_le_iterate) : Set ℂ).Countable :=
      (Set.countable_singleton 0).union (ht_result.image exp_decay_factor)
    have hopen : IsOpen (ball (0 : ℂ) 1 ∩ (norm ∘ g h_beta_le_iterate) ⁻¹' Set.Ioi M) :=
      (hgd h_beta_le_iterate one_le_exp_beta).continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Ioi
    obtain ⟨pm_identity, ⟨h_pm_witness_1, term_vtetkn⟩, h_22⟩ :=
      (h_b_ne_zero.dense_compl ℂ).inter_open_nonempty _ hopen ⟨q0, zero_character_bounded_denominator, hlt⟩
    have pm_nonzero : pm_identity ≠ 0 := fun h => h_22 (Or.inl h)
    set double_submodule_via_product := Function.Periodic.invQParam 1 pm_identity with h_inv_q_param
    have he : exp_decay_factor double_submodule_via_product = pm_identity := by
      rw [q_param_equals_periodic_qparam]
      exact Function.Periodic.qParam_right_inv one_ne_zero pm_nonzero
    have hu2 : double_submodule_via_product ∈ bounded_coefficient_condition_bounded_growth_radical := by
      show 0 < double_submodule_via_product.im
      rw [h_inv_q_param, Function.Periodic.im_invQParam]
      have h1 : ‖pm_identity‖ < 1 := by simpa [mem_ball, dist_zero_right] using h_pm_witness_1
      have h2 : 0 < ‖pm_identity‖ := norm_pos_iff.2 pm_nonzero
      have h3 : Real.log ‖pm_identity‖ < 0 := Real.log_neg h2 h1
      have h4 : 0 < 2 * Real.pi := by positivity
      have h5 : -(1 : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by norm_num) h4
      nlinarith only [h3, h5]
    have h_not_mem_4 : double_submodule_via_product ∉ diophantine_triple_conditions X.α0 𝓑 (apply_gamma_to_path (witness_2 h_beta_le_iterate) h_beta_le_iterate) := fun h => h_22 (Or.inr ⟨double_submodule_via_product, h, he⟩)
    have hb := h_bounded_growth_5 (witness_2 h_beta_le_iterate) h_beta_le_iterate double_submodule_via_product hu2 h_not_mem_4
    rw [← independent_on_Z h_beta_le_iterate one_le_exp_beta double_submodule_via_product hu2, he] at hb
    exact absurd term_vtetkn (not_lt.2 hb)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball (hgd h_beta_le_iterate one_le_exp_beta) (closedBall_subset_ball hr1 (hq h_beta_le_iterate one_le_exp_beta)) (fun q hq => hball q hq)
  set κ : ℂ := g h_beta_le_iterate (q h_beta_le_iterate) with hκ
  have spec_inclusion_eq_kappa : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, theta_composed_with_alpha θ i k (apply_gamma_to_path (witness_2 h_beta_le_iterate) h_beta_le_iterate) u = κ := by
    intro u hu
    rw [← independent_on_Z h_beta_le_iterate one_le_exp_beta u hu]
    exact hconst (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.mobius_in_unit_ball hu)
  let F : (Fin n → ℂ) → ℂ := fun z => epsilon_lift θ (z i) (z k) - κ
  have hF : DifferentiableOn ℂ F (product_set_definition n) := (differentiable_on_rational_function θ i k).sub_const κ
  have h0 : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, F (X.α0.β u) = 0 := by
    refine ((hγs h_beta_le_iterate one_le_exp_beta) F hF).1 fun u hu => ?_
    show theta_composed_with_alpha θ i k (apply_gamma_to_path (witness_2 h_beta_le_iterate) h_beta_le_iterate) u - κ = 0
    rw [spec_inclusion_eq_kappa u hu, sub_self]
  obtain ⟨⟨h_gamma_lt, poly_q, -, hg1, e1, he1, hx1⟩, -⟩ := coordinate_axis_decomposition_instance n X i hi
  have h1 : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, theta_composed_with_alpha θ i k (apply_gamma_to_path h_gamma_lt poly_q) u = κ := by
    intro u hu
    have := ((hg1 F hF).2 h0) u hu
    exact sub_eq_zero.1 this
  have explicit_5x5_matrix : 1 ≤ poly_q.e i := by
    have h := congrFun hx1 0
    simp only [scaled_quadratic_vector, e_is_idempotent, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h
    by_contra hlt
    have k_nonneg : poly_q.e i = 0 := by omega
    rw [k_nonneg] at h
    simp at h
    linarith only [h, he1]
  obtain ⟨K, -, hK⟩ := bounded_and_exponential_decay θ i k h_gamma_lt poly_q
  have h_nonneg_expression : κ = 0 := by
    have hb : ∀ y : ℝ, 0 < y → ‖κ‖ ≤ K * Real.exp (-y) := by
      intro y hy
      have hu : (y : ℂ) * Complex.I ∈ bounded_coefficient_condition_bounded_growth_radical := by simp [bounded_coefficient_condition_bounded_growth_radical, hy]
      have := hK explicit_5x5_matrix _ hu (by simp)
      rw [h1 _ hu] at this
      simpa using this
    have ht : Tendsto (fun y : ℝ => K * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K
    have : ‖κ‖ ≤ 0 :=
      ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun y hy => hb y (by linarith only [hy])⟩)
    exact norm_le_zero_iff.1 this
  intro u hu
  have := h0 u hu
  simp only [F, h_nonneg_expression, sub_zero] at this
  exact this

end

end abc_analytic_foundation.I.trilinear_bound_growth_estimates

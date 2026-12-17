import Mathlib
import Proofs.gamma_transform_vanishing
import Proofs.frechet_derivative_ideal
import Proofs.sl2_modular_eval
import Proofs.rational_matrix_theta
import Proofs.mobius_upper_half_plane_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I.frechet_derivative_ideal_properties

open Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem sl2z_countable_frechet_derivative_ideal_properties : Countable SL(2, ℤ) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

theorem upper_half_plane_is_open_polynomial_evaluation_and_upper_half_plane : IsOpen abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
  show IsOpen {u : ℂ | 0 < u.im}
  exact isOpen_lt continuous_const Complex.continuous_im

theorem open_nonempty_not_countable {O : Set ℂ} (h : IsOpen O) (kernel_nonzero : O.Nonempty) : ¬ O.Countable :=
  fun hc => (h.measure_pos MeasureTheory.volume kernel_nonzero).ne' (hc.measure_zero MeasureTheory.volume)

theorem sl2_action_preserves_upper_half_plane (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical) : abc_analytic_foundation.gamma_order_equiv g z ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show abc_analytic_foundation.gamma_order_equiv g (τ : ℂ) ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical
  rw [abc_analytic_foundation.I.sl2z_action_compat_coe]
  exact (g • τ).2

theorem ratio_cocycle_composition (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical) :
    abc_analytic_foundation.gamma_order_equiv (g * h) z = abc_analytic_foundation.gamma_order_equiv g (abc_analytic_foundation.gamma_order_equiv h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show abc_analytic_foundation.gamma_order_equiv (g * h) (τ : ℂ) = abc_analytic_foundation.gamma_order_equiv g (abc_analytic_foundation.gamma_order_equiv h (τ : ℂ))
  rw [abc_analytic_foundation.I.sl2z_action_compat_coe, abc_analytic_foundation.I.sl2z_action_compat_coe, abc_analytic_foundation.I.sl2z_action_compat_coe, mul_smul]

theorem left_identity_one (z : ℂ) : abc_analytic_foundation.gamma_order_equiv 1 z = z := by
  simp [abc_analytic_foundation.gamma_order_equiv]

theorem inverse_action_cancels_frechet_derivative_ideal_properties (h : SL(2, ℤ)) {w : ℂ} (hw : w ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical) : abc_analytic_foundation.gamma_order_equiv h (abc_analytic_foundation.gamma_order_equiv h⁻¹ w) = w := by
  rw [← ratio_cocycle_composition _ _ hw, mul_inv_cancel, left_identity_one]

theorem mobius_action_continuous_on_upper_half_plane (g : SL(2, ℤ)) : ContinuousOn (abc_analytic_foundation.gamma_order_equiv g) abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
  unfold abc_analytic_foundation.gamma_order_equiv
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro z hz
  exact sl2_lower_entry_nonzero_on_upper_half_plane g hz

theorem polynomial_beta_continuous {n : ℕ} (P : abc_analytic_foundation.analytic_data_structure n) (k : Fin n) :
    ContinuousOn (fun u => P.β u k) abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
  have hee : Continuous abc_analytic_foundation.exp_decay_factor := by
    unfold abc_analytic_foundation.exp_decay_factor
    fun_prop
  have h2 : ContinuousOn (fun u => P.φ k (abc_analytic_foundation.exp_decay_factor u)) abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical :=
    (P.diff k).continuousOn.comp hee.continuousOn (fun u hu => abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.mobius_in_unit_ball hu)
  show ContinuousOn (fun u => (P.e k : ℂ) * u + P.φ k (abc_analytic_foundation.exp_decay_factor u)) abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical
  exact (by fun_prop : Continuous fun u : ℂ => (P.e k : ℂ) * u).continuousOn.add h2

theorem composed_action_continuous {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : abc_analytic_foundation.analytic_data_structure n) (i : Fin n) :
    ContinuousOn (fun u => abc_analytic_foundation.I.apply_gamma_to_path γ P u i) abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
  show ContinuousOn (fun u => abc_analytic_foundation.gamma_order_equiv (γ i) (P.β u i)) abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical
  exact (mobius_action_continuous_on_upper_half_plane (γ i)).comp (polynomial_beta_continuous P i)
    (fun u hu => abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P hu i)

theorem existence_of_decomposition_with_modular_element (hJ1 : abc_analytic_foundation.P.galois_sum_bound) (local_param : abc_analytic_foundation.P.local_parametrization_near_cusp) (cover_refinement : abc_analytic_foundation.I.countable_exception_set_theta_vanishing_modular_invariance_2) (h2 : abc_analytic_foundation.I.doubled_fin)
    {n : ℕ} (X : abc_analytic_foundation.I.mirror_pair_structure n) (i : Fin n) (hi : i ∈ X.S0) (h : SL(2, ℤ)) :
    ∃ (γ : Fin n → SL(2, ℤ)) (P : abc_analytic_foundation.analytic_data_structure n) (m : ℤ), abc_analytic_foundation.Over P X.C ∧
      abc_analytic_foundation.I.good_function_structure_probabilistic_independence_bounds X.α0 (abc_analytic_foundation.I.apply_gamma_to_path γ P) ∧ 0 < P.e i ∧ γ i = h * ModularGroup.T ^ m := by
  classical
  have hiS : i ∈ X.C.S := X.s0_subset_cs hi
  obtain ⟨Y, B, h_b_finite, h_bound_y, obtain_y_b_result, -⟩ := local_param n X.C i hiS
  let U : Set ℂ := abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical ∩ abc_analytic_foundation.gamma_order_equiv h⁻¹ ⁻¹' {w | Y < w.im}
  have hUo : IsOpen U := (mobius_action_continuous_on_upper_half_plane h⁻¹).isOpen_inter_preimage upper_half_plane_is_open_polynomial_evaluation_and_upper_half_plane
    (isOpen_lt continuous_const Complex.continuous_im)
  let t : ℂ := ((|Y| + 1 : ℝ) : ℂ) * Complex.I
  have ht : t ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
    show 0 < t.im
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    positivity
  have hw0 : abc_analytic_foundation.gamma_order_equiv h t ∈ U := by
    refine ⟨sl2_action_preserves_upper_half_plane h ht, ?_⟩
    show Y < (abc_analytic_foundation.gamma_order_equiv h⁻¹ (abc_analytic_foundation.gamma_order_equiv h t)).im
    rw [← ratio_cocycle_composition _ _ ht, inv_mul_cancel, left_identity_one]
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    linarith [le_abs_self Y]
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation := h2 n X i hiS (sl2_action_preserves_upper_half_plane h ht)
  obtain ⟨z, h_mem_u, hz⟩ := mem_closure_iff.1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation U hUo hw0
  simp only [Set.mem_iUnion, Set.mem_image] at hz
  obtain ⟨α, ⟨h_alpha, h_second_11⟩, u0, hu0, rfl⟩ := hz
  obtain ⟨term_gavazm, obtain_mid, obtain_eq, rfl⟩ := h_alpha
  let O : Set ℂ := abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical ∩ (fun v => abc_analytic_foundation.I.apply_gamma_to_path term_gavazm obtain_mid v i) ⁻¹' U
  have hOo : IsOpen O := (composed_action_continuous term_gavazm obtain_mid i).isOpen_inter_preimage upper_half_plane_is_open_polynomial_evaluation_and_upper_half_plane hUo
  have not_countable_2 : ¬ O.Countable := open_nonempty_not_countable hOo ⟨u0, hu0, h_mem_u⟩
  have h_frobenius_defect_eq : ∀ v ∈ O, ∃ x : (Fin n → SL(2, ℤ)) × B,
      x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical,
        abc_analytic_foundation.I.apply_gamma_to_path (Function.update x.1 i (h * x.1 i)) x.2.1 v' = abc_analytic_foundation.I.apply_gamma_to_path term_gavazm obtain_mid v := by
    intro v boolean_component_weight
    have h_bounded_growth : v ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := boolean_component_weight.1
    have ha : ∀ k, abc_analytic_foundation.I.apply_gamma_to_path term_gavazm obtain_mid v k ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical :=
      fun k => sl2_action_preserves_upper_half_plane _ (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane obtain_mid h_bounded_growth k)
    let z' : Fin n → ℂ :=
      Function.update (abc_analytic_foundation.I.apply_gamma_to_path term_gavazm obtain_mid v) i (abc_analytic_foundation.gamma_order_equiv h⁻¹ (abc_analytic_foundation.I.apply_gamma_to_path term_gavazm obtain_mid v i))
    have hz' : ∀ k, z' k ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
      intro k
      by_cases hk : k = i
      · rw [hk]
        simp only [z', Function.update_self]
        exact sl2_action_preserves_upper_half_plane _ (ha i)
      · simp only [z', Function.update_of_ne hk]
        exact ha k
    have eval2_eq_upper_half : abc_analytic_foundation.componentwise_lift z' = abc_analytic_foundation.componentwise_lift (obtain_mid.β v) := by
      funext k
      by_cases hk : k = i
      · rw [hk]
        simp only [abc_analytic_foundation.componentwise_lift, z', Function.update_self]
        rw [abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.j_invariant_sl2z_slash hJ1 _ (ha i)]
        exact abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.j_invariant_sl2z_slash hJ1 _ (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane obtain_mid h_bounded_growth i)
      · simp only [abc_analytic_foundation.componentwise_lift, z', Function.update_of_ne hk]
        exact abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.j_invariant_sl2z_slash hJ1 _ (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane obtain_mid h_bounded_growth k)
    have hzV : abc_analytic_foundation.componentwise_lift z' ∈ X.C.V := by
      rw [eval2_eq_upper_half]
      exact obtain_eq.1 v h_bounded_growth
    have h_y_lt_im : Y < (z' i).im := by
      simp only [z', Function.update_self]
      exact boolean_component_weight.2.2
    obtain ⟨β, hβ, u', hu', γ', hγ', hzeq⟩ := obtain_y_b_result z' hz' hzV h_y_lt_im
    have mem_bounded_growth : u' ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := abc_analytic_foundation.R_subset hu'
    refine ⟨(γ', ⟨β, hβ⟩), hγ', u', mem_bounded_growth, ?_⟩
    funext k
    have e1 : z' k = abc_analytic_foundation.gamma_order_equiv (γ' k) (β.β u' k) := congrFun hzeq k
    by_cases hk : k = i
    · rw [hk] at e1 ⊢
      simp only [z', Function.update_self] at e1
      show abc_analytic_foundation.gamma_order_equiv (Function.update γ' i (h * γ' i) i) (β.β u' i) = abc_analytic_foundation.I.apply_gamma_to_path term_gavazm obtain_mid v i
      rw [Function.update_self, ratio_cocycle_composition _ _ (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane β mem_bounded_growth i), ← e1,
        inverse_action_cancels_frechet_derivative_ideal_properties h (ha i)]
    · simp only [z', Function.update_of_ne hk] at e1
      show abc_analytic_foundation.gamma_order_equiv (Function.update γ' i (h * γ' i) k) (β.β u' k) = abc_analytic_foundation.I.apply_gamma_to_path term_gavazm obtain_mid v k
      rw [Function.update_of_ne hk, ← e1]
  have : Countable SL(2, ℤ) := sl2z_countable_frechet_derivative_ideal_properties
  have : Countable B := h_b_finite.countable.to_subtype
  obtain ⟨x0, -⟩ := h_frobenius_defect_eq u0 ⟨hu0, h_mem_u⟩
  have : Nonempty ((Fin n → SL(2, ℤ)) × B) := ⟨x0⟩
  let spec : ℂ → (Fin n → SL(2, ℤ)) × B → Prop := fun v x =>
    x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical,
      abc_analytic_foundation.I.apply_gamma_to_path (Function.update x.1 i (h * x.1 i)) x.2.1 v' = abc_analytic_foundation.I.apply_gamma_to_path term_gavazm obtain_mid v
  let pick : ℂ → (Fin n → SL(2, ℤ)) × B := fun v =>
    if boolean_component_weight : ∃ x, spec v x then Classical.choose boolean_component_weight else Classical.arbitrary _
  have approx_z_exists : ∀ v ∈ O, spec v (pick v) := by
    intro v boolean_component_weight
    have hex : ∃ x, spec v x := h_frobenius_defect_eq v boolean_component_weight
    simp only [pick, dif_pos hex]
    exact Classical.choose_spec hex
  let A : (Fin n → SL(2, ℤ)) × B → ℂ → Fin n → ℂ := fun x =>
    abc_analytic_foundation.I.apply_gamma_to_path (Function.update x.1 i (h * x.1 i)) x.2.1
  have hA : ∀ x, abc_analytic_foundation.I.is_gamma_transform_of X.C (A x) := fun x => ⟨_, x.2.1, (h_bound_y x.2.1 x.2.2).1, rfl⟩
  have h_factorization_13 := cover_refinement n X.C X.α0 (abc_analytic_foundation.I.apply_gamma_to_path term_gavazm obtain_mid) ⟨i, hiS⟩ ⟨term_gavazm, obtain_mid, obtain_eq, rfl⟩ h_second_11
    ((Fin n → SL(2, ℤ)) × B) A hA ∅ O pick Set.countable_empty (fun v boolean_component_weight => boolean_component_weight.1)
    (fun v boolean_component_weight _ => (approx_z_exists v boolean_component_weight).2)
  obtain ⟨v, h_val_psi_iff, h_good_func⟩ : ∃ v ∈ O, abc_analytic_foundation.I.good_function_structure_probabilistic_independence_bounds X.α0 (A (pick v)) := by
    by_contra hcon
    push Not at hcon
    apply not_countable_2
    refine Set.Countable.mono ?_ h_factorization_13
    intro v boolean_component_weight
    exact ⟨boolean_component_weight, Or.inr (hcon v boolean_component_weight)⟩
  obtain ⟨hT, -⟩ := approx_z_exists v h_val_psi_iff
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hT
  refine ⟨Function.update (pick v).1 i (h * (pick v).1 i), (pick v).2.1, m,
    (h_bound_y _ (pick v).2.2).1, h_good_func, (h_bound_y _ (pick v).2.2).2, ?_⟩
  rw [Function.update_self, hm]

end

end abc_analytic_foundation.I.frechet_derivative_ideal_properties

namespace abc_analytic_foundation.I

open scoped MatrixGroups

theorem derives_coordinate_axis_decomposition (hJ1 : abc_analytic_foundation.P.galois_sum_bound) (local_param : abc_analytic_foundation.P.local_parametrization_near_cusp) (cover_refinement : abc_analytic_foundation.I.countable_exception_set_theta_vanishing_modular_invariance_2) (h2 : abc_analytic_foundation.I.doubled_fin) :
    abc_analytic_foundation.I.coordinate_axis_decomposition := by
  intro n X i hi
  constructor
  · obtain ⟨γ, P, m, prime_spec_base_iff, hg, he, hγ⟩ := frechet_derivative_ideal_properties.existence_of_decomposition_with_modular_element hJ1 local_param cover_refinement h2 X i hi 1
    refine ⟨γ, P, prime_spec_base_iff, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [abc_analytic_foundation.I.scaled_quadratic_vector]
    rw [hγ, one_mul, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [abc_analytic_foundation.I.e_is_idempotent]
  · obtain ⟨γ, P, m, prime_spec_base_iff, hg, he, hγ⟩ :=
      frechet_derivative_ideal_properties.existence_of_decomposition_with_modular_element hJ1 local_param cover_refinement h2 X i hi ModularGroup.S
    refine ⟨γ, P, prime_spec_base_iff, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [abc_analytic_foundation.I.scaled_quadratic_vector]
    rw [hγ, Matrix.SpecialLinearGroup.coe_mul,
      ModularGroup.coe_S, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [abc_analytic_foundation.I.e_is_idempotent, Matrix.mul_apply, Fin.sum_univ_two]

theorem coordinate_decomposition_implies_global_surjectivity (term_ryqoma : abc_analytic_foundation.I.coordinate_axis_decomposition) : abc_analytic_foundation.I.global_surjectivity :=
  abc_analytic_foundation.I.base_property_from_three_hypotheses abc_analytic_foundation.I.ideal_property abc_analytic_foundation.I.scaled_vector_in_lie_algebra_subspace term_ryqoma

end abc_analytic_foundation.I

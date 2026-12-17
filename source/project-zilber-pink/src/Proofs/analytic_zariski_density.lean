import Proofs.homogeneous_ideal_dimension
import Proofs.bounded_lattice_approximation_2
import Proofs.automorphic_forms_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds chain_threshold_structure is_algebraically_dependent matrix_eq_entrywise ex)
namespace bounded_lattice_approximation
open matrix_quadratic_form_bounds.F

theorem local_nonvanishing_and_injective_fderiv {m : ℕ} {κ : Type} [Fintype κ] {g : (Fin m → ℂ) → κ → ℂ} {r : ℝ} (height_zero_real : 0 < r) {c₀ : κ}
    (d : DifferentiableOn ℂ g (Metric.ball 0 r)) (h0 : g 0 c₀ ≠ 0)
    (i : Function.Injective (fderiv ℂ (fun w : Fin (m + 1) → ℂ => (1 + w 0) • g (Fin.tail w)) 0)) :
    ∃ r' ≤ r, 0 < r' ∧ (∀ w ∈ Metric.ball 0 r', g w c₀ ≠ 0) ∧
      DifferentiableOn ℂ (fun w c => g w c / g w c₀) (Metric.ball 0 r') ∧
      Function.Injective (fderiv ℂ (fun w c => g w c / g w c₀) 0) := by
  have d0 := d.differentiableAt (Metric.ball_mem_nhds 0 height_zero_real)
  have col_dot_symm := differentiableAt_pi.1 d0 c₀
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (col_dot_symm.continuousAt.eventually_ne h0)
  have nz : ∀ w ∈ Metric.ball (0 : Fin m → ℂ) (min r ε), g w c₀ ≠ 0 := fun w h =>
    he w (Metric.ball_subset_ball (min_le_right _ _) h)
  have d1 := differentiableOn_pi.1 (d.mono (Metric.ball_subset_ball (min_le_left r ε)))
  have d2 : DifferentiableOn ℂ (fun w c => g w c / g w c₀) (Metric.ball 0 (min r ε)) :=
    differentiableOn_pi.2 fun c => ((d1 c).mul ((d1 c₀).inv nz)).congr fun _ _ => div_eq_mul_inv _ _
  have nb := Metric.ball_mem_nhds (0 : Fin m → ℂ) (lt_min height_zero_real e0)
  refine ⟨_, min_le_left _ _, lt_min height_zero_real e0, nz, d2, (injective_iff_map_eq_zero _).2 fun v boolean_component_weight => ?_⟩
  have e1 := ((col_dot_symm.hasFDerivAt.smul (d2.differentiableAt nb).hasFDerivAt).congr_of_eventuallyEq (f₁ := g)
    (Filter.mem_of_superset nb fun w h => funext fun c => (mul_div_cancel₀ _ (nz w h)).symm)).fderiv
  let τ : (Fin (m + 1) → ℂ) →L[ℂ] Fin m → ℂ := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ
  have e2 : HasFDerivAt (fun w : Fin (m + 1) → ℂ => (1 + w 0) • g (Fin.tail w)) _ 0 :=
    ((hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin (m + 1)) (0 : Fin (m + 1) → ℂ)).const_add (1 : ℂ)).smul
      (HasFDerivAt.comp (g := g) 0 d0.hasFDerivAt τ.hasFDerivAt)
  rw [e2.fderiv] at i
  have z := (injective_iff_map_eq_zero _).1 i (Fin.cons (-(fderiv ℂ (fun w => g w c₀) 0 v / g 0 c₀)) v) (by
    have t : ∀ a : ℂ, τ (Fin.cons a v) = v := fun a => rfl
    funext c
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, t, e1]
    simp [boolean_component_weight, show Fin.tail (0 : Fin (m + 1) → ℂ) = 0 from rfl]
    field_simp
    ring)
  exact funext fun j => congrFun z j.succ

theorem integrality_transfer_through_injective_map (fill : matrix_quadratic_form_bounds.analytic_zariski_dense_extension) (a_9_le_g_r : matrix_quadratic_form_bounds.formal_implicit_function) (matrix_right_inverse : adjoin_range_T) (matrix_left_inverse : subharmonic_constancy) (proj_second_component : domain_regular_axiom) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance)
    (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (wronskian_growth_bound : good_tuple_structure_polynomial_representation_and_determinant_solvers.holomorphic_chart_existence) (lo : good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_extension_local) (rk : F.nonvanishing_multivariate_polynomial_condition) : master_axioms := by
  intro D M κ _ θ 𝒯 m0 ad_J_is_idempotent_cubed b U y o
  have property_N : ∀ γ ∈ D.tag_of M, preserves_structure D.L D.y₀ γ := fun γ h => (((lv D M).1 γ).1 h).1
  have sub : jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y) ⊆ D.X := by rintro _ ⟨γ, h, x, hx, rfl⟩; exact action_preserves_parabolic (property_N γ h) hx.1
  have pa : ∀ γ ∈ D.tag_of M, ∀ x ∈ D.X, valid_params_probabilistic_independence_bounds (θ x) (θ (multiplicative_action_instance γ x)) := fun γ h x hx =>
    (b.sep x hx _ (action_preserves_parabolic (property_N γ h) hx)).2 ⟨γ, h, rfl⟩
  have st : ∀ γ ∈ D.tag_of M, ∀ x ∈ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y), multiplicative_action_instance γ x ∈ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y) := by
    rintro γ h _ ⟨δ, h', x, hx, rfl⟩
    exact ⟨γ * δ, mul_mem h h', x, hx, (action_composition_group_action_height_bounds_2 _ _ _).symm⟩
  have bounded_of_succ : ∀ c₀, ∀ z ∈ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y), θ z c₀ ≠ 0 → ∃ x ∈ D.shifted_set U y, θ x c₀ ≠ 0 ∧ proportional_entries_from θ c₀ z = proportional_entries_from θ c₀ x := by
    rintro c₀ _ ⟨γ, h, x, hx, rfl⟩ z0
    obtain ⟨s, s0, e⟩ := pa γ h x hx.1
    exact ⟨x, hx, fun h => z0 (by rw [e, Pi.smul_apply, h, smul_zero]), funext fun c => by
      rw [proportional_entries_from, e]; exact mul_div_mul_left _ _ s0⟩
  obtain ⟨k, -, triple_y_one_one_y_inv⟩ := b.full
  have cross_block_apply : ∀ f ∈ theta_specialization θ, D.smooth_decay_condition f ∧ ((∀ x ∈ D.shifted_set U y, f x = 0) → ∀ x ∈ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y), f x = 0) := by
    rintro _ ⟨j, P, hP, -, rfl⟩
    refine ⟨((triple_y_one_one_y_inv j _).2 ⟨P, hP, fun _ _ => rfl⟩).1.1, ?_⟩
    rintro h _ ⟨γ, a, x, hx, rfl⟩
    obtain ⟨s, -, e⟩ := pa γ a x hx.1
    change eval _ P = 0
    rw [e, P_holds_for_algebra_map hP]; exact mul_eq_zero_of_right _ (h x hx)
  refine brumerkraemer_bound fill a_9_le_g_r matrix_right_inverse matrix_left_inverse proj_second_component b.model sub ⟨y, subset_of_saturation _ _ (y_in o.1)⟩
    (fun f a f' a' h => ((le_H_plus_one_times_pi D U y o).2.2.2.2.2.2.2.1 f f' (cross_block_apply f a).1 (cross_block_apply f' a').1 fun x hx =>
      h x (subset_of_saturation _ _ hx)).imp (cross_block_apply f a).2 (cross_block_apply f' a').2) (fun z hz x hx p => ?_) (fun c₀ q => ?_)
    (fun c₀ T hT x hx h => ?_) ?_
  · obtain ⟨δ, h, rfl⟩ := (b.sep z (sub hz) x hx).1 p
    exact st δ h z hz
  · obtain ⟨R, a, h⟩ := rk D M κ θ 𝒯 m0 ad_J_is_idempotent_cubed b U y c₀ o q
    refine ⟨R, a, mem_ideal_iff_eval_vanishes.2 fun z hz z0 => ?_⟩
    obtain ⟨x, hx, x0, e⟩ := bounded_of_succ c₀ z hz z0
    rw [e]; exact h x hx x0
  · have p0 := norm_pos_iff.2 h
    obtain ⟨K, kX, derivation_vanishes_on_k0, hK⟩ := lo D M κ θ 𝒯 m0 ad_J_is_idempotent_cubed b (‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1)) (by positivity)
    have option_elim_fun : ‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1) * ‖x‖ ^ T.card < ‖∏ i ∈ T, x i‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (lt_add_one _) p0
    generalize ‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1) = ε at hK option_elim_fun
    have sc : IsCompact (K ∩ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y)) := by
      have := derivation_vanishes_on_k0.inter_right ((((derive_transcendence_axioms_from_chain D U y o).1 K kX derivation_vanishes_on_k0).subset
        (Set.sep_subset _ fun Z => ∃ γ ∈ D.tag_of M, Z = multiplicative_action_instance γ '' D.shifted_set U y)).isClosed_sUnion (by
          rintro _ ⟨-, γ, a, rfl⟩
          rw [(transpose_2 lv action_preserves_subspace_and_rank (property_N γ a) o).2.1]; exact isClosed_2 (ch D).2.2.1))
      convert this using 1
      refine Set.ext fun v => and_congr_right fun boolean_component_weight => ⟨?_, ?_⟩
      · rintro ⟨γ, a, w, hw, rfl⟩
        exact ⟨_, ⟨⟨⟨γ, property_N γ a, rfl⟩, _, ⟨w, hw, rfl⟩, boolean_component_weight⟩, γ, a, rfl⟩, w, hw, rfl⟩
      · rintro ⟨_, ⟨-, γ, a, rfl⟩, w, hw, rfl⟩
        exact ⟨γ, a, w, hw, rfl⟩
    have := isCompact_iff_compactSpace.1 sc
    have matrix_entry_bound_conjTranspose : ∀ c, Continuous fun p : ↥(K ∩ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y)) × (κ → ℂ) => θ p.1 c := fun c =>
      (((ho D).2.1 _ (b.jet_implies c).1).1.mono fun v boolean_component_weight => kX boolean_component_weight.1).restrict.comp continuous_fst
    have tuple_x := isClosedMap_snd_of_compactSpace _
      (isClosed_eq (continuous_pi matrix_entry_bound_conjTranspose) ((matrix_entry_bound_conjTranspose c₀).smul continuous_snd))
    have op : IsOpen {z : κ → ℂ | ε * ‖z‖ ^ T.card < ‖∏ i ∈ T, z i‖} := isOpen_lt (by fun_prop) (by fun_prop)
    obtain ⟨⟨v, _⟩, e, rfl⟩ := closure_minimal (by
      rintro _ ⟨h1, z, ⟨hz, z0⟩, rfl⟩
      have int_weight_to_lie : θ z = θ z c₀ • proportional_entries_from θ c₀ z := funext fun c => (mul_div_cancel₀ _ z0).symm
      obtain ⟨δ, a, v, boolean_component_weight, rfl⟩ := hK T hT z (sub hz) (by
        have pr : ∏ i ∈ T, θ z i = θ z c₀ ^ T.card * ∏ i ∈ T, proportional_entries_from θ c₀ z i := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => congrFun int_weight_to_lie i
        rw [pr, congrArg norm int_weight_to_lie, norm_smul, mul_pow, norm_mul, norm_pow, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (le_of_lt h1) (by positivity))
      obtain ⟨s, s0, e⟩ := pa δ a v (kX boolean_component_weight)
      have := st _ (inv_mem a) _ hz
      rw [← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one] at this
      refine ⟨(⟨v, boolean_component_weight, this⟩, proportional_entries_from θ c₀ (multiplicative_action_instance δ v)), smul_right_injective _ s0 ?_, rfl⟩
      change s • θ v = s • θ v c₀ • proportional_entries_from θ c₀ (multiplicative_action_instance δ v)
      rw [smul_smul, ← e]
      exact int_weight_to_lie.trans (congrArg (· • proportional_entries_from θ c₀ (multiplicative_action_instance δ v)) (congrFun e c₀))) tuple_x (op.inter_closure ⟨option_elim_fun, hx⟩)
    have e' : θ v = θ v c₀ • _ := e
    have v0 : θ v c₀ ≠ 0 := fun z => b.model.ne v (kX v.2.1) (by rw [e', z, zero_smul])
    exact ⟨v, ⟨v.2.2, v0⟩, funext fun c => by rw [proportional_entries_from, congrFun e' c]; exact mul_div_cancel_left₀ _ v0⟩
  · rintro c₀ _ ⟨z, ⟨hz, z0⟩, rfl⟩
    obtain ⟨x, hx, x0, e⟩ := bounded_of_succ c₀ z hz z0
    obtain ⟨o', em⟩ := (galois_gl_finite_fiber_3 D U y o).1 x hx
    obtain ⟨r, Φ, height_zero_real, p0, mem, relation_monotone_zero_level, inj⟩ := wronskian_growth_bound D M κ θ 𝒯 m0 ad_J_is_idempotent_cubed b U x o'
    rw [equivalence_of_members hx.2] at mem
    rw [← p0] at e x0
    rw [← em]
    obtain ⟨r', le, p, nz, d, i⟩ := local_nonvanishing_and_injective_fderiv (g := fun w => θ (Φ w)) height_zero_real
      (differentiableOn_pi.2 fun c => relation_monotone_zero_level _ (b.jet_implies c).1) x0 (inj 1 one_ne_zero)
    exact ⟨_, r', p, e.symm, d, i, fun w h =>
      ⟨Φ w, ⟨subset_of_saturation _ _ (mem w (Metric.ball_subset_ball le h)), nz w h⟩, rfl⟩⟩
end bounded_lattice_approximation

end almost_complex_lattice_automorphic

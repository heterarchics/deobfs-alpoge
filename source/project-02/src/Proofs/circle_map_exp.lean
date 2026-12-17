import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open _root_.bounded_height_framework.height_bound_conjectures_2.Order group_cocycle_and_valuation_axioms Complex

private theorem eventually_nhds_implies_eventually_circle {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem circle_map_integer_power {r : ℝ} (hr : 0 < r) (θ : ℝ) (e : ℤ) :
    circleMap 0 r θ ^ e = exp (((e * Real.log r : ℝ) : ℂ) + ((e * θ : ℝ) : ℂ) * I) := by
  have h : circleMap 0 r θ = exp ((Real.log r : ℂ) + (θ : ℂ) * I) := by
    rw [circleMap, zero_add, exp_add, ← ofReal_exp, Real.exp_log hr]
  rw [h, ← exp_int_mul]
  push_cast
  ring_nf

private theorem exp_periodic_2pi_i (z : ℂ) (n : ℤ) :
    exp (z + n * (2 * Real.pi * I)) = exp z := by
  rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem mul_aut_conjugation_characterization {d m : ℕ} {φ : MulAut (Order.involution_group d)}
    (h : smooth_bump_function (fun _ => 0) m φ) : φ = MulAut.conj ((involution_of_finset Finset.univ ^ m)⁻¹) := by
  have hb : ∀ i, transport_object (fun _ : Fin d => 0) i = Finset.univ := fun i => by ext; simp [transport_object]
  have hφ : φ.toMonoidHom = (MulAut.conj ((involution_of_finset Finset.univ ^ m)⁻¹)).toMonoidHom := by
    apply PresentedGroup.ext
    intro i
    have hi := h i
    simp only [hb, gen] at hi
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    exact hi
  exact MulEquiv.ext fun w => DFunLike.congr_fun hφ w

private theorem continuous_fst_component {X : Type*} [TopologicalSpace X] {k d : ℕ} {f : X → good_function_structure_probabilistic_independence_bounds k d}
    (hf : Continuous f) : Continuous fun x => (f x).valid_frame_to_embedding := by
  unfold good_function_structure_probabilistic_independence_bounds.valid_frame_to_embedding
  exact ((continuous_snd.comp continuous_subtype_val).comp hf).subtype_mk _

theorem main_result_163 : prop_k_implication_chain := by
  intro monodromy_axiom _ _ monodromy_factorization scale_power_two monodromy_axioms_2 bilinear_product_of_scaled_basis_elements h_prop_e prop_f_implication_3 h_filtration_member k d Q A Ω v
    hR u e hu hcusp
  have eval2_homogeneous_scaling_compatible_embedding_lifting := scale_power_two k (d + 2)
  have homogeneous_scaling_identity : Continuous fun w : ℂ × integral_data k (d + 2) => integral_data.loc_scale w.1 w.2 :=
    continuousOn_univ.1 eval2_homogeneous_scaling_compatible_embedding_lifting.1.continuousOn
  obtain ⟨η, L, a, β, h_k_g_snd⟩ := bilinear_product_of_scaled_basis_elements k (d + 2) (u 0) Q.pos
  obtain ⟨u', hu'⟩ : ∃ u' : ℂ → integral_data k (d + 2), u' = fun s => integral_data.loc_scale (exp (η * I)) (u s) :=
    ⟨_, rfl⟩
  have h_u_prime_ne_zero : ContinuousAt u' 0 := by
    rw [hu']
    exact ContinuousAt.comp (g := fun w : ℂ × integral_data k (d + 2) => integral_data.loc_scale w.1 w.2)
      (f := fun s => (exp (η * I), u s)) homogeneous_scaling_identity.continuousAt (continuousAt_const.prodMk hu.continuousAt)
  have no_fiber_poly_sep : ¬integral_data.separation_condition_fiber_polynomial_separation u' := fun h =>
    hcusp ((eval2_homogeneous_scaling_compatible_embedding_lifting.2 (u 0) (exp (η * I))).2.2.2.2 (norm_exp_ofReal_mul_I η) u (hu' ▸ h))
  have h_eval_inf : is_valid_configuration (u' 0) L a β := by rw [hu']; exact h_k_g_snd
  obtain ⟨-, O, hO, hcols⟩ := h_prop_e k d Q (u' 0) L a β h_eval_inf
  have hoff := h_filtration_member k d Q u' L a β v h_u_prime_ne_zero h_eval_inf no_fiber_poly_sep
  filter_upwards [eventually_nhds_implies_eventually_circle hu.eventually_analyticAt,
    eventually_nhds_implies_eventually_circle (h_u_prime_ne_zero.eventually_mem hO), eventually_nhds_implies_eventually_circle hoff,
    self_mem_nhdsWithin] with r han opaque_X_property_from_group_data h_nhds_within (hr : 0 < r)
  intro x g hx0 hx h_iterate_succ
  have cone_satisfaction : ∀ θ, (u (circleMap 0 r θ)).good_function_structure_probabilistic_independence_bounds := fun θ => by
    have h := (x θ).2
    rw [hx θ] at h
    exact ((eval2_homogeneous_scaling_compatible_embedding_lifting.2 _ _).2.2.2.1 (zpow_ne_zero e (circleMap_ne_center hr.ne'))).2.2.1 h
  have h_deriv_bound_7 : Continuous fun θ => u (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (g := u) (f := circleMap 0 r) (han θ).continuousAt
        (continuous_circleMap 0 r).continuousAt
  obtain ⟨V, hV, hVc⟩ : ∃ V : ℂ → ℝ → good_function_structure_probabilistic_independence_bounds k (d + 2),
      (∀ z θ, (V z θ).1 = integral_data.loc_scale (exp z) (u (circleMap 0 r θ))) ∧
        Continuous fun p : ℂ × ℝ => V p.1 p.2 :=
    ⟨fun z θ => ⟨_, ((eval2_homogeneous_scaling_compatible_embedding_lifting.2 _ _).2.2.2.1 (exp_ne_zero z)).2.2.2 (cone_satisfaction θ)⟩, fun _ _ => rfl,
      (Continuous.comp (g := fun w : ℂ × integral_data k (d + 2) => integral_data.loc_scale w.1 w.2)
        (f := fun p : ℂ × ℝ => (exp p.1, u (circleMap 0 r p.2))) homogeneous_scaling_identity
        ((continuous_exp.comp continuous_fst).prodMk (h_deriv_bound_7.comp continuous_snd))).subtype_mk _⟩
  have prime_spec : ∀ z z' θ θ', exp z = exp z' → circleMap 0 r θ = circleMap 0 r θ' →
      V z θ = V z' θ' :=
    fun z z' θ θ' h h' => Subtype.ext (by rw [hV, hV, h, h'])
  have exp_nilpotent_intertiner : ∀ (z z' : ℂ) (n : ℤ), z = z' + n * (2 * Real.pi * I) → exp z = exp z' := by
    rintro z z' n rfl
    exact exp_periodic_2pi_i z' n
  have h_periodic_circle : ∀ θ, circleMap 0 r (θ + 2 * Real.pi) = circleMap 0 r θ := periodic_circleMap 0 r
  let H : ℝ × ℝ → good_function_structure_probabilistic_independence_bounds k (d + 2) := fun p =>
    V ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I) p.1
  let point_action : ℝ × ℝ → good_function_structure_probabilistic_independence_bounds k (d + 2) := fun p => V ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I) p.2
  have h_continuous_on : Continuous H := hVc.comp (f := fun p : ℝ × ℝ =>
    ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I, p.1))
    (by fun_prop)
  have h_analytic_at_3 : Continuous point_action :=
    hVc.comp (f := fun p : ℝ × ℝ => ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I, p.2)) (by fun_prop)
  have h_alg_indep_apply : ∀ θ, H (θ, 0) = x θ := fun θ => Subtype.ext (by
    show (V _ θ).1 = (x θ).1
    rw [hV, hx θ, circle_map_integer_power hr θ e]
    congr 2
    push_cast
    ring)
  have h_lattice_invariant : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t =>
    prime_spec _ _ _ _ (exp_nilpotent_intertiner _ _ e (by push_cast; ring)) (by rw [← zero_add (2 * Real.pi)]; exact h_periodic_circle 0)
  have one_le_h : ∀ θ, H (θ, 1) = point_action (θ, θ) := fun θ =>
    prime_spec _ _ _ _ (by congr 1; push_cast; ring) rfl
  have has_lift_mono : has_lift_with_monodromy A (fun θ => point_action (θ, θ)) g := by
    have h := (monodromy_axioms_2 _ A g).2 H h_continuous_on h_lattice_invariant
      (by rw [show (fun θ => H (θ, 0)) = x from funext h_alg_indep_apply]; exact h_iterate_succ)
    rwa [show (fun θ => H (θ, 1)) = fun θ => point_action (θ, θ) from funext one_le_h] at h
  have h_log_height_nonneg : point_action (0, 0) ∈ Ω := by
    have h_smul_in_poly : Continuous fun t : ℝ => H (0, t) :=
      h_continuous_on.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
    have hsub := (isPreconnected_range h_smul_in_poly).subset_isClopen hR.1 ⟨x 0, ⟨0, h_alg_indep_apply 0⟩, hx0⟩
    rw [← one_le_h 0]
    exact hsub ⟨1, rfl⟩
  have V_smoothness_transfer := monodromy_axiom (finite_dg_structure (d + 2)) (MulAut (Order.involution_group (d + 2))) Q.R.K Q.R.cocycle
  let parameter_y_at_least_one : ℝ → finite_dg_structure (d + 2) := fun θ => (V (((θ + η : ℝ) : ℂ) * I) 0).valid_frame_to_embedding
  have param_y_continuous : Continuous parameter_y_at_least_one := continuous_fst_component
    (hVc.comp (f := fun θ : ℝ => (((θ + η : ℝ) : ℂ) * I, (0 : ℝ))) (by fun_prop))
  have im_beta_pos : Function.Periodic parameter_y_at_least_one (2 * Real.pi) := fun θ =>
    congrArg good_function_structure_probabilistic_independence_bounds.valid_frame_to_embedding (prime_spec _ _ _ _ (exp_nilpotent_intertiner _ _ 1 (by push_cast; ring)) rfl)
  obtain ⟨g1, hg1⟩ := (V_smoothness_transfer.1 parameter_y_at_least_one param_y_continuous).1.exists
  have hy1 : ∀ θ : ℝ,
      (parameter_y_at_least_one θ).1 = (integral_data.loc_scale (exp (θ * I)) (V (((0 + η : ℝ) : ℂ) * I) 0).1).2 := fun θ => by
    show (V _ 0).1.2 = _
    rw [hV, hV, ← (eval2_homogeneous_scaling_compatible_embedding_lifting.2 _ _).2.1, ← exp_add]
    congr 3
    push_cast
    ring
  have h_smooth_bump : smooth_bump_function (fun _ => 0) k g1 := by
    refine monodromy_factorization (d + 2) Q.R parameter_y_at_least_one (fun _ => 0) (fun _ => 0) k g1 param_y_continuous monotone_const
      (fun _ _ _ => rfl) (fun _ _ h => absurd h (lt_irrefl 0)) (fun θ => ?_) hg1
    have h0 : pad_with_N (V (((0 + η : ℝ) : ℂ) * I) 0).1.2 = ∏ i, (X - C (Q.R.y (parameter_y_at_least_one 0) i)) :=
      Q.R.prod (parameter_y_at_least_one 0)
    rw [hy1 θ, (eval2_homogeneous_scaling_compatible_embedding_lifting.2 _ (exp (θ * I))).2.2.1 _ h0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← exp_nat_mul]
    simp only [zero_add, sub_zero, mul_assoc]
  have conjugation_char := mul_aut_conjugation_characterization h_smooth_bump
  have h_rotation_invariant : monodromy_around_circle Q.R.K (fun θ => (point_action (θ, 0)).valid_frame_to_embedding) (g1 ^ e) := (V_smoothness_transfer.1 parameter_y_at_least_one param_y_continuous).2 g1 im_beta_pos hg1 e
  have deriv_nonvanishing : Continuous fun θ : ℝ => point_action (0, θ) :=
    h_analytic_at_3.comp (f := fun θ : ℝ => ((0 : ℝ), θ)) (by fun_prop)
  obtain ⟨g', hg'⟩ := (V_smoothness_transfer.1 (fun θ => (point_action (0, θ)).valid_frame_to_embedding) (continuous_fst_component deriv_nonvanishing)).1.exists
  have h_circle_map_eq : ∀ θ, (point_action (0, θ)).1 = u' (circleMap 0 r θ) := fun θ => by
    show (V _ θ).1 = _
    rw [hV, hu']
    dsimp only
    congr 2
    push_cast
    ring
  obtain ⟨col, hcol, -⟩ := hcols (point_action (0, 0)) (by rw [h_circle_map_eq]; exact opaque_X_property_from_group_data 0)
  have hfix := prop_f_implication_3 k (d + 2) Q.R (fun θ => point_action (0, θ)) L a col g' h_k_g_snd.1 deriv_nonvanishing
    (fun θ => (hcols (point_action (0, θ)) (by rw [h_circle_map_eq]; exact opaque_X_property_from_group_data θ)).imp fun _ h => h.1) hcol hg'
  have huniv : g' (involution_of_finset Finset.univ) = involution_of_finset Finset.univ := by
    have h := (hfix L).1
    rwa [show (Finset.univ.filter fun i => col i ≤ L) = Finset.univ from
      Finset.filter_true_of_mem fun i _ => (hcol.2 i).1.le] at h
  have h_g_d_c := V_smoothness_transfer.2 (fun p => (point_action p).valid_frame_to_embedding) (g1 ^ e) g' (continuous_fst_component h_analytic_at_3)
    (fun p => congrArg good_function_structure_probabilistic_independence_bounds.valid_frame_to_embedding (prime_spec _ _ _ _
      (exp_nilpotent_intertiner _ _ e (by simp only [Prod.fst_add]; push_cast; ring)) (by simp)))
    (fun p => congrArg good_function_structure_probabilistic_independence_bounds.valid_frame_to_embedding (prime_spec _ _ _ _ (by simp)
      (by simp only [Prod.snd_add]; exact h_periodic_circle p.2))) h_rotation_invariant hg'
  obtain ⟨n, t, hw⟩ := h_nhds_within 0 (point_action (0, 0)) col (h_circle_map_eq 0) hcol
  refine (hR.2 (fun θ => point_action (θ, θ)) (g' * g1 ^ e) g
    (h_analytic_at_3.comp (f := fun θ : ℝ => (θ, θ)) (by fun_prop)) h_log_height_nonneg h_g_d_c.2 has_lift_mono).2 _ e hw ?_
  have hY : g' ((involution_of_finset Finset.univ ^ k)⁻¹ ^ e) = (involution_of_finset Finset.univ ^ k)⁻¹ ^ e := by
    rw [map_zpow, map_inv, map_pow, huniv]
  have hW : g' (involution_of_finset Finset.univ ^ n * involution_of_finset {j | col j ≤ t}) =
      involution_of_finset Finset.univ ^ n * involution_of_finset {j | col j ≤ t} := by
    rw [map_mul, map_pow, huniv, (hfix t).1]
  have house_pow_le_pow_house : (involution_of_finset (Finset.univ : Finset (Fin (d + 2))) ^ k)⁻¹ ^ e =
      (involution_of_finset Finset.univ ^ ((k : ℤ) * e))⁻¹ := by
    rw [inv_zpow, zpow_mul, zpow_natCast]
  rw [MulAut.mul_apply, conjugation_char, ← map_zpow, MulAut.conj_apply, map_mul, map_mul, map_inv, hY, hW,
    house_pow_le_pow_house, inv_inv]

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

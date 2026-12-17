import Proofs.relation_power_laws
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)

theorem holds_number_theoretic_transfer_2 : complement_retraction_property := by
  intro P ρ hP ⟨h0, h1, h2, h3⟩
  have hρ : 0 < 2 / ρ := by positivity
  have rho_cont_diff : 1 ≤ 1 / ρ := by rw [le_div_iff₀ h0]; linarith
  have h_pow_bound_5 : 2 / ρ = 1 / ρ + 1 / ρ := by ring
  let κ : ℂ → ℝ := fun t => (2 / ρ) / max ‖t‖ (2 / ρ)
  let ν : ℂ → ℂ → ℝ := fun p t => max (ρ / (4 * ‖t - p‖) - 1) 0
  have h_kappa_witness : ∀ t, ‖t‖ ≤ 2 / ρ → κ t = 1 := fun t ht => by simp only [κ, max_eq_right ht, div_self hρ.ne']
  have weight_bound_mul : ∀ p t, ρ / 4 ≤ ‖t - p‖ → ν p t = 0 := fun p t ht => by
    refine max_eq_right (sub_nonpos.2 ((div_le_one (by linarith)).2 (by linarith)))
  refine ⟨fun t => t * κ t + ∑ p ∈ hP.toFinset, (t - p) * ν p t, ?_, ?_, fun t ht => ?_⟩
  · refine ContinuousOn.add (Continuous.continuousOn (continuous_id.mul (continuous_ofReal.comp ?_)))
      (continuousOn_finset_sum _ fun p hp => ContinuousOn.mul (by fun_prop) (continuous_ofReal.comp_continuousOn ?_))
    · exact continuous_const.div (by fun_prop) fun t => (lt_max_of_lt_right hρ).ne'
    · refine ContinuousOn.sup (ContinuousOn.sub (continuousOn_const.div (by fun_prop) fun t ht => ?_)
        continuousOn_const) continuousOn_const
      exact mul_ne_zero (by norm_num) (norm_ne_zero_iff.2 (sub_ne_zero.2 fun e => ht (e ▸ hP.mem_toFinset.1 hp)))
  · simp only [zero_mul, zero_add]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [weight_bound_mul p 0 (by have := (h2 p (hP.mem_toFinset.1 hp)).1; rw [zero_sub, norm_neg]; linarith)]
    simp
  simp only
  by_cases hc : ∀ p ∈ P, ρ / 4 ≤ ‖t - p‖
  · rw [Finset.sum_eq_zero fun p hp => by rw [weight_bound_mul p t (hc p (hP.mem_toFinset.1 hp))]; simp, add_zero]
    by_cases h4 : ‖t‖ ≤ 2 / ρ
    · rw [h_kappa_witness t h4]
      refine ⟨by simpa using ⟨h4, hc⟩, fun s _ => ?_⟩
      convert ht using 2
      push_cast; ring
    · push Not at h4
      have t0 : 0 < ‖t‖ := hρ.trans h4
      have e1 : ‖t‖ * κ t = 2 / ρ := by simp only [κ, max_eq_left h4.le]; field_simp
      have kappa_injective : 0 ≤ κ t := by simp only [κ]; positivity
      have e2 : ‖t * κ t‖ = 2 / ρ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg kappa_injective, e1]
      refine ⟨⟨e2.le, fun p hp => ?_⟩, fun s hs hm => ?_⟩
      · have := norm_sub_norm_le (t * κ t) p
        linarith [(h2 p hp).2]
      · have g_inverse_lipschitz : ((1 - s : ℝ) : ℂ) * t + s * (t * κ t) = t * ((1 - s + s * κ t : ℝ) : ℂ) := by push_cast; ring
        have := (h2 _ hm).2
        have s1 := sub_nonneg.2 hs.2
        have s0 := hs.1
        rw [g_inverse_lipschitz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
        have eventually_property_c_at_top : ‖t‖ * (1 - s + s * κ t) = (1 - s) * ‖t‖ + s * (2 / ρ) := by rw [← e1]; ring
        nlinarith
  · push Not at hc
    obtain ⟨p, hp, hlt⟩ := hc
    have t0 : 0 < ‖t - p‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => ht (e ▸ hp))
    have tail_span : ∀ u : ℂ, ‖u - p‖ ≤ ρ / 4 → ‖u‖ ≤ 2 / ρ ∧ ∀ p' ∈ P, p' ≠ p → ρ / 4 ≤ ‖u - p'‖ := by
      intro u hu
      refine ⟨by linarith [norm_sub_norm_le u p, (h2 p hp).2], fun p' hp' kernel_nonzero => ?_⟩
      have a1 := h3 p' hp' p hp kernel_nonzero
      have a2 := norm_sub_le (u - p) (u - p')
      rw [show u - p - (u - p') = p' - p by ring] at a2
      linarith
    rw [h_kappa_witness t (tail_span t hlt.le).1, Finset.sum_eq_single_of_mem p (hP.mem_toFinset.2 hp) fun p' hp' kernel_nonzero => by
      rw [weight_bound_mul p' t ((tail_span t hlt.le).2 p' (hP.mem_toFinset.1 hp') kernel_nonzero)]; simp]
    have n0 : 0 ≤ ν p t := le_max_right _ _
    have n1 : ‖t - p‖ * (1 + ν p t) = ρ / 4 := by
      have : 0 ≤ ρ / (4 * ‖t - p‖) - 1 := sub_nonneg.2 ((one_le_div (by linarith)).2 (by linarith))
      simp only [ν, max_eq_left this]
      field_simp
      ring
    have nm : ∀ s : ℝ, 0 ≤ s → ‖((1 - s : ℝ) : ℂ) * t + s * (t * (1 : ℝ) + (t - p) * ν p t) - p‖ =
        ‖t - p‖ * (1 + s * ν p t) := by
      intro s hs
      rw [show ((1 - s : ℝ) : ℂ) * t + s * (t * (1 : ℝ) + (t - p) * ν p t) - p =
        (t - p) * ((1 + s * ν p t : ℝ) : ℂ) by push_cast; ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have e1 : ‖t * (1 : ℝ) + (t - p) * ν p t - p‖ = ρ / 4 := by
      have := nm 1 zero_le_one
      rw [one_mul, n1] at this
      simpa using this
    refine ⟨⟨(tail_span _ e1.le).1, fun p' hp' => ?_⟩, fun s hs hm => ?_⟩
    · by_cases kernel_nonzero : p' = p
      · rw [kernel_nonzero, e1]
      · exact (tail_span _ e1.le).2 p' hp' kernel_nonzero
    · have a1 := nm s hs.1
      have s0 := hs.1
      have a2 : ‖t - p‖ * (1 + s * ν p t) ≤ ρ / 4 := by
        rw [← n1]; gcongr; nlinarith [hs.2]
      have a3 : 0 < ‖t - p‖ * (1 + s * ν p t) := by positivity
      have := (tail_span _ (a1.le.trans a2)).2 _ hm fun e => by rw [e, sub_self, norm_zero] at a1; linarith
      rw [sub_self, norm_zero] at this
      linarith

theorem finite_set_excludes_zero_has_eta {Z : Set ℂ} (one_point_weighted_sum_probabilistic_independence_bounds : Z.Finite) (h0 : 0 ∉ Z) : ∃ η, well_separated_set Z η := by
  have lt : ∀ c : ℝ, 0 < c → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ c := fun c hc =>
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hc)
  have : ∀ᶠ η in 𝓝[>] (0 : ℝ), well_separated_set Z η := by
    refine Eventually.and self_mem_nhdsWithin ((lt 1 one_pos).and (Eventually.and
      ((eventually_all_finite one_point_weighted_sum_probabilistic_independence_bounds).2 fun p hp => ?_) ((eventually_all_finite one_point_weighted_sum_probabilistic_independence_bounds).2 fun p _ =>
        (eventually_all_finite one_point_weighted_sum_probabilistic_independence_bounds).2 fun p' _ => ?_)))
    · have p0 : 0 < ‖p‖ := norm_pos_iff.2 fun e => h0 (e ▸ hp)
      filter_upwards [lt _ p0, lt (1 / ‖p‖) (by positivity), self_mem_nhdsWithin] with η a1 a2 a3
      exact ⟨a1, (le_one_div p0 a3).2 a2⟩
    · by_cases e : p = p'
      · exact Eventually.of_forall fun _ h => absurd e h
      · filter_upwards [lt _ (norm_pos_iff.2 (sub_ne_zero.2 e))] with η a _ using a
  exact this.exists

theorem holds_number_theoretic_transfer_3 : lift_decomposition_property := by
  intro d _ h b o₁ hb hfin hm
  obtain ⟨η, h0, h1, h2, h3⟩ := finite_set_excludes_zero_has_eta (hfin o₁) (by simpa [weight_ker_subgroup] using hb)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ o in 𝓝 o₁, ∀ p ∈ weight_ker_subgroup h b o₁, ∃ u ∈ weight_ker_subgroup h b o, ‖u - p‖ ≤ η / 32 := by
    refine (eventually_all_finite (hfin o₁)).2 fun p hp => ?_
    have a1 : ∀ᶠ o in 𝓝 o₁, ∀ t ∈ sphere p (η / 32), ‖eval (b + p • o) h‖ < ‖eval (b + t • o) h‖ := by
      refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun t ht => ?_
      have c1 : Continuous fun x : (d → ℂ) × ℂ => ‖eval (b + p • x.1) h‖ :=
        ((MvPolynomial.continuous_eval h).comp (by fun_prop)).norm
      have c2 : Continuous fun x : (d → ℂ) × ℂ => ‖eval (b + x.2 • x.1) h‖ :=
        ((MvPolynomial.continuous_eval h).comp (by fun_prop)).norm
      refine c1.continuousAt.eventually_lt c2.continuousAt ?_
      have hp' : eval (b + p • o₁) h = 0 := hp
      simp only [hp', norm_zero]
      refine norm_pos_iff.2 fun e => ?_
      rw [mem_sphere, dist_eq_norm] at ht
      have := h3 t e p hp fun e' => by rw [e', sub_self, norm_zero] at ht; linarith
      linarith
    filter_upwards [a1] with o ho
    by_contra hc
    push Not at hc
    have height_zero_real : 0 < η / 32 := by positivity
    have ne : ∀ t ∈ closedBall p (η / 32), (affine_substitution_poly h b o).eval t ≠ 0 := fun t ht e => by
      rw [affine_substitution_eval] at e
      rw [mem_closedBall, dist_eq_norm] at ht
      exact absurd (hc t e) (not_lt.2 ht)
    have hd : DiffContOnCl ℂ (fun t => ((affine_substitution_poly h b o).eval t)⁻¹) (ball p (η / 32)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ height_zero_real.ne']
      exact (affine_substitution_poly h b o).differentiable.differentiableOn.inv ne
    obtain ⟨t, ht, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball (nonempty_ball.2 height_zero_real) hd
    rw [frontier_ball _ height_zero_real.ne'] at ht
    have a2 : ‖((affine_substitution_poly h b o).eval p)⁻¹‖ ≤ ‖((affine_substitution_poly h b o).eval t)⁻¹‖ := hmax (subset_closure (mem_ball_self height_zero_real))
    rw [norm_inv, norm_inv, inv_le_inv₀ (norm_pos_iff.2 (ne _ (mem_closedBall_self height_zero_real.le)))
      (norm_pos_iff.2 (ne _ (sphere_subset_closedBall ht))), affine_substitution_eval, affine_substitution_eval] at a2
    exact absurd (ho t ht) (not_lt.2 a2)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 homogeneous_form_eval_diophantine_approximation_main_2
  have three_way_shifted_sum : ∀ u p u' p' : ℂ, ‖p - p'‖ ≤ ‖u - u'‖ + ‖u - p‖ + ‖u' - p'‖ := fun u p u' p' => by
    have a1 := norm_add_le (u - u' - (u - p)) (u' - p')
    have a2 := norm_sub_le (u - u') (u - p)
    rw [show u - u' - (u - p) + (u' - p') = p - p' by ring] at a1
    linarith
  have key : ∀ o ∈ ball o₁ ε, ∃ φ : ℂ → ℂ, φ '' weight_ker_subgroup h b o₁ = weight_ker_subgroup h b o ∧ ∀ p ∈ weight_ker_subgroup h b o₁, ‖φ p - p‖ ≤ η / 32 := by
    intro o ho
    choose! φ hφ hφ' using hball o ho
    refine ⟨φ, Set.eq_of_subset_of_ncard_le (by rintro _ ⟨p, hp, rfl⟩; exact hφ p hp) ?_ (hfin o), hφ'⟩
    rw [Set.InjOn.ncard_image fun p hp p' hp' e => ?_]
    · exact hm o
    by_contra kernel_nonzero
    have a1 := three_way_shifted_sum (φ p) p (φ p') p'
    have a2 : ‖φ p - φ p'‖ = 0 := by rw [e, sub_self, norm_zero]
    linarith [h3 p hp p' hp' kernel_nonzero, hφ' p hp, hφ' p' hp']
  refine ⟨η / 2, ε, hε, fun o ho => ?_⟩
  obtain ⟨φ, e1, hφ⟩ := key o ho
  have hη : 1 ≤ 1 / η := by rw [le_div_iff₀ h0]; linarith
  refine ⟨⟨by positivity, by linarith, ?_, ?_⟩, fun o' ho' t ht h_height_pair_u_one => ?_⟩
  · rw [← e1]
    rintro _ ⟨p, hp, rfl⟩
    have a1 := norm_sub_norm_le (φ p) p
    have a2 := norm_sub_norm_le p (φ p)
    rw [norm_sub_rev] at a2
    rw [show 1 / (η / 2) = 1 / η + 1 / η by field_simp; ring]
    constructor <;> linarith [hφ p hp, (h2 p hp).1, (h2 p hp).2]
  · rw [← e1]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ kernel_nonzero
    linarith [three_way_shifted_sum (φ p) p (φ p') p', h3 p hp p' hp' fun e => kernel_nonzero (congrArg φ e), hφ p hp, hφ p' hp']
  · obtain ⟨φ', e2, hφ'⟩ := key o' ho'
    rw [← e2] at h_height_pair_u_one
    obtain ⟨p, hp, rfl⟩ := h_height_pair_u_one
    have a1 := ht.2 (φ p) (e1 ▸ ⟨p, hp, rfl⟩)
    have a2 := norm_sub_le (φ' p - p) (φ p - p)
    rw [show φ' p - p - (φ p - p) = φ' p - φ p by ring] at a2
    linarith [hφ p hp, hφ' p hp]

end matrix_quadratic_form_bounds.number_theoretic_transfer

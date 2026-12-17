import Proofs.analytic_continuation_action
import Proofs.analytic_periodic_action
import Proofs.schinzel_bundle_existence
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
open MvPolynomial (eval)

section
variable (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) {G G' : ℕ} {d e : Type} [Fintype d] [Fintype e] {Γ : Subgroup (multiplicative_submultiplicative G)}
section
variable {h : MvPolynomial d ℂ} {S : Set (full_point G d e)} (hc : good_set_conditions h S Γ)
include group_action_cocycle hc
theorem analytic_composition_group_action {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {γ : multiplicative_submultiplicative G} (hγ : γ ∈ Γ) {σ : E → approximation_structure_probabilistic_independence_bounds G e} {x : E}
    {w : d → ℂ} (hσ : AnalyticAt ℂ σ x) (hx : (w, σ x) ∈ S) : AnalyticAt ℂ (fun y => fiber_action_on_point γ (σ y)) x :=
  (((group_action_cocycle G (σ x).1).2 γ ((hc.mem _ hx).2 γ hγ)).1.comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)
theorem group_action_compatibility_height_bounds_and_theta_series_approximation (γ : multiplicative_submultiplicative G) {δ : multiplicative_submultiplicative G} (hδ : δ ∈ Γ) {w : d → ℂ} {q : approximation_structure_probabilistic_independence_bounds G e} (hq : (w, q) ∈ S) :
    fiber_action_on_point (γ * δ) q = fiber_action_on_point γ (fiber_action_on_point δ q) := by
  rw [fiber_action_on_point, fiber_action_on_point, fiber_action_on_point, (((group_action_cocycle G q.1).2 δ ((hc.mem _ hq).2 δ hδ)).2.2.2 γ).2]
omit hc [Fintype e] in
theorem group_action_identity_height_bounds_and_theta_series_approximation (q : approximation_structure_probabilistic_independence_bounds G e) : fiber_action_on_point 1 q = q := by rw [fiber_action_on_point, (group_action_cocycle G q.1).1]
theorem group_action_inverse_height_bounds_and_theta_series_approximation_3 {δ : multiplicative_submultiplicative G} (hδ : δ ∈ Γ) {w : d → ℂ} {q : approximation_structure_probabilistic_independence_bounds G e} (hq : (w, q) ∈ S) : fiber_action_on_point δ⁻¹ (fiber_action_on_point δ q) = q := by
  rw [← group_action_compatibility_height_bounds_and_theta_series_approximation group_action_cocycle hc _ hδ hq, inv_mul_cancel, group_action_identity_height_bounds_and_theta_series_approximation group_action_cocycle]
theorem local_analytic_section_exists_height_bounds_and_theta_series_approximation {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds G e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => fiber_action_on_point γ (σ x), fun x hx => analytic_composition_group_action group_action_cocycle hc hγ ((h1 σ hσ).1 x hx) ((h1 σ hσ).2 x hx),
    fun x hx => hc.u_range_countable γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

theorem fiber_joined_in_component (covering_map_on_nonzero_locus_lemma : good_uniformization_hypotheses.projection_is_covering_map) (main_implication_transfer : discriminant_joined_transfer) (nonvanishing_dense : nonvanishing_set_preconnected_dense) (joining_from_preconds : analytic_section_joining_number_theoretic_transfer) {D : MvPolynomial d ℂ} {b o : d → ℂ}
    (hS : IsPreconnected S) (hD : ∀ o, eval o D ≠ 0 → weight_exception_sum_bound h b o) (ho : eval o D ≠ 0) (q q' : approximation_structure_probabilistic_independence_bounds G e)
    (hq : (b, q) ∈ S) (hq' : (b, q') ∈ S) : JoinedIn (matrix_compatibility_under_map S b o Set.univ) (0, q) (0, q') := by
  have matrix_map_subtype : number_theoretic_transfer.transfer_structure_embedding_tower_proportionality h S := ⟨fun p hp => (hc.mem p hp).1, covering_map_on_nonzero_locus_lemma G d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := matrix_map_subtype.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds G e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := local_analytic_section_exists_height_bounds_and_theta_series_approximation group_action_cocycle hc (matrix_map_subtype.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let approximation_class_valuation_derivation_core : full_point G d e → approximation_structure_probabilistic_independence_bounds G e → Prop := fun p q_bracket_bound =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (matrix_compatibility_under_map S b (p'.1 - b) Set.univ) (1, p'.2) (0, q_bracket_bound)
  have A1 : ∀ p ∈ S, ∃ q_bracket_bound, approximation_class_valuation_derivation_core p q_bracket_bound := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨q_bracket_bound, reduction_coordinate_height_dichotomy⟩ := joining_from_preconds d _ h S b p.1 r σ matrix_map_subtype hb hr h1 h2
    refine ⟨q_bracket_bound, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually reduction_coordinate_height_dichotomy] with p' a1 a2
    rwa [a1] at a2
  have coeff_map_ideal_image : ∀ p ∈ S, ∀ q_bracket_bound pm_identity, approximation_class_valuation_derivation_core p q_bracket_bound → approximation_class_valuation_derivation_core p pm_identity → JoinedIn (matrix_compatibility_under_map S b o Set.univ) (0, q_bracket_bound) (0, pm_identity) := by
    intro p hp q_bracket_bound pm_identity a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((nonvanishing_dense d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact main_implication_transfer d _ h D S b q_bracket_bound pm_identity matrix_map_subtype hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have prime_coprime_property : ∀ q, (b, q) ∈ S → approximation_class_valuation_derivation_core (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : support_interval, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ q_bracket_bound pm_identity, approximation_class_valuation_derivation_core p q_bracket_bound → approximation_class_valuation_derivation_core p' pm_identity → JoinedIn (matrix_compatibility_under_map S b o Set.univ) (0, q_bracket_bound) (0, pm_identity))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 q_bracket_bound pm_identity a1 a2 => ?_) (fun x y _ _ h1 q_bracket_bound pm_identity a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (prime_coprime_property q hq) (prime_coprime_property q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy q_bracket_bound pm_identity a1 a2
    exact (coeff_map_ideal_image x hx _ _ a1 h0).trans (coeff_map_ideal_image y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

theorem equiv_analytic_continuation (main_implication_one_holds_number_theoretic_transfer : equiv_ratio_beta) {f : upper_triangle_function G → upper_triangle_function G'} {π : Γ →* multiplicative_submultiplicative G'} {R : ℝ} (hf : analytic_equivariance_structure S Γ f π R) {b : d → ℂ}
    (hb : eval b h ≠ 0) (hR : ‖b‖ + 1 ≤ R) : ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
      ∃ q', (b, q') ∈ S ∧ ∀ γ ∈ Γ, ∀ (G'' : ℕ) (F : upper_triangle_function G' → upper_triangle_function G''), AnalyticOnNhd ℂ F (transcendence_flatness_framework G') →
        Set.MapsTo F (transcendence_flatness_framework G') (transcendence_flatness_framework G'') → Eqv 3 (sym (F (f (fiber_action_on_point γ q').1))) (sym (F (f (fiber_action_on_point γ q).1))) := by
  obtain ⟨r, hr, H⟩ := local_analytic_section_exists_height_bounds_and_theta_series_approximation group_action_cocycle hc hb
  have m1 := min_le_left r 1
  have double_poly_map := min_le_right r 1
  refine ⟨min r 1 / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨σ, han, opaque_X_property_from_group_data, e0⟩ := H _ hq (ball_subset_ball (by linarith) hw)
  have h_last_bound_4 : ∀ t ∈ ball (0 : ℂ) 2, ‖t • (w - b)‖ < min r 1 := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < min r 1 / 2 := by rwa [mem_ball, dist_eq_norm] at hw
    rw [norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact (h_last_bound_4 t ht).trans_le m1
  have h1 : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  refine ⟨σ b, opaque_X_property_from_group_data b (mem_ball_self hr), fun γ hγ G'' F hF hF' => ?_⟩
  have h2 : AnalyticOnNhd ℂ (fun t : ℂ => fiber_action_on_point γ (σ (b + t • (w - b)))) (ball 0 2) := fun t ht =>
    analytic_composition_group_action group_action_cocycle hc hγ (h1 t ht) (opaque_X_property_from_group_data _ (hl t ht))
  have h3 : ∀ t ∈ ball (0 : ℂ) 2, f (fiber_action_on_point γ (σ (b + t • (w - b)))).1 ∈ transcendence_flatness_framework G' := fun t ht =>
    hf.mem (b + t • (w - b), fiber_action_on_point γ (σ (b + t • (w - b)))) (hc.u_range_countable γ hγ _ (opaque_X_property_from_group_data _ (hl t ht)))
      ((norm_add_le _ _).trans (by linarith [h_last_bound_4 t ht]))
  have h_theta_param : bounded_by_iterated.integral_at_top ⟨0, 2, fun t => F (f (fiber_action_on_point γ (σ (b + t • (w - b)))).1)⟩ :=
    ⟨two_pos, hF.comp (hf.analytic.comp (analytic_fst_projection h2) (Set.mapsTo_univ _ _)) h3, fun t ht => hF' (h3 t ht)⟩
  have := main_implication_one_holds_number_theoretic_transfer G'' _ h_theta_param 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  have e1 : σ w = q := e0
  rw [← e1]
  norm_num at this
  exact this

theorem analytic_lift_exists (uniq : analytic_continuation_uniqueness_number_theoretic_transfer_3) (lift : jet_patch_extension) (b o : d → ℂ) (hP : (weight_ker_subgroup h b o).Finite) (hn : (weight_ker_subgroup h b o).Nonempty) :
    ∃ σ : ℂ × approximation_structure_probabilistic_independence_bounds G e → ℂ → approximation_structure_probabilistic_independence_bounds G e, let P := weight_ker_subgroup h b o
    let r : ℂ × approximation_structure_probabilistic_independence_bounds G e → ℂ × approximation_structure_probabilistic_independence_bounds G e → Prop := fun p q => close_to_complement P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ matrix_compatibility_under_map S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) ∧
        ∀ γ ∈ Γ, r (p.1, fiber_action_on_point γ p.2) (q.1, fiber_action_on_point γ q.2)) ∧ AnalyticOnNhd ℂ (σ p) (ball p.1 (infDist p.1 P)) ∧
      ∀ γ ∈ Γ, Set.EqOn (σ (p.1, fiber_action_on_point γ p.2)) (fun t => fiber_action_on_point γ (σ p t)) (ball p.1 (infDist p.1 P))) ∧
    ∀ A p q, JoinedIn (matrix_compatibility_under_map S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ matrix_compatibility_under_map S b o A ∧ y ∈ matrix_compatibility_under_map S b o A) p q := by
  have hnot : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, p.1 ∉ weight_ker_subgroup h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, 0 < infDist p.1 (weight_ker_subgroup h b o) := fun p hp => inf_dist_to_finite_set_positive hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, ∃ β : ℂ → approximation_structure_probabilistic_independence_bounds G e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (weight_ker_subgroup h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (weight_ker_subgroup h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift G d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P r
  have integrality_conditions_main : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, ∀ q, r p q → q ∈ matrix_compatibility_under_map S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.scaled_real_in_ball hP hn)⟩
  have agree : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := integrality_conditions_main p hp q hr
    uniq G d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.scaled_real_in_ball hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have witt_trunc_lift : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).scaled_real_in_ball hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, ∀ γ ∈ Γ, (p.1, fiber_action_on_point γ p.2) ∈ matrix_compatibility_under_map S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.u_range_countable γ hγ _ hp.2⟩
  have inv : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, fiber_action_on_point γ p.2)) (fun t => fiber_action_on_point γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    uniq G d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn
      (fun t ht => (analytic_composition_group_action group_action_cocycle hc hγ (h1 p hp t ht) (h3 p hp t ht)).continuousAt.continuousWithinAt)
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.u_range_countable γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (fiber_action_on_point γ) (h2 p hp).symm))
  refine ⟨fun p hp => ⟨⟨close_pair_from_inf_dist_bound hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨witt_trunc_lift p hp q hr, agree p hp q hr,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.scaled_real_in_ball hP hn)).trans (congrArg (fiber_action_on_point γ) hr.2)⟩⟩, h1 p hp, inv p hp⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  rintro A p q ⟨c, preservation⟩
  have hu : ∀ t, c t ∈ matrix_compatibility_under_map S b o Set.univ := fun t => ⟨trivial, (preservation t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : support_interval =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ matrix_compatibility_under_map S b o A ∧ y ∈ matrix_compatibility_under_map S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have abs_le_one_cases : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    abs_le_one_cases.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t bound_iterated k_leq_R_bound card_le_two_pow_T
  have base_result_concludes_main_package := close_pair_from_inf_dist_bound hP hn (hnot _ (hu s)) bound_iterated.le
  have hr : r (c s) (c t) :=
    ⟨base_result_concludes_main_package, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (base_result_concludes_main_package.scaled_real_in_ball hP hn), card_le_two_pow_T⟩ ⟨(hu t).2, k_leq_R_bound⟩ rfl)⟩
  exact ⟨.single ⟨hr, preservation s, preservation t⟩, .single ⟨witt_trunc_lift _ (hu s) _ hr, preservation t, preservation s⟩⟩

@[reducible] def fiber_mul_action_instance_height_bounds_and_theta_series_approximation (b o : d → ℂ) : MulAction Γ (matrix_compatibility_under_map S b o Set.univ) where
  smul γ x := ⟨(x.1.1, fiber_action_on_point γ.1 x.1.2), trivial, hc.u_range_countable γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, fiber_action_on_point 1 x.1.2) = x.1 by rw [group_action_identity_height_bounds_and_theta_series_approximation group_action_cocycle])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, fiber_action_on_point (γ.1 * δ.1) x.1.2) = (x.1.1, fiber_action_on_point γ.1 (fiber_action_on_point δ.1 x.1.2)) by
    rw [group_action_compatibility_height_bounds_and_theta_series_approximation group_action_cocycle hc _ δ.2 x.2.2])
end

include group_action_cocycle in
theorem lie_main_result (analytic_section_extension_lemma : good_uniformization_hypotheses.analytic_lift_along_path) (uniq : analytic_continuation_uniqueness_number_theoretic_transfer_3) {h : MvPolynomial (Option d) ℂ} {S : Set (full_point G (Option d) e)}
    (hc : good_set_conditions h S Γ) {X r : ℝ} {y : d → ℂ} (hO : finite_covering_number X S Γ) (kernel_nonzero : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, eval (zero_t r y u) h ≠ 0) :
    (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ q, (zero_t r y u, q) ∈ S → ∃ β, analytic_section_into_set S r y β ∧ β u = q) ∧
    ∀ β, analytic_section_into_set S r y β → (∀ β', analytic_section_into_set S r y β' → ∀ γ ∈ Γ, β' I = fiber_action_on_point γ (β I) → ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β' u = fiber_action_on_point γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + m) = fiber_action_on_point T (β u) := by
  classical
  have hact : ∀ β, analytic_section_into_set S r y β → ∀ γ ∈ Γ, analytic_section_into_set S r y fun u => fiber_action_on_point γ (β u) := fun β hβ γ hγ =>
    ⟨fun u hu => analytic_composition_group_action group_action_cocycle hc hγ (hβ.1 u hu) (hβ.2 u hu), fun u hu => hc.u_range_countable γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', analytic_section_into_set S r y β → analytic_section_into_set S r y β' → ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β u = β' u → Set.EqOn β β' bounded_coefficient_condition_bounded_growth_radical :=
    fun β β' h1 h2 => uniq G _ e h S Γ hc ℂ bounded_coefficient_condition_bounded_growth_radical (zero_t r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (analytic_on_nhd_periodic r y bounded_coefficient_condition_bounded_growth_radical).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I imaginary_unit_in_upper_half_plane e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := analytic_section_extension_lemma G _ e h S Γ hc _ (analytic_on_nhd_periodic r y bounded_coefficient_condition_bounded_growth_radical) kernel_nonzero u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, cubic_diophantine_bound_for_helper_fn⟩ := hO (zero_t r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, fiber_action_on_point γ (β (I + j)) ∈ T := fun j =>
    cubic_diophantine_bound_for_helper_fn _ (by rw [← periodic_integer_shift r y I j]; exact hβ.2 _ (upper_half_plane_nat_add _ imaginary_unit_in_upper_half_plane j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, fiber_action_on_point (γ j) (β (I + j)) = fiber_action_on_point (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + m) = fiber_action_on_point ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => upper_half_plane_nat_add u hu m,
      fun u hu => by rw [← periodic_integer_shift r y u m]; exact hβ.2 _ (upper_half_plane_nat_add u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (upper_half_plane_nat_add _ imaginary_unit_in_upper_half_plane j) ?_
    rw [group_action_compatibility_height_bounds_and_theta_series_approximation group_action_cocycle hc _ (hγ _) (hβ.2 _ (upper_half_plane_nat_add _ imaginary_unit_in_upper_half_plane j)), e0, group_action_inverse_height_bounds_and_theta_series_approximation_3 group_action_cocycle hc (hγ _) (hβ.2 _ (upper_half_plane_nat_add _ imaginary_unit_in_upper_half_plane _)),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → fiber_action_on_point (γ j) (β (I + j)) = fiber_action_on_point (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + m) = fiber_action_on_point T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => fiber_action_on_point (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

end

theorem main_uniform_bound_theorem (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (covering_map_on_nonzero_locus_lemma : good_uniformization_hypotheses.projection_is_covering_map) (uniq : analytic_continuation_uniqueness_number_theoretic_transfer_3) (complement_mul_mu : jet_patch_extension) (move : conjugate_symmetry_step) (two : polynomial_step_bound) (submatrix_2 : Ab_condition_def) (ch : arc_relation_property) :
    ∃ C : ℕ, ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
    (S : Set (full_point G d e)) (Γ : Subgroup (multiplicative_submultiplicative G)) (b o : d → ℂ) (ρ Y R : ℝ) (f : upper_triangle_function G → upper_triangle_function G') (π : Γ →* multiplicative_submultiplicative G'),
    good_set_conditions h S Γ → analytic_equivariance_structure S Γ f π R → ‖b‖ + Real.exp (C * Y ^ 3) * ‖o‖ ≤ R → (weight_ker_subgroup h b o).Finite → (weight_ker_subgroup h b o).Nonempty →
    well_separated_set (weight_ker_subgroup h b o) ρ → 1 ≤ Y → ((weight_ker_subgroup h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → finite_covering_number Y S Γ → (∃ q, (b, q) ∈ S) →
    (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (matrix_compatibility_under_map S b o Set.univ) (0, q) (0, q')) →
    ∃ (σ : ℂ → approximation_structure_probabilistic_independence_bounds G e) (a : bounded_by_iterated G') (k : ℕ), a.integral_at_top ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
      (∀ t, a.β t = f (σ t).1) ∧ (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ R) ∧
      Submonoid.closure {γ : Γ | relation_path_of_length weight_split_data k a (a.map (extend_action (π γ)))} = ⊤ ∧
      ∀ q, (b, q) ∈ S → ∃ γ : Γ, ∃ a', relation_path_of_length weight_split_data k a a' ∧ a'.β a'.c = extend_action (π γ) (f q.1) := by
  classical
  obtain ⟨C, two⟩ := two
  refine ⟨6 * C + 11, fun G G' d e _ _ h S Γ b o ρ Y R f π hc hf hR hP hn hsep hY h_sep hρ h_stability ⟨q₀, hq₀⟩ hj => ?_⟩
  have matrix_map_subtype : number_theoretic_transfer.transfer_structure_embedding_tower_proportionality h S := ⟨fun p hp => (hc.mem p hp).1, covering_map_on_nonzero_locus_lemma G d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := analytic_lift_exists group_action_cocycle hc uniq complement_mul_mu b o hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ matrix_compatibility_under_map S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [matrix_compatibility_under_map]
  let act := fiber_mul_action_instance_height_bounds_and_theta_series_approximation group_action_cocycle hc b o
  let el : matrix_compatibility_under_map S b o Set.univ → bounded_by_iterated G' := fun p => ⟨p.1.1, infDist p.1.1 (weight_ker_subgroup h b o), fun t => f (σ p.1 t).1⟩
  let r : matrix_compatibility_under_map S b o Set.univ → matrix_compatibility_under_map S b o Set.univ → Prop := fun p q =>
    close_to_complement (weight_ker_subgroup h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : matrix_compatibility_under_map S b o Set.univ) s, relation_path_of_length (close_to_complement (weight_ker_subgroup h b o)) k x.1.1 s →
      ∃ y : matrix_compatibility_under_map S b o Set.univ, y.1.1 = s ∧ relation_path_of_length r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, relation_base_case_iff_equality.1 hs, relation_base_case_iff_equality.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := relation_path_successor_decomposition.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.scaled_real_in_ball hP hn)⟩, rfl, relation_path_successor_decomposition.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, analytic_approx_3, -, implies_chain_step⟩ := h_stability b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (matrix_compatibility_under_map S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : matrix_compatibility_under_map S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) analytic_approx_3, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : matrix_compatibility_under_map S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := submatrix_2 Γ (matrix_compatibility_under_map S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ perturbed_point (weight_ker_subgroup h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_sep hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' matrix_map_subtype hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := implies_chain_step q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 + Y ≤ (6 * C + 11) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    have a_le_t_minus_invR_times_J_with_Q : Y ≤ Y ^ 3 := le_self_pow₀ hY three_ne_zero
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨h_main_conjunction, G2⟩ := key
  push_cast at hR ⊢
  let N : ℂ → ℝ := fun t => ‖t‖ + infDist t (weight_ker_subgroup h b o)
  have hM : 2 ^ K * Real.exp Y ≤ Real.exp ((6 * C + 11) * Y ^ 3) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (K : ℝ) + Y ≤ _ by linarith))
    rw [Real.exp_add, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have triangular_action_conditions : N 0 ≤ Real.exp Y := by
    obtain ⟨p, hp⟩ := hn
    have a1 := infDist_le_dist_of_mem (x := 0) hp
    rw [dist_comm, dist_zero_right] at a1
    have a2 : 1 / ρ ≤ Real.exp Y := by
      rw [div_le_iff₀ hsep.1]
      have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    simp only [N, norm_zero]
    linarith [(hsep.2.2.1 p hp).2]
  have nb : ∀ s, N s ≤ 2 ^ K * Real.exp Y → ∀ t ∈ ball s (infDist s (weight_ker_subgroup h b o)), ‖b + t • o‖ ≤ R := by
    intro s hs t ht
    rw [mem_ball, dist_eq_norm] at ht
    refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul]
    gcongr
    have := norm_sub_norm_le t s
    simp only [N] at hs
    linarith
  have ok : ∀ x : matrix_compatibility_under_map S b o Set.univ, N x.1.1 ≤ 2 ^ K * Real.exp Y → (el x).integral_at_top := fun x hx =>
    ⟨inf_dist_to_finite_set_positive hP hn (H1 _ x.2).1.1.1, hf.analytic.comp (analytic_fst_projection (H1 _ x.2).2.2.2.1) (Set.mapsTo_univ _ _),
      fun t ht => hf.mem _ ((H1 _ x.2).2.1 t ht) (nb _ hx t ht)⟩
  have up : ∀ k ≤ K, (2 : ℝ) ^ k * Real.exp Y ≤ 2 ^ K * Real.exp Y := fun k hk => by gcongr; exact one_le_two
  have chain : ∀ k ≤ K, ∀ y, relation_path_of_length r k f₀ y → N y.1.1 ≤ 2 ^ k * Real.exp Y ∧ relation_path_of_length weight_split_data k (el f₀) (el y) := by
    intro k
    induction k with
    | zero => intro _ y hy; rw [← relation_base_case_iff_equality.1 hy]; exact ⟨by simpa using triangular_action_conditions, relation_base_case_iff_equality.2 rfl⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨x, a1, a2⟩ := relation_path_successor_decomposition.1 hy
      obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := ih (by omega) x a1
      have ackermann_bound_by_A := (lipschitz_infDist_pt (weight_ker_subgroup h b o)).dist_le_mul x.1.1 y.1.1
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at ackermann_bound_by_A
      have iterate_ack_four_le_ack_six : N y.1.1 ≤ 2 ^ (k + 1) * Real.exp Y := by
        have bound_iterated := a2.1.2.2
        have k_leq_R_bound := min_le_left (infDist x.1.1 (weight_ker_subgroup h b o)) (infDist y.1.1 (weight_ker_subgroup h b o))
        have card_le_two_pow_T := norm_sub_norm_le y.1.1 x.1.1
        rw [norm_sub_rev] at card_le_two_pow_T
        have block_matrix_assembly : 0 ≤ infDist x.1.1 (weight_ker_subgroup h b o) := infDist_nonneg
        simp only [N] at a3 ⊢
        rw [pow_succ]
        linarith [(abs_le.1 ackermann_bound_by_A).1, norm_nonneg x.1.1]
      exact ⟨iterate_ack_four_le_ack_six, relation_path_successor_decomposition.2 ⟨_, a_le_t_minus_invR_times_J_with_Q, ok x (a3.trans (up k (by omega))), ok y (iterate_ack_four_le_ack_six.trans (up _ hk)), a2.1.2.2, ackermann_bound_by_A,
        fun t ht => congrArg (fun q : approximation_structure_probabilistic_independence_bounds G e => f q.1) (((H1 _ x.2).2.2.1 _ a2).2.1 ht)⟩⟩
  have last : ∀ (γ : Γ) x, relation_path_of_length r K f₀ (γ • x) → relation_path_of_length weight_split_data (K + 1) (el f₀) ((el x).map (extend_action (π γ))) := by
    intro γ x a
    obtain ⟨a1, a2⟩ := chain K le_rfl _ a
    refine relation_path_successor_decomposition.2 ⟨_, a2, (ch G' 0 _ (ok _ a1)).2.1 _ rfl rfl fun t ht => ?_⟩
    have a3 := hf.r_equivariance_under_sl2z γ _ ((H1 _ x.2).2.1 t ht)
    have a_le_t_minus_invR_times_J_with_Q : σ (x.1.1, fiber_action_on_point γ.1 x.1.2) t = fiber_action_on_point γ.1 (σ x.1 t) := (H1 _ x.2).2.2.2.2 γ.1 γ.2 ht
    show f (σ (x.1.1, fiber_action_on_point γ.1 x.1.2) t).1 = extend_action (π γ) (f (σ x.1 t).1)
    rw [a_le_t_minus_invR_times_J_with_Q]
    exact a3
  have height_bound_implications : N f₀.1.1 ≤ 2 ^ K * Real.exp Y := triangular_action_conditions.trans (by simpa using up 0 (Nat.zero_le _))
  refine ⟨σ f₀.1, el f₀, K + 1, ok _ height_bound_implications, rfl, ?_, ?_, fun _ => rfl,
    fun t ht => ⟨(H1 _ f₀.2).2.1 t ht, nb _ height_bound_implications t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; linarith
  · exact eq_top_iff.2 (h_main_conjunction.symm.le.trans (Submonoid.closure_mono fun γ hγ => last γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ, _, last γ _ a, congrArg (fun x : approximation_structure_probabilistic_independence_bounds G e => extend_action (π γ) (f x.1)) (H1 _ ((fib _).2 hq)).1.2⟩

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation

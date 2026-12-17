import Proofs.group_action_analytic_solution
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution.H
open matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric

variable {g : main_structure_unitary_approximation_setup} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (full_point g d e)}
  {Γ : Subgroup (multiplicative_submultiplicative g)}

omit [Fintype d] in
theorem analytic_composition_gamma (j : group_action_analytic_cocycle) (γ : multiplicative_submultiplicative g) {q : approximation_structure_probabilistic_independence_bounds g e} (hq : integral_at_top γ q.1) :
    AnalyticAt ℂ (fiber_action_on_point (e := e) γ) q :=
  (AnalyticAt.comp (f := fun q : approximation_structure_probabilistic_independence_bounds g e => q.1) ((j g q.1).2 γ hq).1 analyticAt_fst).prod analyticAt_snd

omit [Fintype d] [Fintype e] in
theorem group_action_mul_smul (j : group_action_analytic_cocycle) (γ' γ : multiplicative_submultiplicative g) {q : approximation_structure_probabilistic_independence_bounds g e} (hq : integral_at_top γ q.1) :
    fiber_action_on_point (γ' * γ) q = fiber_action_on_point γ' (fiber_action_on_point γ q) := Prod.ext (((j g q.1).2 γ hq).2.2.2 γ').2 rfl

omit [Fintype d] [Fintype e] in
theorem identity_is_identity_analytic_sections (j : group_action_analytic_cocycle) (q : approximation_structure_probabilistic_independence_bounds g e) : fiber_action_on_point 1 q = q := Prod.ext (j g q.1).1 rfl

def poly_degree_bound_structure (S : Set (full_point g d e)) (D : Set (d → ℂ)) (σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e) : Prop :=
  AnalyticOnNhd ℂ σ D ∧ ∀ w ∈ D, (w, σ w) ∈ S

theorem poly_degree_bound_structure.multiplicative_action_instance (j : group_action_analytic_cocycle) (hc : good_set_conditions h S Γ) {D : Set (d → ℂ)} {σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e} (hσ : poly_degree_bound_structure S D σ)
    {γ : multiplicative_submultiplicative g} (hγ : γ ∈ Γ) : poly_degree_bound_structure S D fun w => fiber_action_on_point γ (σ w) :=
  ⟨fun w hw => AnalyticAt.comp (f := σ) (analytic_composition_gamma j γ ((hc.mem _ (hσ.2 w hw)).2 γ hγ)) (hσ.1 w hw),
    fun w hw => hc.u_range_countable γ hγ _ (hσ.2 w hw)⟩

theorem local_analytic_section_exists_analytic_sections (j : group_action_analytic_cocycle) (hc : good_set_conditions h S Γ) {w_is_grade_zero : d → ℂ} (h0 : MvPolynomial.eval w_is_grade_zero h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball w_is_grade_zero r → ∃ σ, poly_degree_bound_structure S (ball w_is_grade_zero r) σ ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, hB, hp⟩ := hc.loc w_is_grade_zero h0
  refine ⟨r, hr, fun p hS hb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, h1⟩ := hp p hS hb
  exact ⟨_, poly_degree_bound_structure.multiplicative_action_instance j hc (hB σ hσ) hγ, h1.symm⟩

theorem section_agrees_on_neighborhood (hc : good_set_conditions h S Γ) {w : d → ℂ} {σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e} (hσ : ContinuousAt σ w)
    (hS : ∀ᶠ y in 𝓝 w, (y, σ y) ∈ S) : ∀ᶠ p in 𝓝 (w, σ w), p ∈ S → σ p.1 = p.2 := by
  obtain ⟨W, hW, hi⟩ := hc.inj _ hS.self_of_nhds
  have h1 : ∀ᶠ y in 𝓝 w, (y, σ y) ∈ S ∩ W :=
    hS.and ((continuousAt_id.prodMk hσ).eventually (p := fun p => p ∈ W) hW)
  have h2 : Tendsto (fun p : full_point g d e => p.1) (𝓝 (w, σ w)) (𝓝 w) := continuousAt_fst
  filter_upwards [hW, h2.eventually h1] with p hp hp' hpS
  exact congrArg Prod.snd (hi hp' ⟨hpS, hp⟩ rfl)

theorem poly_degree_bound_structure.section_agrees_on_neighborhood (hc : good_set_conditions h S Γ) {D : Set (d → ℂ)} (hD : IsOpen D) {σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e} (hσ : poly_degree_bound_structure S D σ)
    {p : full_point g d e} (hw : p.1 ∈ D) (hp : σ p.1 = p.2) : ∀ᶠ q in 𝓝 p, q ∈ S → q.1 ∈ D ∧ σ q.1 = q.2 := by
  have h1 := H.section_agrees_on_neighborhood hc (hσ.1 _ hw).continuousAt (Filter.mem_of_superset (hD.mem_nhds hw) hσ.2)
  rw [hp] at h1
  filter_upwards [h1, (hD.preimage continuous_fst).mem_nhds hw] with q h2 h3 h4
  exact ⟨h3, h2 h4⟩

theorem poly_degree_bound_structure.is_lift_unique (hc : good_set_conditions h S Γ) {w_is_grade_zero : d → ℂ} {r : ℝ} {σ σ' : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e} (hσ : poly_degree_bound_structure S (ball w_is_grade_zero r) σ)
    (hσ' : poly_degree_bound_structure S (ball w_is_grade_zero r) σ') {w : d → ℂ} (hw : w ∈ ball w_is_grade_zero r) (he : σ w = σ' w) :
    Set.EqOn σ σ' (ball w_is_grade_zero r) := by
  refine hσ.1.eqOn_of_preconnected_of_eventuallyEq hσ'.1 (convex_ball w_is_grade_zero r).isPreconnected hw ?_
  have h1 := (continuousAt_id.prodMk (hσ'.1 w hw).continuousAt).eventually
    (hσ.section_agrees_on_neighborhood hc isOpen_ball (p := (w, σ' w)) hw he)
  filter_upwards [h1, isOpen_ball.mem_nhds hw] with y h2 h3
  exact (h2 (hσ'.2 y h3)).2

theorem analyticity_implies_covering_map : hypothesis_implies_covering_group_action_analytic_solution := by
  intro j g d e _ _ h S Γ hc w_is_grade_zero h0
  obtain ⟨r, hr, hp⟩ := local_analytic_section_exists_analytic_sections j hc h0
  have hm := mem_ball_self (x := w_is_grade_zero) hr
  by_cases kernel_nonzero : ∃ q, (w_is_grade_zero, q) ∈ S
  swap
  · refine (IsEvenlyCovered.of_preimage_eq_empty Empty (ball_mem_nhds w_is_grade_zero hr) ?_).to_isEvenlyCovered_preimage
    refine Set.eq_empty_of_forall_notMem fun p hb => kernel_nonzero ?_
    obtain ⟨σ, hσ, -⟩ := hp p.1 p.2 hb
    exact ⟨_, hσ.2 _ hm⟩
  obtain ⟨q0, zero_character_bounded_denominator⟩ := kernel_nonzero
  obtain ⟨ι, v, boolean_component_weight, hi, hs⟩ : ∃ (ι : Type) (v : ι → approximation_structure_probabilistic_independence_bounds g e), (∀ i, (w_is_grade_zero, v i) ∈ S) ∧ Function.Injective v ∧
      ∀ q, (w_is_grade_zero, q) ∈ S → ∃ i, v i = q :=
    ⟨{q // (w_is_grade_zero, q) ∈ S}, Subtype.val, fun i => i.2, Subtype.val_injective, fun q hq => ⟨⟨q, hq⟩, rfl⟩⟩
  choose σ hσ h_sigma_exists_2 using fun i => hp _ (boolean_component_weight i) hm
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  haveI : Nonempty ι := ⟨(hs q0 zero_character_bounded_denominator).choose⟩
  haveI : Nonempty ((d → ℂ) → S) := ⟨fun _ => ⟨_, zero_character_bounded_denominator⟩⟩
  refine (IsEvenlyCovered.of_trivialization (t := IsOpen.trivializationDiscrete (f := fun p : S => p.1.1)
    (fun i => {p : S | p.1.1 ∈ ball w_is_grade_zero r ∧ σ i p.1.1 = p.1.2}) (ball w_is_grade_zero r) isOpen_ball ?_ ?_ ?_ ?_ ?_)
    hm).to_isEvenlyCovered_preimage
  · intro i W hW
    refine ⟨fun ho => (ho.preimage (by fun_prop)).inter (isOpen_iff_mem_nhds.2 fun p hp' => ?_),
      fun ho => isOpen_iff_mem_nhds.2 fun w hw => ?_⟩
    · exact (continuous_subtype_val.continuousAt.eventually ((hσ i).section_agrees_on_neighborhood hc isOpen_ball hp'.1 hp'.2)).mono
        fun q hq => hq q.2
    · obtain ⟨O, hO, h_comap_bound⟩ := isOpen_induced_iff.1 ho
      have h1 : (w, σ i w) ∈ O := by
        have : (⟨_, (hσ i).2 w (hW hw)⟩ : S) ∈ Subtype.val ⁻¹' O := h_comap_bound ▸ ⟨hw, hW hw, rfl⟩
        exact this
      filter_upwards [(continuousAt_id.prodMk ((hσ i).1 w (hW hw)).continuousAt).eventually
        (p := fun p => p ∈ O) (hO.mem_nhds h1), isOpen_ball.mem_nhds (hW hw)] with y h2 h3
      have : (⟨_, (hσ i).2 y h3⟩ : S) ∈ Subtype.val ⁻¹' O := h2
      rw [h_comap_bound] at this
      exact this.1
  · intro i p hp' q hq hpq
    refine Subtype.ext (Prod.ext hpq ?_)
    rw [← hp'.2, ← hq.2]
    exact congrArg _ hpq
  · intro i w hw
    exact ⟨⟨_, (hσ i).2 w hw⟩, ⟨hw, rfl⟩, rfl⟩
  · intro i k hik
    refine Set.disjoint_left.2 fun p h1 h2 => hik (hi ?_)
    exact (h_sigma_exists_2 i).symm.trans (((hσ i).is_lift_unique hc (hσ k) h1.1 (h1.2.trans h2.2.symm) hm).trans (h_sigma_exists_2 k))
  · intro p hb
    obtain ⟨τ, hτ, h1⟩ := hp p.1 p.2 hb
    obtain ⟨i, h2⟩ := hs _ (hτ.2 _ hm)
    exact Set.mem_iUnion.2 ⟨i, hb, ((hσ i).is_lift_unique hc hτ hm ((h_sigma_exists_2 i).trans h2) hb).trans h1⟩

theorem set_is_convex_analytic_sections : Convex ℝ bounded_coefficient_condition_bounded_growth_radical := convex_halfSpace_im_gt 0
theorem upper_half_plane_is_open_analytic_sections : IsOpen bounded_coefficient_condition_bounded_growth_radical := isOpen_lt continuous_const continuous_im

theorem hypotheses_imply_analytic_extension : hypotheses_implies_analytic_extension := by
  intro j covering_map_on_nonzero_locus_lemma g d e _ _ h S Γ hc f hf kernel_nonzero u0 hu0 q hq
  classical
  haveI := set_is_convex_analytic_sections.contractibleSpace ⟨u0, hu0⟩
  haveI := set_is_convex_analytic_sections.locallyPathConnectedSpace
  obtain ⟨F, ⟨h0, hF⟩, -⟩ := (covering_map_on_nonzero_locus_lemma g d e h S Γ hc).existsUnique_continuousMap_lifts
    (⟨bounded_coefficient_condition_bounded_growth_radical.restrict f, hf.continuousOn.restrict⟩ : C(bounded_coefficient_condition_bounded_growth_radical, d → ℂ)) (a₀ := ⟨u0, hu0⟩) (e₀ := ⟨_, hq⟩) rfl
    fun a => kernel_nonzero a.1 a.2
  let β : ℂ → approximation_structure_probabilistic_independence_bounds g e := fun u => if hu : u ∈ bounded_coefficient_condition_bounded_growth_radical then (F ⟨u, hu⟩).1.2 else q
  have hβ : ∀ u : bounded_coefficient_condition_bounded_growth_radical, (f u, β u) = (F u).1 := fun u => Prod.ext (congrFun hF u).symm (dif_pos u.2)
  have hS : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, (f u, β u) ∈ S := fun u hu => (hβ ⟨u, hu⟩).symm ▸ (F ⟨u, hu⟩).2
  have hcont : ContinuousOn (fun u => (f u, β u)) bounded_coefficient_condition_bounded_growth_radical :=
    continuousOn_iff_continuous_restrict.2 ((continuous_subtype_val.comp F.continuous).congr fun u => (hβ u).symm)
  refine ⟨β, fun u hu => ?_, ?_, hS⟩
  · obtain ⟨r, hr, hp⟩ := local_analytic_section_exists_analytic_sections j hc (kernel_nonzero u hu)
    obtain ⟨σ, hσ, h1⟩ := hp _ (hS u hu) (mem_ball_self hr)
    refine (AnalyticAt.comp (f := f) (hσ.1 _ (mem_ball_self hr)) (hf u hu)).congr ?_
    filter_upwards [(hcont.continuousAt (upper_half_plane_is_open_analytic_sections.mem_nhds hu)).eventually
      (hσ.section_agrees_on_neighborhood hc isOpen_ball (mem_ball_self hr) h1), upper_half_plane_is_open_analytic_sections.mem_nhds hu] with y h2 h3
    exact (h2 (hS y h3)).2
  · have := congrArg Prod.snd (hβ ⟨u0, hu0⟩)
    rw [h0] at this
    exact this

theorem main_hypothesis_implies_covering_analytic_sections : main_hypothesis_implies_covering_group_action_analytic_solution := by
  intro j g d e _ _ h S Γ hc hconn F hF ⟨w_is_grade_zero, h_prime_order, h1, h2⟩
  let Z : full_point g d e → Prop := fun p => ∀ᶠ q in 𝓝 p, q ∈ S → F q = 0
  have key : ∀ p ∈ S, ∀ᶠ p' in 𝓝[S] p, (Z p ↔ Z p') := fun p hp => by
    obtain ⟨r, hr, hs⟩ := local_analytic_section_exists_analytic_sections j hc (hc.mem p hp).1
    obtain ⟨σ, hσ, h3⟩ := hs p hp (mem_ball_self hr)
    have han : AnalyticOnNhd ℝ (fun w => F (w, σ w)) (ball p.1 r) := fun w hw =>
      AnalyticAt.comp (f := fun w => (w, σ w)) (hF _ (hσ.2 w hw))
        (analyticAt_id.prod (hσ.1 w hw).restrictScalars)
    have one_point_weighted_sum_probabilistic_independence_bounds : ∀ q : full_point g d e, q.1 ∈ ball p.1 r → σ q.1 = q.2 → (Z q ↔ ∀ w ∈ ball p.1 r, F (w, σ w) = 0) := by
      intro q hq hq'
      refine ⟨fun hz => han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hq ?_,
        fun hz => (hσ.section_agrees_on_neighborhood hc isOpen_ball hq hq').mono fun y hy hyS => ?_⟩
      · have h4 : Tendsto (fun w => (w, σ w)) (𝓝 q.1) (𝓝 q) := by
          have := (continuousAt_id.prodMk (hσ.1 _ hq).continuousAt).tendsto
          simp only [id, hq'] at this
          exact this
        filter_upwards [h4.eventually hz, isOpen_ball.mem_nhds hq] with w h5 reduction_coordinate_height_dichotomy
        exact h5 (hσ.2 w reduction_coordinate_height_dichotomy)
      · have := hz _ (hy hyS).1
        rwa [(hy hyS).2] at this
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hσ.section_agrees_on_neighborhood hc isOpen_ball (mem_ball_self hr) h3),
      self_mem_nhdsWithin] with q h4 h5
    rw [one_point_weighted_sum_probabilistic_independence_bounds p (mem_ball_self hr) h3, one_point_weighted_sum_probabilistic_independence_bounds q (h4 h5).1 (h4 h5).2]
  have h0 : Z (w_is_grade_zero, h_prime_order w_is_grade_zero) := by
    have h4 : Tendsto (fun p : full_point g d e => p.1) (𝓝 (w_is_grade_zero, h_prime_order w_is_grade_zero)) (𝓝 w_is_grade_zero) := continuousAt_fst
    filter_upwards [section_agrees_on_neighborhood hc h1 (h2.mono fun _ h => h.1), h4.eventually h2] with q h5 reduction_coordinate_height_dichotomy h7
    have := reduction_coordinate_height_dichotomy.2
    rwa [h5 h7] at this
  intro p hp
  have := hconn.induction₂ (fun p p' => Z p ↔ Z p') key (fun _ _ _ _ _ _ a b => a.trans b)
    (fun _ _ _ _ a => a.symm) h2.self_of_nhds.1 hp
  exact (this.1 h0).self_of_nhds hp

theorem fiber_nonempty_from_hypothesis_analytic_sections : fiber_nonempty_from_hypothesis_group_action_analytic_solution := by
  intro nonvanishing_foundation g d e _ _ h S Γ hc ⟨p, hp⟩ w hw
  have := (nonvanishing_foundation d h hc.ne).isPreconnected.induction₂ (fun w w' => (∃ q, (w, q) ∈ S) ↔ ∃ q, (w', q) ∈ S)
    (fun w hw => by
      obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc w hw
      have : ∀ y ∈ ball w r, ∀ y' ∈ ball w r, (∃ q, (y, q) ∈ S) → ∃ q, (y', q) ∈ S := by
        rintro y hy y' hy' ⟨q, hq⟩
        obtain ⟨-, -, σ, hσ, -⟩ := hs _ hq hy
        exact ⟨_, (hB σ hσ).2 y' hy'⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w hr)] with y hy
      exact ⟨this _ (mem_ball_self hr) _ hy, this _ hy _ (mem_ball_self hr)⟩)
    (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) (hc.mem p hp).1 hw
  exact this.1 ⟨p.2, hp⟩

end almost_complex_lattice_automorphic.group_action_analytic_solution.H





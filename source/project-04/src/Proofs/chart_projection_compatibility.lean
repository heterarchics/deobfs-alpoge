import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace chart_section_projection

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ}

def proj (a z : complex_vector_main_multivariable_approximation (n + 1)) : complex_vector_main_multivariable_approximation (n + 1) := pair_shift a (Fin.tail z)

def root_coefficient_relations (C : measurable_fibration_structure Y (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1)) (x y : Y) : Prop :=
  ∃ O σ, C.local_section O σ ∧ Convex ℝ O ∧ C.p x ∈ O ∧ proj a (C.p x) ∈ O ∧ σ (C.p x) = x ∧
    σ (proj a (C.p x)) = y

open Classical in
def chart_map_choice (C : measurable_fibration_structure Y (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1)) (x : Y) : Y :=
  if h : ∃ y, root_coefficient_relations C a x y then h.choose else x

lemma chart_restrict_to_open {C : measurable_fibration_structure Y (n + 1)} {O O' : Set (complex_vector_main_multivariable_approximation (n + 1))} {σ : complex_vector_main_multivariable_approximation (n + 1) → Y}
    (h : C.local_section O σ) (h_comap_bound : IsOpen O') : C.local_section (O ∩ O') σ :=
  ⟨h.1.inter h_comap_bound, inter_subset_left.trans h.2.1, h.2.2.1.mono inter_subset_left,
    fun ξ hξ => h.2.2.2 ξ hξ.1⟩

lemma chart_map_well_defined {C : measurable_fibration_structure Y (n + 1)} (hG : C.manifold_structure) (a : complex_vector_main_multivariable_approximation (n + 1)) {x : Y}
    {O : Set (complex_vector_main_multivariable_approximation (n + 1))} {σ : complex_vector_main_multivariable_approximation (n + 1) → Y} (hs : C.local_section O σ) (hc : Convex ℝ O)
    (h1 : C.p x ∈ O) (h2 : proj a (C.p x) ∈ O) (h3 : σ (C.p x) = x) :
    chart_map_choice C a x = σ (proj a (C.p x)) := by
  have hex : ∃ y, root_coefficient_relations C a x y := ⟨_, O, σ, hs, hc, h1, h2, h3, rfl⟩
  obtain ⟨O', σ', hs', hc', h_coeff_eq_10, h2', h_g3_fixed, h_a4_ne_zero⟩ := hex.choose_spec
  have hr : chart_map_choice C a x = hex.choose := by simp only [chart_map_choice, hex, ↓reduceDIte]
  rw [hr, ← h_a4_ne_zero]
  have pfaffian_as_determinant_of_submatrix : C.local_section (O' ∩ O) σ := by rw [inter_comm]; exact chart_restrict_to_open hs hs'.1
  have heq : EqOn σ' σ (O' ∩ O) :=
    hG.unique _ σ' σ (chart_restrict_to_open hs' hs.1) pfaffian_as_determinant_of_submatrix (hc'.inter hc).isPreconnected
      ⟨C.p x, ⟨h_coeff_eq_10, h1⟩, h_g3_fixed.trans h3.symm⟩
  exact heq ⟨h2', h2⟩

lemma sigma_proj_commute {C : measurable_fibration_structure Y (n + 1)} (hG : C.manifold_structure) (a : complex_vector_main_multivariable_approximation (n + 1))
    {O : Set (complex_vector_main_multivariable_approximation (n + 1))} {σ : complex_vector_main_multivariable_approximation (n + 1) → Y} (hs : C.local_section O σ) (hc : Convex ℝ O)
    {ξ : complex_vector_main_multivariable_approximation (n + 1)} (h1 : ξ ∈ O) (h2 : proj a ξ ∈ O) : chart_map_choice C a (σ ξ) = σ (proj a ξ) := by
  have hp : C.p (σ ξ) = ξ := hs.2.2.2 ξ h1
  have := chart_map_well_defined hG a hs hc (by rw [hp]; exact h1) (by rw [hp]; exact h2) (by rw [hp])
  rw [this, hp]

lemma proj_continuous_x (hS : good_weight_condition) (a : complex_vector_main_multivariable_approximation (n + 1)) : Continuous (proj a) :=
  (hS n a).2.1.continuous.comp
    (continuous_pi fun i => continuous_apply (Fin.succ i) : Continuous fun z : complex_vector_main_multivariable_approximation (n + 1) =>
      Fin.tail z)

lemma fin_tail_differentiable (z : complex_vector_main_multivariable_approximation (n + 1)) :
    DifferentiableAt ℂ (fun ξ : complex_vector_main_multivariable_approximation (n + 1) => Fin.tail ξ) z :=
  differentiableAt_pi.2 fun i => differentiableAt_apply (Fin.succ i) z

def good_set_def_chart_section_projection (C : measurable_fibration_structure Y (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1)) (φ : Y → ℝ) : Set (complex_vector_main_multivariable_approximation (n + 1)) :=
  {z | ∃ ρ, ball (proj a z) ρ ⊆ C.base ∧ z ∈ ball (proj a z) ρ ∧
    ∀ x ∈ C.p ⁻¹' {z}, φ (chart_map_choice C a x) < φ x + 1}

lemma proj_zero_fixes_section {C : measurable_fibration_structure Y (n + 1)} (hC : C.good_function_structure_probabilistic_independence_bounds) (hG : C.manifold_structure) (hS : good_weight_condition)
    (a : complex_vector_main_multivariable_approximation (n + 1)) {x : Y} (hx : x ∈ C.base_preimage) (hl : cross_rel a (C.p x) = 0) : chart_map_choice C a x = x := by
  obtain ⟨z, hzx⟩ : ∃ z, C.p x = z := ⟨_, rfl⟩
  have hz : z ∈ C.base := hzx ▸ hx
  rw [hzx] at hl
  have hpz : proj a z = z := ((hS n a).1 z).2.2.1.1 hl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen z hz
  obtain ⟨d, σ, homogeneous_submodule_as_span⟩ := hC.split (ball z ρ) isOpen_ball (convex_ball _ _) hb
  obtain ⟨i, -, hi⟩ := (homogeneous_submodule_as_span.2 z (mem_ball_self hρ)).surjOn (show x ∈ C.p ⁻¹' {z} from hzx)
  rw [← hi, sigma_proj_commute hG a (homogeneous_submodule_as_span.1 i) (convex_ball _ _) (mem_ball_self hρ)
    (by rw [hpz]; exact mem_ball_self hρ), hpz]

lemma zero_proj_in_good_set {C : measurable_fibration_structure Y (n + 1)} (hC : C.good_function_structure_probabilistic_independence_bounds) (hG : C.manifold_structure) (hS : good_weight_condition)
    (a : complex_vector_main_multivariable_approximation (n + 1)) (φ : Y → ℝ) {z : complex_vector_main_multivariable_approximation (n + 1)} (hz : z ∈ C.base) (hl : cross_rel a z = 0) :
    z ∈ good_set_def_chart_section_projection C a φ := by
  have hpz : proj a z = z := ((hS n a).1 z).2.2.1.1 hl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen z hz
  refine ⟨ρ, by rw [hpz]; exact hb, by rw [hpz]; exact mem_ball_self hρ, ?_⟩
  intro x hx
  have hx' : C.p x = z := hx
  have hxd : x ∈ C.base_preimage := by show C.p x ∈ C.base; rw [hx']; exact hz
  rw [proj_zero_fixes_section hC hG hS a hxd (by rw [hx']; exact hl)]
  linarith

lemma good_set_is_open {C : measurable_fibration_structure Y (n + 1)} (hC : C.good_function_structure_probabilistic_independence_bounds) (hG : C.manifold_structure) (hS : good_weight_condition)
    (a : complex_vector_main_multivariable_approximation (n + 1)) {φ : Y → ℝ} (hφ : ContinuousOn φ C.base_preimage) : IsOpen (good_set_def_chart_section_projection C a φ) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨ρ, hsub, hz, hw⟩
  obtain ⟨d, σ, homogeneous_submodule_as_span⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have hpc := proj_continuous_x hS a
  have w_pow_in_ring : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have hd : ∀ᶠ ξ in 𝓝 z, dist ξ (proj a ξ) + dist (proj a ξ) (proj a z) < ρ := by
    have hcont : Continuous fun ξ => dist ξ (proj a ξ) + dist (proj a ξ) (proj a z) :=
      (continuous_id.dist hpc).add (hpc.dist continuous_const)
    have h0 : dist z (proj a z) + dist (proj a z) (proj a z) < ρ := by
      rw [dist_self, add_zero]; exact mem_ball.1 hz
    exact hcont.continuousAt.eventually_lt continuousAt_const h0
  have hwt : ∀ i, ∀ᶠ ξ in 𝓝 z, φ (σ i (proj a ξ)) < φ (σ i ξ) + 1 := by
    intro i
    have hs := homogeneous_submodule_as_span.1 i
    have c_choice : ContinuousOn (fun ξ => φ (σ i ξ)) (ball (proj a z) ρ) :=
      hφ.comp hs.2.2.1 (fun ξ hξ => by
        show C.p (σ i ξ) ∈ C.base
        rw [hs.2.2.2 ξ hξ]; exact hsub hξ)
    have c1 : ContinuousAt (fun ξ => φ (σ i ξ)) z := c_choice.continuousAt (isOpen_ball.mem_nhds hz)
    have c2 : ContinuousAt (fun ξ => φ (σ i (proj a ξ))) z :=
      (c_choice.continuousAt (isOpen_ball.mem_nhds w_pow_in_ring)).comp hpc.continuousAt
    have h0 : φ (σ i (proj a z)) < φ (σ i z) + 1 := by
      have := hw (σ i z) (show C.p (σ i z) = z from hs.2.2.2 z hz)
      rwa [sigma_proj_commute hG a hs (convex_ball _ _) hz w_pow_in_ring] at this
    exact c2.eventually_lt (c1.add continuousAt_const) h0
  filter_upwards [hd, Filter.eventually_all.2 hwt] with ξ hξ h_apply_10
  have h_ball_exists : ξ ∈ ball (proj a z) ρ :=
    mem_ball.2 (lt_of_le_of_lt (dist_triangle _ _ _) hξ)
  have h_proj_in_ball : proj a ξ ∈ ball (proj a z) ρ :=
    mem_ball.2 (by linarith [dist_nonneg (x := ξ) (y := proj a ξ)])
  refine ⟨ρ - dist (proj a ξ) (proj a z), ?_, ?_, ?_⟩
  · exact (ball_subset_ball' (by linarith)).trans hsub
  · rw [mem_ball]; linarith
  · intro x hx
    obtain ⟨i, -, rfl⟩ := (homogeneous_submodule_as_span.2 ξ h_ball_exists).surjOn hx
    rw [sigma_proj_commute hG a (homogeneous_submodule_as_span.1 i) (convex_ball _ _) h_ball_exists h_proj_in_ball]
    exact h_apply_10 i

omit [MeasurableSpace Y] [TopologicalSpace Y] in
lemma wt_le_pow {x y : Y} (φ : Y → ℝ) (f : Y → ℂ) (h : φ y < φ x + 1) :
    ENNReal.ofReal (‖f y‖ ^ 2 * Real.exp (-φ x)) ≤ 3 * wt f φ y := by
  unfold wt
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have he1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have he : Real.exp (-φ x) ≤ 3 * Real.exp (-φ y) := by
    calc Real.exp (-φ x) ≤ Real.exp (1 + -φ y) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 * Real.exp (-φ y) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-φ y) := mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
  calc ‖f y‖ ^ 2 * Real.exp (-φ x) ≤ ‖f y‖ ^ 2 * (3 * Real.exp (-φ y)) :=
        mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = 3 * (‖f y‖ ^ 2 * Real.exp (-φ y)) := by ring

lemma V_smoothness_transfer {C : measurable_fibration_structure Y (n + 1)} (hC : C.good_function_structure_probabilistic_independence_bounds) (hG : C.manifold_structure) (hS : good_weight_condition) (a : complex_vector_main_multivariable_approximation (n + 1))
    (φ : Y → ℝ) {f : Y → ℂ} (hf : C.is_complex_differentiable_at a f) :
    (C.mk_chart_data (good_set_def_chart_section_projection C a φ)).holomorphic_on_chart fun x => f (chart_map_choice C a x) := by
  intro x hx
  change C.p x ∈ good_set_def_chart_section_projection C a φ at hx
  change DifferentiableAt ℂ ((fun x => f (chart_map_choice C a x)) ∘ C.sec x) (C.p x)
  obtain ⟨z, hzx⟩ : ∃ z, C.p x = z := ⟨_, rfl⟩
  rw [hzx] at hx ⊢
  obtain ⟨ρ, hsub, hz, -⟩ := hx
  obtain ⟨d, σ, homogeneous_submodule_as_span⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have w_pow_in_ring : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  obtain ⟨i, -, hi⟩ := (homogeneous_submodule_as_span.2 z hz).surjOn (show x ∈ C.p ⁻¹' {z} from hzx)
  have hs := homogeneous_submodule_as_span.1 i
  have cone_witt_cond : C.sec x =ᶠ[𝓝 z] σ i := by rw [← hi]; exact (hG.lintegral_tsum_ite_eq_change_of_vars _ _ hs).2 z hz
  have aeval_height_bound_height_valuation_bounds : ((fun x => f (chart_map_choice C a x)) ∘ C.sec x) =ᶠ[𝓝 z]
      fun ξ => f (σ i (pair_shift a (Fin.tail ξ))) := by
    have hO : ∀ᶠ ξ in 𝓝 z, ξ ∈ ball (proj a z) ρ := isOpen_ball.mem_nhds hz
    have h_comap_bound : ∀ᶠ ξ in 𝓝 z, proj a ξ ∈ ball (proj a z) ρ :=
      (proj_continuous_x hS a).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds w_pow_in_ring)
    filter_upwards [cone_witt_cond, hO, h_comap_bound] with ξ h1 h2 h3
    simp only [Function.comp_apply]
    rw [h1, sigma_proj_commute hG a hs (convex_ball _ _) h2 h3]
    rfl
  have hdiff : DifferentiableAt ℂ (fun ξ : complex_vector_main_multivariable_approximation (n + 1) => f (σ i (pair_shift a (Fin.tail ξ)))) z := by
    have hF := hf _ _ hs
    have hopen : IsOpen (pair_shift a ⁻¹' ball (proj a z) ρ) :=
      isOpen_ball.preimage (hS n a).2.1.continuous
    have hmem : Fin.tail z ∈ pair_shift a ⁻¹' ball (proj a z) ρ := w_pow_in_ring
    exact (hF.differentiableAt (hopen.mem_nhds hmem)).comp z (fin_tail_differentiable z)
  exact hdiff.congr_of_eventuallyEq aeval_height_bound_height_valuation_bounds

lemma fiber_sum_bound_chart_section_projection {C : measurable_fibration_structure Y (n + 1)} (hC : C.good_function_structure_probabilistic_independence_bounds) (hG : C.manifold_structure) (a : complex_vector_main_multivariable_approximation (n + 1))
    (φ : Y → ℝ) (f : Y → ℂ) {z : complex_vector_main_multivariable_approximation (n + 1)} (h_kappa_in_set : z ∈ good_set_def_chart_section_projection C a φ) :
    ∑' x : C.p ⁻¹' {z}, wt (fun x => f (chart_map_choice C a x)) φ x ≤
      3 * ∑' x : C.p ⁻¹' {pair_shift a (Fin.tail z)}, wt f φ x := by
  obtain ⟨ρ, hsub, hz, hw⟩ := h_kappa_in_set
  obtain ⟨d, σ, homogeneous_submodule_as_span⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have w_pow_in_ring : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have height_invariance_under_field_embedding : ∀ x : C.p ⁻¹' {z}, chart_map_choice C a x.1 ∈ C.p ⁻¹' {pair_shift a (Fin.tail z)} := by
    rintro ⟨x, hx⟩
    obtain ⟨i, -, rfl⟩ := (homogeneous_submodule_as_span.2 z hz).surjOn hx
    rw [sigma_proj_commute hG a (homogeneous_submodule_as_span.1 i) (convex_ball _ _) hz w_pow_in_ring]
    exact (homogeneous_submodule_as_span.1 i).2.2.2 _ w_pow_in_ring
  let m : C.p ⁻¹' {z} → C.p ⁻¹' {pair_shift a (Fin.tail z)} := fun x => ⟨chart_map_choice C a x.1, height_invariance_under_field_embedding x⟩
  have hinj : Function.Injective m := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
    obtain ⟨i, -, rfl⟩ := (homogeneous_submodule_as_span.2 z hz).surjOn hx
    obtain ⟨j, -, rfl⟩ := (homogeneous_submodule_as_span.2 z hz).surjOn hx'
    have h' : σ i (proj a z) = σ j (proj a z) := by
      have := congrArg Subtype.val h
      simp only [m] at this
      rwa [sigma_proj_commute hG a (homogeneous_submodule_as_span.1 i) (convex_ball _ _) hz w_pow_in_ring,
        sigma_proj_commute hG a (homogeneous_submodule_as_span.1 j) (convex_ball _ _) hz w_pow_in_ring] at this
    have hij : i = j := (homogeneous_submodule_as_span.2 _ w_pow_in_ring).injOn (mem_univ _) (mem_univ _) h'
    subst hij; rfl
  calc ∑' x : C.p ⁻¹' {z}, wt (fun x => f (chart_map_choice C a x)) φ x
      ≤ ∑' x : C.p ⁻¹' {z}, 3 * wt f φ (m x) :=
        ENNReal.tsum_le_tsum fun x => wt_le_pow φ f (hw x.1 x.2)
    _ = 3 * ∑' x : C.p ⁻¹' {z}, wt f φ (m x) := ENNReal.tsum_mul_left
    _ ≤ 3 * ∑' y : C.p ⁻¹' {pair_shift a (Fin.tail z)}, wt f φ y :=
        by gcongr; exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun y => wt f φ y

end chart_section_projection

theorem chart_section_projection : implicit_function_roots_2 := by
  intro full_closure_structure_instance hS n Y _ _ C a φ f hC hφ hf
  have hG : C.manifold_structure := full_closure_structure_instance.germ (n + 1) Y C hC
  refine ⟨chart_section_projection.good_set_def_chart_section_projection C a φ, fun x => f (chart_section_projection.chart_map_choice C a x),
    chart_section_projection.good_set_is_open hC hG hS a hφ, fun z hz => ?_,
    fun z hz hl => chart_section_projection.zero_proj_in_good_set hC hG hS a φ hz hl, chart_section_projection.V_smoothness_transfer hC hG hS a φ hf,
    fun x hx hl => ?_, fun z hz => chart_section_projection.fiber_sum_bound_chart_section_projection hC hG a φ f hz⟩
  · obtain ⟨ρ, hsub, hzb, -⟩ := hz
    exact hsub hzb
  · show f _ = f x
    rw [chart_section_projection.proj_zero_fixes_section hC hG hS a hx hl]

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework

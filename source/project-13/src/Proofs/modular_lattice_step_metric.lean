module

public import Proofs.shift_measure_integrability
public import Proofs.lattice_eval_norm_properties
public import Proofs.lattice_val_pair_ineq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

namespace valued_lattice
variable {L : Type*} [Lattice L] [valued_lattice L]

theorem rel_le_graded_stable_part (a b : L) : rel a b ≤ join_meet_val_diff a b := sub_le_sub_right (val_monotone_modular_lattice_metric_3 le_sup_left) _

theorem rel_sup_le_sum_modular_lattice_metric_2 [OrderBot L] {J : Type*} (s : Finset J) (a : J → L) (c : L) :
    rel (s.sup a) c ≤ ∑ j ∈ s, rel (a j) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rel_eq_zero_of_le_modular_lattice_metric]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    exact (rel_join_left_subadditive_modular_lattice_metric_2 _ _ _).trans (add_le_add le_rfl ih)
end valued_lattice

namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L]

structure bounded_support_step (x : step_function_structure_entropy_decomposition_determinant L) (R : ℝ) : Prop where
  low : ∀ a ≤ -R, x.step a = ⊤
  high : ∀ a > R, x.step a = ⊥

theorem truncation_has_bounded_support (x : step_function_structure_entropy_decomposition_determinant L) (R : ℝ≥0) : bounded_support_step (x.is_unit_dilation R) R where
  low a ha := by rw [restrict_step_eq_ite, ite_eq_left ha]
  high a ha := by
    rw [restrict_step_eq_ite, ite_eq_right ha.not_ge, ite_eq_right]
    exact fun h => by linarith [R.coe_nonneg]

theorem finite_range_implies_eventually_constant {x : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) (a : ℝ) : ∃ b < a, x.step b = x.step a := by
  obtain ⟨b, hb, exists_orthogonal_nilpotent_element⟩ := Set.Finite.exists_minimalFor' x.step (Iio a) (hx.subset (image_subset_range _ _))
    ⟨a - 1, by simp⟩
  refine ⟨b, hb, le_antisymm ?_ (x.anti (le_of_lt hb))⟩
  rw [x.left a]
  refine le_iInf₂ fun c hc => ?_
  rcases le_total b c with h | h
  · exact exists_orthogonal_nilpotent_element hc (x.anti h)
  · exact x.anti h

theorem integrability_of_antitone_step {s : ℝ → L} (anti : Antitone s) {R : ℝ} (low : ∀ a ≤ -R, s a = ⊤)
    (high : ∀ a > R, s a = ⊥) : IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a * (top_val L - val (s a))) (Iio 0) := by
  have boolean_component_weight : Antitone fun a => val (s a) := fun a b h => val_monotone_modular_lattice_metric_3 (anti h)
  have hI : IntegrableOn (fun a => val (s a)) (Icc (-|R|) |R|) := (boolean_component_weight.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have hR := le_abs_self R
  constructor
  · refine (hI.continuousOn_mul continuousOn_id isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi fun a ha => ?_
    have : |R| < a := by
      by_contra h
      exact ha.2 ⟨by linarith [abs_nonneg R, mem_Ioi.1 ha.1], not_lt.1 h⟩
    rw [high a (hR.trans_lt this), valued_complete_lattice.val_bot, mul_zero]
  · have hI' : IntegrableOn (fun a => top_val L - val (s a)) (Icc (-|R|) |R|) :=
      (integrableOn_const measure_Icc_lt_top.ne).sub hI
    refine (hI'.continuousOn_mul continuousOn_id isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Iio fun a ha => ?_
    have : a < -|R| := by
      by_contra h
      exact ha.2 ⟨not_lt.1 h, by linarith [abs_nonneg R, mem_Iio.1 ha.1]⟩
    rw [low a (by linarith), top_val, sub_self, mul_zero]

theorem monotone_map_preserves_finite_range_step {x : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) {R : ℝ} (hR : bounded_support_step x R) {f : L → L}
    (hf : Monotone f) (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥) : step_function_props fun a => f (x.step a) := by
  have anti : Antitone fun a => f (x.step a) := hf.comp_antitone x.anti
  have low : ∀ a ≤ -R, f (x.step a) = ⊤ := fun a ha => by rw [hR.low a ha, top]
  have high : ∀ a > R, f (x.step a) = ⊥ := fun a ha => by rw [hR.high a ha, bot]
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_,
    top_le_iff.1 (le_iSup_of_le (-R) (low _ le_rfl).ge), le_bot_iff.1 (iInf_le_of_le (R + 1) (high _ (by simp)).le),
    (integrability_of_antitone_step anti low high).1, (integrability_of_antitone_step anti low high).2⟩
  obtain ⟨b, hb, e⟩ := finite_range_implies_eventually_constant hx a
  exact iInf₂_le_of_le b hb (congrArg f e).le

theorem distance_bound_via_indicator {x y : step_function_structure_entropy_decomposition_determinant L} {R ε : ℝ} (hx : bounded_support_step x R) (hy : bounded_support_step y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) {r : ℝ} (hr : 0 < r) :
    cross_rel x y r ≤ (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * ε) r := by
  have hε : 0 ≤ ε := (rel_nonneg_modular_lattice_metric_2 _ _).trans (h 0)
  rcases le_or_gt r (2 * R) with hr' | hr'
  · rw [indicator_of_mem (mem_Ioc.2 ⟨hr, hr'⟩)]
    calc cross_rel x y r ≤ ∫ a, (Ioc (-R) R).indicator (fun _ => ε) a := by
          refine integral_mono_of_nonneg (.of_forall fun a => rel_nonneg_modular_lattice_metric_2 _ _)
            ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc)
            (.of_forall fun a => ?_)
          by_cases ha : a ∈ Ioc (-R) R
          · rw [indicator_of_mem ha]
            exact (rel_antimono_right _ (y.anti (by linarith))).trans (h a)
          · rw [indicator_of_notMem ha]
            refine (rel_eq_zero_of_le_modular_lattice_metric ?_).le
            rcases le_or_gt a (-R) with h₁ | h₁
            · rw [hy.low (a - r) (by linarith)]; exact le_top
            · rw [hx.high a (not_le.1 fun h₂ => ha ⟨h₁, h₂⟩)]; exact bot_le
      _ = 2 * R * ε := by
          rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
          ring
  · rw [indicator_of_notMem fun h' => h'.2.not_gt hr']
    refine (integral_eq_zero_of_ae (.of_forall fun a => rel_eq_zero_of_le_modular_lattice_metric ?_)).le
    rcases le_or_gt a R with h₁ | h₁
    · rw [hy.low (a - r) (by linarith)]; exact le_top
    · rw [hx.high a h₁]; exact bot_le

theorem distance_nonneg_orthogonal_pair_lattice_steps (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) : 0 ≤ cross_rel x y r := integral_nonneg fun _ => rel_nonneg_modular_lattice_metric_2 _ _

theorem lp_dist_bound_off_set {x y : step_function_structure_entropy_decomposition_determinant L} {R ε : ℝ} (hR : 0 ≤ R) (hx : bounded_support_step x R) (hy : bounded_support_step y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) (h' : ∀ a, rel (y.step a) (x.step a) ≤ ε) :
    dist x y ≤ √(16 * R ^ 2 * ε) := by
  have hi : Integrable ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * ε) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have hε : 0 ≤ ε := (rel_nonneg_modular_lattice_metric_2 _ _).trans (h 0)
  rw [dist_integral_formula]
  refine Real.sqrt_le_sqrt ?_
  calc 2 * ∫ r in Ioi (0:ℝ), (cross_rel x y r + cross_rel y x r)
      ≤ 2 * ∫ r in Ioi (0:ℝ), 2 * (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * ε) r := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (.of_forall fun r => add_nonneg (distance_nonneg_orthogonal_pair_lattice_steps _ _ _) (distance_nonneg_orthogonal_pair_lattice_steps _ _ _)) (hi.const_mul 2).integrableOn
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)) zero_le_two
        have h₁ := distance_bound_via_indicator hx hy h hr
        have h₂ := distance_bound_via_indicator hy hx h' hr
        dsimp only
        linarith
    _ = 16 * R ^ 2 * ε := by
        rw [integral_const_mul, integral_indicator_const _ measurableSet_Ioc,
          measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
          Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring

theorem truncation_converges_orthogonal_pair_lattice_steps (x : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun n : ℕ => dist x (x.is_unit_dilation n)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => ∫ a, (max (|a| - n) 0) ^ 2 ∂x.C_measure_equals) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.C_measure_equals)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (identity_memLp2 x).integrable_sq (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ n.cast_nonneg) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [max_eq_right (sub_nonpos.2 hn), sq, mul_zero]
  rw [integral_zero] at lim
  have := lim.sqrt
  rw [Real.sqrt_zero] at this
  refine this.congr fun n => ?_
  rw [← NNReal.coe_natCast n, ← clamp_operator_dist_sq, Real.sqrt_sq dist_nonneg]

theorem perturbation_has_finite_range (x : step_function_structure_entropy_decomposition_determinant L) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) (R : ℝ≥0) :
    (range ((x.is_unit_modulation δ θ hδ).is_unit_dilation R).step).Finite := by
  refine (((finite_Icc ⌈(-R - θ) / δ⌉ ⌈(R - θ) / δ⌉).image fun k : ℤ => x.step (θ + δ * k)).insert ⊥
    |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [restrict_step_eq_ite]
  split_ifs with h₁ h₂
  · simp
  · refine .inr (.inr ⟨⌈(a - θ) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;> gcongr
    exact (not_le.1 h₁).le
  · simp

theorem finite_range_dense_approximation (x : step_function_structure_entropy_decomposition_determinant L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : step_function_structure_entropy_decomposition_determinant L) (R : ℝ≥0), (range y.step).Finite ∧ bounded_support_step y R ∧ dist x y < ε := by
  obtain ⟨n, hn⟩ := ((truncation_converges_orthogonal_pair_lattice_steps x).eventually_lt_const (half_pos hε)).exists
  have hm : 0 < √(top_val L) + 1 := by positivity
  have hδ : 0 < ε / 2 / (√(top_val L) + 1) := by positivity
  refine ⟨(x.is_unit_modulation _ 0 hδ).is_unit_dilation n, n, perturbation_has_finite_range x 0 hδ n, truncation_has_bounded_support _ _, ?_⟩
  have h₁ := dist_triangle x (x.is_unit_dilation n) ((x.is_unit_modulation _ 0 hδ).is_unit_dilation n)
  have h₂ := (clamp_operator_lipschitz (L := L) n).dist_le_mul x (x.is_unit_modulation _ 0 hδ)
  have h₃ := floor_shift_dist_bound (θ := 0) hδ x
  have h₄ : ε / 2 / (√(top_val L) + 1) * √(top_val L) ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hε).le
  rw [NNReal.coe_one, one_mul] at h₂
  linarith

theorem monotone_approximation_into_dense_set {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, join_meet_val_diff a b < ε) (s : Finset L) (hs : ⊤ ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : L → L, Monotone f ∧ f ⊤ = ⊤ ∧ f ⊥ = ⊥ ∧ (∀ a, f a ∈ 𝒟) ∧
      ∀ a ∈ s, rel a (f a) ≤ ε ∧ rel (f a) a ≤ ε := by
  classical
  have hcard : (1 : ℝ) ≤ s.card := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨_, hs⟩)
  have hε' : 0 < ε / s.card := by positivity
  have of_target : ∀ a, ∃ b ∈ 𝒟, join_meet_val_diff a b ≤ ε / s.card ∧ (a = ⊤ → b = ⊤) ∧ (a = ⊥ → b = ⊥) := fun a => by
    by_cases h : a = ⊤ ∨ a = ⊥
    · exact ⟨a, by rcases h with rfl | rfl <;> assumption, by rw [dist_self_eq_zero_modular_lattice_metric]; exact hε'.le, id, id⟩
    · obtain ⟨b, hb, hab⟩ := dense a _ hε'
      exact ⟨b, hb, hab.le, fun e => absurd (.inl e) h, fun e => absurd (.inr e) h⟩
  choose w hw downward_map existence_of_good_chart_and_polynomials downward_map_choice using of_target
  refine ⟨fun a => (s.filter (· ≤ a)).sup w, fun a b h => Finset.sup_mono fun c hc => ?_, ?_, ?_, fun a => ?_,
    fun a ha => ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2.trans h⟩
  · exact top_le_iff.1 ((existence_of_good_chart_and_polynomials ⊤ rfl).ge.trans (Finset.le_sup (Finset.mem_filter.2 ⟨hs, le_rfl⟩)))
  · exact le_bot_iff.1 (Finset.sup_le fun c hc => (downward_map_choice c (le_bot_iff.1 (Finset.mem_filter.1 hc).2)).le)
  · exact Finset.sup_induction bot (fun a ha b hb => sup a ha b hb) fun c _ => hw c
  · calc rel a ((s.filter (· ≤ a)).sup w) ≤ rel a (w a) :=
          rel_antimono_right a (Finset.le_sup (f := w) (Finset.mem_filter.2 ⟨ha, le_rfl⟩))
      _ ≤ ε / s.card := (rel_le_graded_stable_part _ _).trans (downward_map a)
      _ ≤ ε := div_le_self hε.le hcard
  · calc rel ((s.filter (· ≤ a)).sup w) a ≤ ∑ c ∈ s.filter (· ≤ a), rel (w c) a := rel_sup_le_sum_modular_lattice_metric_2 _ _ _
      _ ≤ ∑ c ∈ s.filter (· ≤ a), ε / s.card := Finset.sum_le_sum fun c hc =>
          (rel_antimono_right _ (Finset.mem_filter.1 hc).2).trans ((rel_le_graded_stable_part _ _).trans (dist_comm_modular_lattice_metric_2 c _ ▸ downward_map c))
      _ ≤ ∑ _c ∈ s, ε / s.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hε'.le
      _ = ε := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

theorem finite_range_in_dense_set_is_dense {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, join_meet_val_diff a b < ε) :
    Dense {y : step_function_structure_entropy_decomposition_determinant L | (range y.step).Finite ∧ ∀ a, y.step a ∈ 𝒟} := by
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨y, R, hy, hR, hxy⟩ := finite_range_dense_approximation x (half_pos hε)
  have hpos : 0 < 16 * (R : ℝ) ^ 2 + 1 := by positivity
  have hη : 0 < (ε / 2) ^ 2 / (16 * (R : ℝ) ^ 2 + 1) := by positivity
  obtain ⟨f, mono, ftop, implies_variant, hf, of_target⟩ := monotone_approximation_into_dense_set top bot sup dense hy.toFinset
    (hy.mem_toFinset.2 ⟨-R, hR.low _ le_rfl⟩) hη
  let z : step_function_structure_entropy_decomposition_determinant L := of_fintype_sum _ (monotone_map_preserves_finite_range_step hy hR mono ftop implies_variant)
  have hz : bounded_support_step z R := ⟨fun a ha => (congrArg f (hR.low a ha)).trans ftop,
    fun a ha => (congrArg f (hR.high a ha)).trans implies_variant⟩
  have hyz : dist y z ≤ ε / 2 := by
    refine (lp_dist_bound_off_set R.coe_nonneg hR hz (fun a => (of_target _ (hy.mem_toFinset.2 ⟨a, rfl⟩)).1)
      fun a => (of_target _ (hy.mem_toFinset.2 ⟨a, rfl⟩)).2).trans (Real.sqrt_le_iff.2 ⟨(half_pos hε).le, ?_⟩)
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    nlinarith [sq_nonneg (ε / 2)]
  refine ⟨z, ?_, (hy.image f).subset (by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => hf _⟩
  rw [Metric.mem_ball, dist_comm]
  linarith [dist_triangle x y z]

theorem add_step_value_in_inf_sups_infs (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    (x ⊞₂ y).step c ∈ sInf '' 𝒫 (sSup '' 𝒫 image2 (· ⊓ ·) (range x.step) (range y.step)) := by
  refine ⟨(fun c' => ⨆ a, x.step a ⊓ y.step (c' - a)) '' Iio c, ?_, by rw [add_step, sInf_image]⟩
  rintro _ ⟨c', -, rfl⟩
  refine ⟨range fun a => x.step a ⊓ y.step (c' - a), ?_, rfl⟩
  rintro _ ⟨a, rfl⟩
  exact mem_image2_of_mem (mem_range_self _) (mem_range_self _)

theorem add_preserves_finite_range {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    (range (x ⊞₂ y).step).Finite :=
  ((((hx.image2 _ hy).powerset.image _).powerset).image _).subset (range_subset_iff.2 (add_step_value_in_inf_sups_infs x y))

theorem add_preserves_membership_in_closed_set {𝒟 : Set L} (sup : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (inf : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) (hx' : ∀ a, x.step a ∈ 𝒟) (hy' : ∀ a, y.step a ∈ 𝒟) (c : ℝ) :
    (x ⊞₂ y).step c ∈ 𝒟 := by
  have fin := hx.image2 (· ⊓ ·) hy
  have symmetric_approximation_existence : image2 (· ⊓ ·) (range x.step) (range y.step) ⊆ 𝒟 := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have := inf {x.step a, y.step b} (toFinite _) (insert_subset (hx' a) (singleton_subset_iff.2 (hy' b)))
    rwa [sInf_pair] at this
  obtain ⟨s, hs, e⟩ := add_step_value_in_inf_sups_infs x y c
  rw [← e]
  refine inf s ((fin.powerset.image _).subset hs) fun b hb => ?_
  obtain ⟨t, ht, rfl⟩ := hs hb
  exact sup t (fin.subset ht) (Subset.trans ht symmetric_approximation_existence)

end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant

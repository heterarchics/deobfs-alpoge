module

public import Proofs.joint_measure_shifts
public import Proofs.lattice_eval_orthogonal
public import Proofs.modular_lattice_metric_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

namespace valued_lattice
variable {L : Type*} [Lattice L] [valued_lattice L]

theorem rel_le_modular_lattice_metric (a b : L) : rel a b ≤ D1_lt_d a b := by
  have := val_monotone_modular_lattice_metric_4 (le_sup_left : a ≤ a ⊔ b)
  simp only [rel, D1_lt_d]; linarith

theorem rel_sup_le_sum_modular_lattice_metric_3 [OrderBot L] {J : Type*} (s : Finset J) (a : J → L) (c : L) :
    rel (s.sup a) c ≤ ∑ j ∈ s, rel (a j) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rel]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    exact (rel_join_left_subadditive_modular_lattice_metric_3 _ _ _).trans (by linarith)
end valued_lattice

namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L]

structure bounded_support_step (x : step_function_structure_entropy_decomposition_determinant L) (R : ℝ) : Prop where
  low : ∀ a ≤ -R, x.step a = ⊤
  high : ∀ a > R, x.step a = ⊥

theorem shift_preserves_orthogonal_pair_lattice_steps (x : step_function_structure_entropy_decomposition_determinant L) (R : ℝ≥0) : bounded_support_step (x.is_rat_trunc R) R := by
  refine ⟨fun a ha => by simp [restrict_step_eq_ite, ha], fun a ha => ?_⟩
  have h0 : (0 : ℝ) ≤ R := R.2
  simp [restrict_step_eq_ite, show ¬a ≤ -(R : ℝ) by linarith, show ¬a ≤ (R : ℝ) by linarith]

theorem step_eventually_periodic {x : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) (a : ℝ) :
    ∃ b < a, x.step b = x.step a := by
  obtain ⟨m, hm⟩ := (hx.subset (image_subset_range x.step (Iio a))).exists_minimal
    (nonempty_Iio.image _)
  obtain ⟨b₀, hb₀, rfl⟩ := hm.prop
  refine ⟨b₀, hb₀, le_antisymm ?_ (x.anti hb₀.le)⟩
  rw [x.left a]
  exact le_iInf₂ fun b hb => (le_total b b₀).elim (fun h => x.anti h)
    fun h => hm.le_of_le ⟨b, hb, rfl⟩ (x.anti h)

theorem integrability_of_step_weighted {s : ℝ → L} (anti : Antitone s) {R : ℝ} (low : ∀ a ≤ -R, s a = ⊤)
    (high : ∀ a > R, s a = ⊥) : IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a * (lift_sum_formula L - val (s a))) (Iio 0) := by
  have boolean_component_weight : Antitone fun a => val (s a) := fun a b h => val_monotone_modular_lattice_metric_4 (anti h)
  have hw : Monotone fun a => lift_sum_formula L - val (s a) := fun a b h => sub_le_sub_left (boolean_component_weight h) _
  constructor
  · have h1 : IntegrableOn (fun a => a * val (s a)) (Icc 0 |R|) :=
      ((boolean_component_weight.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id
        isCompact_Icc
    have h2 : IntegrableOn (fun a => a * val (s a)) (Ioi |R|) :=
      integrableOn_zero.congr_fun (fun a ha => by
        simp [high a ((le_abs_self R).trans_lt ha), valued_complete_lattice.val_bot]) measurableSet_Ioi
    exact (h1.union h2).mono_set fun a ha => (le_or_gt a |R|).imp (fun h => ⟨ha.le, h⟩) id
  · have h1 : IntegrableOn (fun a => a * (lift_sum_formula L - val (s a))) (Icc (-|R|) 0) :=
      ((hw.monotoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id
        isCompact_Icc
    have h2 : IntegrableOn (fun a => a * (lift_sum_formula L - val (s a))) (Iio (-|R|)) :=
      integrableOn_zero.congr_fun (fun a ha => by
        simp [low a (ha.le.trans (neg_le_neg (le_abs_self R))), lift_sum_formula]) measurableSet_Iio
    exact (h1.union h2).mono_set fun a ha => (le_or_gt (-|R|) a).imp (fun h => ⟨h, ha.le⟩) id

theorem monotone_map_preserves_orthogonal_pair_lattice_steps {x : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) {R : ℝ} (hR : bounded_support_step x R) {f : L → L}
    (hf : Monotone f) (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥) : step_function_props fun a => f (x.step a) := by
  have anti : Antitone fun a => f (x.step a) := hf.comp_antitone x.anti
  have low : ∀ a ≤ -R, f (x.step a) = ⊤ := fun a ha => by rw [hR.low a ha, top]
  have high : ∀ a > R, f (x.step a) = ⊥ := fun a ha => by rw [hR.high a ha, bot]
  obtain ⟨hp, hn⟩ := integrability_of_step_weighted anti low high
  refine ⟨anti, fun a => ?_, ?_, ?_, hp, hn⟩
  · obtain ⟨b, hb, e⟩ := step_eventually_periodic hx a
    exact le_antisymm (le_iInf₂ fun c hc => anti hc.le) ((iInf₂_le b hb).trans_eq (congrArg f e))
  · exact eq_top_iff.2 (le_iSup_of_le (-R) (low _ le_rfl).ge)
  · exact eq_bot_iff.2 (iInf_le_of_le (R + 1) (high _ (by linarith)).le)

theorem bound_by_indicator {x y : step_function_structure_entropy_decomposition_determinant L} {R ε : ℝ} (hx : bounded_support_step x R) (hy : bounded_support_step y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) {r : ℝ} (hr : 0 < r) :
    cross_rel x y r ≤ (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * ε) r := by
  unfold cross_rel
  by_cases norm_inv_two_real_le_one : r ≤ 2 * R
  · rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, norm_inv_two_real_le_one⟩)]
    have key : ∀ a, rel (x.step a) (y.step (a - r)) ≤ (Ioc (-R) R).indicator (fun _ => ε) a := by
      intro a
      by_cases ha : a ∈ Ioc (-R) R
      · rw [indicator_of_mem ha]
        exact (rel_antitone_right_submodule_relation_properties _ (y.anti (by linarith))).trans (h a)
      · rw [indicator_of_notMem ha]
        rcases not_and_or.1 ha with ha | ha
        · rw [hx.low a (not_lt.1 ha), hy.low (a - r) (by linarith [not_lt.1 ha])]; simp [rel]
        · rw [hx.high a (not_le.1 ha)]; simp [rel]
    calc ∫ a, rel (x.step a) (y.step (a - r)) ≤ ∫ a, (Ioc (-R) R).indicator (fun _ => ε) a :=
          integral_mono_of_nonneg (Eventually.of_forall fun a => rel_nonneg_modular_lattice_metric_3 _ _)
            ((continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
              measurableSet_Ioc) (Eventually.of_forall key)
      _ = 2 * R * ε := by
          rw [integral_indicator measurableSet_Ioc, setIntegral_const,
            Real.volume_real_Ioc_of_le (by linarith)]
          simp only [smul_eq_mul]; ring
  · rw [indicator_of_notMem (fun hm => norm_inv_two_real_le_one hm.2)]
    have : ∀ a, rel (x.step a) (y.step (a - r)) = 0 := by
      intro a
      rcases le_or_gt a R with ha | ha
      · rw [hy.low (a - r) (by linarith)]; simp [rel]
      · rw [hx.high a ha]; simp [rel]
    simp [this]

theorem nonneg_orthogonal_pair_lattice_steps_2 (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) : 0 ≤ cross_rel x y r :=
  integral_nonneg fun _ => rel_nonneg_modular_lattice_metric_3 _ _

theorem dist_bound_by_epsilon {x y : step_function_structure_entropy_decomposition_determinant L} {R ε : ℝ} (hR : 0 ≤ R) (hx : bounded_support_step x R) (hy : bounded_support_step y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) (h' : ∀ a, rel (y.step a) (x.step a) ≤ ε) :
    dist x y ≤ √(16 * R ^ 2 * ε) := by
  have hg : ∀ r ∈ Ioi (0 : ℝ),
      cross_rel x y r + cross_rel y x r ≤ (Ioc 0 (2 * R)).indicator (fun _ => 4 * R * ε) r := by
    intro r hr
    have h1 := bound_by_indicator hx hy h hr
    have h2 := bound_by_indicator hy hx h' hr
    simp only [indicator_apply] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> linarith
  have hI : ∫ r in Ioi (0 : ℝ), (cross_rel x y r + cross_rel y x r) ≤ 8 * R ^ 2 * ε := by
    calc ∫ r in Ioi (0 : ℝ), (cross_rel x y r + cross_rel y x r)
        ≤ ∫ r in Ioi (0 : ℝ), (Ioc 0 (2 * R)).indicator (fun _ => 4 * R * ε) r :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun r => add_nonneg (nonneg_orthogonal_pair_lattice_steps_2 _ _ _) (nonneg_orthogonal_pair_lattice_steps_2 _ _ _))
            ((continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
              measurableSet_Ioc).integrableOn
            ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hg))
      _ = 8 * R ^ 2 * ε := by
          rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
            setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]
          simp only [smul_eq_mul]; ring
  rw [dist_eq_integral_sqrt]
  exact Real.sqrt_le_sqrt (by linarith)

theorem shift_approximates_x (x : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun n : ℕ => dist x (x.is_rat_trunc n)) atTop (𝓝 0) :=
  (tendsto_iff_dist_tendsto_zero.1 ((scale_tendsto_identity x).comp tendsto_natCast_atTop_atTop)).congr
    fun _ => dist_comm _ _

theorem has_finite_step_range (x : step_function_structure_entropy_decomposition_determinant L) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) (R : ℝ≥0) :
    (range ((x.quantize_step δ θ hδ).is_rat_trunc R).step).Finite := by
  refine ((((Set.finite_Icc ⌈(-(R : ℝ) - θ) / δ⌉ ⌈((R : ℝ) - θ) / δ⌉).image
    fun k : ℤ => x.step (θ + δ * k)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [restrict_step_eq_ite, ceil_shift_step_eq]
  split_ifs with h1 h2
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ⟨_, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;>
      exact div_le_div_of_nonneg_right (by linarith) hδ.le
  · exact Or.inl rfl

theorem finite_step_dense_approximation (x : step_function_structure_entropy_decomposition_determinant L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : step_function_structure_entropy_decomposition_determinant L) (R : ℝ≥0), (range y.step).Finite ∧ bounded_support_step y R ∧ dist x y < ε := by
  obtain ⟨n, hn⟩ := ((shift_approximates_x x).eventually (gt_mem_nhds (half_pos hε))).exists
  have hm : 0 ≤ √(lift_sum_formula L) := Real.sqrt_nonneg _
  have hδ : 0 < ε / (2 * (√(lift_sum_formula L) + 1)) := by positivity
  refine ⟨(x.quantize_step _ 0 hδ).is_rat_trunc n, n, has_finite_step_range x 0 hδ n, shift_preserves_orthogonal_pair_lattice_steps _ _, ?_⟩
  have h1 := approx_point_within_delta (θ := 0) hδ x
  have h2 : dist (x.is_rat_trunc n) ((x.quantize_step _ 0 hδ).is_rat_trunc n) ≤ dist x (x.quantize_step _ 0 hδ) := by
    simpa using (clamp_operator_lipschitz (L := L) (n : ℝ≥0)).dist_le_mul x (x.quantize_step _ 0 hδ)
  have h3 : ε / (2 * (√(lift_sum_formula L) + 1)) * √(lift_sum_formula L) < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith [dist_triangle x (x.is_rat_trunc n) ((x.quantize_step _ 0 hδ).is_rat_trunc n)]

theorem dense_set_monotone_approximation {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
    (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, D1_lt_d a b < ε) (s : Finset L) (hs : ⊤ ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : L → L, Monotone f ∧ f ⊤ = ⊤ ∧ f ⊥ = ⊥ ∧ (∀ a, f a ∈ 𝒟) ∧
      ∀ a ∈ s, rel a (f a) ≤ ε ∧ rel (f a) a ≤ ε := by
  classical
  set η := ε / (s.card + 1) with eta_def_2
  have hη : 0 < η := by positivity
  have h_eta_witness : η ≤ ε := div_le_self hε.le (by linarith [(s.card.cast_nonneg : (0 : ℝ) ≤ s.card)])
  choose g hgd_2 hgd using fun a => dense a η hη
  let g' : L → L := fun t => if t = ⊥ then ⊥ else if t = ⊤ then ⊤ else g t
  have g_prime_bot : g' ⊥ = ⊥ := by simp [g']
  have h_g_maps_top : g' ⊤ = ⊤ := by by_cases h : (⊤ : L) = ⊥ <;> simp [g', h]
  have hg' : ∀ t, g' t ∈ 𝒟 ∧ D1_lt_d t (g' t) < η := by
    intro t; simp only [g']; split_ifs with h1 h2
    exacts [⟨bot, by simp [h1, D1_lt_d, hη]⟩, ⟨top, by simp [h2, D1_lt_d, hη]⟩, ⟨hgd_2 t, hgd t⟩]
  let f : L → L := fun a => (s.filter (· ≤ a)).sup g'
  have hmono : Monotone f := fun a b hab => Finset.sup_mono fun t ht => by
    simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.trans hab⟩
  have ftop : f ⊤ = ⊤ :=
    eq_top_iff.2 (h_g_maps_top.ge.trans (Finset.le_sup (Finset.mem_filter.2 ⟨hs, le_top⟩)))
  have implies_variant : f ⊥ = ⊥ := by
    refine (Finset.sup_eq_bot_iff _ _).2 fun t ht => ?_
    rw [le_bot_iff.1 (Finset.mem_filter.1 ht).2, g_prime_bot]
  refine ⟨f, hmono, ftop, implies_variant, fun a => Finset.sup_induction (p := (· ∈ 𝒟)) bot sup
    fun t _ => (hg' t).1, fun a ha => ⟨?_, ?_⟩⟩
  · calc rel a (f a) ≤ rel a (g' a) :=
          rel_antitone_right_submodule_relation_properties _ (Finset.le_sup (Finset.mem_filter.2 ⟨ha, le_rfl⟩))
      _ ≤ D1_lt_d a (g' a) := rel_le_modular_lattice_metric _ _
      _ ≤ ε := ((hg' a).2.trans_le h_eta_witness).le
  · calc rel (f a) a ≤ ∑ t ∈ s.filter (· ≤ a), rel (g' t) a := rel_sup_le_sum_modular_lattice_metric_3 _ _ _
      _ ≤ ∑ t ∈ s.filter (· ≤ a), η := Finset.sum_le_sum fun t ht =>
          ((rel_antitone_right_submodule_relation_properties _ (Finset.mem_filter.1 ht).2).trans (rel_le_modular_lattice_metric _ _)).trans
            (by rw [dist_comm_modular_lattice_metric_3]; exact (hg' t).2.le)
      _ ≤ (s.card + 1) * η := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_filter_le _ _).trans s.card.le_succ) hη.le
      _ = ε := by rw [eta_def_2, mul_div_assoc', mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero _)]

theorem finite_step_dense_sublattice_is_dense {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, D1_lt_d a b < ε) :
    Dense {y : step_function_structure_entropy_decomposition_determinant L | (range y.step).Finite ∧ ∀ a, y.step a ∈ 𝒟} := by
  classical
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨z, R, hz, h_coord_2, hxz⟩ := finite_step_dense_approximation x (half_pos hε)
  set ε' := ε ^ 2 / (128 * ((R : ℝ) ^ 2 + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have htop : ⊤ ∈ hz.toFinset := hz.mem_toFinset.2 ⟨-R, h_coord_2.low _ le_rfl⟩
  obtain ⟨f, hf, amf_construction, fb, h_bilinear_left, bilinear_form_sub_left⟩ := dense_set_monotone_approximation top bot sup dense hz.toFinset htop hε'0
  let y : step_function_structure_entropy_decomposition_determinant L := of_exists_and_bound _ (monotone_map_preserves_orthogonal_pair_lattice_steps hz h_coord_2 hf amf_construction fb)
  have hyR : bounded_support_step y R := ⟨fun a ha => (congrArg f (h_coord_2.low a ha)).trans amf_construction,
    fun a ha => (congrArg f (h_coord_2.high a ha)).trans fb⟩
  have Z_satisfies_relation : ∀ a, rel (z.step a) (y.step a) ≤ ε' ∧ rel (y.step a) (z.step a) ≤ ε' :=
    fun a => bilinear_form_sub_left _ (hz.mem_toFinset.2 ⟨a, rfl⟩)
  have hzy := dist_bound_by_epsilon R.2 h_coord_2 hyR (fun a => (Z_satisfies_relation a).1) (fun a => (Z_satisfies_relation a).2)
  have hs : √(16 * (R : ℝ) ^ 2 * ε') < ε / 2 := by
    rw [Real.sqrt_lt' (half_pos hε), hε', ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (R : ℝ)) (sq_nonneg ε), sq_pos_of_pos hε]
  refine ⟨y, ?_, ?_, fun a => h_bilinear_left _⟩
  · rw [Metric.mem_ball, dist_comm]
    linarith [dist_triangle x z y, hzy.trans_lt hs]
  · exact (hz.image f).subset (range_subset_iff.2 fun a => ⟨z.step a, ⟨a, rfl⟩, rfl⟩)

theorem step_of_addition_in_sInf_image (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    (x ⊞₂ y).step c ∈ sInf '' 𝒫 (sSup '' 𝒫 image2 (· ⊓ ·) (range x.step) (range y.step)) := by
  rw [add_step_in_D]
  refine ⟨(fun c' => ⨆ a, x.step a ⊓ y.step (c' - a)) '' Iio c, ?_, sInf_image⟩
  rintro _ ⟨c', -, rfl⟩
  refine ⟨range fun a => x.step a ⊓ y.step (c' - a), ?_, sSup_range⟩
  rintro _ ⟨a, rfl⟩
  exact mem_image2_of_mem (mem_range_self a) (mem_range_self _)

theorem step_range_finite_of_addition {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    (range (x ⊞₂ y).step).Finite :=
  (((hx.image2 _ hy).powerset.image _).powerset.image _).subset
    (range_subset_iff.2 (step_of_addition_in_sInf_image x y))

theorem step_of_addition_in_closed_set {𝒟 : Set L} (sup : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (inf : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) (hx' : ∀ a, x.step a ∈ 𝒟) (hy' : ∀ a, y.step a ∈ 𝒟) (c : ℝ) :
    (x ⊞₂ y).step c ∈ 𝒟 := by
  have hI : (image2 (· ⊓ ·) (range x.step) (range y.step)).Finite := hx.image2 _ hy
  have h_inf_subset : image2 (· ⊓ ·) (range x.step) (range y.step) ⊆ 𝒟 := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    simpa [sInf_pair] using inf {x.step a, y.step b} ((finite_singleton _).insert _)
      (by rintro _ (rfl | rfl); exacts [hx' a, hy' b])
  obtain ⟨T, hT, e⟩ := step_of_addition_in_sInf_image x y c
  rw [← e]
  refine inf T ((hI.powerset.image _).subset hT) fun t ht => ?_
  obtain ⟨S, hS, rfl⟩ := hT ht
  exact sup S (hI.subset hS) (hS.trans h_inf_subset)

end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant

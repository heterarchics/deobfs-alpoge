module

public import Proofs.pure_lattice_structure
public import Proofs.busemann_function_geodesic
public import Proofs.geodesic_dist_integral

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space step_function_structure_entropy_decomposition_determinant
namespace ring_like_structure_on_relation
namespace pure_filter_structure
variable {T : ring_like_structure_on_relation}

theorem rank_modularity {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) :
    T.tonorm_structure_entropy_decomposition_determinant.atom_2 (A ⊔ B) + T.tonorm_structure_entropy_decomposition_determinant.atom_2 (A ⊓ B) = T.tonorm_structure_entropy_decomposition_determinant.atom_2 A + T.tonorm_structure_entropy_decomposition_determinant.atom_2 B :=
  norm_structure_entropy_decomposition_determinant.rank_modular_eq (N := T.tonorm_structure_entropy_decomposition_determinant) ⟨A, hA⟩ ⟨B, hB⟩

theorem rank_lipschitz (F G : T.tonorm_structure_entropy_decomposition_determinant.X) : |T.tonorm_structure_entropy_decomposition_determinant.atom_2 F.pt.1 - T.tonorm_structure_entropy_decomposition_determinant.atom_2 G.pt.1| ≤ dist F G := by
  have h := (valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_2 F.pt G.pt).trans (chain_of_boxes.pt_bound_by_dist F G)
  rwa [rank_of_lattice_unit, Real.sqrt_one, one_mul] at h

theorem weighted_rank_lipschitz {S : T.Sub Unit} (hS : T.is_admissible_sub S) (F G : T.tonorm_structure_entropy_decomposition_determinant.X) :
    |T.limit_under_at_top_def S F.pt.1 - T.limit_under_at_top_def S G.pt.1| ≤ dist F G := by
  have h₁ := limit_lipschitz_bound_shift_lift_convexity hS F.pt.2 G.pt.2
  have h₂ := limit_lipschitz_bound_shift_lift_convexity hS G.pt.2 F.pt.2
  have h₃ := rel_bounded_by_dist F G
  have h₄ := rel_bounded_by_dist G F
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [dist_comm] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem weighted_rank_coincidence {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.limit_under_at_top_def T.o n = T.tonorm_structure_entropy_decomposition_determinant.atom_2 n := by
  simpa [sub_pow_unit_eq_id] using limit_of_full_space (ι := Unit) hn

theorem nonneg_threshold {φ : ℝ} (hφ : 0 ≤ φ) : T.bounded_height_number_field_conditions T.o φ :=
  ⟨T.pow_le_pow_of_le_exponent_algebraic_independence_heights_3 φ hφ _ zero_in_cone, (shift_zero_eq_id_shift_lift_convexity zero_in_cone).ge.trans (shift_antitone_in_t (neg_nonpos.2 hφ) zero_in_cone)⟩

theorem meet_negation_identity {S : T.Sub Unit} (hS : T.is_admissible_sub S) {φ M : ℝ} (h : φ ≤ M) :
    T.power_sum_product_bound (-M) S ⊓ T.power_sum_product_bound (-φ) T.o = T.power_sum_product_bound (-φ) S := by
  have pure := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [sub_pow_unit_eq_id] at pure
  rw [show -φ = -M + (M - φ) by ring, sum_le_exp_ge_two _ _ zero_in_cone, sum_le_exp_ge_two _ _ hS.1,
    ← shift_inf _ hS.1 (T.power_in_span _ _ zero_in_cone), pure]

private theorem rank_meet_formula {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.is_admissible_sub S) (hG : G ∈ T.L Unit) (hn : n ∈ T.L Unit)
    (hb : T.bounded_height_number_field_conditions n φ) (hM : φ ≤ M) (low : T.power_sum_product_bound (-φ) S ≤ G) (high : G ≤ T.power_sum_product_bound (-M) S ⊔ T.power_sum_product_bound φ T.o) :
    T.tonorm_structure_entropy_decomposition_determinant.atom_2 (n ⊓ G) = T.limit_under_at_top_def S n + (T.tonorm_structure_entropy_decomposition_determinant.atom_2 (G ⊓ T.power_sum_product_bound φ T.o) - T.tonorm_structure_entropy_decomposition_determinant.atom_2 (T.power_sum_product_bound φ T.o) +
      T.tonorm_structure_entropy_decomposition_determinant.atom_2 (T.power_sum_product_bound (-φ) S ⊔ T.power_sum_product_bound φ T.o) - φ * T.rank_in_subset S) := by
  have hE : T.power_sum_product_bound φ T.o ∈ T.L Unit := eval_of_le_member_in_le φ zero_in_level_set
  have hW : T.power_sum_product_bound (-φ) S ⊔ T.power_sum_product_bound φ T.o ∈ T.L Unit := by
    simpa only [sub_pow_unit_eq_id] using T.sup_power_mem φ _ (T.power_in_span (-φ) S hS.1)
  have meet : n ⊓ G ⊔ T.power_sum_product_bound φ T.o = n ⊓ (T.power_sum_product_bound (-φ) S ⊔ T.power_sum_product_bound φ T.o) := by
    rw [inf_sup_assoc_of_le _ hb.1]
    refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left n (sup_le_sup_right low _))
    calc n ⊓ (G ⊔ T.power_sum_product_bound φ T.o) ≤ T.power_sum_product_bound (-φ) T.o ⊓ (T.power_sum_product_bound (-M) S ⊔ T.power_sum_product_bound φ T.o) :=
          inf_le_inf hb.2 (sup_le high le_sup_right)
      _ = T.power_sum_product_bound (-φ) S ⊔ T.power_sum_product_bound φ T.o := by
          rw [← inf_sup_assoc_of_le _ (hb.1.trans hb.2), inf_comm, meet_negation_identity hS hM]
  have h₁ := rank_modularity ((T.L Unit).inf_mem hn hG) hE
  have h₂ := rank_modularity hn hW
  have h₃ := (eval_sup_inf_decomposition hS hn φ).2
  rw [← limit_equals_eval_when_contained hS hn hb.2, sub_pow_unit_eq_id] at h₃
  rw [meet, inf_right_comm, inf_eq_right.2 hb.1, inf_comm _ G] at h₁
  rw [← sup_assoc, sup_right_comm, sup_eq_left.2 hb.1] at h₂
  linarith

variable {𝔏 : Type} [valued_complete_lattice 𝔏] {P : T.pure_filter_structure 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem integral_as_lub.height_difference_symmetric_step (h : P.integral_as_lub s G) (hs : step_function_structure_orthogonal_pair_lattice_steps s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.bounded_height_number_field_conditions n φ) (e : s (-φ) = s φ) :
    T.tonorm_structure_entropy_decomposition_determinant.atom_2 (n ⊓ G) - T.tonorm_structure_entropy_decomposition_determinant.atom_2 (T.o ⊓ G) = T.limit_under_at_top_def (P.d_minus (s φ)) n := by
  obtain ⟨R, hR, -, top⟩ := hs.exists_extend_R
  have high : G ≤ T.power_sum_product_bound (-(R + φ)) (P.d_minus (s φ)) ⊔ T.power_sum_product_bound φ T.o := h.le_of_log_le_log fun β => by
    rcases le_total β (-φ) with h₁ | h₁
    · exact (((shift_le_iff _ (P.step_mem_chain _) zero_in_cone).2 (P.indicator_le_top _)).trans
        (shift_antitone_in_t (by linarith) zero_in_cone)).trans le_sup_right
    rcases le_total β R with h₂ | h₂
    · exact (((shift_le_iff _ (P.step_mem_chain _) (P.step_mem_chain _)).2 (P.d_minus.monotone (e ▸ hs.anti h₁))).trans
        (shift_antitone_in_t (by linarith) (P.step_mem_chain _))).trans le_sup_left
    · rw [top β h₂, P.lattice_map_bot_is_bot, shift_bot_x]
      exact bot_le
  have hM : φ ≤ R + φ := le_add_of_nonneg_left hR
  rw [rank_meet_formula (P.pure _) (h.app_mem_L hs) hn hb hM (h.le φ) high,
    rank_meet_formula (P.pure _) (h.app_mem_L hs) zero_in_level_set (nonneg_threshold hφ) hM (h.le φ) high, limit_of_origin_is_zero (P.pure _)]
  ring

variable (P) in
def step_integral_kernel (y : step_function_structure_entropy_decomposition_determinant 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.limit_under_at_top_def (P.d_minus (y.step β)) n - if β < 0 then T.tonorm_structure_entropy_decomposition_determinant.atom_2 n else 0

theorem step_integral_kernel_vanishes {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.step_integral_kernel y n β = 0 := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [step_integral_kernel, h₂, P.colon_top_eq_top, weighted_rank_coincidence hn, ite_eq_left h₁, sub_self]
  · rw [step_integral_kernel, h₂, P.lattice_map_bot_is_bot, limit_of_bottom_is_zero hn, ite_eq_right h₁.not_gt, sub_self]

private def step_character_difference (F : T.tonorm_structure_entropy_decomposition_determinant.X) (n : T.Sub Unit) (ξ : ℝ≥0) (a : ℝ) : ℝ :=
  T.tonorm_structure_entropy_decomposition_determinant.atom_2 (n ⊓ T.power_sum_product_bound (ξ * a) F.pt.1) - T.tonorm_structure_entropy_decomposition_determinant.atom_2 (T.o ⊓ T.power_sum_product_bound (ξ * a) F.pt.1) -
    if a < 0 then T.tonorm_structure_entropy_decomposition_determinant.atom_2 n else 0

private theorem scaled_distance_as_integral (F H : T.tonorm_structure_entropy_decomposition_determinant.X) {ξ : ℝ≥0} (hξ : 0 < ξ) :
    (dist chain_of_boxes.o F ^ 2 - dist H F ^ 2) / (2 * ξ) = ∫ a, step_character_difference F H.pt.1 ξ a := by
  have neg_varpi_le_xi : (0 : ℝ) < ξ := hξ
  have comp := Measure.integral_comp_mul_left (fun β => val (H.pt ⊓ shifted_valued_lattice.shift β F.pt) -
    val ((chain_of_boxes.o : T.tonorm_structure_entropy_decomposition_determinant.X).pt ⊓ shifted_valued_lattice.shift β F.pt) -
      if 0 < β then val H.pt - val (chain_of_boxes.o : T.tonorm_structure_entropy_decomposition_determinant.X).pt else 0) (-ξ)
  rw [← chain_of_boxes.dist_squared_difference_integral, inv_neg, abs_neg, abs_of_pos (inv_pos.2 neg_varpi_le_xi), smul_eq_mul] at comp
  rw [dist_comm _ F, dist_comm _ F, ← div_div, div_eq_inv_mul, ← comp]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have sign : 0 < -(ξ : ℝ) * a ↔ a < 0 := by
    rw [neg_mul, neg_pos]
    exact ⟨fun h => neg_of_mul_neg_right h neg_varpi_le_xi.le, mul_neg_of_pos_of_neg neg_varpi_le_xi⟩
  have base : val (chain_of_boxes.o : T.tonorm_structure_entropy_decomposition_determinant.X).pt = 0 := shifted_valued_lattice.valuation_upper_bound_weighted_sum_evaluation
  have shift : T.power_sum_product_bound (ξ * a) F.pt.1 = (shifted_valued_lattice.shift (-ξ * a) F.pt).1 := by rw [shift_inverse_relation, neg_mul, neg_neg]
  simp only [step_character_difference, sign, base, sub_zero, shift, ← point_projection_of_identity]
  rfl

private theorem scaled_height_kernel_measurable (F : T.tonorm_structure_entropy_decomposition_determinant.X) (hn : n ∈ T.L Unit) (ξ : ℝ≥0) :
    Measurable (step_character_difference F n ξ) := by
  have anti : ∀ m ∈ T.L Unit, Antitone fun a : ℝ => T.tonorm_structure_entropy_decomposition_determinant.atom_2 (m ⊓ T.power_sum_product_bound (ξ * a) F.pt.1) := fun m hm a b h =>
    monotonicity_of_indexed_map ((T.L Unit).inf_mem hm (eval_of_le_member_in_le _ F.pt.2)) ((T.L Unit).inf_mem hm (eval_of_le_member_in_le _ F.pt.2))
      (inf_le_inf_left m (shift_antitone_in_t (mul_le_mul_of_nonneg_left h ξ.coe_nonneg) (T.pointwise_bound _ F.pt.2)))
  exact ((anti n hn).measurable.sub (anti _ zero_in_level_set).measurable).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem scaled_height_kernel_bounded (F H : T.tonorm_structure_entropy_decomposition_determinant.X) (ξ : ℝ≥0) (a : ℝ) :
    |step_character_difference F H.pt.1 ξ a| ≤ 2 * dist H chain_of_boxes.o := by
  have h₁ := (valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_2 _ _).trans ((valued_lattice.dist_inf_le_dist H.pt (chain_of_boxes.o : T.tonorm_structure_entropy_decomposition_determinant.X).pt
    ⟨_, eval_of_le_member_in_le (ξ * a) F.pt.2⟩).trans (chain_of_boxes.pt_bound_by_dist H chain_of_boxes.o))
  have h₂ := rank_lipschitz H chain_of_boxes.o
  rw [rank_of_lattice_unit, Real.sqrt_one, one_mul] at h₁
  rw [show T.tonorm_structure_entropy_decomposition_determinant.atom_2 (chain_of_boxes.o : T.tonorm_structure_entropy_decomposition_determinant.X).pt.1 = 0 from T.tonorm_structure_entropy_decomposition_determinant.rank_of_zero_is_zero Unit, sub_zero] at h₂
  have h₃ : |if a < 0 then T.tonorm_structure_entropy_decomposition_determinant.atom_2 H.pt.1 else 0| ≤ dist H chain_of_boxes.o := by
    split_ifs
    exacts [h₂, by simp]
  rw [step_character_difference, ← point_projection_of_identity, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₃)

variable {y : step_function_structure_entropy_decomposition_determinant 𝔏} {F : T.tonorm_structure_entropy_decomposition_determinant.X} {ξ : ℝ≥0} {φ : ℝ}

private theorem scaled_kernel_equals_step_kernel (hy : (range y.step).Finite) (h : P.integral_as_lub (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    (hn : n ∈ T.L Unit) (hφ : 0 ≤ φ) (hb : T.bounded_height_number_field_conditions n φ) {a : ℝ} (e₁ : y.step (a - φ / ξ) = y.step a)
    (e₂ : y.step (a + φ / ξ) = y.step a) : step_character_difference F n ξ a = P.step_integral_kernel y n a := by
  have neg_varpi_le_xi : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ.ne'
  have hs := finite_range_implies_step_function (scalar_mult_preserves_finite_range hy ξ)
  have step : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [smul_step_eq_step_div hξ.ne']
    congr 1
    field_simp
    ring
  have := (h.power_sum_product_bound hs (-(ξ * a))).height_difference_symmetric_step (hs.sub_2 _) hn hφ hb (by rw [step, step, e₂, neg_div, ← sub_eq_add_neg, e₁])
  rw [neg_neg, step, e₂] at this
  rw [step_character_difference, this, step_integral_kernel]

variable {γ : ℝ≥0 → T.tonorm_structure_entropy_decomposition_determinant.X} {c : ℝ}

private theorem height_as_integral_of_step_kernel (hy : (range y.step).Finite) (h : ∀ ξ, P.integral_as_lub (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = chain_of_boxes.o) (H : T.tonorm_structure_entropy_decomposition_determinant.X) (hφ : 0 ≤ φ) (hb : T.bounded_height_number_field_conditions H.pt.1 φ) :
    eval_right_branch γ H = ∫ β, P.step_integral_kernel y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (finite_range_implies_step_function hy).exists_extend_R
  have small : Tendsto (fun ξ : ℝ≥0 => φ / ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine busemann_limit_equals_value (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ => step_character_difference (γ ξ) H.pt.1 ξ) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H chain_of_boxes.o)
    (.of_forall fun ξ => (scaled_height_kernel_measurable _ H.pt.2 ξ).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    rw [bregman_divergence_proxy, h₀, scaled_distance_as_integral _ _ hξ]
  · filter_upwards [eventually_ge_atTop 1] with ξ hξ
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha]
      exact scaled_height_kernel_bounded _ _ _ _
    have h₁ : φ / ξ ≤ φ := div_le_self hφ hξ
    have h₂ : 0 ≤ φ / ξ := by positivity
    rw [indicator_of_notMem ha, norm_le_zero_iff]
    rcases not_and_or.1 ha with ha | ha <;> rw [not_le] at ha
    · rw [scaled_kernel_equals_step_kernel hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [low, low] <;> linarith)
        (by rw [low, low] <;> linarith), step_integral_kernel_vanishes H.pt.2 (.inl ⟨by linarith, low a (by linarith)⟩)]
    · rw [scaled_kernel_equals_step_kernel hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [high, high] <;> linarith)
        (by rw [high, high] <;> linarith), step_integral_kernel_vanishes H.pt.2 (.inr ⟨by linarith, high a (by linarith)⟩)]
  · filter_upwards [finite_range_implies_locally_constant_orthogonal_pair_lattice_steps_2 hy] with a ha
    have l₁ : Tendsto (fun ξ : ℝ≥0 => a - φ / ξ) atTop (𝓝 a) := by simpa using small.const_sub a
    have l₂ : Tendsto (fun ξ : ℝ≥0 => a + φ / ξ) atTop (𝓝 a) := by simpa using small.const_add a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with ξ e₁ e₂ hξ
    exact (scaled_kernel_equals_step_kernel hy (h ξ) hξ H.pt.2 hφ hb e₁ e₂).symm

theorem step_kernel_integrable (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.step_integral_kernel y n) := by
  have int := step_function_integrable_orthogonal_pair_lattice_steps_2 hy (fun S => T.limit_under_at_top_def (P.d_minus S) n - val S * T.tonorm_structure_entropy_decomposition_determinant.atom_2 n)
    (by rw [P.lattice_map_bot_is_bot, limit_of_bottom_is_zero hn, valued_complete_lattice.val_bot, zero_mul, sub_self])
    (by rw [P.colon_top_eq_top, weighted_rank_coincidence hn, ← top_val, P.sub_unit_has_trivial_valuation, one_mul, sub_self])
  refine (int.add ((finite_range_implies_step_function hy).step_function_kernel_integrable.mul_const (T.tonorm_structure_entropy_decomposition_determinant.atom_2 n))).congr (.of_forall fun β => ?_)
  simp only [Pi.add_apply, tag_of, step_integral_kernel, P.sub_unit_has_trivial_valuation]
  split_ifs <;> ring

private theorem step_kernel_integral_continuous (hy : (range y.step).Finite) :
    Continuous fun H : T.tonorm_structure_entropy_decomposition_determinant.X => ∫ β, P.step_integral_kernel y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (finite_range_implies_step_function hy).exists_extend_R
  refine (LipschitzWith.of_dist_le' (K := 2 * R * 2) fun H H' => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (step_kernel_integrable hy H.pt.2) (step_kernel_integrable hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · have h₁ := abs_le.1 (weighted_rank_lipschitz (P.pure (y.step β)) H H')
      have h₂ := abs_le.1 (rank_lipschitz H H')
      rw [indicator_of_mem hβ, step_integral_kernel, step_integral_kernel, Real.norm_eq_abs, abs_le]
      split_ifs <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, dist_nonneg (x := H) (y := H')]
    · have off : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥ := by
        rcases not_and_or.1 hβ with h | h <;> rw [not_le] at h
        exacts [.inl ⟨by linarith, low β h.le⟩, .inr ⟨by linarith, high β h.le⟩]
      rw [indicator_of_notMem hβ, step_integral_kernel_vanishes H.pt.2 off, step_integral_kernel_vanishes H'.pt.2 off, sub_self, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring

theorem height_as_integral_general (hy : (range y.step).Finite) (h : ∀ ξ, P.integral_as_lub (ξ • y).step (γ ξ).pt.1)
    (upper_set : lipschitz_path γ c) (h₀ : γ 0 = chain_of_boxes.o) (H : T.tonorm_structure_entropy_decomposition_determinant.X) : eval_right_branch γ H = ∫ β, P.step_integral_kernel y H.pt.1 β := by
  obtain ⟨tr, e, lim, -⟩ := functional_approximation_by_compact_support H
  refine tendsto_nhds_unique ((upper_set.continuous_of_path.tendsto H).comp lim)
    ((((step_kernel_integral_continuous hy).tendsto H).comp lim).congr fun φ => ?_)
  have hb := nonneg_threshold (T := T) (Nat.cast_nonneg φ)
  refine (height_as_integral_of_step_kernel hy h h₀ (tr φ) (Nat.cast_nonneg φ) ?_).symm
  rw [e]
  exact ⟨le_sup_right, sup_le inf_le_right (hb.1.trans hb.2)⟩

end pure_filter_structure
end ring_like_structure_on_relation
end entropy_decomposition_determinant

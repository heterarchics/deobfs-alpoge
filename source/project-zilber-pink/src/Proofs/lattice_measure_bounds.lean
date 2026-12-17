module
public import Proofs.pure_filter_lattice_rank
public import Proofs.busemann_geodesic_convexity
public import Proofs.lattice_shift_integral

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space step_function_structure_entropy_decomposition_determinant
namespace ring_like_structure_on_relation
namespace pure_filter_structure
variable {T : ring_like_structure_on_relation}

theorem modular_function_on_lattice {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) :
    T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (A ⊔ B) + T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (A ⊓ B) = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 A + T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 B :=
  T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.height_modular_law ⟨A, hA⟩ ⟨B, hB⟩

theorem rank_lipschitz (F G : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : |T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 F.pt.1 - T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 G.pt.1| ≤ dist F G := by
  have h := (valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_3 F.pt G.pt).trans (chain_of_boxes.map_contracting F G)
  rwa [unit_lattice_rank_one, Real.sqrt_one, one_mul] at h

theorem lipschitz_bound_on_points {S : T.Sub Unit} (hS : T.is_admissible_sub S) (F G : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    |T.limit_under_at_top_def S F.pt.1 - T.limit_under_at_top_def S G.pt.1| ≤ dist F G := by
  have h₁ := T.height_difference_bounded_by_relation hS F.pt.2 G.pt.2
  have h₂ := T.height_difference_bounded_by_relation hS G.pt.2 F.pt.2
  have d₁ := T.relation_bounded_by_distance F G
  have d₂ := T.relation_bounded_by_distance G F
  rw [dist_comm] at d₂
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem equals_on_l_elements {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.limit_under_at_top_def T.o n = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n := by
  simpa [sub_pow_unit_eq_id] using T.height_of_full_pow (ι := Unit) hn

theorem nonneg_phi_implies_bound {φ : ℝ} (hφ : 0 ≤ φ) : T.main_estimates_and_descent T.o φ := by
  refine ⟨T.infl_bound_via φ hφ _ zero_in_cone, ?_⟩
  have h := T.infl_bound_via φ hφ _ (T.power_in_span (-φ) _ zero_in_cone)
  have e := shift_neg_left_inv (T := T) zero_in_cone (-φ)
  rw [neg_neg] at e
  rwa [e] at h

theorem inf_absorption {S : T.Sub Unit} (hS : T.is_admissible_sub S) {φ M : ℝ} (h : φ ≤ M) :
    T.nat_poly_bound_growth_bound_predicates (-M) S ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) T.o = T.nat_poly_bound_growth_bound_predicates (-φ) S := by
  have e := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [sub_pow_unit_eq_id] at e
  have e' := congrArg (T.nat_poly_bound_growth_bound_predicates (-M)) e
  rwa [inf_shift_lift_convexity _ hS.1 (T.power_in_span _ _ zero_in_cone), ← add_apply_2 _ _ zero_in_cone, ← add_apply_2 _ _ hS.1,
    show -M + (M - φ) = -φ by ring] at e'

private theorem measure_decomposition_bound_integral_lattice_and_step_function {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.is_admissible_sub S) (hG : G ∈ T.L Unit)
    (hn : n ∈ T.L Unit) (hb : T.main_estimates_and_descent n φ) (hM : φ ≤ M) (low : T.nat_poly_bound_growth_bound_predicates (-φ) S ≤ G)
    (high : G ≤ T.nat_poly_bound_growth_bound_predicates (-M) S ⊔ T.nat_poly_bound_growth_bound_predicates φ T.o) :
    T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (n ⊓ G) = T.limit_under_at_top_def S n + (T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (T.nat_poly_bound_growth_bound_predicates (-φ) S ⊔ G ⊓ T.nat_poly_bound_growth_bound_predicates φ T.o) - φ * T.rank_in_subset S) := by
  obtain ⟨hL, hidx⟩ := T.meet_join_decomposition_shift_lift_convexity hS hn φ
  have hb' := T.limit_equals_meet_under_bound hS hn hb.2
  rw [sub_pow_unit_eq_id] at hL hidx hb'
  have hD : n ⊓ T.nat_poly_bound_growth_bound_predicates (-M) S ≤ T.nat_poly_bound_growth_bound_predicates (-φ) S :=
    (inf_le_inf_right _ hb.2).trans (by rw [inf_comm, inf_absorption hS hM])
  have key : (n ⊔ T.nat_poly_bound_growth_bound_predicates (-φ) S) ⊓ G = T.nat_poly_bound_growth_bound_predicates (-φ) S ⊔ G ⊓ T.nat_poly_bound_growth_bound_predicates φ T.o := by
    refine le_antisymm ?_ (sup_le (le_inf le_sup_right low)
      (le_inf (inf_le_right.trans (hb.1.trans le_sup_left)) inf_le_left))
    rw [sup_comm, sup_inf_assoc_of_le n low]
    refine sup_le le_sup_left ?_
    have h₁ : n ⊓ G ≤ T.nat_poly_bound_growth_bound_predicates (-φ) S ⊔ T.nat_poly_bound_growth_bound_predicates φ T.o :=
      (inf_le_inf_left n high).trans (by rw [← inf_sup_assoc_of_le _ hb.1]; exact sup_le_sup_right hD _)
    calc n ⊓ G ≤ (T.nat_poly_bound_growth_bound_predicates (-φ) S ⊔ T.nat_poly_bound_growth_bound_predicates φ T.o) ⊓ G := le_inf h₁ inf_le_right
      _ = T.nat_poly_bound_growth_bound_predicates (-φ) S ⊔ G ⊓ T.nat_poly_bound_growth_bound_predicates φ T.o := by rw [sup_inf_assoc_of_le _ low, inf_comm]
  have m₁ := modular_function_on_lattice hn hG
  have m₂ := modular_function_on_lattice hL hG
  rw [key, sup_assoc, sup_eq_right.2 low] at m₂
  rw [hb', hidx]
  linarith

variable {𝔏 : Type} [valued_complete_lattice 𝔏] {P : T.pure_filter_structure 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem integral_as_lub.symmetric_measure_difference (h : P.integral_as_lub s G) (hs : step_function_structure_orthogonal_pair_lattice_steps s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.main_estimates_and_descent n φ) (e : s (-φ) = s φ) :
    T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (n ⊓ G) - T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (T.o ⊓ G) = T.limit_under_at_top_def (P.conjugate_tau (s φ)) n := by
  obtain ⟨R, hR, -, hi⟩ := hs.extend_rank_function
  have hS := P.pure (s φ)
  have up : G ≤ T.nat_poly_bound_growth_bound_predicates (-(φ + R)) (P.conjugate_tau (s φ)) ⊔ T.nat_poly_bound_growth_bound_predicates φ T.o := h.integral_lub_minimal fun β => by
    by_cases hβ : β < -φ
    · refine le_sup_of_le_right (((strict_mono_iff _ (P.box_limit _) zero_in_cone).2 (P.b_image_le_T_o _)).trans ?_)
      exact antitone_in_time (by linarith) zero_in_cone
    have le : P.conjugate_tau (s β) ≤ P.conjugate_tau (s φ) := P.conjugate_tau.monotone (e ▸ hs.anti (not_lt.1 hβ))
    by_cases hβ' : β ≤ φ + R
    · exact le_sup_of_le_left (((strict_mono_iff _ (P.box_limit _) hS.1).2 le).trans (antitone_in_time (by linarith) hS.1))
    · rw [hi β (by linarith), P.lattice_map_bot_is_bot, shift_preserves_bot]
      exact bot_le
  have e₁ := measure_decomposition_bound_integral_lattice_and_step_function hS (h.step_function_in_lower_set hs) hn hb (by linarith) (h.le φ) up
  have e₂ := measure_decomposition_bound_integral_lattice_and_step_function hS (h.step_function_in_lower_set hs) zero_in_level_set (nonneg_phi_implies_bound hφ) (by linarith) (h.le φ) up
  rw [T.height_of_zero_is_zero_shift_lift_convexity hS] at e₂
  linarith

variable (P) in
def step_integral_kernel (y : step_function_structure_entropy_decomposition_determinant 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.limit_under_at_top_def (P.conjugate_tau (y.step β)) n - if β < 0 then T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n else 0

theorem step_extremal_vanishing {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.step_integral_kernel y n β = 0 := by
  rcases h with ⟨hβ, e⟩ | ⟨hβ, e⟩
  · rw [step_integral_kernel, e, P.matrix_sub_top_eq_pow, equals_on_l_elements hn, ite_eq_left hβ, sub_self]
  · rw [step_integral_kernel, e, P.lattice_map_bot_is_bot, T.height_of_bot_is_zero hn, ite_eq_right (not_lt.2 hβ), sub_self]

variable {y : step_function_structure_entropy_decomposition_determinant 𝔏} {F : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} {ξ : ℝ≥0} {φ : ℝ}

variable {γ : ℝ≥0 → T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} {c : ℝ}

private theorem step_composition_measurable_integral_lattice_and_step_function (hy : (range y.step).Finite) (g : 𝔏 → ℝ) : Measurable fun β => g (y.step β) := by
  have e : (fun β => g (y.step β)) = fun β => ∑ v ∈ hy.toFinset, (y.step ⁻¹' {v}).indicator (fun _ => g v) β := by
    funext β
    rw [Finset.sum_eq_single (y.step β) (fun v _ boolean_component_weight => indicator_of_notMem (fun h => boolean_component_weight h.symm) _)
      (fun h => absurd (hy.mem_toFinset.2 (mem_range_self β)) h),
      indicator_of_mem (show β ∈ y.step ⁻¹' {y.step β} from rfl)]
  rw [e]
  refine Finset.measurable_sum _ fun v _ => measurable_const.indicator (Set.OrdConnected.measurableSet ⟨?_⟩)
  intro a (ha : y.step a = v) b (hb : y.step b = v) c hc
  exact le_antisymm ((y.anti hc.1).trans_eq ha) (hb.symm.trans_le (y.anti hc.2))

theorem step_function_integrable_integral_lattice_and_step_function (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.step_integral_kernel y n) := by
  obtain ⟨R, hR, lo, hi⟩ := (finite_range_step_implies hy).extend_rank_function
  have measurable_coe_x : Measurable (P.step_integral_kernel y n) := (step_composition_measurable_integral_lattice_and_step_function hy fun v => T.limit_under_at_top_def (P.conjugate_tau v) n).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ β, ‖P.step_integral_kernel y n β‖ ≤ ∑ v ∈ hy.toFinset, |T.limit_under_at_top_def (P.conjugate_tau v) n| + |T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n| := fun β => by
    have h₁ := Finset.single_le_sum (f := fun v => |T.limit_under_at_top_def (P.conjugate_tau v) n|) (fun _ _ => abs_nonneg _)
      (hy.mem_toFinset.2 (mem_range_self β))
    have h₂ : |(if β < 0 then T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n else 0)| ≤ |T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n| := by
      split_ifs <;> simp
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  refine (Measure.integrableOn_of_bounded (s := Icc (-R) R) measure_Icc_lt_top.ne measurable_coe_x.aestronglyMeasurable
    (Eventually.of_forall extract_witness_from_existential_bounded_field_degree_framework)).integrable_of_forall_notMem_eq_zero fun β hβ => ?_
  rcases not_and_or.1 hβ with h | h
  · exact step_extremal_vanishing hn (.inl ⟨by linarith, lo β (by linarith)⟩)
  · exact step_extremal_vanishing hn (.inr ⟨by linarith, hi β (by linarith)⟩)

private def indicator_vec (F H : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (β : ℝ) : ℝ :=
  val (H.pt ⊓ shifted_valued_lattice.shift β F.pt) - val ((chain_of_boxes.o : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X).pt ⊓ shifted_valued_lattice.shift β F.pt) -
    if 0 < β then val H.pt - val (chain_of_boxes.o : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X).pt else 0

private theorem shifted_val_difference_measurable (F H : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : Measurable (indicator_vec F H) := by
  have m : ∀ A : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, Measurable fun β => val (A.pt ⊓ shifted_valued_lattice.shift β F.pt) := fun A =>
    (show Monotone fun β => val (A.pt ⊓ shifted_valued_lattice.shift β F.pt) from
      fun a b h => valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_inf_left _ (F.filter_point_shift_monotone h))).measurable
  exact ((m H).sub (m _)).sub (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private theorem shifted_val_difference_bound (F H : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (β : ℝ) : |indicator_vec F H β| ≤ 2 * dist H chain_of_boxes.o := by
  have d := chain_of_boxes.map_contracting H chain_of_boxes.o
  rw [unit_lattice_rank_one, Real.sqrt_one, one_mul] at d
  have a₁ := abs_le.1 (((valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_3 _ _).trans (valued_lattice.dist_inf_le _ _ _)).trans d :
    |val (H.pt ⊓ shifted_valued_lattice.shift β F.pt) - val ((chain_of_boxes.o : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X).pt ⊓ shifted_valued_lattice.shift β F.pt)| ≤ _)
  have a₂ := abs_le.1 ((valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_3 H.pt (chain_of_boxes.o : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X).pt).trans d)
  rw [indicator_vec]
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem integral_representation_of_shifted_val (h₀ : γ 0 = chain_of_boxes.o) (H : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) {t : ℝ≥0} (ht : 0 < t) :
    katet_metric_space.busemann_approx γ H t = ∫ a, indicator_vec (γ t) H (-t * a) := by
  have e : (dist (γ t) chain_of_boxes.o ^ 2 - dist (γ t) H ^ 2) / 2 = ∫ β, indicator_vec (γ t) H β :=
    chain_of_boxes.dist_squared_difference_integral_formula (γ t) H chain_of_boxes.o
  have ht' : (0 : ℝ) < t := ht
  rw [Measure.integral_comp_mul_left (indicator_vec (γ t) H), ← e, katet_metric_space.busemann_approx, h₀, dist_comm chain_of_boxes.o, dist_comm H,
    smul_eq_mul, abs_inv, abs_neg, abs_of_pos ht']
  field_simp

private theorem val_inf_shift_identity (A F : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (r : ℝ) :
    val (A.pt ⊓ shifted_valued_lattice.shift r F.pt) = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (A.pt.1 ⊓ T.nat_poly_bound_growth_bound_predicates (-r) F.pt.1) := by
  rw [← shift_inverse_relation]
  rfl

private theorem step_periodicity_identity (hy : (range y.step).Finite) (h : P.integral_as_lub (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    {H : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hφ : 0 ≤ φ) (hb : T.main_estimates_and_descent H.pt.1 φ) {a : ℝ}
    (e₁ : y.step (a - φ / ξ) = y.step a) (e₂ : y.step (a + φ / ξ) = y.step a) :
    indicator_vec F H (-ξ * a) = P.step_integral_kernel y H.pt.1 a := by
  have hs : step_function_structure_orthogonal_pair_lattice_steps (ξ • y).step := finite_range_step_implies (finite_range_preserved_under_smul hy ξ)
  have neg_varpi_le_xi : (0 : ℝ) < ξ := hξ
  have st : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [smul_step_eq_apply hξ.ne' y]
    congr 1
    field_simp
    ring
  have key := (h.nat_poly_bound_growth_bound_predicates hs (-(ξ * a))).symmetric_measure_difference (hs.sub_2 _) H.pt.2 hφ hb
    (by rw [st, st, neg_div, ← sub_eq_add_neg, e₁, e₂])
  rw [st, e₂, neg_neg] at key
  have boolean_component_weight : val (chain_of_boxes.o : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X).pt = 0 := shifted_valued_lattice.val_bound_with_log_card
  rw [indicator_vec, step_integral_kernel, val_inf_shift_identity, val_inf_shift_identity, point_projection_of_identity, boolean_component_weight, neg_mul, neg_neg, ← key, sub_zero]
  congr 1
  exact if_congr ⟨fun h => by nlinarith, fun h => by nlinarith⟩ rfl rfl

private theorem integral_representation_under_periodicity (hy : (range y.step).Finite) (h : ∀ ξ, P.integral_as_lub (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = chain_of_boxes.o) (H : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (hφ : 0 ≤ φ) (hb : T.main_estimates_and_descent H.pt.1 φ) :
    eval_right_branch γ H = ∫ β, P.step_integral_kernel y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi⟩ := (finite_range_step_implies hy).extend_rank_function
  refine katet_metric_space.busemann_limit_eq (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun t : ℝ≥0 => fun a => indicator_vec (γ t) H (-t * a)) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H chain_of_boxes.o)
    (.of_forall fun t => ((shifted_val_difference_measurable (γ t) H).comp (measurable_id.const_mul (-(t : ℝ)))).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (integral_representation_of_shifted_val h₀ H ht).symm
  · filter_upwards [eventually_ge_atTop 1] with t ht
    refine .of_forall fun a => ?_
    have small : φ / t ≤ φ := div_le_self hφ (by exact_mod_cast ht)
    have pos : 0 ≤ φ / t := by positivity
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha, Real.norm_eq_abs]
      exact shifted_val_difference_bound _ _ _
    rw [indicator_of_notMem ha]
    rcases not_and_or.1 ha with ha | ha
    · rw [step_periodicity_identity hy (h t) (by positivity) hφ hb (by rw [lo _ (by linarith), lo a (by linarith)])
        (by rw [lo _ (by linarith), lo a (by linarith)]), step_extremal_vanishing H.pt.2 (.inl ⟨by linarith, lo a (by linarith)⟩),
        norm_zero]
    · rw [step_periodicity_identity hy (h t) (by positivity) hφ hb (by rw [hi _ (by linarith), hi a (by linarith)])
        (by rw [hi _ (by linarith), hi a (by linarith)]), step_extremal_vanishing H.pt.2 (.inr ⟨by linarith, hi a (by linarith)⟩),
        norm_zero]
  · filter_upwards [finite_range_implies_locally_constant_orthogonal_pair_lattice_steps_3 hy] with a ha
    have lim : Tendsto (fun t : ℝ≥0 => φ / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
    have l₁ : Tendsto (fun t : ℝ≥0 => a - φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.sub lim
    have l₂ : Tendsto (fun t : ℝ≥0 => a + φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.add lim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with t h₁ h₂ ht
    exact (step_periodicity_identity hy (h t) ht hφ hb h₁ h₂).symm

private theorem integral_continuity_in_H (hy : (range y.step).Finite) :
    Continuous fun H : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X => ∫ β, P.step_integral_kernel y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi⟩ := (finite_range_step_implies hy).extend_rank_function
  refine (LipschitzWith.of_dist_le' (K := 4 * R) fun H H' => ?_).continuous
  rw [Real.dist_eq, ← integral_sub (step_function_integrable_integral_lattice_and_step_function hy H.pt.2) (step_function_integrable_integral_lattice_and_step_function hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (f := fun β => P.step_integral_kernel y H.pt.1 β - P.step_integral_kernel y H'.pt.1 β)
    (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const (μ := volume) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · rw [indicator_of_mem hβ, Real.norm_eq_abs, step_integral_kernel, step_integral_kernel]
      have a₁ := abs_le.1 (lipschitz_bound_on_points (P.pure (y.step β)) H H')
      have a₂ := abs_le.1 (rank_lipschitz H H')
      split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [indicator_of_notMem hβ]
    rcases not_and_or.1 hβ with h | h
    · rw [step_extremal_vanishing H.pt.2 (.inl ⟨by linarith, lo β (by linarith)⟩),
        step_extremal_vanishing H'.pt.2 (.inl ⟨by linarith, lo β (by linarith)⟩), sub_zero, norm_zero]
    · rw [step_extremal_vanishing H.pt.2 (.inr ⟨by linarith, hi β (by linarith)⟩),
        step_extremal_vanishing H'.pt.2 (.inr ⟨by linarith, hi β (by linarith)⟩), sub_zero, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring

theorem integral_representation_main (hy : (range y.step).Finite) (h : ∀ ξ, P.integral_as_lub (ξ • y).step (γ ξ).pt.1)
    (zero_t : lipschitz_path γ c) (h₀ : γ 0 = chain_of_boxes.o) (H : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : eval_right_branch γ H = ∫ β, P.step_integral_kernel y H.pt.1 β := by
  obtain ⟨tr, pred_trace, lim, -⟩ := T.functional_eventually_zero_approximation H
  have property_C_monotone : ∀ k : ℕ, T.main_estimates_and_descent (tr k).pt.1 k := fun k => by
    rw [pred_trace k]
    exact ⟨le_sup_right, sup_le inf_le_right (antitone_in_time (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) zero_in_cone)⟩
  exact tendsto_nhds_unique (((zero_t.bilinear_form_continuous_indexed_family_kernel.tendsto H).comp lim).congr fun k =>
    integral_representation_under_periodicity hy h h₀ (tr k) (Nat.cast_nonneg k) (property_C_monotone k)) (((integral_continuity_in_H hy).tendsto H).comp lim)

end pure_filter_structure
end ring_like_structure_on_relation
end entropy_decomposition_determinant

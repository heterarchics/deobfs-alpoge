module
public import Proofs.empty_module_placeholder_4
import Proofs.drop_distance_truncation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space drop_distance_truncation
namespace ring_like_structure_on_relation
variable (T : ring_like_structure_on_relation) {ι κ : Type} [Fintype ι] [Fintype κ]

def limit_under_at_top_def (S : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (n : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) : ℝ :=
  limUnder atTop fun φ : ℝ => T.property_R_monotone_with_params (n.pow ι ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) S) S

def main_estimates_and_descent (n : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) (φ : ℝ) : Prop := T.nat_poly_bound_growth_bound_predicates φ T.o ≤ n ∧ n ≤ T.nat_poly_bound_growth_bound_predicates (-φ) T.o

variable {T} {S S' : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {n n' : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit}

theorem evaluation_monotone_in_phi (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) :
    Monotone fun φ : ℝ => T.property_R_monotone_with_params (n.pow ι ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) S) S := fun _ _ h =>
  monotone_drop_distance_truncation_2 (inf_le_inf_left _ (antitone_in_time (neg_le_neg h) hS.1)) (rel_pow_meet_shift_ne_infty hS hn _)
    (rel_le_shift_ne_infty hS inf_le_right)

theorem tendsto_meet_expression (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => T.property_R_monotone_with_params (n.pow ι ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) S) S) atTop (𝓝 (T.limit_under_at_top_def S n)) := by
  have mono := evaluation_monotone_in_phi hS hn
  have h := tendsto_atTop_ciSup mono ⟨_, Set.forall_mem_range.2 fun φ =>
    (mono (le_max_left φ 0)).trans (diff_pow_meet_shift_neg_bound hS hn (le_max_right φ 0))⟩
  rwa [limit_under_at_top_def, h.limUnder_eq]

private theorem tendsto_linear_minus_rel (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.rank_in_subset S - (T.rel (T.nat_poly_bound_growth_bound_predicates (-φ) S) (n.pow ι)).toReal) atTop
      (𝓝 (T.limit_under_at_top_def S n)) :=
  (tendsto_meet_expression hS hn).congr fun φ => diff_pow_meet_shift_neg hS hn φ

theorem meet_join_decomposition_shift_lift_convexity (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.nat_poly_bound_growth_bound_predicates (-φ) S ∈ T.L ι ∧ T.property_R_monotone_with_params (n.pow ι ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) S) S =
      T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (n.pow ι) - T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (n.pow ι ⊔ T.nat_poly_bound_growth_bound_predicates (-φ) S) + φ * T.rank_in_subset S := by
  have hN := pow_mem_lattice (ι := ι) hn
  have mem : n.pow ι ⊔ T.nat_poly_bound_growth_bound_predicates (-φ) S ∈ T.L ι :=
    (le_iff_rel_pow_ne_infinity ((T.C ι).sup_mem (T.pointwise_bound ι hN) (T.power_in_span _ S hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ hN).2 (T.todistance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ le_sup_left))
  have e := as_degree_difference mem hN
  rw [of_le_pos_rel le_sup_left, T.todistance_structure_entropy_decomposition_determinant.rel_sup_left_eq] at e
  exact ⟨mem, by rw [diff_pow_meet_shift_neg hS hn]; linarith⟩

theorem limit_equals_meet_under_bound (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.nat_poly_bound_growth_bound_predicates (-φ) T.o) :
    T.limit_under_at_top_def S n = T.property_R_monotone_with_params (n.pow ι ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) S) S :=
  tendsto_nhds_unique (tendsto_meet_expression hS hn) (tendsto_const_nhds.congr'
    ((eventually_ge_atTop φ).mono fun _ hψ => (congrArg (T.property_R_monotone_with_params · S) (eq_G_minus hS h hψ)).symm))

theorem height_bound_by_scaled_divisor (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}
    (h₁ : X ≤ n.pow ι) (h₂ : X ≤ T.nat_poly_bound_growth_bound_predicates (-φ) S) (hX : T.rel S X ≠ ∞) : T.property_R_monotone_with_params X S ≤ T.limit_under_at_top_def S n :=
  (monotone_drop_distance_truncation_2 (le_inf h₁ h₂) hX (rel_le_shift_ne_infty hS inf_le_right)).trans
    ((evaluation_monotone_in_phi hS hn).ge_of_tendsto (tendsto_meet_expression hS hn) φ)

theorem height_of_zero_is_zero_shift_lift_convexity (hS : T.is_admissible_sub S) : T.limit_under_at_top_def S T.o = 0 := by
  rw [limit_equals_meet_under_bound hS zero_mem_L (φ := 0) (le_of_eq (by rw [neg_zero, shift_zero_eq_id_shift_lift_convexity (T.pointwise_bound _ zero_mem_L)])),
    neg_zero, shift_zero_eq_id_shift_lift_convexity hS.1, inf_eq_right.2 hS.2.1, self_pair_zero]

theorem height_of_bot_is_zero (hn : n ∈ T.L Unit) : T.limit_under_at_top_def (⊥ : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) n = 0 :=
  tendsto_nhds_unique (tendsto_meet_expression bottom_is_valid.1 hn)
    (tendsto_const_nhds.congr fun φ => by rw [shift_preserves_bot, inf_bot_eq, self_pair_zero])

theorem height_of_full_pow (hn : n ∈ T.L Unit) :
    T.limit_under_at_top_def (T.o.pow ι) n = Fintype.card ι * T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n := by
  have hN := pow_mem_lattice (ι := ι) hn
  have hO := full_space_is_valid (T := T) (ι := ι)
  have e : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (n.pow ι) = Fintype.card ι * T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n := by
    simp only [admissible_lattice_structure_entropy_decomposition_determinant_3.atom_2, T.todistance_structure_entropy_decomposition_determinant.rel_pow_fintype_eq_card_nsmul, sub_pow_unit_eq_id, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    ring
  have t := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN)
    (fun _ => zero_le) fun _ => le_self_add
  have t0 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t).const_sub
    (T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero, e] at t0
  refine tendsto_nhds_unique (tendsto_meet_expression hO.1 hn) (t0.congr fun φ => ?_)
  obtain ⟨mem, h⟩ := meet_join_decomposition_shift_lift_convexity hO.1 hn φ
  have e2 := as_degree_difference mem (eval_of_le_member_in_le (-φ) (T.o_in_C_unit ι))
  rw [of_le_pos_rel le_sup_right, T.todistance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties, translate_degree_shift _ (T.o_in_C_unit ι), admissible_lattice_structure_entropy_decomposition_determinant_3.rank_zero_eq_zero] at e2
  rw [h, hO.2, Function.comp_apply]
  linarith

theorem height_shift_by_scaling (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.limit_under_at_top_def S (T.nat_poly_bound_growth_bound_predicates (-ϑ) n) = T.limit_under_at_top_def S n + ϑ * T.rank_in_subset S := by
  refine tendsto_nhds_unique (tendsto_linear_minus_rel hS (eval_of_le_member_in_le _ hn)) ((((tendsto_linear_minus_rel hS hn).comp
    (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.rank_in_subset S)).congr fun φ => ?_)
  rw [Function.comp_apply, id, ← power_le_exp_ge_two _ (T.pointwise_bound _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring,
    add_apply_2 _ _ hS.1, rel_scaled_by_t _ (T.power_in_span _ _ hS.1) (pow_mem_closed (T.pointwise_bound _ hn))]
  ring

theorem height_additive_on_join {S' : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hS : T.is_admissible_sub S) (hS' : T.is_admissible_sub S') (hn : n ∈ T.L Unit) :
    T.limit_under_at_top_def (S.sum_submodule S') n = T.limit_under_at_top_def S n + T.limit_under_at_top_def S' n :=
  tendsto_nhds_unique (tendsto_linear_minus_rel (hS.sum_submodule hS').1 hn)
    (((tendsto_linear_minus_rel hS hn).add (tendsto_linear_minus_rel hS' hn)).congr fun φ => by
      rw [(hS.sum_submodule hS').2, translate_preserves_operation _ hS.1 hS'.1, matroid_structure_entropy_decomposition_determinant_4.Sub.pow_sum_decomp, T.todistance_structure_entropy_decomposition_determinant.rel_comap_additive,
        ENNReal.toReal_add (rel_shift_pow_ne_infty hS hn _) (rel_shift_pow_ne_infty hS' hn _)]
      ring)

theorem height_difference_bounded_by_relation (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.limit_under_at_top_def S n - T.limit_under_at_top_def S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((tendsto_linear_minus_rel hS hn).sub (tendsto_linear_minus_rel hS hn')) fun φ => ?_
  have ha := rel_shift_pow_ne_infty hS hn (-φ)
  have hb := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card ι))
    (drop_distance_truncation.rel_C_L_finite (T.pointwise_bound _ hn) hn')
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, hb⟩)
    (T.todistance_structure_entropy_decomposition_determinant.rel_pow_fintype_eq_card_nsmul ι n n' ▸ T.todistance_structure_entropy_decomposition_determinant.rel_triangle_ineq (T.nat_poly_bound_growth_bound_predicates (-φ) S) (n.pow ι) (n'.pow ι))
  rw [ENNReal.toReal_add ha hb, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

theorem height_lipschitz_in_divisor (hS : T.is_admissible_sub S) (hS' : T.is_admissible_sub S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.main_estimates_and_descent n φ) : |T.limit_under_at_top_def S' n - T.limit_under_at_top_def S n| ≤ φ * (T.rank_in_subset S' - T.rank_in_subset S) := by
  have hφ := shift_le_neg_shift_implies_nonneg (hb.1.trans hb.2)
  have hr := rank_monotone_in_sub hS' h
  have ha := rel_shift_pow_ne_infty hS hn (-φ)
  rw [limit_equals_meet_under_bound hS hn hb.2, limit_equals_meet_under_bound hS' hn hb.2, diff_pow_meet_shift_neg hS hn, diff_pow_meet_shift_neg hS' hn]
  have up := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ha⟩)
    (rel_shift_pow_bound hS hS' h hφ hb.1)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ha,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg two_pos.le hφ) (sub_nonneg.2 hr))] at up
  have lo := ENNReal.toReal_mono (rel_shift_pow_ne_infty hS' hn _)
    (T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_3 ((strict_mono_iff (-φ) hS.1 hS'.1).2 h) (n.pow ι))
  rw [abs_le]
  constructor <;> linarith

theorem height_submodular_inequality_shift_lift_convexity {S'' : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hS : T.is_admissible_sub S) (hS' : T.is_admissible_sub S') (hS'' : T.is_admissible_sub S'')
    (h : S ⊔ S' ≤ S'') (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.limit_under_at_top_def S n + T.limit_under_at_top_def S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.limit_under_at_top_def S'' n + T.limit_under_at_top_def (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((tendsto_linear_minus_rel hS hn).add (tendsto_linear_minus_rel hS' hn)).sub_const _)
    ((tendsto_linear_minus_rel hS'' hn).add (tendsto_linear_minus_rel (hS.good_map_inter hS') hn))
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have sub := T.todistance_structure_entropy_decomposition_determinant.rel_sup_add_inf_le_add (T.nat_poly_bound_growth_bound_predicates (-φ) S) (T.nat_poly_bound_growth_bound_predicates (-φ) S') (n.pow ι)
  rw [← sup_shift_lift_convexity _ hS.1 hS'.1, ← inf_shift_lift_convexity _ hS.1 hS'.1] at sub
  have three_way_shifted_sum := T.todistance_structure_entropy_decomposition_determinant.rel_triangle_ineq (T.nat_poly_bound_growth_bound_predicates (-φ) S'') (T.nat_poly_bound_growth_bound_predicates (-φ) (S ⊔ S')) (n.pow ι)
  rw [rel_scaled_by_t _ hS''.1 ((T.C ι).sup_mem hS.1 hS'.1)] at three_way_shifted_sum
  have ha := rel_shift_pow_ne_infty hS hn (-φ)
  have hb := rel_shift_pow_ne_infty hS' hn (-φ)
  have key := calc T.rel (T.nat_poly_bound_growth_bound_predicates (-φ) S'') (n.pow ι) + T.rel (T.nat_poly_bound_growth_bound_predicates (-φ) (S ⊓ S')) (n.pow ι)
      _ ≤ T.rel S'' (S ⊔ S') + T.rel (T.nat_poly_bound_growth_bound_predicates (-φ) (S ⊔ S')) (n.pow ι) +
          T.rel (T.nat_poly_bound_growth_bound_predicates (-φ) (S ⊓ S')) (n.pow ι) :=
        add_le_add three_way_shifted_sum le_rfl
      _ ≤ T.rel S'' (S ⊔ S') +
          (T.rel (T.nat_poly_bound_growth_bound_predicates (-φ) S) (n.pow ι) + T.rel (T.nat_poly_bound_growth_bound_predicates (-φ) S') (n.pow ι)) := by
        rw [add_assoc]
        exact add_le_add le_rfl sub
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.add_ne_top.2 ⟨ha, hb⟩⟩) key
  rw [ENNReal.toReal_add hfin (ENNReal.add_ne_top.2 ⟨ha, hb⟩), ENNReal.toReal_add ha hb,
    ENNReal.toReal_add (rel_shift_pow_ne_infty hS'' hn _) (rel_shift_pow_ne_infty (hS.good_map_inter hS') hn _)] at this
  beta_reduce
  nlinarith [measure_subadditivity_drop_distance_truncation hS hS' hS'' h]

theorem height_bound_under_map_shift_lift_convexity (t : Matrix κ ι ℤ) {S' : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hS : T.is_admissible_sub S)
    (hK : T.is_admissible_sub (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥))
    (hS' : T.is_admissible_sub S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.limit_under_at_top_def S n ≤ T.limit_under_at_top_def (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) n + T.limit_under_at_top_def S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (tendsto_linear_minus_rel hS hn)
    (((tendsto_linear_minus_rel hK hn).add (tendsto_linear_minus_rel hS' hn)).add_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have h_lub_diff := T.todistance_structure_entropy_decomposition_determinant.rel_map_add_rel_inf_le_rel t (T.nat_poly_bound_growth_bound_predicates (-φ) S) (matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps t n)
  rw [← phi_map_matrix_commutes _ t hS.1, ← shift_preserves_bot (-φ), ← translate_inf_matrix_action _ t hS.1 (T.bot_mem' κ)] at h_lub_diff
  have three_way_shifted_sum := T.todistance_structure_entropy_decomposition_determinant.rel_triangle_ineq (T.nat_poly_bound_growth_bound_predicates (-φ) S') (T.nat_poly_bound_growth_bound_predicates (-φ) (S.map t)) (n.pow κ)
  rw [rel_scaled_by_t _ hS'.1 (T.map_preserves t S hS.1)] at three_way_shifted_sum
  have ha := rel_shift_pow_ne_infty hS' hn (-φ)
  have hb := rel_shift_pow_ne_infty hK hn (-φ)
  have key := calc T.rel (T.nat_poly_bound_growth_bound_predicates (-φ) S') (n.pow κ) + T.rel (T.nat_poly_bound_growth_bound_predicates (-φ) (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥)) (n.pow ι)
      _ ≤ T.rel S' (S.map t) + T.rel (T.nat_poly_bound_growth_bound_predicates (-φ) (S.map t)) (n.pow κ) +
          T.rel (T.nat_poly_bound_growth_bound_predicates (-φ) (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥)) (n.pow ι) := add_le_add three_way_shifted_sum le_rfl
      _ ≤ T.rel S' (S.map t) + T.rel (T.nat_poly_bound_growth_bound_predicates (-φ) S) (n.pow ι) := by
        rw [add_assoc]
        exact add_le_add le_rfl h_lub_diff
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, rel_shift_pow_ne_infty hS hn _⟩) key
  rw [ENNReal.toReal_add hfin (rel_shift_pow_ne_infty hS hn _), ENNReal.toReal_add ha hb] at this
  beta_reduce
  nlinarith [measure_map_bound t hS hK hS' h]

theorem height_invariant_under_invertible_map [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1)
    (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) : T.limit_under_at_top_def (S.map t) n = T.limit_under_at_top_def S n := by
  unfold limit_under_at_top_def
  congr 1
  funext φ
  rw [phi_map_matrix_commutes _ t hS.1, inf_comm, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_eq_pow_of_mul_eq_one h, ring_like_structure_on_relation.property_R_monotone_with_params,
    ring_like_structure_on_relation.property_R_monotone_with_params, T.todistance_structure_entropy_decomposition_determinant.rel_map_left_inverse h, T.todistance_structure_entropy_decomposition_determinant.rel_map_left_inverse h, inf_comm (T.nat_poly_bound_growth_bound_predicates (-φ) S)]

theorem functional_eventually_zero_approximation (x : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : ∃ tr : ℕ → T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.nat_poly_bound_growth_bound_predicates (-(φ : ℝ)) T.o ⊔ T.nat_poly_bound_growth_bound_predicates φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨drop_distance_truncation.trunc x, drop_distance_truncation.trunc_first_component x, drop_distance_truncation.trunc_tendsto_self x, drop_distance_truncation.trunc_rel_tendsto_zero x⟩

theorem maximal_ideal_quotient (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.main_estimates_and_descent n φ) :
    ∃ x : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, x.pt.1 = n :=
  ⟨drop_distance_truncation.pointwise_algebraic_independence_and_height_bound hn hb.1 hb.2, rfl⟩

theorem relation_bounded_by_distance (x x' : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' :=
  drop_distance_truncation.relation_bounded_by_distance x x'

theorem distance_squared_bound_shift_lift_convexity (x x' : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) {φ : ℝ} (h : T.main_estimates_and_descent x.pt.1 φ)
    (h' : T.main_estimates_and_descent x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  drop_distance_truncation.dist_xi_zeta_bound x x' h.1 h.2 h'.1 h'.2

end ring_like_structure_on_relation
end entropy_decomposition_determinant

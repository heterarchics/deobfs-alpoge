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

def limit_under_at_top_def (S : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (n : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) : ℝ :=
  limUnder atTop fun φ : ℝ => T.top_index (n.pow ι ⊓ T.power_2 (-φ) S) S

def bounded_height_number_field_structure (n : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (φ : ℝ) : Prop := T.power_2 φ T.o ≤ n ∧ n ≤ T.power_2 (-φ) T.o

variable {T} {S S' : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {n n' : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit}

theorem evaluation_monotone_in_phi (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hn : n ∈ T.L Unit) :
    Monotone fun φ : ℝ => T.top_index (n.pow ι ⊓ T.power_2 (-φ) S) S := fun _ _ h =>
  pair_monotone_in_first_arg (inf_le_inf_left _ (shift_antitone_in_t (neg_le_neg h) hS.1)) (rel_set_meet_translate_finite hS hn _)
    (rel_below_translate_finite hS inf_le_right)

theorem evaluation_tendsto_limit_shift_lift_convexity (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => T.top_index (n.pow ι ⊓ T.power_2 (-φ) S) S) atTop (𝓝 (T.limit_under_at_top_def S n)) := by
  refine tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup (evaluation_monotone_in_phi hS hn)
    ⟨(T.rel (n.pow ι) (T.o.pow ι)).toReal, ?_⟩⟩
  rintro _ ⟨φ, rfl⟩
  exact (evaluation_monotone_in_phi hS hn (le_max_left φ 0)).trans (energy_truncation_upper_bound hS hn (le_max_right φ 0))

private theorem linear_form_tendsto_limit (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.rank_in_subset S - (T.rel (T.power_2 (-φ) S) (n.pow ι)).toReal) atTop (𝓝 (T.limit_under_at_top_def S n)) :=
  (evaluation_tendsto_limit_shift_lift_convexity hS hn).congr (energy_truncation_identity hS hn)

theorem eval_sup_inf_decomposition (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.power_2 (-φ) S ∈ T.L ι ∧ T.top_index (n.pow ι ⊓ T.power_2 (-φ) S) S =
      T.tonorm_structure_entropy_decomposition_determinant.atom_2 (n.pow ι) - T.tonorm_structure_entropy_decomposition_determinant.atom_2 (n.pow ι ⊔ T.power_2 (-φ) S) + φ * T.rank_in_subset S := by
  have hL : n.pow ι ⊔ T.power_2 (-φ) S ∈ T.L ι :=
    (le_iff_rel_pow_ne_infinity ((T.C ι).sup_mem (beta_pow_bound (T.pointwise_bound _ hn)) (T.power_in_span_2 _ _ hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ (pow_of_le_member_in_le hn)).2 (T.rel_antimono_right _ le_sup_left))
  refine ⟨hL, ?_⟩
  rw [← as_difference_of_potential (pow_of_le_member_in_le hn) hL, pair_negation_when_le le_sup_left, T.rel_join_left, energy_truncation_identity hS hn]
  ring

theorem limit_equals_eval_when_contained (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.power_2 (-φ) T.o) :
    T.limit_under_at_top_def S n = T.top_index (n.pow ι ⊓ T.power_2 (-φ) S) S :=
  tendsto_nhds_unique (evaluation_tendsto_limit_shift_lift_convexity hS hn) <| tendsto_const_nhds.congr' <|
    (eventually_ge_atTop φ).mono fun _ hψ => by simp only [step_indicator_diff_as_Ioc_indicators hS h hψ]

theorem limit_upper_bound_shift_lift_convexity (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h₁ : X ≤ n.pow ι)
    (h₂ : X ≤ T.power_2 (-φ) S) (hX : T.rel S X ≠ ∞) : T.top_index X S ≤ T.limit_under_at_top_def S n :=
  (pair_monotone_in_first_arg (le_inf h₁ h₂) hX (rel_below_translate_finite hS inf_le_right)).trans
    ((evaluation_monotone_in_phi hS hn).ge_of_tendsto (evaluation_tendsto_limit_shift_lift_convexity hS hn) φ)

theorem limit_of_origin_is_zero (hS : T.approximation_data_structure_dual_basis_and_approximation S) : T.limit_under_at_top_def S T.o = 0 := by
  rw [limit_equals_eval_when_contained hS origin_in_lattice_drop_distance_truncation (φ := 0) (by rw [neg_zero, shift_zero_eq_id_shift_lift_convexity (T.pointwise_bound _ origin_in_lattice_drop_distance_truncation)]), neg_zero, shift_zero_eq_id_shift_lift_convexity hS.1,
    inf_eq_right.2 hS.2.1, self_pair_zero]

theorem limit_of_bottom_is_zero (hn : n ∈ T.L Unit) : T.limit_under_at_top_def (⊥ : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) n = 0 :=
  tendsto_nhds_unique (evaluation_tendsto_limit_shift_lift_convexity bot_is_linear_with_zero.1 hn) <| by
    simpa only [shift_bot_x, inf_bot_eq, self_pair_zero] using tendsto_const_nhds

theorem limit_of_full_space (hn : n ∈ T.L Unit) : T.limit_under_at_top_def (T.o.pow ι) n = Fintype.card ι * T.tonorm_structure_entropy_decomposition_determinant.atom_2 n := by
  have hN : n.pow ι ∈ T.L ι := pow_of_le_member_in_le hn
  have hvol : T.tonorm_structure_entropy_decomposition_determinant.atom_2 (n.pow ι) = Fintype.card ι * T.tonorm_structure_entropy_decomposition_determinant.atom_2 n := by
    simp only [norm_structure_entropy_decomposition_determinant.atom_2, T.rel_pow_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id]
    ring
  have htail : Tendsto (fun φ : ℝ => T.rel (n.pow ι) (T.power_2 (-φ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN) (fun _ => zero_le)
      fun _ => le_self_add
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail).const_sub (T.tonorm_structure_entropy_decomposition_determinant.atom_2 (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero] at hlim
  refine tendsto_nhds_unique (evaluation_tendsto_limit_shift_lift_convexity top_submodule_is_full_rank.1 hn) (hvol ▸ hlim.congr fun φ => ?_)
  have h_k_g_snd : n.pow ι ⊓ T.power_2 (-φ) (T.o.pow ι) ∈ T.L ι := (T.L ι).inf_mem hN (eval_of_le_member_in_le _ (T.T_o_in_C_unit ι))
  rw [as_difference_of_potential h_k_g_snd (T.T_o_in_C_unit ι), norm_structure_entropy_decomposition_determinant.rank_of_zero_is_zero, Function.comp, ← T.rel_inf_eq_rel, ← pair_positive_when_ge inf_le_left,
    as_difference_of_potential hN h_k_g_snd]
  ring

theorem limit_shift_by_phi (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.limit_under_at_top_def S (T.power_2 (-ϑ) n) = T.limit_under_at_top_def S n + ϑ * T.rank_in_subset S := by
  have h := ((linear_form_tendsto_limit hS hn).comp (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.rank_in_subset S)
  refine tendsto_nhds_unique (linear_form_tendsto_limit hS (eval_of_le_member_in_le _ hn)) (h.congr fun φ => ?_)
  rw [← eval_commutes_with_pow _ (T.pointwise_bound _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring, power_additive_equiv _ _ hS.1,
    rel_scaled_by_t _ (T.power_in_span_2 _ _ hS.1) (beta_pow_bound (T.pointwise_bound _ hn))]
  simp only [Function.comp, id]
  ring

theorem limit_additive_in_sub {S' : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ} (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hS' : T.approximation_data_structure_dual_basis_and_approximation S') (hn : n ∈ T.L Unit) :
    T.limit_under_at_top_def (S.Sub_sum S') n = T.limit_under_at_top_def S n + T.limit_under_at_top_def S' n := by
  refine tendsto_nhds_unique (linear_form_tendsto_limit (hS.Sub_sum hS').1 hn)
    (((linear_form_tendsto_limit hS hn).add (linear_form_tendsto_limit hS' hn)).congr fun φ => ?_)
  rw [(hS.Sub_sum hS').2, shift_transpose _ hS.1 hS'.1, matroid_structure_entropy_decomposition_determinant_2.Sub.pow_add_sub, T.rel_prod_add,
    ENNReal.toReal_add (rel_translate_pow_finite hS hn _) (rel_translate_pow_finite hS' hn _)]
  ring

theorem limit_lipschitz_bound_shift_lift_convexity (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.limit_under_at_top_def S n - T.limit_under_at_top_def S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((linear_form_tendsto_limit hS hn).sub (linear_form_tendsto_limit hS hn')) fun φ => ?_
  have h := ENNReal.toReal_le_add' (T.rel_triangle_inequality_modular_lattice_metric_3 (T.power_2 (-φ) S) (n.pow ι) (n'.pow ι))
    (fun e => absurd e (rel_translate_pow_finite hS hn _))
    (fun e => absurd e (rank_relation_finite (beta_pow_bound (T.pointwise_bound _ hn)) (pow_of_le_member_in_le hn')))
  rw [T.rel_pow_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

theorem bounded_difference_under_order (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hS' : T.approximation_data_structure_dual_basis_and_approximation S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.bounded_height_number_field_structure n φ) : |T.limit_under_at_top_def S' n - T.limit_under_at_top_def S n| ≤ φ * (T.rank_in_subset S' - T.rank_in_subset S) := by
  have hφ := truncation_comparison_implies_nonneg (hb.1.trans hb.2)
  have h₁ : (T.rel (T.power_2 (-φ) S) (n.pow ι)).toReal ≤ (T.rel (T.power_2 (-φ) S') (n.pow ι)).toReal :=
    ENNReal.toReal_mono (rel_translate_pow_finite hS' hn _) (T.rel_mono_left_modular_lattice_metric_2 ((shift_le_iff _ hS.1 hS'.1).2 h) _)
  have h₂ := ENNReal.toReal_le_add (relative_value_monotone_in_set hS hS' h hφ hb.1) ENNReal.ofReal_ne_top
    (rel_translate_pow_finite hS hn _)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 (volume_monotone hS' h)))] at h₂
  rw [limit_equals_eval_when_contained hS hn hb.2, limit_equals_eval_when_contained hS' hn hb.2, energy_truncation_identity hS hn, energy_truncation_identity hS' hn, abs_le]
  constructor <;> linarith

theorem submodular_inequality_shift_lift_convexity {S'' : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hS' : T.approximation_data_structure_dual_basis_and_approximation S') (hS'' : T.approximation_data_structure_dual_basis_and_approximation S'') (h : S ⊔ S' ≤ S'')
    (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.limit_under_at_top_def S n + T.limit_under_at_top_def S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.limit_under_at_top_def S'' n + T.limit_under_at_top_def (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((linear_form_tendsto_limit hS hn).add (linear_form_tendsto_limit hS' hn)).sub_const _)
    ((linear_form_tendsto_limit hS'' hn).add (linear_form_tendsto_limit (hS.combine_2 hS') hn)) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hsup : S ⊔ S' ∈ T.C ι := (T.C ι).sup_mem hS.1 hS'.1
  have h_frobenius := rank_relation_finite (T.power_in_span_2 (-φ) _ hsup) (pow_of_le_member_in_le (ι := ι) hn)
  have h₁ := T.rel_triangle_inequality_modular_lattice_metric_3 (T.power_2 (-φ) S'') (T.power_2 (-φ) (S ⊔ S')) (n.pow ι)
  rw [rel_scaled_by_t _ hS''.1 hsup] at h₁
  have h₂ := T.rel_modular_inequality_submodule_relation_properties_2 (T.power_2 (-φ) S) (T.power_2 (-φ) S') (n.pow ι)
  rw [← shift_sup_x _ hS.1 hS'.1, ← shift_inf _ hS.1 hS'.1] at h₂
  have h₃ := ENNReal.toReal_le_add h₂ (rel_translate_pow_finite hS hn _) (rel_translate_pow_finite hS' hn _)
  rw [ENNReal.toReal_add h_frobenius (rel_translate_pow_finite (hS.combine_2 hS') hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (step_norm_triangle_ineq hS hS' hS'' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin h_frobenius
  simp only
  linarith

theorem map_bound_with_kernel (t : Matrix κ ι ℤ) {S' : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ} (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hK : T.approximation_data_structure_dual_basis_and_approximation (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥))
    (hS' : T.approximation_data_structure_dual_basis_and_approximation S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.limit_under_at_top_def S n ≤ T.limit_under_at_top_def (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥) n + T.limit_under_at_top_def S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (linear_form_tendsto_limit hS hn)
    (((linear_form_tendsto_limit hK hn).add (linear_form_tendsto_limit hS' hn)).add_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have is_unit_preserved_under_ring_map : S.map t ∈ T.C κ := T.map_preserves t S hS.1
  have h_frobenius := rank_relation_finite (T.power_in_span_2 (-φ) _ is_unit_preserved_under_ring_map) (pow_of_le_member_in_le (ι := κ) hn)
  have h₁ := T.rel_triangle_inequality_modular_lattice_metric_3 (T.power_2 (-φ) S') (T.power_2 (-φ) (S.map t)) (n.pow κ)
  rw [rel_scaled_by_t _ hS'.1 is_unit_preserved_under_ring_map] at h₁
  have h₂ := T.rel_map_bound t (T.power_2 (-φ) S) (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_map_le t n)
  rw [← shift_map_shift_lift_convexity _ _ hS.1, ← shift_bot_x (-φ), ← shift_inf_comap_shift_lift_convexity _ _ hS.1 (T.bot_mem' κ)] at h₂
  have h₃ := ENNReal.toReal_mono (rel_translate_pow_finite hS hn _) h₂
  rw [ENNReal.toReal_add h_frobenius (rel_translate_pow_finite hK hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (volume_bound_via_matrix_map t hS hK hS' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin h_frobenius
  simp only
  linarith

theorem map_invariance_under_split_epi [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : T.approximation_data_structure_dual_basis_and_approximation S)
    (hn : n ∈ T.L Unit) : T.limit_under_at_top_def (S.map t) n = T.limit_under_at_top_def S n := by
  refine ((evaluation_tendsto_limit_shift_lift_convexity hS hn).congr fun φ => ?_).limUnder_eq
  rw [shift_map_shift_lift_convexity _ _ hS.1, inf_comm (n.pow κ), ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_inf_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.pow_map_inverse_matrix h, top_index, top_index,
    T.rel_map_map_eq_rel_of_split h, T.rel_map_map_eq_rel_of_split h, inf_comm]

theorem hahn_series_polynomial_approximation (x : T.tonorm_structure_entropy_decomposition_determinant.X) : ∃ tr : ℕ → T.tonorm_structure_entropy_decomposition_determinant.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.power_2 (-(φ : ℝ)) T.o ⊔ T.power_2 φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨trunc x, trunc_first_component x, trunc_tendsto_x x, trunc_relation_tendsto_zero x⟩

theorem chart_hom_existence (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.bounded_height_number_field_structure n φ) : ∃ x : T.tonorm_structure_entropy_decomposition_determinant.X, x.pt.1 = n :=
  ⟨evaluation_2 hn hb.1 hb.2, rfl⟩

theorem rel_bounded_by_dist (x x' : T.tonorm_structure_entropy_decomposition_determinant.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := drop_distance_truncation.rel_bounded_by_dist x x'

theorem dist_squared_bound_shift_lift_convexity (x x' : T.tonorm_structure_entropy_decomposition_determinant.X) {φ : ℝ} (h : T.bounded_height_number_field_structure x.pt.1 φ) (h' : T.bounded_height_number_field_structure x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  dist_xi_zeta_bound x x' h.1 h.2 h'.1 h'.2

end ring_like_structure_on_relation
end entropy_decomposition_determinant

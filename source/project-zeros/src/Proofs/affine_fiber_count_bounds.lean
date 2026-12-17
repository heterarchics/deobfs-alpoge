module

public import Proofs.gaussian_convexity_structure
import Proofs.submodule_relation_properties

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def upper_set (ξ e : E) (y : ℝ) : E := ξ + y • e

abbrev relation_data_indexed_norm_entropy_fiber.color_indicator {r : tagged_rmk E E} (ρ : relation_data_indexed_norm_entropy_fiber r) (e : E) (b : ℝ) (a : Tag E) : ρ.Sub Unit :=
  ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨0, 0⟩ (upper_set a.c e) a.h b

namespace relation_data_indexed_norm_entropy_fiber
variable {r : tagged_rmk E E} (ρ : relation_data_indexed_norm_entropy_fiber r)

private theorem le_upper_union_K (e : E) (b : ℝ) (a : Tag E) {y : ℝ} (hy : 0 ≤ y) :
    ρ.color_indicator e b a ≤ ρ.U ⟨a.c + y • e, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
  (ρ.glb_characterization_of _ _ _ _).1 ⟨y, hy, rfl⟩

private theorem is_sup_of_upper_bounds {e : E} {b : ℝ} {a : Tag E} {X : ρ.Sub Unit}
    (hX : ∀ y, 0 ≤ y → X ≤ ρ.U ⟨a.c + y • e, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩) : X ≤ ρ.color_indicator e b a :=
  (ρ.glb_characterization_of _ _ _ _).2 fun _ ⟨y, hy, hA⟩ => hA ▸ hX y hy

private theorem K_zero_le (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.color_indicator e b a :=
  ρ.is_sup_of_upper_bounds fun _ _ => le_sup_right

private theorem le_U_a_join_K_zero (e : E) (b : ℝ) (a : Tag E) : ρ.color_indicator e b a ≤ ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.le_upper_union_K e b a le_rfl

private theorem le_U_unit_step_join_K_zero (e : E) (b : ℝ) (a : Tag E) :
    ρ.color_indicator e b a ≤ ρ.U ⟨a.c + e, a.h - b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.le_upper_union_K e b a zero_le_one

private theorem antitone_in_b (e : E) (a : Tag E) : Antitone fun b => ρ.color_indicator e b a :=
  fun _ _ hb => ρ.monotonicity_of_fiber_count_bounds _ _ le_rfl hb

private theorem rel_finite (e : E) (a : Tag E) (b b' : ℝ) : ρ.M.rel (ρ.color_indicator e b a) (ρ.color_indicator e b' a) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ρ.M.equivalence_preserves_inequality (ρ.le_U_a_join_K_zero e b a) (ρ.K_zero_le e b' a))
  rw [ρ.M.rel_sup_right_eq_submodule_relation_properties, ρ.rel_U_K_eq_n]
  exact ENNReal.ofReal_ne_top

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem low_of_unit_eq_K (k : Tag E) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [low]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem U_le_high_of_finite_family {ι : Type} [Fintype ι] (a : ι → Tag E) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  le_sup (f := ρ.U ∘ a) (mem_univ i)
end relation_data_indexed_norm_entropy_fiber

namespace gaussian_convexity_structure
variable {r : tagged_rmk E E} (h : gaussian_convexity_structure r) (ρ : relation_data_indexed_norm_entropy_fiber r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

private theorem M_rel_U_K_formula (ξ ζ : E) (c d : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩) (ρ.K ⟨ζ, d⟩) = ENNReal.ofReal (Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2)) := by
  rw [ρ.rel_U_K_eq_n, h.kernel_pairing_r0_pc]

private theorem cone_sum_comparison {α : Type} {l : Filter α} {ξ ζ : α → E} {c d : α → ℝ}
    (hl : Tendsto (fun x => c x - d x + ‖ξ x - ζ x‖ ^ 2 / 2) l atBot) :
    ρ.M.corner_distance_structure l (fun x => ρ.U ⟨ξ x, c x⟩) fun x => ρ.K ⟨ζ x, d x⟩ := by
  simpa only [distance_structure_entropy_decomposition_determinant.corner_distance_structure, h.M_rel_U_K_formula ρ, ENNReal.ofReal_zero, Function.comp_apply] using
    ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hl)

private theorem M_limit_inf_sup_family (e : E) (b : ℝ) (a : Tag E) {x : ℝ} (hx : 0 < x) {Y : Finset ℝ}
    (hY : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ x) :
    ρ.M.corner_distance_structure atTop
      (fun R : ℝ => (ρ.U a ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨a.c + x • e, a.h - x * b⟩ ⊔ ρ.K ⟨0, -R⟩))
      fun _ => Y.inf fun y => ρ.U ⟨upper_set a.c e y, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  refine .converges_finset_inf fun y hy => ?_
  have hθ : y / x ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (hY y hy).1 hx.le, (div_le_one hx).2 (hY y hy).2⟩
  have hc : (1 - y / x) • a.c + (y / x) • (a.c + x • e) = upper_set a.c e y := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hx.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul, upper_set]
  have hh : (1 - y / x) * a.h + y / x * (a.h - x * b) = a.h - y * b := by field_simp; ring
  have hC := h.tendsto_convex_combination_approx ρ a.c (a.c + x • e) a.h (a.h - x * b) hθ fun _ : Unit => ⟨0, 0⟩
  rw [hc, hh, ρ.low_of_unit_eq_K] at hC
  have hK : ρ.M.corner_distance_structure atTop (fun R : ℝ => ρ.K ⟨0, -R⟩) fun _ => ρ.U ⟨upper_set a.c e y, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .monotone_first ((eventually_ge_atTop 0).mono fun R hR => le_sup_of_le_right (ρ.h_monotone_5 ⟨rfl, neg_nonpos.2 hR⟩))
  refine (hK.sup_subspace_bound hC).mono (.of_forall fun R => ?_) (.of_forall fun _ => le_rfl)
  rw [inf_comm _ (_ ⊔ ρ.U _), ← sup_inf_assoc_of_le _ (le_inf le_sup_right le_sup_right)]
  refine le_inf (inf_le_left.trans (sup_le ?_ le_sup_left)) le_rfl
  exact le_sup_of_le_right le_sup_left

theorem symmetric_join_eq_U_K (e : E) (b : ℝ) (a : Tag E) : ρ.color_indicator e b a ⊔ ρ.color_indicator (-e) (-b) a = ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  refine le_antisymm (sup_le (ρ.le_U_a_join_K_zero _ _ _) (ρ.le_U_a_join_K_zero _ _ _))
    (sup_le (ρ.M.rel_le_all_eps_imp_le fun ε hε => ?_) (le_sup_of_le_left (ρ.K_zero_le _ _ _)))
  obtain ⟨Y, hY, h_norm_bound_59⟩ := ρ.approximation_of_by_finite_inf ⟨0, 0⟩ (upper_set a.c e) a.h b (ENNReal.half_pos hε.ne')
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, fiber_count_bound⟩ := ρ.approximation_of_by_finite_inf ⟨0, 0⟩ (upper_set a.c (-e)) a.h (-b) (ENNReal.half_pos hε.ne')
  obtain ⟨x₀, hx₀⟩ := (Y ∪ Z).bddAbove
  have hx : 0 < max x₀ 1 := lt_max_of_lt_right one_pos
  have map_eq_target := ((h.M_limit_inf_sup_family ρ e b a hx fun y hy =>
      ⟨hY y hy, le_max_of_le_left (hx₀ (mem_union_left _ hy))⟩).sup_2
    (h.M_limit_inf_sup_family ρ (-e) (-b) a hx fun y hy =>
      ⟨one_point_weighted_sum_probabilistic_independence_bounds y hy, le_max_of_le_left (hx₀ (mem_union_right _ hy))⟩)).mono (A := fun _ => ρ.U a)
    (.of_forall fun R => by
      simpa only [ρ.low_of_unit_eq_K, smul_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using
        h.upper_shift_inequality ρ a.c (max x₀ 1 • e) a.h (max x₀ 1 * b) fun _ : Unit => ⟨0, -R⟩)
    (.of_forall fun _ => le_rfl)
  refine (ρ.M.rel_monotone_left (ρ.M.converges_const_imp_le map_eq_target) _).trans ((ρ.M.rel_sup_add_le _ _ _ _).trans ?_)
  exact (add_le_add h_norm_bound_59 fiber_count_bound).trans_eq (ENNReal.add_halves ε)

private theorem M_limit_below_S (e : E) {b m : ℝ} (hm : m < b) (a : Tag E) {S : ℝ → ρ.Sub Unit}
    (hS : ∀ y, ρ.U ⟨a.c + y • e, a.h - y * b⟩ ≤ S y) :
    ρ.M.corner_distance_structure atTop (fun _ => ρ.color_indicator e b a) fun y => S y ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hK : ρ.M.corner_distance_structure atTop (fun y : ℝ => ρ.U ⟨a.c + y • e, a.h - y * b⟩) fun y => ρ.K ⟨y • e, -(y * m)⟩ := by
    refine h.cone_sum_comparison ρ ?_
    have h_linear_map_2 : Tendsto (fun y : ℝ => y * (m - b) + (a.h + ‖a.c‖ ^ 2 / 2)) atTop atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 hm))
    refine h_linear_map_2.congr fun y => ?_
    rw [add_sub_cancel_right]
    ring
  exact (((distance_structure_entropy_decomposition_determinant.corner_distance_structure.monotone_first (.of_forall hS)).converges_inf_left hK).sup_2 (.monotone_first (.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun _ hy => ρ.le_upper_union_K e b a hy) (.of_forall fun _ => le_rfl)

private theorem M_limit_triple_inf_sup_to_zero (e : E) {b m b' : ℝ} (hm : m < b) (hm' : b' < m) (a₀ : Tag E) (a : ι → Tag E)
    (a' : κ → Tag E) :
    ρ.M.corner_distance_structure atTop (fun y : ℝ => (ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ univ.sup fun i => ρ.color_indicator e b (a i)) ⊓
      univ.sup fun k => ρ.color_indicator (-e) (-b') (a' k)) fun _ => ρ.K ⟨0, 0⟩ := by
  let s (y : ℝ) : Option (ι ⊕ κ) → Tag E := fun o => o.elim a₀
    (Sum.elim (fun i => ⟨(a i).c + y • e, (a i).h - y * b⟩) fun k => ⟨(a' k).c + y • -e, (a' k).h - y * -b'⟩)
  have h₀ : ρ.M.corner_distance_structure atTop (fun y : ℝ => ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩)
      fun y => ρ.high (s y) ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .monotone_first (.of_forall fun y => le_sup_of_le_left (inf_le_inf_right _ (ρ.U_le_high_of_finite_family (s y) none)))
  have hP := h₀.sup_subspace_bound (.converges_finset_sup (s := univ) fun i _ =>
    h.M_limit_below_S ρ e hm (a i) fun y => ρ.U_le_high_of_finite_family (s y) (some (.inl i)))
  have hQ := distance_structure_entropy_decomposition_determinant.corner_distance_structure.converges_finset_sup (s := univ) fun k _ =>
    h.M_limit_below_S ρ (-e) (neg_lt_neg hm') (a' k) fun y => ρ.U_le_high_of_finite_family (s y) (some (.inr k))
  refine (hP.inf_2 hQ).trans (.monotone_first (.of_forall fun y => ?_))
  simpa only [zero_add, zero_sub, smul_neg, mul_neg, neg_neg] using h.lower_shift_inequality ρ 0 (y • e) 0 (y * m) (s y)

theorem inf_sup_opposite_le_K_zero (e : E) {b b' : ℝ} (hb : b' < b) (a : ι → Tag E) (a' : κ → Tag E) :
    (univ.sup fun i => ρ.color_indicator e b (a i)) ⊓ (univ.sup fun k => ρ.color_indicator (-e) (-b') (a' k)) ≤ ρ.K ⟨0, 0⟩ := by
  obtain ⟨m, hm', hm⟩ := exists_between hb
  exact ρ.M.converges_const_imp_le ((h.M_limit_triple_inf_sup_to_zero ρ e hm hm' ⟨0, 0⟩ a a').mono
    (.of_forall fun _ => inf_le_inf_right _ le_sup_right) (.of_forall fun _ => le_rfl))

theorem rho_inf_U_K_le_rho (e : E) (b : ℝ) (a a' : Tag E) : ρ.color_indicator e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ≤ ρ.color_indicator e b a' := by
  refine (ρ.glb_of_strictly_smaller_b h.integral_scaling_preserves_relation _ _ _ _).2 ?_
  rintro _ ⟨b₀, hb₀, rfl⟩
  refine ρ.M.rel_le_all_eps_imp_le fun ε hε => ?_
  obtain ⟨u, v, hu, huv, boolean_component_weight, hε'⟩ :=
    ρ.M.antitone_rel_approximation_submodule_relation_properties_3 (ρ.antitone_in_b e a') hb₀ (ρ.rel_finite e a' b₀ b) hε
  have hind : (ρ.color_indicator e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ⊔ ρ.color_indicator e v a') ⊓ ρ.color_indicator (-e) (-u) a' ≤ ρ.color_indicator e v a' := by
    have := h.inf_sup_opposite_le_K_zero ρ e huv ![a, a'] fun _ : Unit => a'
    simp only [univ_fin2, sup_insert, sup_singleton, univ_unique, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact ((inf_le_inf_right _ (sup_le_sup_right (inf_le_left.trans (ρ.antitone_in_b e a boolean_component_weight)) _)).trans this).trans
      (ρ.K_zero_le _ _ _)
  refine (ρ.M.rel_antitone_right_submodule_relation_properties _ (ρ.antitone_in_b e a' (hu.trans huv.le))).trans
    ((ρ.M.rel_modular_inequality_submodule_relation_properties_3 (inf_le_right.trans (h.symmetric_join_eq_U_K ρ e u a').ge) (ρ.antitone_in_b e a' huv.le)).trans ?_)
  rwa [ρ.M.rel_zero_of_le hind, add_zero]

theorem rho_inf_additivity (ξ η : E) (c a b : ℝ) :
    ρ.color_indicator ξ a ⟨0, c⟩ ⊓ ρ.color_indicator η b ⟨0, c⟩ ≤ ρ.color_indicator (ξ + η) (a + b) ⟨0, c⟩ := by
  refine ρ.is_sup_of_upper_bounds fun y hy => ?_
  calc ρ.color_indicator ξ a ⟨0, c⟩ ⊓ ρ.color_indicator η b ⟨0, c⟩
      ≤ ρ.color_indicator η b ⟨0, c⟩ ⊓ (ρ.U ⟨0 + y • ξ, c - y * a⟩ ⊔ ρ.K ⟨0, 0⟩) :=
        le_inf inf_le_right (inf_le_left.trans (ρ.le_upper_union_K ξ a ⟨0, c⟩ hy))
    _ ≤ ρ.color_indicator η b ⟨0 + y • ξ, c - y * a⟩ := h.rho_inf_U_K_le_rho ρ η b _ _
    _ ≤ ρ.U ⟨0 + y • ξ + y • η, c - y * a - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := ρ.le_upper_union_K η b _ hy
    _ = _ := by rw [smul_add, mul_add, add_assoc, sub_sub]

theorem rho_tendsto_zero (e : E) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    Tendsto (fun y : ℝ => ρ.M.rel (ρ.U ⟨0, c⟩ ⊓ ρ.K ⟨y • e, -(y * b')⟩) (ρ.color_indicator e b ⟨0, c⟩)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨u, v, hu, huv, boolean_component_weight, hε'⟩ := ρ.M.antitone_rel_approximation_submodule_relation_properties_3 (ρ.antitone_in_b e ⟨0, c⟩) hb
    (ρ.rel_finite e _ b b') (ENNReal.half_pos hε.ne')
  obtain ⟨m, hum, alg_hom_result⟩ := exists_between huv
  have hind := h.M_limit_triple_inf_sup_to_zero ρ e alg_hom_result hum ⟨0, c⟩ (fun _ : Unit => ⟨0, c⟩) fun _ : Unit => ⟨0, c⟩
  simp only [univ_unique, sup_singleton] at hind
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hind _ (ENNReal.half_pos hε.ne'), eventually_ge_atTop 0] with y hy hy₀
  have hK : ρ.K ⟨y • e, -(y * b')⟩ ≤ ρ.K ⟨y • e, -(y * m)⟩ :=
    ρ.h_monotone_5 ⟨rfl, neg_le_neg (mul_le_mul_of_nonneg_left (alg_hom_result.le.trans boolean_component_weight) hy₀)⟩
  refine (ρ.M.equivalence_preserves_inequality (inf_le_inf_left _ hK) (ρ.antitone_in_b e _ (hu.trans huv.le))).trans
    ((ρ.M.rel_modular_inequality_submodule_relation_properties_3 ((inf_le_left.trans le_sup_left).trans (h.symmetric_join_eq_U_K ρ e u ⟨0, c⟩).ge)
      (ρ.antitone_in_b e _ huv.le)).trans ?_)
  exact (add_le_add hε' ((ρ.M.rel_antitone_right_submodule_relation_properties _ (ρ.K_zero_le _ _ _)).trans hy)).trans_eq (ENNReal.add_halves ε)

theorem rho_rel_exp_scaling (e : E) (b c : ℝ) : ρ.M.rel (ρ.color_indicator e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) =
    ENNReal.ofReal (Real.exp c) * ρ.M.rel (ρ.color_indicator e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) := by
  let up : Tag E →o Tag E := ⟨Tag.up c, fun _ _ hle => ⟨hle.1, add_le_add_left hle.2 c⟩⟩
  let ρ' := ρ.pull up OrderHom.id
  have h_k_g_snd : ρ'.step_indicator_diff_orthogonal_pair_lattice_steps ⟨0, 0⟩ (upper_set 0 e) 0 b = ρ.color_indicator e b ⟨0, c⟩ := by
    have hy : ∀ y : ℝ, c - y * b = 0 - y * b + c := fun y => by ring
    have h_is_glb := ρ.glb_characterization_of ⟨0, 0⟩ (upper_set 0 e) c b
    simp only [hy] at h_is_glb
    exact (ρ'.glb_characterization_of _ _ _ _).unique h_is_glb
  have existence_of_differentiable_determinant_function := relation_data_indexed_norm_entropy_fiber.submodule_correspondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => ⟨0, 0⟩) (μ := Unit)
    (Empty.elim : Empty → Tag E) (Empty.elim : Empty → Tag E) (0 : Matrix Unit Empty ℚ) 0 0
  simp only [pi_indexed_submodule, univ_eq_empty, sup_empty, bot_inf_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3, bot_sup_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id,
    relation_data_indexed_norm_entropy_fiber.low_of_unit_eq_K] at existence_of_differentiable_determinant_function
  have hrel := relation_data_indexed_norm_entropy_fiber.submodule_correspondence.rel_scaled_via_approx (c := ⟨Real.exp c, (Real.exp_pos c).le⟩)
    (fun b a m => NNReal.eq (h.integral_scaling_preserves_relation.col b a m c)) (ρ.compatibility_of_under_morphism ρ' ⟨0, 0⟩ (upper_set 0 e) 0 b) existence_of_differentiable_determinant_function
  rw [h_k_g_snd] at hrel
  rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos c).le]
  exact hrel

private theorem rho_shift_bound (e : E) (c b δ : ℝ) (hδ : 0 ≤ δ) :
    ρ.color_indicator e b ⟨e, c - δ⟩ ≤ ρ.color_indicator e (b + δ) ⟨e, c - δ⟩ ⊔ ρ.color_indicator e b ⟨0, c + b⟩ := by
  have hcell : ρ.color_indicator (-e) (-(b + δ)) ⟨e, c - δ⟩ ⊓ ρ.color_indicator e b ⟨e, c - δ⟩ ≤ ρ.color_indicator e b ⟨0, c + b⟩ := by
    refine (le_inf inf_le_right (inf_le_left.trans ?_)).trans (h.rho_inf_U_K_le_rho ρ e b ⟨e, c - δ⟩ ⟨0, c + b⟩)
    have hh : c - δ - -(b + δ) = c + b := by ring
    simpa only [add_neg_cancel, hh] using ρ.le_U_unit_step_join_K_zero (-e) (-(b + δ)) ⟨e, c - δ⟩
  refine le_trans ?_ (sup_le_sup_left hcell _)
  rw [← sup_inf_assoc_of_le _ (ρ.antitone_in_b e _ (le_add_of_nonneg_right hδ)), h.symmetric_join_eq_U_K ρ]
  exact le_inf (ρ.le_U_a_join_K_zero _ _ _) le_rfl

private theorem rho_shift_iterated_bound (e : E) (c b δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    ρ.color_indicator e b ⟨e, c - δ⟩ ≤ ρ.color_indicator e (b + n * δ) ⟨e, c - δ⟩ ⊔
      ((range n).image fun j : ℕ => b + j * δ).sup fun t => ρ.color_indicator e t ⟨0, c + t⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, image_insert, sup_insert, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← sup_assoc]
    exact ih.trans (sup_le_sup_right (h.rho_shift_bound ρ e c _ δ hδ) _)

private theorem rho_atTop (e : E) (a : Tag E) :
    ρ.M.corner_distance_structure atTop (fun b : ℝ => ρ.color_indicator e b a) fun _ => ρ.K ⟨0, 0⟩ := by
  have hU : ρ.M.corner_distance_structure atTop (fun b : ℝ => ρ.U ⟨a.c + e, a.h - b⟩) fun _ => ρ.K ⟨0, 0⟩ :=
    h.cone_sum_comparison ρ (tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_right _ _
      (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)))
  exact (hU.sup_subspace_bound (.monotone_first (.of_forall fun _ => le_rfl))).mono (.of_forall fun b => ρ.le_U_unit_step_join_K_zero e b a)
    (.of_forall fun _ => le_rfl)

private theorem rho_nhdsGT (ξ : E) (c : ℝ) :
    ρ.M.corner_distance_structure (𝓝[>] 0) (fun _ => ρ.U ⟨ξ, c⟩) fun δ : ℝ => ρ.U ⟨ξ, c - δ⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hf : Continuous fun δ : ℝ =>
      ENNReal.ofReal (Real.exp (c - 0 + ‖ξ - 0‖ ^ 2 / 2) - Real.exp (c - δ - 0 + ‖ξ - 0‖ ^ 2 / 2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  refine .rel_tendsto_zero_imp_converges ((hf.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun δ hδ => ?_)
  have hle : ρ.U ⟨ξ, c - δ⟩ ≤ ρ.U ⟨ξ, c⟩ := ρ.monotone_map_x ⟨rfl, sub_le_self c (le_of_lt hδ)⟩
  have bound_add_diophantine_approximation_bounds_7 := ρ.M.rel_add (le_sup_right : ρ.K ⟨0, 0⟩ ≤ _) (sup_le_sup_right hle (ρ.K ⟨0, 0⟩))
  rw [ρ.M.rel_sup_right_eq_submodule_relation_properties, ρ.M.rel_sup_right_eq_submodule_relation_properties, h.M_rel_U_K_formula, h.M_rel_U_K_formula] at bound_add_diophantine_approximation_bounds_7
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, bound_add_diophantine_approximation_bounds_7, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  exact ρ.M.rel_monotone_left le_sup_left _

theorem rho_finite_cover_bound (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨e, c⟩) ((B.sup fun b => ρ.color_indicator e b ⟨0, c + b⟩) ⊔ ρ.K ⟨0, 0⟩) ≤ ε := by
  have h_eps_div_three_pos : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨δ, h_delta_bound_4, hδ⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 (h.rho_nhdsGT ρ e c) _ h_eps_div_three_pos).and eventually_mem_nhdsWithin).exists
  obtain ⟨b, hb⟩ := (ENNReal.tendsto_nhds_zero.1 (h.rho_atTop ρ (-e) ⟨e, c - δ⟩) _ h_eps_div_three_pos).exists
  have h_intro_var_17 : Tendsto (fun n : ℕ => -b + n * δ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  obtain ⟨n, hn⟩ := (h_intro_var_17.eventually (ENNReal.tendsto_nhds_zero.1 (h.rho_atTop ρ e ⟨e, c - δ⟩) _ h_eps_div_three_pos)).exists
  refine ⟨(range n).image fun j : ℕ => -b + j * δ, ?_⟩
  set T := ((range n).image fun j : ℕ => -b + j * δ).sup fun t => ρ.color_indicator e t ⟨0, c + t⟩
  have hcover : ρ.U ⟨e, c - δ⟩ ⊔ ρ.K ⟨0, 0⟩ ≤
      T ⊔ (ρ.color_indicator e (-b + n * δ) ⟨e, c - δ⟩ ⊔ ρ.color_indicator (-e) b ⟨e, c - δ⟩) := by
    rw [← h.symmetric_join_eq_U_K ρ e (-b), neg_neg, ← sup_assoc, sup_comm T]
    exact sup_le_sup_right (h.rho_shift_iterated_bound ρ e c (-b) δ (le_of_lt hδ) n) _
  have h_rel_sup_le := (ρ.M.rel_sup_add_le _ _ _ _).trans (add_le_add hn hb)
  rw [sup_idem] at h_rel_sup_le
  calc ρ.M.rel (ρ.U ⟨e, c⟩) (T ⊔ ρ.K ⟨0, 0⟩)
      ≤ ε / 3 + (ε / 3 + ε / 3) := by
        refine (ρ.M.rel_triangle_ineq _ _ _).trans (add_le_add h_delta_bound_4 ((ρ.M.rel_monotone_left hcover _).trans ?_))
        refine (ρ.M.rel_sup_add_le _ _ _ _).trans ?_
        rwa [ρ.M.rel_self_zero_ultrafilter_limit_completeness, zero_add]
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

end gaussian_convexity_structure
end entropy_decomposition_determinant.indexed_norm_entropy_fiber

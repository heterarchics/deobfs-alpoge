module

public import Proofs.ball_limit_convexity
public import Proofs.step_function_structure

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space step_function_structure_entropy_decomposition_determinant
namespace ring_like_structure_on_relation

structure pure_filter_structure (T : ring_like_structure_on_relation) (𝔏 : Type) [valued_complete_lattice 𝔏] where
  sub_unit_has_trivial_valuation : top_val 𝔏 = 1
  d_minus : 𝔏 →o T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit
  pure : ∀ S, T.is_admissible_sub (d_minus S)
  h_rank_eq_val : ∀ S, T.rank_in_subset (d_minus S) = val S

namespace pure_filter_structure
variable {T : ring_like_structure_on_relation}

theorem zero_in_level_set : T.o ∈ T.L Unit := sub_pow_unit_eq_id T.o ▸ T.T_o_in_C_unit Unit
theorem zero_in_cone : T.o ∈ T.C Unit := T.pointwise_bound Unit zero_in_level_set
theorem point_projection_of_identity : (chain_of_boxes.o : T.tonorm_structure_entropy_decomposition_determinant.X).pt.1 = T.o := sub_pow_unit_eq_id T.o
theorem shift_inverse_relation (r : ℝ) (A : T.L Unit) : (shifted_valued_lattice.shift r A).1 = T.power_sum_product_bound (-r) A.1 := by
  rw [T.h_power_shift, neg_neg]; rfl
theorem rank_of_lattice_unit : shifted_valued_lattice.rank (T.L Unit) = 1 := by
  change ((Fintype.card Unit : ℕ) : ℝ) = 1
  simp
theorem injectivity_of_point_map {F G : T.tonorm_structure_entropy_decomposition_determinant.X} (h : F.pt.1 = G.pt.1) : F = G := chain_of_boxes.ext (Subtype.ext h)
theorem monotonicity_of_indexed_map {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.tonorm_structure_entropy_decomposition_determinant.atom_2 A ≤ T.tonorm_structure_entropy_decomposition_determinant.atom_2 B :=
  (T.tonorm_structure_entropy_decomposition_determinant.rank_strictMono_x ι).monotone (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) h
theorem shift_neg_left_inv {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.power_sum_product_bound (-c) (T.power_sum_product_bound c A) = A := by
  rw [← sum_le_exp_ge_two _ _ hA, neg_add_cancel, shift_zero_eq_id_shift_lift_convexity hA]
theorem hausdorff_dist_eq_sub_inf (F G : T.tonorm_structure_entropy_decomposition_determinant.X) (r : ℝ) :
    chain_of_boxes.cross_rel F G r = T.tonorm_structure_entropy_decomposition_determinant.atom_2 F.pt.1 - T.tonorm_structure_entropy_decomposition_determinant.atom_2 (F.pt.1 ⊓ T.power_sum_product_bound (-r) G.pt.1) := by
  rw [← shift_inverse_relation]; rfl
theorem hausdorff_dist_eq_sup_sub (F G : T.tonorm_structure_entropy_decomposition_determinant.X) (r : ℝ) :
    chain_of_boxes.cross_rel F G r = T.tonorm_structure_entropy_decomposition_determinant.atom_2 (F.pt.1 ⊔ T.power_sum_product_bound (-r) G.pt.1) - T.tonorm_structure_entropy_decomposition_determinant.atom_2 (T.power_sum_product_bound (-r) G.pt.1) := by
  rw [← shift_inverse_relation, chain_of_boxes.cross_rel, valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_2]; rfl

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (P : T.pure_filter_structure 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem step_mem_chain (S : 𝔏) : P.d_minus S ∈ T.C Unit := (P.pure S).1
theorem indicator_le_top (S : 𝔏) : P.d_minus S ≤ T.o := sub_pow_unit_eq_id T.o ▸ (P.pure S).2.1
theorem colon_top_eq_top : P.d_minus ⊤ = T.o := by
  rw [← sub_pow_unit_eq_id T.o]
  refine (P.pure ⊤).eq_of_le_and_rev_le top_submodule_is_full_rank.1 (P.pure ⊤).2.1 ?_
  rw [top_submodule_is_full_rank.2, P.h_rank_eq_val, ← top_val, P.sub_unit_has_trivial_valuation]
  simp
theorem lattice_map_bot_is_bot : P.d_minus ⊥ = ⊥ :=
  (bot_is_linear_with_zero.1.eq_of_le_and_rev_le (P.pure ⊥) bot_le (by rw [bot_is_linear_with_zero.2, P.h_rank_eq_val, valued_complete_lattice.val_bot])).symm

def integral_as_lub (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.power_sum_product_bound (-β) (P.d_minus (s β))) n

theorem integral_exists_in_L (hs : step_function_structure_orthogonal_pair_lattice_steps s) : ∃ n ∈ T.L Unit, P.integral_as_lub s n ∧ T.tonorm_structure_entropy_decomposition_determinant.atom_2 n = ∫ β, tag_of s β := by
  have e : (fun β => T.rank_in_subset (P.d_minus (s β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) = tag_of s := by
    funext β
    simp [tag_of, P.h_rank_eq_val, P.sub_unit_has_trivial_valuation]
  have anti : Antitone fun β => P.d_minus (s β) := P.d_minus.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, sup, atom_2⟩ := exists_lub_full_integral (fun β => P.pure (s β)) anti (e ▸ hs.step_function_kernel_integrable)
  obtain ⟨a, ha⟩ := hs.low
  exact ⟨n, hn, is_lub_of_antitone_family (fun β => P.pure (s β)) anti ⟨a, by rw [ha, P.colon_top_eq_top, sub_pow_unit_eq_id]⟩ sup hn, e ▸ atom_2⟩

variable {P}
theorem integral_as_lub.le (h : P.integral_as_lub s n) (β : ℝ) : T.power_sum_product_bound (-β) (P.d_minus (s β)) ≤ n := h.1 (mem_range_self β)
theorem integral_as_lub.le_of_log_le_log (h : P.integral_as_lub s n) {U : T.Sub Unit} (hU : ∀ β, T.power_sum_product_bound (-β) (P.d_minus (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem integral_as_lub.app_mem_L (h : P.integral_as_lub s n) (hs : step_function_structure_orthogonal_pair_lattice_steps s) : n ∈ T.L Unit :=
  let ⟨_, hm, h', _⟩ := P.integral_exists_in_L hs
  h'.unique h ▸ hm
theorem integral_as_lub.integral_lub_mem_C (h : P.integral_as_lub s n) (hs : step_function_structure_orthogonal_pair_lattice_steps s) : n ∈ T.C Unit := T.pointwise_bound Unit (h.app_mem_L hs)
theorem integral_as_lub.atom_2 (h : P.integral_as_lub s n) (hs : step_function_structure_orthogonal_pair_lattice_steps s) : T.tonorm_structure_entropy_decomposition_determinant.atom_2 n = ∫ β, tag_of s β :=
  let ⟨_, _, h', ratio_le_sum_cross⟩ := P.integral_exists_in_L hs
  h'.unique h ▸ ratio_le_sum_cross
theorem integral_as_lub.mono (h : P.integral_as_lub s n) (h' : P.integral_as_lub s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.le_of_log_le_log fun β => ((shift_le_iff _ (P.step_mem_chain _) (P.step_mem_chain _)).2 (P.d_minus.monotone (le β))).trans (h'.le β)

private theorem integral_as_lub.k_le_two_r_pow_k {c : ℝ} (h : P.integral_as_lub (fun β => s (β - c)) n') (h' : P.integral_as_lub s n)
    (hn : n ∈ T.C Unit) : n' ≤ T.power_sum_product_bound (-c) n :=
  h.le_of_log_le_log fun β => by
    rw [show -β = -c + -(β - c) by ring, sum_le_exp_ge_two _ _ (P.step_mem_chain _)]
    exact (shift_le_iff _ (T.power_in_span _ _ (P.step_mem_chain _)) hn).2 (h'.le _)

theorem integral_as_lub.power_sum_product_bound (h : P.integral_as_lub s n) (hs : step_function_structure_orthogonal_pair_lattice_steps s) (c : ℝ) : P.integral_as_lub (fun β => s (β - c)) (T.power_sum_product_bound (-c) n) := by
  obtain ⟨m, hm, h', -⟩ := P.integral_exists_in_L (hs.sub_2 c)
  have h_pos_expr := T.pointwise_bound Unit hm
  have back : n ≤ T.power_sum_product_bound (- -c) m := integral_as_lub.k_le_two_r_pow_k (s := fun β => s (β - c)) (by simpa using h) h' h_pos_expr
  have := (shift_le_iff (-c) (h.integral_lub_mem_C hs) (T.power_in_span _ _ h_pos_expr)).2 back
  rw [neg_neg, shift_neg_left_inv h_pos_expr] at this
  rwa [le_antisymm this (h'.k_le_two_r_pow_k h (h.integral_lub_mem_C hs))]

theorem integral_as_lub.sup_2 (h : P.integral_as_lub s n) (h' : P.integral_as_lub s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.integral_as_lub (fun β => s β ⊔ s' β) (n ⊔ n') := by
  have e : ∀ β, T.power_sum_product_bound (-β) (P.d_minus (s β ⊔ s' β)) = T.power_sum_product_bound (-β) (P.d_minus (s β)) ⊔ T.power_sum_product_bound (-β) (P.d_minus (s' β)) := fun β => by
    rw [← shift_sup_x _ (P.step_mem_chain _) (P.step_mem_chain _)]
    rcases cmp β with le | le
    · rw [sup_eq_right.2 le, sup_eq_right.2 (P.d_minus.monotone le)]
    · rw [sup_eq_left.2 le, sup_eq_left.2 (P.d_minus.monotone le)]
  refine ⟨forall_mem_range.2 fun β => (e β).trans_le (sup_le_sup (h.le β) (h'.le β)), fun U hU => ?_⟩
  have hU' := fun β => (e β).ge.trans (hU (mem_range_self β))
  exact sup_le (h.le_of_log_le_log fun β => le_sup_left.trans (hU' β)) (h'.le_of_log_le_log fun β => le_sup_right.trans (hU' β))

theorem integral_as_lub.bounded_point_existence (h : P.integral_as_lub s n) (hs : step_function_structure_orthogonal_pair_lattice_steps s) : ∃ F : T.tonorm_structure_entropy_decomposition_determinant.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.exists_extend_R
  refine ring_like_structure_on_relation.bounded_point_existence (h.app_mem_L hs) (φ := R) ⟨?_, h.le_of_log_le_log fun β => ?_⟩
  · simpa only [low _ le_rfl, P.colon_top_eq_top, neg_neg] using h.le (-R)
  · rcases le_total β R with hβ | hβ
    · exact ((shift_le_iff _ (P.step_mem_chain _) zero_in_cone).2 (P.indicator_le_top _)).trans (shift_antitone_in_t (neg_le_neg hβ) zero_in_cone)
    · rw [high β hβ, P.lattice_map_bot_is_bot, shift_bot_x]
      exact bot_le

theorem step_bound_zero : P.integral_as_lub (0 : step_function_structure_entropy_decomposition_determinant 𝔏).step T.o := by
  refine ⟨forall_mem_range.2 fun β => ?_, fun U hU => ?_⟩
  · rw [zero_step_eq_ite]
    split_ifs with h
    · rw [P.colon_top_eq_top]
      exact T.pow_le_pow_of_le_exponent_algebraic_independence_heights_3 _ (neg_nonneg.2 h) _ zero_in_cone
    · rw [P.lattice_map_bot_is_bot, shift_bot_x]
      exact bot_le
  · simpa only [zero_step_eq_ite, le_refl, ite_true, P.colon_top_eq_top, neg_zero, shift_zero_eq_id_shift_lift_convexity zero_in_cone] using hU (mem_range_self 0)

variable {y y' : step_function_structure_entropy_decomposition_determinant 𝔏} {F G : T.tonorm_structure_entropy_decomposition_determinant.X}

theorem integral_as_lub.tree_distance_le_step_distance (h : P.integral_as_lub y.step F.pt.1) (h' : P.integral_as_lub y'.step G.pt.1) (hy : step_function_structure_orthogonal_pair_lattice_steps y.step)
    (hy' : step_function_structure_orthogonal_pair_lattice_steps y'.step) (r : ℝ) : chain_of_boxes.cross_rel F G r ≤ step_function_structure_entropy_decomposition_determinant.cross_rel y y' r := by
  obtain ⟨m, hm, hj, atom_2⟩ := P.integral_exists_in_L (hy.combine_x (hy'.sub_2 r))
  have le : m ≤ F.pt.1 ⊓ T.power_sum_product_bound (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono (h'.power_sum_product_bound hy' r) fun _ => inf_le_right)
  rw [hausdorff_dist_eq_sub_inf, step_function_structure_entropy_decomposition_determinant.cross_rel, hy.integral_rel_via_inf (hy'.sub_2 r), ← atom_2, h.atom_2 hy]
  exact sub_le_sub_left (monotonicity_of_indexed_map hm ((T.L Unit).inf_mem F.pt.2 (eval_of_le_member_in_le _ G.pt.2)) le) _

theorem integral_as_lub.dist_eq_drop (h : P.integral_as_lub y.step F.pt.1) (h' : P.integral_as_lub y'.step G.pt.1) (hy : step_function_structure_orthogonal_pair_lattice_steps y.step)
    (hy' : step_function_structure_orthogonal_pair_lattice_steps y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    chain_of_boxes.cross_rel F G r = step_function_structure_entropy_decomposition_determinant.cross_rel y y' r := by
  rw [hausdorff_dist_eq_sup_sub, step_function_structure_entropy_decomposition_determinant.cross_rel, hy.integral_rel_via_sup (hy'.sub_2 r), (h'.power_sum_product_bound hy' r).atom_2 (hy'.sub_2 r),
    (h.sup_2 (h'.power_sum_product_bound hy' r) fun _ => cmp _ _).atom_2 (hy.sup_2 (hy'.sub_2 r))]

theorem integral_as_lub.tree_dist_le_step_dist (h : P.integral_as_lub y.step F.pt.1) (h' : P.integral_as_lub y'.step G.pt.1) (hy : step_function_structure_orthogonal_pair_lattice_steps y.step)
    (hy' : step_function_structure_orthogonal_pair_lattice_steps y'.step) : dist F G ≤ dist y y' := by
  rw [chain_of_boxes.dist_integral_formula, step_function_structure_entropy_decomposition_determinant.dist_integral_formula]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (integral_mono
    ((chain_of_boxes.integrable_on_positive_reals_of_pair_function F G).add (chain_of_boxes.integrable_on_positive_reals_of_pair_function G F))
    ((hy.integrable_on_positive_reals_of_pair_function hy').add (hy'.integrable_on_positive_reals_of_pair_function hy)) fun r => ?_) zero_le_two)
  exact add_le_add (h.tree_distance_le_step_distance h' hy hy' r) (h'.tree_distance_le_step_distance h hy' hy r)

theorem integral_as_lub.lift_dist_eq_dist (h : P.integral_as_lub y.step F.pt.1) (h' : P.integral_as_lub y'.step G.pt.1) (hy : step_function_structure_orthogonal_pair_lattice_steps y.step)
    (hy' : step_function_structure_orthogonal_pair_lattice_steps y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  simp only [chain_of_boxes.dist_integral_formula, step_function_structure_entropy_decomposition_determinant.dist_integral_formula, h.dist_eq_drop h' hy hy' cmp, h'.dist_eq_drop h hy' hy fun a b => (cmp b a).symm]

theorem integral_as_lub.dist_to_origin_eq_step_norm (h : P.integral_as_lub y.step F.pt.1) (hy : step_function_structure_orthogonal_pair_lattice_steps y.step) : dist F chain_of_boxes.o = hermitian_norm y := by
  refine h.lift_dist_eq_dist (point_projection_of_identity (T := T) ▸ step_bound_zero) hy zero_at_zero_orthogonal_pair_lattice_steps.iterative_join fun a b => ?_
  rw [zero_step_eq_ite]
  split_ifs
  exacts [.inl le_top, .inr bot_le]

variable (P) in
theorem continuous_step_to_tree_map : ∃ step_function_map : step_function_structure_entropy_decomposition_determinant 𝔏 → T.tonorm_structure_entropy_decomposition_determinant.X, Continuous step_function_map ∧
    ∀ y : step_function_structure_entropy_decomposition_determinant 𝔏, (range y.step).Finite → P.integral_as_lub y.step (step_function_map y).pt.1 := by
  have ex : ∀ y : {y : step_function_structure_entropy_decomposition_determinant 𝔏 | (range y.step).Finite}, ∃ F : T.tonorm_structure_entropy_decomposition_determinant.X, P.integral_as_lub y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.integral_exists_in_L (finite_range_implies_step_function y.2)
    obtain ⟨F, rfl⟩ := hn.bounded_point_existence (finite_range_implies_step_function y.2)
    exact ⟨F, hn⟩
  choose f hf using ex
  have realized_L_lipschitz : LipschitzWith 1 f := LipschitzWith.mk_one fun y y' =>
    (hf y).tree_dist_le_step_dist (hf y') (finite_range_implies_step_function y.2) (finite_range_implies_step_function y'.2)
  refine ⟨finite_range_step_dense_orthogonal_pair_lattice_steps_2.extend f,
    (finite_range_step_dense_orthogonal_pair_lattice_steps_2.uniformContinuous_extend realized_L_lipschitz.uniformContinuous).continuous, fun y hy => ?_⟩
  rw [finite_range_step_dense_orthogonal_pair_lattice_steps_2.extend_eq realized_L_lipschitz.continuous ⟨y, hy⟩]
  exact hf ⟨y, hy⟩

end pure_filter_structure
end ring_like_structure_on_relation
end entropy_decomposition_determinant

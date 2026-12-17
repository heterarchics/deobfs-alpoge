module
public import Proofs.height_limit_bound
public import Proofs.lattice_step_functions

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space step_function_structure_entropy_decomposition_determinant
namespace ring_like_structure_on_relation

structure pure_filter_structure (T : ring_like_structure_on_relation) (𝔏 : Type) [valued_complete_lattice 𝔏] where
  sub_unit_trivial : lift_sum_formula 𝔏 = 1
  conjugate_tau : 𝔏 →o T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit
  pure : ∀ S, T.is_admissible_sub (conjugate_tau S)
  h_rank_eq_val : ∀ S, T.rank_in_subset (conjugate_tau S) = val S

namespace pure_filter_structure
variable {T : ring_like_structure_on_relation}

theorem zero_in_level_set : T.o ∈ T.L Unit := by simpa only [sub_pow_unit_eq_id] using T.o_in_C_unit Unit
theorem zero_in_cone : T.o ∈ T.C Unit := T.pointwise_bound Unit zero_in_level_set
theorem point_projection_of_identity : (chain_of_boxes.o : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X).pt.1 = T.o := sub_pow_unit_eq_id T.o
theorem shift_inverse_relation (r : ℝ) (A : T.L Unit) : (shifted_valued_lattice.shift r A).1 = T.nat_poly_bound_growth_bound_predicates (-r) A.1 := by
  rw [T.h_power_shift, neg_neg]; rfl
theorem unit_lattice_rank_one : shifted_valued_lattice.rank (T.L Unit) = 1 := by
  show ((Fintype.card Unit : ℕ) : ℝ) = 1; simp
theorem injectivity_of_point_map {F G : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (h : F.pt.1 = G.pt.1) : F = G := chain_of_boxes.ext (Subtype.ext h)
theorem lattice_norm_monotone {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 A ≤ T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 B := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (show (⟨A, hA⟩ : T.L ι) ≤ ⟨B, hB⟩ from h)
theorem shift_neg_left_inv {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.nat_poly_bound_growth_bound_predicates (-c) (T.nat_poly_bound_growth_bound_predicates c A) = A := by
  rw [← add_apply_2 _ _ hA, neg_add_cancel, shift_zero_eq_id_shift_lift_convexity hA]
theorem distance_formula_lower_form (F G : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (r : ℝ) :
    chain_of_boxes.cross_rel F G r = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 F.pt.1 - T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (F.pt.1 ⊓ T.nat_poly_bound_growth_bound_predicates (-r) G.pt.1) := by
  rw [chain_of_boxes.cross_rel, valued_lattice.rel, ← shift_inverse_relation]; rfl
theorem distance_formula_upper_form (F G : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (r : ℝ) :
    chain_of_boxes.cross_rel F G r = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (F.pt.1 ⊔ T.nat_poly_bound_growth_bound_predicates (-r) G.pt.1) - T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (T.nat_poly_bound_growth_bound_predicates (-r) G.pt.1) := by
  rw [chain_of_boxes.cross_rel, valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3, ← shift_inverse_relation]; rfl

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (P : T.pure_filter_structure 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem box_limit (S : 𝔏) : P.conjugate_tau S ∈ T.C Unit := (P.pure S).1
theorem b_image_le_T_o (S : 𝔏) : P.conjugate_tau S ≤ T.o := sub_pow_unit_eq_id T.o ▸ (P.pure S).2.1
theorem matrix_sub_top_eq_pow : P.conjugate_tau ⊤ = T.o := by
  have h := full_space_is_valid (T := T) (ι := Unit)
  rw [← sub_pow_unit_eq_id T.o]
  refine is_admissible_sub.antitone_eq_of_le (P.pure ⊤) h.1 (P.pure ⊤).2.1 ?_
  rw [h.2, P.h_rank_eq_val, show val (⊤ : 𝔏) = lift_sum_formula 𝔏 from rfl, P.sub_unit_trivial]; simp
theorem lattice_map_bot_is_bot : P.conjugate_tau ⊥ = ⊥ :=
  (is_admissible_sub.antitone_eq_of_le (bottom_is_valid (T := T) (ι := Unit)).1 (P.pure ⊥) bot_le
    (by rw [P.h_rank_eq_val, valued_complete_lattice.val_bot, (bottom_is_valid (T := T) (ι := Unit)).2])).symm

def integral_as_lub (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.nat_poly_bound_growth_bound_predicates (-β) (P.conjugate_tau (s β))) n

theorem zj_minus_delta_bound (hs : step_function_structure_orthogonal_pair_lattice_steps s) : ∃ n ∈ T.L Unit, P.integral_as_lub s n ∧ T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n = ∫ β, tag_of s β := by
  have e : ∀ b, (T.rank_in_subset (P.conjugate_tau (s b)) - if b < 0 then ((Fintype.card Unit : ℕ) : ℝ) else 0) = tag_of s b := fun b => by
    rw [P.h_rank_eq_val, tag_of, Fintype.card_unit, Nat.cast_one, ← P.sub_unit_trivial]
  have anti : Antitone fun b => P.conjugate_tau (s b) := P.conjugate_tau.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, hc, boolean_component_weight⟩ := exists_minimal_integral (fun b => P.pure (s b)) anti (by simpa only [e] using hs.integrable_of_condition)
  obtain ⟨a, ha⟩ := hs.low
  refine ⟨n, hn, isLUB_of_antitone_extreme (fun b => P.pure (s b)) anti
    ⟨a, (congrArg P.conjugate_tau ha).trans (P.matrix_sub_top_eq_pow.trans (sub_pow_unit_eq_id T.o).symm)⟩ hc hn, ?_⟩
  simpa only [e] using boolean_component_weight

variable {P}
theorem integral_as_lub.le (h : P.integral_as_lub s n) (β : ℝ) : T.nat_poly_bound_growth_bound_predicates (-β) (P.conjugate_tau (s β)) ≤ n := h.1 (mem_range_self β)
theorem integral_as_lub.integral_lub_minimal (h : P.integral_as_lub s n) {U : T.Sub Unit} (hU : ∀ β, T.nat_poly_bound_growth_bound_predicates (-β) (P.conjugate_tau (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem integral_as_lub.step_function_in_lower_set (h : P.integral_as_lub s n) (hs : step_function_structure_orthogonal_pair_lattice_steps s) : n ∈ T.L Unit := by
  obtain ⟨m, hm, hj, -⟩ := P.zj_minus_delta_bound hs
  rwa [IsLUB.unique h hj]
theorem integral_as_lub.step_function_in_upper_set (h : P.integral_as_lub s n) (hs : step_function_structure_orthogonal_pair_lattice_steps s) : n ∈ T.C Unit := T.pointwise_bound _ (h.step_function_in_lower_set hs)
theorem integral_as_lub.atom_2 (h : P.integral_as_lub s n) (hs : step_function_structure_orthogonal_pair_lattice_steps s) : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n = ∫ β, tag_of s β := by
  obtain ⟨m, -, hj, boolean_component_weight⟩ := P.zj_minus_delta_bound hs
  rwa [IsLUB.unique h hj]
theorem integral_as_lub.mono (h : P.integral_as_lub s n) (h' : P.integral_as_lub s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.integral_lub_minimal fun β => ((strict_mono_iff _ (P.box_limit _) (P.box_limit _)).2 (P.conjugate_tau.monotone (le β))).trans (h'.le β)

theorem integral_as_lub.nat_poly_bound_growth_bound_predicates (h : P.integral_as_lub s n) (hs : step_function_structure_orthogonal_pair_lattice_steps s) (c : ℝ) : P.integral_as_lub (fun β => s (β - c)) (T.nat_poly_bound_growth_bound_predicates (-c) n) := by
  obtain ⟨m, -, hm, -⟩ := P.zj_minus_delta_bound (hs.sub_2 c)
  have hn := h.step_function_in_upper_set hs
  have h_pos_expr := hm.step_function_in_upper_set (hs.sub_2 c)
  suffices e : m = T.nat_poly_bound_growth_bound_predicates (-c) n by rwa [← e]
  refine le_antisymm (hm.integral_lub_minimal fun β => ?_) ?_
  · rw [show -β = -c + -(β - c) by ring, add_apply_2 _ _ (P.box_limit _)]
    exact (strict_mono_iff _ (T.power_in_span _ _ (P.box_limit _)) hn).2 (h.le _)
  · have : n ≤ T.nat_poly_bound_growth_bound_predicates c m := h.integral_lub_minimal fun β => by
      have := (strict_mono_iff c (T.power_in_span _ _ (P.box_limit _)) h_pos_expr).2 (hm.le (β + c))
      rwa [← add_apply_2 _ _ (P.box_limit _), add_sub_cancel_right, show c + -(β + c) = -β by ring] at this
    exact ((strict_mono_iff _ hn (T.power_in_span _ _ h_pos_expr)).2 this).trans_eq (shift_neg_left_inv h_pos_expr c)

theorem integral_as_lub.height_sup_le_bounded_arithmetic_instances_3 (h : P.integral_as_lub s n) (h' : P.integral_as_lub s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.integral_as_lub (fun β => s β ⊔ s' β) (n ⊔ n') := by
  constructor
  · rintro _ ⟨β, rfl⟩
    rcases cmp β with c | c
    · exact (sup_eq_right.2 c ▸ h'.le β).trans le_sup_right
    · exact (sup_eq_left.2 c ▸ h.le β).trans le_sup_left
  · intro U hU
    have mono := fun {a b : 𝔏} (e : a ≤ b) β => (strict_mono_iff (-β) (P.box_limit a) (P.box_limit b)).2 (P.conjugate_tau.monotone e)
    exact sup_le (h.integral_lub_minimal fun β => (mono le_sup_left β).trans (hU (mem_range_self β)))
      (h'.integral_lub_minimal fun β => (mono le_sup_right β).trans (hU (mem_range_self β)))

theorem integral_as_lub.maximal_ideal_quotient (h : P.integral_as_lub s n) (hs : step_function_structure_orthogonal_pair_lattice_steps s) : ∃ F : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.extend_rank_function
  refine ring_like_structure_on_relation.maximal_ideal_quotient (h.step_function_in_lower_set hs) (φ := R) ⟨?_, h.integral_lub_minimal fun β => ?_⟩
  · have := h.le (-R)
    rwa [neg_neg, low _ le_rfl, P.matrix_sub_top_eq_pow] at this
  · rcases le_total β R with hβ | hβ
    · exact ((strict_mono_iff _ (P.box_limit _) zero_in_cone).2 (P.b_image_le_T_o _)).trans
        (antitone_in_time (neg_le_neg hβ) zero_in_cone)
    · rw [high _ hβ, P.lattice_map_bot_is_bot, shift_preserves_bot]; exact bot_le

theorem zero_has_witness : P.integral_as_lub (0 : step_function_structure_entropy_decomposition_determinant 𝔏).step T.o := by
  constructor
  · rintro _ ⟨β, rfl⟩
    dsimp only
    rw [zero_step_in_distinguished_subset]
    split_ifs with hβ
    · rw [P.matrix_sub_top_eq_pow]; exact T.infl_bound_via _ (neg_nonneg.2 hβ) _ zero_in_cone
    · rw [P.lattice_map_bot_is_bot, shift_preserves_bot]; exact bot_le
  · intro U hU
    have := hU (mem_range_self (0 : ℝ))
    simpa only [zero_step_in_distinguished_subset, le_refl, ↓reduceIte, P.matrix_sub_top_eq_pow, neg_zero, shift_zero_eq_id_shift_lift_convexity zero_in_cone] using this

variable {y y' : step_function_structure_entropy_decomposition_determinant 𝔏} {F G : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}

theorem integral_as_lub.tower_distance_le_step_distance (h : P.integral_as_lub y.step F.pt.1) (h' : P.integral_as_lub y'.step G.pt.1) (hy : step_function_structure_orthogonal_pair_lattice_steps y.step)
    (hy' : step_function_structure_orthogonal_pair_lattice_steps y'.step) (r : ℝ) : chain_of_boxes.cross_rel F G r ≤ step_function_structure_entropy_decomposition_determinant.cross_rel y y' r := by
  have hm := h'.nat_poly_bound_growth_bound_predicates hy' r
  obtain ⟨k, hk, hj, boolean_component_weight⟩ := P.zj_minus_delta_bound (hy.good_map_inter (hy'.sub_2 r))
  have le : k ≤ F.pt.1 ⊓ T.nat_poly_bound_growth_bound_predicates (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono hm fun _ => inf_le_right)
  have := lattice_norm_monotone hk ((T.L Unit).inf_mem F.pt.2 (eval_of_le_member_in_le _ G.pt.2)) le
  rw [distance_formula_lower_form, h.atom_2 hy, step_function_structure_entropy_decomposition_determinant.cross_rel, hy.integral_rel_eq_diff_inf (hy'.sub_2 r)]
  linarith

theorem integral_as_lub.eq_drop (h : P.integral_as_lub y.step F.pt.1) (h' : P.integral_as_lub y'.step G.pt.1) (hy : step_function_structure_orthogonal_pair_lattice_steps y.step)
    (hy' : step_function_structure_orthogonal_pair_lattice_steps y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    chain_of_boxes.cross_rel F G r = step_function_structure_entropy_decomposition_determinant.cross_rel y y' r := by
  have hm := h'.nat_poly_bound_growth_bound_predicates hy' r
  have hsup := h.height_sup_le_bounded_arithmetic_instances_3 hm fun β => cmp β (β - r)
  rw [distance_formula_upper_form, hsup.atom_2 (hy.height_sup_le_bounded_arithmetic_instances_3 (hy'.sub_2 r)), hm.atom_2 (hy'.sub_2 r), step_function_structure_entropy_decomposition_determinant.cross_rel,
    hy.integral_rel_eq_diff_sup (hy'.sub_2 r)]

theorem integral_as_lub.limit_is_lipschitz (h : P.integral_as_lub y.step F.pt.1) (h' : P.integral_as_lub y'.step G.pt.1) (hy : step_function_structure_orthogonal_pair_lattice_steps y.step)
    (hy' : step_function_structure_orthogonal_pair_lattice_steps y'.step) : dist F G ≤ dist y y' := by
  rw [chain_of_boxes.dist_eq_integral_sqrt, step_function_structure_entropy_decomposition_determinant.dist_eq_integral_sqrt]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono
    ((chain_of_boxes.integrable_on F G).add (chain_of_boxes.integrable_on G F)) ((hy.integrable_on hy').add
    (hy'.integrable_on hy)) fun r => add_le_add (h.tower_distance_le_step_distance h' hy hy' r) (h'.tower_distance_le_step_distance h hy' hy r)) zero_le_two)

theorem integral_as_lub.dist_low_eq_up (h : P.integral_as_lub y.step F.pt.1) (h' : P.integral_as_lub y'.step G.pt.1) (hy : step_function_structure_orthogonal_pair_lattice_steps y.step)
    (hy' : step_function_structure_orthogonal_pair_lattice_steps y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  rw [chain_of_boxes.dist_eq_integral_sqrt, step_function_structure_entropy_decomposition_determinant.dist_eq_integral_sqrt]
  simp only [h.eq_drop h' hy hy' cmp, h'.eq_drop h hy' hy fun a b => (cmp b a).symm]

theorem integral_as_lub.distance_to_origin_equals_measure (h : P.integral_as_lub y.step F.pt.1) (hy : step_function_structure_orthogonal_pair_lattice_steps y.step) : dist F chain_of_boxes.o = p_adic_norm_formula y := by
  have h0 : P.integral_as_lub (0 : step_function_structure_entropy_decomposition_determinant 𝔏).step (chain_of_boxes.o : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X).pt.1 := by rw [point_projection_of_identity]; exact zero_has_witness
  exact h.dist_low_eq_up h0 hy zero_orthogonal_pair_lattice_steps.iterative_join fun a b => by rw [zero_step_in_distinguished_subset]; split_ifs <;> simp

variable (P) in
theorem exists_continuous_lub_selector : ∃ step_function_map : step_function_structure_entropy_decomposition_determinant 𝔏 → T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, Continuous step_function_map ∧
    ∀ y : step_function_structure_entropy_decomposition_determinant 𝔏, (range y.step).Finite → P.integral_as_lub y.step (step_function_map y).pt.1 := by
  let S := {y : step_function_structure_entropy_decomposition_determinant 𝔏 | (range y.step).Finite}
  have ex : ∀ y : S, ∃ F : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, P.integral_as_lub y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.zj_minus_delta_bound (finite_range_step_implies y.2)
    obtain ⟨F, hF⟩ := hn.maximal_ideal_quotient (finite_range_step_implies y.2)
    exact ⟨F, hF ▸ hn⟩
  choose f hf using ex
  have minimizer_stability : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [NNReal.coe_one, one_mul]
    exact (hf y).limit_is_lipschitz (hf y') (finite_range_step_implies y.2) (finite_range_step_implies y'.2)
  have scaled_sequence_is_cauchy := isUniformInducing_val S
  have height_data_distance : DenseRange ((↑) : S → step_function_structure_entropy_decomposition_determinant 𝔏) := by rw [DenseRange, Subtype.range_coe]; exact finite_range_step_dense_orthogonal_pair_lattice_steps_3
  refine ⟨(scaled_sequence_is_cauchy.isDenseInducing height_data_distance).extend f,
    (uniformContinuous_uniformly_extend scaled_sequence_is_cauchy height_data_distance minimizer_stability.uniformContinuous).continuous, fun y hy => ?_⟩
  have e := uniformly_extend_of_ind scaled_sequence_is_cauchy height_data_distance minimizer_stability.uniformContinuous ⟨y, hy⟩
  exact (congrArg (fun F : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X => P.integral_as_lub y.step F.pt.1) e).mpr (hf ⟨y, hy⟩)

end pure_filter_structure
end ring_like_structure_on_relation
end entropy_decomposition_determinant

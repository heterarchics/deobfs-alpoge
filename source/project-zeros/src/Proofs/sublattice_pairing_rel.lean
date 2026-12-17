module
public import Proofs.empty_module_placeholder_3
public import Proofs.pow_submodule_relation

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.drop_distance_truncation
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}
    {n : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit}

theorem self_pair_zero (X : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : T.top_index X X = 0 := sub_self _

theorem of_le_neg_rel (h : X ≤ Y) : T.top_index X Y = -(T.rel Y X).toReal := by
  simp [ring_like_structure_on_relation.top_index, T.rel_zero_of_le h]

theorem of_le_pos_rel (h : Y ≤ X) : T.top_index X Y = (T.rel X Y).toReal := by
  simp [ring_like_structure_on_relation.top_index, T.rel_zero_of_le h]

theorem monotone_drop_distance_truncation_2 (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.top_index X S ≤ T.top_index Y S := by
  rw [ring_like_structure_on_relation.top_index, ring_like_structure_on_relation.top_index]
  linarith [ENNReal.toReal_mono hY (T.rel_monotone_left h S),
    ENNReal.toReal_mono hX (T.rel_antitone_right_submodule_relation_properties S h)]

theorem rel_transitive_finite {Z : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠
    ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_triangle_ineq X Y Z)

theorem rel_C_L_finite (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
    rel_transitive_finite (rel_ne_infinity_submodule_lattice_lift hX) (T.fin Y hY).2

theorem zero_mem_L : T.o ∈ T.L Unit := by simpa only [ring_like_structure_on_relation.sub_pow_unit_eq_id] using T.o_in_C_unit Unit

theorem step_norm_nonneg (S : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : 0 ≤ T.rank_in_subset S := ENNReal.toReal_nonneg

theorem rank_monotone_in_sub (hS' : T.is_admissible_sub S') (h : S ≤ S') : T.rank_in_subset S ≤ T.rank_in_subset S' :=
    ENNReal.toReal_mono (rel_C_L_finite hS'.1 (eval_of_le_member_in_le 1 (T.o_in_C_unit ι))) (T.rel_monotone_left h _)

theorem closure_of_valid_element_is_self (hS : T.is_admissible_sub S) : T.base_sum_embedding S = S :=
    le_antisymm (extreme_closure_le hS.1 hS le_rfl) (extreme_closure_properties hS.1 hS.2.1).2.1

theorem inf_absorption (hS : T.is_admissible_sub S) {r s : ℝ} (h : r ≤ s) : T.power_2 r S ⊓ T.power_2 s (T.o.pow ι) =
    T.power_2 s S := by
  rw [show s = r + (s - r) by ring, add_apply_2 _ _ pow_in_class, add_apply_2 _ _ hS.1,
    ← hS.2.2 (s - r) (sub_nonneg.2 h), inf_shift_lift_convexity _ hS.1 (T.power_in_span_2 _ _ pow_in_class)]

theorem rel_shift_pair (hS : T.is_admissible_sub S) (r s : ℝ) :
    T.rel (T.power_2 r S) (T.power_2 s S) = ENNReal.ofReal ((s - r) * T.rank_in_subset S) := by
  rcases le_total r s with h | h
  · have e := ring_like_structure_on_relation.rel_scaled_by_t r hS.1 (T.power_in_span_2 (s - r) S hS.1)
    rw [← add_apply_2 _ _ hS.1, show r + (s - r) = s by ring] at e
    rw [e, hS.rel_scaled_by_t (sub_nonneg.2 h)]
  · rw [T.rel_zero_of_le (antitone_in_time h hS.1), eq_comm, ENNReal.ofReal_eq_zero]
    nlinarith [step_norm_nonneg S]

theorem rel_shift_zero (hS : T.is_admissible_sub S) (r : ℝ) : T.rel (T.power_2 r S) S = ENNReal.ofReal (-r * T.rank_in_subset S) :=
    by
  simpa only [shift_zero_eq_id_shift_lift_convexity hS.1, zero_sub] using rel_shift_pair hS r 0

theorem rel_zero_shift (hS : T.is_admissible_sub S) (r : ℝ) : T.rel S (T.power_2 r S) = ENNReal.ofReal (r * T.rank_in_subset S) :=
    by
  simpa only [shift_zero_eq_id_shift_lift_convexity hS.1, sub_zero] using rel_shift_pair hS 0 r

theorem diff_shift_neg (hS : T.is_admissible_sub S) (φ : ℝ) : T.top_index (T.power_2 (-φ) S) S = φ * T.rank_in_subset S := by
  rw [ring_like_structure_on_relation.top_index, rel_shift_zero hS, rel_zero_shift hS, neg_neg, neg_mul, ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

theorem measure_subadditivity_drop_distance_truncation {S'' : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hS : T.is_admissible_sub S) (hS' : T.is_admissible_sub S') (hS'' : T.is_admissible_sub S'')
    (h : S ⊔ S' ≤ S'') :
    T.rank_in_subset S + T.rank_in_subset S' ≤ T.rank_in_subset S'' + T.rank_in_subset (S ⊓ S') := by
  have e := extreme_closure_modular_measure hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [closure_of_valid_element_is_self hS, closure_of_valid_element_is_self hS', closure_of_valid_element_is_self (hS.inf_2 hS')] at e
  linarith [rank_monotone_in_sub hS'' (extreme_closure_le ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem measure_map_bound (t : Matrix κ ι ℤ) {B : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hS : T.is_admissible_sub S)
    (hK : T.is_admissible_sub (S ⊓ preimage_2 t ⊥))
    (hB : T.is_admissible_sub B) (h : S.map t ≤ B) : T.rank_in_subset S ≤ T.rank_in_subset (S ⊓ preimage_2 t ⊥) + T.rank_in_subset B := by
  have e := measure_decomposition_via_map t hS.1 hS.2.1
  rw [closure_of_valid_element_is_self hS, closure_of_valid_element_is_self hK] at e
  linarith [rank_monotone_in_sub hB (extreme_closure_le (T.map_preserves t S hS.1) hB h)]

theorem rel_shift_pow_ne_infty (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.power_2 φ S) (n.pow ι) ≠
    ∞ := rel_C_L_finite (T.power_in_span_2 φ S hS.1) (ring_like_structure_on_relation.pow_mem_lattice hn)

theorem rel_translate_meet_translate_finite (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.power_2 φ S) (n.pow ι ⊓ T.power_2 φ S) ≠ ∞ := by
  rw [inf_comm, T.rel_inf_eq_rel]
  exact rel_shift_pow_ne_infty hS hn φ

theorem rel_le_shift_ne_infty (hS : T.is_admissible_sub S) {φ : ℝ} (h : X ≤ T.power_2 φ S) : T.rel X S ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [rel_shift_zero hS]) (T.rel_monotone_left h S)

theorem rel_pow_meet_shift_ne_infty (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel S (n.pow ι ⊓ T.power_2 φ S) ≠ ∞ :=
    rel_transitive_finite (by simp [rel_zero_shift hS]) (rel_translate_meet_translate_finite hS hn φ)

theorem diff_pow_meet_shift_neg (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.top_index (n.pow ι ⊓ T.power_2 (-φ) S) S =
    φ * T.rank_in_subset S - (T.rel (T.power_2 (-φ) S) (n.pow ι)).toReal := by
  have hQP : n.pow ι ⊓ T.power_2 (-φ) S ≤ T.power_2 (-φ) S := inf_le_right
  rw [distance_additivity ((T.rel_zero_of_le hQP).trans_ne ENNReal.zero_ne_top) (rel_translate_meet_translate_finite hS hn _)
      (rel_le_shift_ne_infty hS le_rfl) ((rel_zero_shift hS _).trans_ne ENNReal.ofReal_ne_top),
    of_le_neg_rel hQP, diff_shift_neg hS, inf_comm, T.rel_inf_eq_rel]
  ring

theorem diff_pow_meet_shift_neg_bound (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.top_index (n.pow ι ⊓ T.power_2 (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  have hP : T.power_2 (-φ) S ⊓ T.o.pow ι = S := by
    simpa only [shift_zero_eq_id_shift_lift_convexity pow_in_class, shift_zero_eq_id_shift_lift_convexity hS.1] using inf_absorption hS (neg_nonpos.2 h)
  have e : T.rel (n.pow ι ⊓ T.power_2 (-φ) S) S = T.rel (n.pow ι ⊓ T.power_2 (-φ) S) (T.o.pow ι) :=
    T.rel_meet_congr (by rw [inf_assoc, inf_assoc, hP, inf_eq_right.2 (hP.symm.le.trans inf_le_left)])
  rw [ring_like_structure_on_relation.top_index, e]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono (T.fin _ (ring_like_structure_on_relation.pow_mem_lattice hn)).1 (T.rel_monotone_left inf_le_left _))

theorem eq_G_minus (hS : T.is_admissible_sub S) {φ ψ : ℝ} (h : n ≤ T.power_2 (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.power_2 (-ψ) S = n.pow ι ⊓ T.power_2 (-φ) S := by
  have hn' : n.pow ι ≤ T.power_2 (-φ) (T.o.pow ι) :=
    (matroid_structure_entropy_decomposition_determinant_4.Sub.pow_monotone_submodule h).trans_eq (translate_pow_commutes _ (T.pointwise_bound Unit zero_mem_L)).symm
  rw [← inf_absorption hS (neg_le_neg hψ), inf_comm (T.power_2 (-ψ) S), ← inf_assoc, inf_eq_left.2 hn']

theorem shift_le_neg_shift_implies_nonneg {φ : ℝ} (h : T.power_2 φ T.o ≤ T.power_2 (-φ) T.o) : 0 ≤ φ := by
  obtain ⟨ho, hr⟩ := full_space_is_valid (T := T) (ι := Unit)
  rw [ring_like_structure_on_relation.sub_pow_unit_eq_id] at ho hr
  have e := rel_shift_pair ho φ (-φ)
  rw [T.rel_zero_of_le h, hr, Fintype.card_unit, Nat.cast_one, mul_one, eq_comm,
    ENNReal.ofReal_eq_zero] at e
  linarith

theorem rel_shift_pow_bound (hS : T.is_admissible_sub S) (hS' : T.is_admissible_sub S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.power_2 φ T.o ≤ n) : T.rel (T.power_2 (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.rank_in_subset S' - T.rank_in_subset S)) + T.rel (T.power_2 (-φ) S) (n.pow ι) := by
  have hn' : T.power_2 φ (T.o.pow ι) ≤ n.pow ι :=
    (translate_pow_commutes _ (T.pointwise_bound Unit zero_mem_L)).trans_le (matroid_structure_entropy_decomposition_determinant_4.Sub.pow_monotone_submodule hn)
  refine (T.rel_triangle_ineq _ (T.power_2 (-φ) S ⊔ n.pow ι) _).trans ?_
  rw [T.rel_sup_right_eq_submodule_relation_properties]
  refine add_le_add_left ((T.rel_antitone_right_submodule_relation_properties _ (sup_le_sup_left hn' _)).trans ?_) _
  rw [T.join_shift (-φ) φ S hS.1, show φ - -φ = 2 * φ by ring,
    ring_like_structure_on_relation.rel_scaled_by_t _ hS'.1 (T.pointwise_bound ι (T.sup_power_mem _ S hS.1))]
  simpa only [inf_eq_right.2 h, ring_like_structure_on_relation.shift_join] using hS'.rel_scaled_le_bound hS (mul_nonneg zero_le_two hφ)

end entropy_decomposition_determinant.drop_distance_truncation

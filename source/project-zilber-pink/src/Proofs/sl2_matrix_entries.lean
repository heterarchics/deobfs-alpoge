module

public import Mathlib

@[expose] public section


open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open Matrix
section
variable {A : Type} [CommRing A]
def special_linear_group_lower_triangular (α : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, 0; α, 1], by simp [det_fin_two]⟩
def upper_unipotent_probabilistic_independence_bounds (β : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, β; 0, 1], by simp [det_fin_two]⟩
def diag_embed_units (t : Aˣ) : SpecialLinearGroup (Fin 2) A :=
  ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩
private theorem det_eq_one_probabilistic_independence_bounds (g : SpecialLinearGroup (Fin 2) A) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← det_fin_two]; exact g.2
private theorem sl2_ext_probabilistic_independence_bounds_3 {g k : SpecialLinearGroup (Fin 2) A} (h_val_bound_10 : g 0 0 = k 0 0)
    (height_zero_one_bound_2 : g 0 1 = k 0 1) (eval_sum_result : g 1 0 = k 1 0) (hd_one_one : g 1 1 = k 1 1) : g = k :=
  Subtype.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> assumption)
private theorem sl2_mul_entry_probabilistic_independence_bounds (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] private theorem lower_unipotent_00 (α : A) : special_linear_group_lower_triangular α 0 0 = 1 := rfl
@[simp] private theorem lower_unipotent_01 (α : A) : special_linear_group_lower_triangular α 0 1 = 0 := rfl
@[simp] private theorem lower_unipotent_10 (α : A) : special_linear_group_lower_triangular α 1 0 = α := rfl
@[simp] private theorem lower_unipotent_11 (α : A) : special_linear_group_lower_triangular α 1 1 = 1 := rfl
@[simp] private theorem upper_unipotent_00 (β : A) : upper_unipotent_probabilistic_independence_bounds β 0 0 = 1 := rfl
@[simp] private theorem upper_unipotent_01 (β : A) : upper_unipotent_probabilistic_independence_bounds β 0 1 = β := rfl
@[simp] private theorem upper_unipotent_10 (β : A) : upper_unipotent_probabilistic_independence_bounds β 1 0 = 0 := rfl
@[simp] private theorem upper_unipotent_11 (β : A) : upper_unipotent_probabilistic_independence_bounds β 1 1 = 1 := rfl
@[simp] private theorem diagonal_unit_00 (t : Aˣ) : diag_embed_units t 0 0 = (t⁻¹ : Aˣ) := rfl
@[simp] private theorem diagonal_unit_01 (t : Aˣ) : diag_embed_units t 0 1 = 0 := rfl
@[simp] private theorem diagonal_unit_10 (t : Aˣ) : diag_embed_units t 1 0 = 0 := rfl
@[simp] private theorem diag_embed_one_one (t : Aˣ) : diag_embed_units t 1 1 = t := rfl
private theorem sl2_decomposition (g : SpecialLinearGroup (Fin 2) A) (c' : A)
    (hc : g 1 0 * c' = 1) :
    g = upper_unipotent_probabilistic_independence_bounds ((g 0 0 - 1) * c') * special_linear_group_lower_triangular (g 1 0) * upper_unipotent_probabilistic_independence_bounds ((g 1 1 - 1) * c') := by
  have hd := det_eq_one_probabilistic_independence_bounds g
  apply sl2_ext_probabilistic_independence_bounds_3 <;> simp [sl2_mul_entry_probabilistic_independence_bounds]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-g 0 1 + c' * (g 0 0 + g 1 1 - g 0 0 * g 1 1 - 1)) * hc - c' * hd
  · linear_combination (1 - g 1 1) * hc
theorem sl2_generated_by_elementary_over_local_ring_probabilistic_independence_bounds_3 [IsLocalRing A] :
    Subgroup.closure (Set.range (special_linear_group_lower_triangular (A := A)) ∪ Set.range upper_unipotent_probabilistic_independence_bounds) = ⊤ := by
  set S := Set.range (special_linear_group_lower_triangular (A := A)) ∪ Set.range upper_unipotent_probabilistic_independence_bounds
  have hL (a : A) : special_linear_group_lower_triangular a ∈ Subgroup.closure S := Subgroup.subset_closure (.inl ⟨a, rfl⟩)
  have hU (b : A) : upper_unipotent_probabilistic_independence_bounds b ∈ Subgroup.closure S := Subgroup.subset_closure (.inr ⟨b, rfl⟩)
  have key (k : SpecialLinearGroup (Fin 2) A) (hk : IsUnit (k 1 0)) : k ∈ Subgroup.closure S := by
    obtain ⟨c, hc⟩ := hk
    rw [sl2_decomposition k ↑c⁻¹ (by rw [← hc, Units.mul_inv])]
    exact mul_mem (mul_mem (hU _) (hL _)) (hU _)
  refine eq_top_iff.2 fun g _ => ?_
  by_cases hc : IsUnit (g 1 0)
  · exact key g hc
  rw [show g = special_linear_group_lower_triangular (-1) * (special_linear_group_lower_triangular 1 * g) by apply sl2_ext_probabilistic_independence_bounds_3 <;> simp [sl2_mul_entry_probabilistic_independence_bounds]]
  refine mul_mem (hL _) (key _ ?_)
  have m (x : A) : x ∈ IsLocalRing.maximalIdeal A ↔ ¬IsUnit x := IsLocalRing.mem_maximalIdeal x
  simp only [sl2_mul_entry_probabilistic_independence_bounds, lower_unipotent_10, lower_unipotent_11, one_mul]
  by_contra h
  have h0 : g 0 0 ∈ IsLocalRing.maximalIdeal A := by
    simpa using Ideal.sub_mem _ ((m _).2 h) ((m _).2 hc)
  refine (m 1).1 ?_ isUnit_one
  rw [← det_eq_one_probabilistic_independence_bounds g]
  exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ h0) (Ideal.mul_mem_left _ _ ((m _).2 hc))
theorem sl2_upper_triangular_decomposition_probabilistic_independence_bounds_3 (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = diag_embed_units t * upper_unipotent_probabilistic_independence_bounds β := by
  have hd : g 1 1 * g 0 0 = 1 := by simpa [h, mul_comm] using det_eq_one_probabilistic_independence_bounds g
  have hi : (↑(Units.mkOfMulEqOne _ _ hd)⁻¹ : A) = g 0 0 := rfl
  refine ⟨Units.mkOfMulEqOne _ _ hd, g 1 1 * g 0 1, sl2_ext_probabilistic_independence_bounds_3 ?_ ?_ ?_ ?_⟩ <;>
    simp [sl2_mul_entry_probabilistic_independence_bounds, h, hi]
  all_goals first | rfl | linear_combination -g 0 1 * hd

end
def weyl_element {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]
private theorem entries_for_field {t : F} (ht : t ≠ 0) :
    weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds t 0 0 = 0 ∧ weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds t 0 1 = -t⁻¹ ∧
      weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds t 1 0 = t ∧ weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds t 1 1 = 0 := by
  simp [weyl_element, sl2_mul_entry_probabilistic_independence_bounds, ht]
theorem w_torus_formula (t : Fˣ) :
    weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds t * (weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds 1)⁻¹ = diag_embed_units t := by
  obtain ⟨a0, a1, a2, a3⟩ := entries_for_field t.ne_zero
  obtain ⟨index_three, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := entries_for_field (F := F) one_ne_zero
  rw [mul_inv_eq_iff_eq_mul]
  apply sl2_ext_probabilistic_independence_bounds_3 <;> simp [sl2_mul_entry_probabilistic_independence_bounds, *]
private theorem commutator_elementary_conjugation (a : F) :
    weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds 1 * upper_unipotent_probabilistic_independence_bounds (-a) = special_linear_group_lower_triangular a * weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds 1 := by
  obtain ⟨index_three, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := entries_for_field (F := F) one_ne_zero
  apply sl2_ext_probabilistic_independence_bounds_3 <;> simp [sl2_mul_entry_probabilistic_independence_bounds, *]

end

private structure additive_to_multiplicative_transfer_data {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  unit_val_mul : ∀ a b, u (a + b) = u a * u b
  additive_2 : ∀ a b, v (a + b) = v a * v b
  weyl_element_action : ∀ t ≠ 0, ∀ a, weyl_element u v t * u a = v (-a / t ^ 2) * weyl_element u v t
  weyl_conj_action : ∀ t ≠ 0, ∀ b, weyl_element u v t * v b = u (-(t ^ 2 * b)) * weyl_element u v t
  weyl_mult : ∀ s ≠ 0, ∀ t ≠ 0, weyl_element u v s * (weyl_element u v 1)⁻¹ * (weyl_element u v t * (weyl_element u v 1)⁻¹) =
    weyl_element u v (s * t) * (weyl_element u v 1)⁻¹
private def normalized_transfer_map {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G :=
  weyl_element u v t * (weyl_element u v 1)⁻¹
private def sl2_to_group_transfer {F G : Type} [Field F] [Group G] (u v : F → G)
    (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then normalized_transfer_map u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * weyl_element u v (g 1 0) * v (g 1 1 / g 1 0)

namespace additive_to_multiplicative_transfer_data
variable {F G : Type} [Field F] [Group G] {u v : F → G}
private theorem transfer_u_zero (R : additive_to_multiplicative_transfer_data u v) : u 0 = 1 := by simpa using R.unit_val_mul 0 0
private theorem transfer_data_v_zero_eq_one (R : additive_to_multiplicative_transfer_data u v) : v 0 = 1 := by simpa using R.additive_2 0 0
private theorem additive_map_neg_equals_inv (R : additive_to_multiplicative_transfer_data u v) (a : F) : u (-a) = (u a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.unit_val_mul, neg_add_cancel, R.transfer_u_zero])
private theorem second_map_neg_equals_inv (R : additive_to_multiplicative_transfer_data u v) (a : F) : v (-a) = (v a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.additive_2, neg_add_cancel, R.transfer_data_v_zero_eq_one])
private theorem w_neg_eq_inv (R : additive_to_multiplicative_transfer_data u v) (t : F) : weyl_element u v (-t) = (weyl_element u v t)⁻¹ := by
  simp only [weyl_element, inv_neg, neg_neg, R.additive_map_neg_equals_inv, R.second_map_neg_equals_inv]
  group
private theorem w_decomposition (R : additive_to_multiplicative_transfer_data u v) {t : F} (ht : t ≠ 0) :
    weyl_element u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.weyl_element_action t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp] at h
  rw [eq_mul_inv_of_mul_eq h, weyl_element]
  group
private theorem u_expansion (R : additive_to_multiplicative_transfer_data u v) {t : F} (ht : t ≠ 0) :
    u t = v t⁻¹ * weyl_element u v t * v t⁻¹ := by
  rw [R.w_decomposition ht, R.second_map_neg_equals_inv]
  group
private theorem w_one_mul_u_commute (R : additive_to_multiplicative_transfer_data u v) (a : F) :
    weyl_element u v 1 * u a = v (-a) * weyl_element u v 1 := by
  simpa using R.weyl_element_action 1 one_ne_zero a
private theorem w_one_mul_v_commute (R : additive_to_multiplicative_transfer_data u v) (b : F) :
    weyl_element u v 1 * v b = u (-b) * weyl_element u v 1 := by
  simpa using R.weyl_conj_action 1 one_ne_zero b
private theorem v_w_conjugation (R : additive_to_multiplicative_transfer_data u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * normalized_transfer_map u v t = normalized_transfer_map u v t * v (β * t ^ 2) := by
  have h1 := R.w_one_mul_u_commute (-(β * t ^ 2))
  have h2 := R.weyl_element_action t ht (-(β * t ^ 2))
  rw [neg_neg] at h1 h2
  rw [show β * t ^ 2 / t ^ 2 = β by field_simp] at h2
  rw [normalized_transfer_map, eq_mul_inv_of_mul_eq h1.symm, eq_mul_inv_of_mul_eq h2.symm]
  group
private theorem w_one_mul_w_eq_w_inv (R : additive_to_multiplicative_transfer_data u v) {t : F} (ht : t ≠ 0) :
    weyl_element u v 1 * normalized_transfer_map u v t = weyl_element u v t⁻¹ := by
  have wronskian_growth_bound (a : F) : weyl_element u v 1 * u a * (weyl_element u v 1)⁻¹ = v (-a) := by
    rw [R.w_one_mul_u_commute, mul_inv_cancel_right]
  have matrix_map_subtype (b : F) : weyl_element u v 1 * v (-b) * (weyl_element u v 1)⁻¹ = u b := by
    rw [R.w_one_mul_v_commute, neg_neg, mul_inv_cancel_right]
  have hn : weyl_element u v t = u t * v (-t⁻¹) * u t := rfl
  rw [R.w_decomposition (inv_ne_zero ht), inv_inv, ← matrix_map_subtype t⁻¹, ← wronskian_growth_bound t, normalized_transfer_map, hn]
  group
private theorem w_mul_eq_w_product (R : additive_to_multiplicative_transfer_data u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    weyl_element u v s * normalized_transfer_map u v t = weyl_element u v (s * t⁻¹) := by
  have e := R.weyl_mult s hs t⁻¹ (inv_ne_zero ht)
  rw [← mul_assoc] at e
  calc weyl_element u v s * normalized_transfer_map u v t
      = weyl_element u v s * (weyl_element u v 1)⁻¹ * (weyl_element u v 1 * normalized_transfer_map u v t) := by group
    _ = _ := by rw [R.w_one_mul_w_eq_w_inv ht]; exact mul_right_cancel e
private theorem w_one_mul_w_eq (R : additive_to_multiplicative_transfer_data u v) {t : F} (ht : t ≠ 0) :
    weyl_element u v 1 * weyl_element u v t = normalized_transfer_map u v (-t⁻¹) := by
  have h4 := R.weyl_mult (-1) (by simp) (-1) (by simp)
  simp only [mul_neg, mul_one, neg_neg, R.w_neg_eq_inv, mul_inv_cancel] at h4
  have e := R.w_mul_eq_w_product (inv_ne_zero ht) (neg_ne_zero.2 (one_ne_zero (α := F)))
  simp only [normalized_transfer_map, R.w_neg_eq_inv, inv_neg, inv_one, mul_neg, mul_one] at e
  have o := R.w_one_mul_w_eq_w_inv ht
  simp only [normalized_transfer_map] at o
  rw [normalized_transfer_map, R.w_neg_eq_inv, ← e, ← o, ← mul_one (weyl_element u v 1 * weyl_element u v t), ← h4]
  group

private theorem sl2f_decomposition_lower_zero {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    sl2_to_group_transfer u v g = normalized_transfer_map u v (g 1 1) * v (g 0 1 * g 1 1) := by
  simp [sl2_to_group_transfer, h]
private theorem sl2f_decomposition_lower_nonzero {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    sl2_to_group_transfer u v g = v (g 0 0 / g 1 0) * weyl_element u v (g 1 0) * v (g 1 1 / g 1 0) := by
  simp [sl2_to_group_transfer, h]
private theorem of_elementary (b : F) : sl2_to_group_transfer u v (upper_unipotent_probabilistic_independence_bounds b) = v b := by
  rw [sl2f_decomposition_lower_zero rfl]; simp [normalized_transfer_map]
private theorem one_eq_one_weyl_element_cocycle_identities (R : additive_to_multiplicative_transfer_data u v) : sl2_to_group_transfer u v 1 = 1 := by
  rw [sl2f_decomposition_lower_zero (by simp)]; simp [normalized_transfer_map, R.transfer_data_v_zero_eq_one]
private theorem map_one_eq_one_weyl_element_cocycle_identities (R : additive_to_multiplicative_transfer_data u v) :
    sl2_to_group_transfer u v (weyl_element special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds 1) = weyl_element u v 1 := by
  obtain ⟨h0, -, h1, h2⟩ := entries_for_field (F := F) one_ne_zero
  rw [sl2f_decomposition_lower_nonzero (by rw [h1]; exact one_ne_zero), h0, h1, h2]
  simp [R.transfer_data_v_zero_eq_one]
private theorem map_mul_scalar_left (R : additive_to_multiplicative_transfer_data u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    sl2_to_group_transfer u v (upper_unipotent_probabilistic_independence_bounds β * g) = v β * sl2_to_group_transfer u v g := by
  rcases eq_or_ne (g 1 0) 0 with h | h
  · have hd := det_eq_one_probabilistic_independence_bounds g
    rw [h, mul_zero, sub_zero] at hd
    rw [sl2f_decomposition_lower_zero (by simp [sl2_mul_entry_probabilistic_independence_bounds, h]), sl2f_decomposition_lower_zero h, ← mul_assoc,
      R.v_w_conjugation (right_ne_zero_of_mul_eq_one hd), mul_assoc, ← R.additive_2]
    congr 2 <;> simp [sl2_mul_entry_probabilistic_independence_bounds]; ring
  · rw [sl2f_decomposition_lower_nonzero (by simpa [sl2_mul_entry_probabilistic_independence_bounds] using h), sl2f_decomposition_lower_nonzero h, ← mul_assoc, ← mul_assoc,
      ← R.additive_2]
    congr 3
    all_goals simp [sl2_mul_entry_probabilistic_independence_bounds]
    field_simp
    ring
private theorem map_mul_identity_left (R : additive_to_multiplicative_transfer_data u v) (g : SpecialLinearGroup (Fin 2) F) :
    sl2_to_group_transfer u v (weyl_element special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds 1 * g) = weyl_element u v 1 * sl2_to_group_transfer u v g := by
  obtain ⟨w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := entries_for_field (F := F) one_ne_zero
  have e0 (j) : (weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds 1 * g) 0 j = -g 1 j := by simp [sl2_mul_entry_probabilistic_independence_bounds, w_is_grade_zero, w_of_EE_identity]
  have e1 (j) : (weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds 1 * g) 1 j = g 0 j := by simp [sl2_mul_entry_probabilistic_independence_bounds, w_of_WEx_identity, W_cubed_zero]
  have differentiability_of_matrix_determinant := det_eq_one_probabilistic_independence_bounds g
  rcases eq_or_ne (g 1 0) 0 with hc | hc
  · rw [hc, mul_zero, sub_zero] at differentiability_of_matrix_determinant
    have hd := right_ne_zero_of_mul_eq_one differentiability_of_matrix_determinant
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left differentiability_of_matrix_determinant
    rw [sl2f_decomposition_lower_nonzero (by rw [e1, ha]; exact inv_ne_zero hd), sl2f_decomposition_lower_zero hc, ← mul_assoc,
      R.w_one_mul_w_eq_w_inv hd, e0, e1, e1, ha, hc]
    simp [R.transfer_data_v_zero_eq_one]
  rcases eq_or_ne (g 0 0) 0 with ha | ha
  · have hb : g 0 1 = -(g 1 0)⁻¹ := by
      rw [ha, zero_mul, zero_sub] at differentiability_of_matrix_determinant
      field_simp
      linear_combination -differentiability_of_matrix_determinant
    rw [sl2f_decomposition_lower_zero (by rw [e1, ha]), sl2f_decomposition_lower_nonzero hc, ha, zero_div, R.transfer_data_v_zero_eq_one, one_mul,
      ← mul_assoc, R.w_one_mul_w_eq hc, e0, e1, hb]
    simp [div_eq_mul_inv]
  have hx : -(g 0 0 / g 1 0) ≠ 0 := by simp [ha, hc]
  have hc' : -(g 1 0)⁻¹ ≠ 0 := by simp [hc]
  rw [sl2f_decomposition_lower_nonzero (by rwa [e1]), sl2f_decomposition_lower_nonzero hc, ← mul_assoc, ← mul_assoc, R.w_one_mul_v_commute,
    R.u_expansion hx, mul_assoc _ (weyl_element u v 1), R.w_one_mul_w_eq hc, mul_assoc (_ * _) (v _),
    R.v_w_conjugation hc', ← mul_assoc, mul_assoc (v _) (weyl_element u v (-(g 0 0 / g 1 0))),
    R.w_mul_eq_w_product hx hc', mul_assoc _ (v _), ← R.additive_2, e0, e1, e1]
  congr 3 <;> field_simp
  all_goals linear_combination -differentiability_of_matrix_determinant
private def annihilator_set (R : additive_to_multiplicative_transfer_data u v) : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {x | ∀ g, sl2_to_group_transfer u v (x * g) = sl2_to_group_transfer u v x * sl2_to_group_transfer u v g}
  one_mem' g := by rw [one_mul, R.one_eq_one_weyl_element_cocycle_identities, one_mul]
  mul_mem' {x y} hx hy g := by rw [mul_assoc, hx, hy, hx, mul_assoc]
  inv_mem' {x} hx g := by
    have h₁ := hx (x⁻¹ * g)
    have h₂ := hx x⁻¹
    rw [mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel, R.one_eq_one_weyl_element_cocycle_identities] at h₂
    rw [h₁, ← mul_assoc, eq_inv_of_mul_eq_one_right h₂.symm, inv_mul_cancel, one_mul]
private theorem map_is_multiplicative (R : additive_to_multiplicative_transfer_data u v) (x g : SpecialLinearGroup (Fin 2) F) :
    sl2_to_group_transfer u v (x * g) = sl2_to_group_transfer u v x * sl2_to_group_transfer u v g := by
  have hU (b : F) : upper_unipotent_probabilistic_independence_bounds b ∈ R.annihilator_set := fun g => by
    rw [R.map_mul_scalar_left, of_elementary]
  have hW : weyl_element special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds 1 ∈ R.annihilator_set := fun g => by
    rw [R.map_mul_identity_left, R.map_one_eq_one_weyl_element_cocycle_identities]
  have : ⊤ ≤ R.annihilator_set := by
    rw [← sl2_generated_by_elementary_over_local_ring_probabilistic_independence_bounds_3 (A := F), Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · rw [eq_mul_inv_of_mul_eq (commutator_elementary_conjugation a).symm]
      exact mul_mem (mul_mem hW (hU _)) (inv_mem hW)
    · exact hU b
  exact this (Subgroup.mem_top x) g
private theorem map_of_unipotent (R : additive_to_multiplicative_transfer_data u v) (a : F) : sl2_to_group_transfer u v (special_linear_group_lower_triangular a) = u a := by
  have h := R.map_is_multiplicative (special_linear_group_lower_triangular a) (weyl_element special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds 1)
  rw [← commutator_elementary_conjugation, R.map_is_multiplicative, R.map_one_eq_one_weyl_element_cocycle_identities, of_elementary, R.w_one_mul_v_commute,
    neg_neg] at h
  exact (mul_right_cancel h).symm

end additive_to_multiplicative_transfer_data
theorem exists_homomorphism_extending_u_v {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (boolean_component_weight : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, weyl_element u v t * u a = v (-a / t ^ 2) * weyl_element u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, weyl_element u v t * v b = u (-(t ^ 2 * b)) * weyl_element u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, weyl_element u v s * (weyl_element u v 1)⁻¹ * (weyl_element u v t * (weyl_element u v 1)⁻¹) =
      weyl_element u v (s * t) * (weyl_element u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G,
      (∀ a, ρ (special_linear_group_lower_triangular a) = u a) ∧ ∀ b, ρ (upper_unipotent_probabilistic_independence_bounds b) = v b := by
  have R : additive_to_multiplicative_transfer_data u v := ⟨hu, boolean_component_weight, h₁, h₂, h₃⟩
  exact ⟨⟨⟨sl2_to_group_transfer u v, R.one_eq_one_weyl_element_cocycle_identities⟩, R.map_is_multiplicative⟩, R.map_of_unipotent,
    fun b => additive_to_multiplicative_transfer_data.of_elementary b⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds

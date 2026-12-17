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
def diagonal_unit (t : Aˣ) : SpecialLinearGroup (Fin 2) A := ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩

private theorem sl2_det_eq_one (g : SpecialLinearGroup (Fin 2) A) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [det_fin_two] at h

private theorem sl2_ext_probabilistic_independence_bounds_2 {g k : SpecialLinearGroup (Fin 2) A} (h_val_bound_8 : g 0 0 = k 0 0) (height_zero_one_bound : g 0 1 = k 0 1)
    (eval_sum_result : g 1 0 = k 1 0) (hd_one_one : g 1 1 = k 1 1) : g = k := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem sl2_mul_apply (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] private theorem lower_unipotent_00 (α : A) : special_linear_group_lower_triangular α 0 0 = 1 := rfl
@[simp] private theorem lower_unipotent_01 (α : A) : special_linear_group_lower_triangular α 0 1 = 0 := rfl
@[simp] private theorem lower_unipotent_10 (α : A) : special_linear_group_lower_triangular α 1 0 = α := rfl
@[simp] private theorem lower_unipotent_11 (α : A) : special_linear_group_lower_triangular α 1 1 = 1 := rfl
@[simp] private theorem upper_unipotent_00 (β : A) : upper_unipotent_probabilistic_independence_bounds β 0 0 = 1 := rfl
@[simp] private theorem upper_unipotent_01 (β : A) : upper_unipotent_probabilistic_independence_bounds β 0 1 = β := rfl
@[simp] private theorem upper_unipotent_10 (β : A) : upper_unipotent_probabilistic_independence_bounds β 1 0 = 0 := rfl
@[simp] private theorem upper_unipotent_11 (β : A) : upper_unipotent_probabilistic_independence_bounds β 1 1 = 1 := rfl
@[simp] private theorem diagonal_unit_00 (t : Aˣ) : diagonal_unit t 0 0 = (t⁻¹ : Aˣ) := rfl
@[simp] private theorem diagonal_unit_01 (t : Aˣ) : diagonal_unit t 0 1 = 0 := rfl
@[simp] private theorem diagonal_unit_10 (t : Aˣ) : diagonal_unit t 1 0 = 0 := rfl
@[simp] private theorem apply_one_one_eq_self (t : Aˣ) : diagonal_unit t 1 1 = t := rfl

private theorem sl2_factorization_with_c (g : SpecialLinearGroup (Fin 2) A) (c' : A) (hc : g 1 0 * c' = 1) :
    g = upper_unipotent_probabilistic_independence_bounds ((g 0 0 - 1) * c') * special_linear_group_lower_triangular (g 1 0) * upper_unipotent_probabilistic_independence_bounds ((g 1 1 - 1) * c') := by
  have hd := sl2_det_eq_one g
  apply sl2_ext_probabilistic_independence_bounds_2 <;> simp only [sl2_mul_apply, lower_unipotent_00, lower_unipotent_01, lower_unipotent_10, lower_unipotent_11, upper_unipotent_00, upper_unipotent_01,
    upper_unipotent_10, upper_unipotent_11]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-c') * hd - (g 0 1 + (g 0 0 - 1) * (g 1 1 - 1) * c') * hc
  · ring
  · linear_combination (1 - g 1 1) * hc

theorem sl2_generated_by_elementary_over_local_ring_probabilistic_independence_bounds_2 [IsLocalRing A] :
    Subgroup.closure (Set.range (special_linear_group_lower_triangular (A := A)) ∪ Set.range upper_unipotent_probabilistic_independence_bounds) = ⊤ := by
  set H := Subgroup.closure (Set.range (special_linear_group_lower_triangular (A := A)) ∪ Set.range upper_unipotent_probabilistic_independence_bounds)
  have hl : ∀ α : A, special_linear_group_lower_triangular α ∈ H := fun α => Subgroup.subset_closure (Or.inl ⟨α, rfl⟩)
  have hu : ∀ β : A, upper_unipotent_probabilistic_independence_bounds β ∈ H := fun β => Subgroup.subset_closure (Or.inr ⟨β, rfl⟩)
  have hunit : ∀ g : SpecialLinearGroup (Fin 2) A, IsUnit (g 1 0) → g ∈ H := by
    intro g hg
    obtain ⟨c', hc⟩ := hg.exists_right_inv
    rw [sl2_factorization_with_c g c' hc]
    exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  rw [eq_top_iff]
  intro g _
  have hsum : IsUnit (g 0 0 * g 1 1 + g 1 0 * -g 0 1) := by
    rw [show g 0 0 * g 1 1 + g 1 0 * -g 0 1 = 1 by linear_combination sl2_det_eq_one g]
    exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with ha | hc
  · obtain ⟨a', ha'⟩ := (isUnit_of_mul_isUnit_left ha).exists_right_inv
    have hmem : special_linear_group_lower_triangular ((1 - g 1 0) * a') * g ∈ H := by
      apply hunit
      rw [show (special_linear_group_lower_triangular ((1 - g 1 0) * a') * g) 1 0 = 1 by
        rw [sl2_mul_apply, lower_unipotent_10, lower_unipotent_11]
        linear_combination (1 - g 1 0) * ha']
      exact isUnit_one
    exact (H.mul_mem_cancel_left (hl _)).1 hmem
  · exact hunit g (isUnit_of_mul_isUnit_left hc)

theorem sl2_upper_triangular_decomposition_probabilistic_independence_bounds_2 (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = diagonal_unit t * upper_unipotent_probabilistic_independence_bounds β := by
  have hd : g 0 0 * g 1 1 = 1 := by linear_combination sl2_det_eq_one g + g 0 1 * h
  refine ⟨⟨g 1 1, g 0 0, by rw [mul_comm, hd], hd⟩, g 0 1 * g 1 1, ?_⟩
  apply sl2_ext_probabilistic_independence_bounds_2 <;> simp only [sl2_mul_apply, diagonal_unit_00, diagonal_unit_01, diagonal_unit_10, apply_one_one_eq_self, upper_unipotent_00, upper_unipotent_01,
    upper_unipotent_10, upper_unipotent_11, Units.inv_mk]
  · ring
  · linear_combination (-g 0 1) * hd
  · rw [h]; ring
  · ring
end
def weyl_element {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]

private theorem weyl_element_matrix_entries {t : F} (ht : t ≠ 0) :
    weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds t 0 0 = 0 ∧ weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds t 0 1 = -t⁻¹ ∧
      weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds t 1 0 = t ∧ weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds t 1 1 = 0 := by
  simp only [weyl_element, sl2_mul_apply, lower_unipotent_00, lower_unipotent_01, lower_unipotent_10, lower_unipotent_11, upper_unipotent_00, upper_unipotent_01,
    upper_unipotent_10, upper_unipotent_11]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem torus_ratio_formula (t : Fˣ) :
    weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds t * (weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds 1)⁻¹ = diagonal_unit t := by
  obtain ⟨h_weyl_entries_2, h_bound_43, t10, t11⟩ := weyl_element_matrix_entries t.ne_zero
  obtain ⟨h_weyl_entry_2, h_weyl_entries, h_weyl_entry_3, h_weyl_entry⟩ := weyl_element_matrix_entries (one_ne_zero (α := F))
  rw [mul_inv_eq_iff_eq_mul]
  apply sl2_ext_probabilistic_independence_bounds_2 <;> simp [sl2_mul_apply, h_weyl_entries_2, h_bound_43, t10, t11, h_weyl_entry_2, h_weyl_entries, h_weyl_entry_3, h_weyl_entry]

private theorem weyl_one_commutes_with_elementary (a : F) :
    weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds 1 * upper_unipotent_probabilistic_independence_bounds (-a) = special_linear_group_lower_triangular a * weyl_element (special_linear_group_lower_triangular (A := F)) upper_unipotent_probabilistic_independence_bounds 1 := by
  obtain ⟨h_weyl_entry_2, h_weyl_entries, h_weyl_entry_3, h_weyl_entry⟩ := weyl_element_matrix_entries (one_ne_zero (α := F))
  apply sl2_ext_probabilistic_independence_bounds_2 <;> simp [sl2_mul_apply, h_weyl_entry_2, h_weyl_entries, h_weyl_entry_3, h_weyl_entry]
end

private structure additive_pair_structure {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  unit_val_mul : ∀ a b, u (a + b) = u a * u b
  additive : ∀ a b, v (a + b) = v a * v b
  weyl_element_action : ∀ t ≠ 0, ∀ a, weyl_element u v t * u a = v (-a / t ^ 2) * weyl_element u v t
  weyl_conj_action : ∀ t ≠ 0, ∀ b, weyl_element u v t * v b = u (-(t ^ 2 * b)) * weyl_element u v t
  weyl_mult : ∀ s ≠ 0, ∀ t ≠ 0, weyl_element u v s * (weyl_element u v 1)⁻¹ * (weyl_element u v t * (weyl_element u v 1)⁻¹) =
    weyl_element u v (s * t) * (weyl_element u v 1)⁻¹

private def normalized_weyl_element {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := weyl_element u v t * (weyl_element u v 1)⁻¹

private def sl2_to_group_homomorphism {F G : Type} [Field F] [Group G] (u v : F → G) (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then normalized_weyl_element u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * weyl_element u v (g 1 0) * v (g 1 1 / g 1 0)

namespace additive_pair_structure
variable {F G : Type} [Field F] [Group G] {u v : F → G}

private theorem additive_pair_u_zero (R : additive_pair_structure u v) : u 0 = 1 := by
  have h := R.unit_val_mul 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem additive_pair_v_zero (R : additive_pair_structure u v) : v 0 = 1 := by
  have h := R.additive 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem additive_pair_u_neg (R : additive_pair_structure u v) (a : F) : u (-a) = (u a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.unit_val_mul, neg_add_cancel, R.additive_pair_u_zero]

private theorem additive_pair_v_neg (R : additive_pair_structure u v) (a : F) : v (-a) = (v a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.additive, neg_add_cancel, R.additive_pair_v_zero]

private theorem weyl_element_neg_inverse (R : additive_pair_structure u v) (t : F) : weyl_element u v (-t) = (weyl_element u v t)⁻¹ := by
  simp only [weyl_element, inv_neg, R.additive_pair_u_neg, R.additive_pair_v_neg, _root_.mul_inv_rev, mul_assoc]

private theorem neg_inverse_identity (R : additive_pair_structure u v) {t : F} (ht : t ≠ 0) : weyl_element u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.weyl_element_action t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp, mul_inv_eq_iff_eq_mul.symm] at h
  calc weyl_element u v t = weyl_element u v t * u t * (u t)⁻¹ := by group
    _ = v (-t⁻¹) * weyl_element u v t * (u t)⁻¹ := by rw [← h];  group
    _ = v (-t⁻¹) * u t * v (-t⁻¹) := by rw [weyl_element]; group

private theorem u_from (R : additive_pair_structure u v) {t : F} (ht : t ≠ 0) : u t = v t⁻¹ * weyl_element u v t * v t⁻¹ := by
  rw [R.neg_inverse_identity ht, R.additive_pair_v_neg]
  group

private theorem one_commutes_u (R : additive_pair_structure u v) (a : F) : weyl_element u v 1 * u a = v (-a) * weyl_element u v 1 := by
  simpa using R.weyl_element_action 1 one_ne_zero a

private theorem one_commutes_v (R : additive_pair_structure u v) (b : F) : weyl_element u v 1 * v b = u (-b) * weyl_element u v 1 := by
  simpa using R.weyl_conj_action 1 one_ne_zero b

private theorem v_commutes (R : additive_pair_structure u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * normalized_weyl_element u v t = normalized_weyl_element u v t * v (β * t ^ 2) := by
  have h₁ := R.weyl_element_action t ht (-(β * t ^ 2))
  have h₂ := R.one_commutes_u (-(β * t ^ 2))
  rw [show - -(β * t ^ 2) / t ^ 2 = β by field_simp] at h₁
  rw [neg_neg] at h₂
  calc v β * normalized_weyl_element u v t = weyl_element u v t * u (-(β * t ^ 2)) * (weyl_element u v 1)⁻¹ := by rw [h₁, normalized_weyl_element, mul_assoc]
    _ = normalized_weyl_element u v t * (weyl_element u v 1 * u (-(β * t ^ 2))) * (weyl_element u v 1)⁻¹ := by rw [normalized_weyl_element]; group
    _ = normalized_weyl_element u v t * v (β * t ^ 2) := by rw [h₂]; group

private theorem one_mul_weyl_element_cocycle_identities_2 (R : additive_pair_structure u v) {t : F} (ht : t ≠ 0) :
    weyl_element u v 1 * normalized_weyl_element u v t = weyl_element u v t⁻¹ := by
  have hu := R.one_commutes_u t
  have boolean_component_weight := R.one_commutes_v (-t⁻¹)
  rw [neg_neg] at boolean_component_weight
  rw [R.neg_inverse_identity (inv_ne_zero ht), inv_inv, normalized_weyl_element, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  calc weyl_element u v 1 * weyl_element u v t = weyl_element u v 1 * u t * v (-t⁻¹) * u t := by simp only [weyl_element, mul_assoc]
    _ = v (-t) * (weyl_element u v 1 * v (-t⁻¹)) * u t := by rw [hu]; group
    _ = v (-t) * u t⁻¹ * (weyl_element u v 1 * u t) := by rw [boolean_component_weight]; group
    _ = v (-t) * u t⁻¹ * v (-t) * weyl_element u v 1 := by rw [hu]; group

private theorem mul_weyl_element_cocycle_identities (R : additive_pair_structure u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    weyl_element u v s * normalized_weyl_element u v t = weyl_element u v (s * t⁻¹) := by
  have h := R.weyl_mult s hs t⁻¹ (inv_ne_zero ht)
  calc weyl_element u v s * normalized_weyl_element u v t = weyl_element u v s * (weyl_element u v 1)⁻¹ * (weyl_element u v 1 * normalized_weyl_element u v t) := by group
    _ = weyl_element u v s * (weyl_element u v 1)⁻¹ * (weyl_element u v t⁻¹ * (weyl_element u v 1)⁻¹) * weyl_element u v 1 := by
      rw [R.one_mul_weyl_element_cocycle_identities_2 ht]; group
    _ = weyl_element u v (s * t⁻¹) := by rw [h]; group

private theorem one_mul_weyl_element_cocycle_identities_3 (R : additive_pair_structure u v) {t : F} (ht : t ≠ 0) :
    weyl_element u v 1 * weyl_element u v t = normalized_weyl_element u v (-t⁻¹) := by
  have hneg : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have h_weyl_neg_inv : weyl_element u v (-1) = (weyl_element u v 1)⁻¹ := R.weyl_element_neg_inverse 1
  have h_house_bound_2 := R.weyl_mult (-1) hneg (-1) hneg
  rw [h_weyl_neg_inv, neg_mul_neg, one_mul, mul_inv_cancel] at h_house_bound_2
  have H_product_rule := R.weyl_mult t⁻¹ (inv_ne_zero ht) (-1) hneg
  rw [h_weyl_neg_inv, mul_neg_one] at H_product_rule
  calc weyl_element u v 1 * weyl_element u v t = weyl_element u v 1 * normalized_weyl_element u v t * weyl_element u v 1 * 1 := by rw [normalized_weyl_element]; group
    _ = weyl_element u v t⁻¹ * weyl_element u v 1 *
        ((weyl_element u v 1)⁻¹ * (weyl_element u v 1)⁻¹ * ((weyl_element u v 1)⁻¹ * (weyl_element u v 1)⁻¹)) := by
      rw [R.one_mul_weyl_element_cocycle_identities_2 ht, h_house_bound_2]
    _ = normalized_weyl_element u v (-t⁻¹) := by rw [normalized_weyl_element, ← H_product_rule]; group

private theorem cocycle_lower_zero {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    sl2_to_group_homomorphism u v g = normalized_weyl_element u v (g 1 1) * v (g 0 1 * g 1 1) := ite_eq_left h

private theorem cocycle_lower_nonzero {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    sl2_to_group_homomorphism u v g = v (g 0 0 / g 1 0) * weyl_element u v (g 1 0) * v (g 1 1 / g 1 0) := ite_eq_right h

private theorem cocycle_of (b : F) : sl2_to_group_homomorphism u v (upper_unipotent_probabilistic_independence_bounds b) = v b := by
  rw [cocycle_lower_zero (upper_unipotent_10 b)]
  simp [normalized_weyl_element]

private theorem cocycle_one_eq_one (R : additive_pair_structure u v) : sl2_to_group_homomorphism u v 1 = 1 := by
  have h : (1 : SpecialLinearGroup (Fin 2) F) = upper_unipotent_probabilistic_independence_bounds 0 := by apply sl2_ext_probabilistic_independence_bounds_2 <;> simp
  rw [h, cocycle_of, R.additive_pair_v_zero]

private theorem cocycle_one (R : additive_pair_structure u v) : sl2_to_group_homomorphism u v (weyl_element special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds 1) = weyl_element u v 1 := by
  obtain ⟨h_weyl_entry_2, -, h_weyl_entry_3, h_weyl_entry⟩ := weyl_element_matrix_entries (one_ne_zero (α := F))
  rw [cocycle_lower_nonzero (by rw [h_weyl_entry_3]; exact one_ne_zero), h_weyl_entry_2, h_weyl_entry_3, h_weyl_entry]
  simp [R.additive_pair_v_zero]

private theorem cocycle_scalar_mul (R : additive_pair_structure u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    sl2_to_group_homomorphism u v (upper_unipotent_probabilistic_independence_bounds β * g) = v β * sl2_to_group_homomorphism u v g := by
  have block_matrix_product_first_entry : (upper_unipotent_probabilistic_independence_bounds β * g) 0 0 = g 0 0 + β * g 1 0 := by simp [sl2_mul_apply]
  have h_upper_unipotent_apply : (upper_unipotent_probabilistic_independence_bounds β * g) 0 1 = g 0 1 + β * g 1 1 := by simp [sl2_mul_apply]
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : (upper_unipotent_probabilistic_independence_bounds β * g) 1 0 = g 1 0 := by simp [sl2_mul_apply]
  have h_block_one : (upper_unipotent_probabilistic_independence_bounds β * g) 1 1 = g 1 1 := by simp [sl2_mul_apply]
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      intro hd
      simpa [hc, hd] using sl2_det_eq_one g
    rw [cocycle_lower_zero hc, cocycle_lower_zero (frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant.trans hc), h_upper_unipotent_apply, h_block_one, ← mul_assoc, R.v_commutes hd, mul_assoc,
      ← R.additive]
    congr 2
    ring
  · rw [cocycle_lower_nonzero hc, cocycle_lower_nonzero (frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant ▸ hc), block_matrix_product_first_entry, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one, ← mul_assoc, ← mul_assoc, ← R.additive]
    congr 3
    field_simp
    ring

private theorem cocycle_one_mul (R : additive_pair_structure u v) (g : SpecialLinearGroup (Fin 2) F) :
    sl2_to_group_homomorphism u v (weyl_element special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds 1 * g) = weyl_element u v 1 * sl2_to_group_homomorphism u v g := by
  obtain ⟨h_weyl_entry_2, h_weyl_entries, h_weyl_entry_3, h_weyl_entry⟩ := weyl_element_matrix_entries (one_ne_zero (α := F))
  set W : SpecialLinearGroup (Fin 2) F := weyl_element special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds 1
  have block_matrix_product_first_entry : (W * g) 0 0 = -g 1 0 := by simp [sl2_mul_apply, h_weyl_entry_2, h_weyl_entries]
  have h_upper_unipotent_apply : (W * g) 0 1 = -g 1 1 := by simp [sl2_mul_apply, h_weyl_entry_2, h_weyl_entries]
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : (W * g) 1 0 = g 0 0 := by simp [sl2_mul_apply, h_weyl_entry_3, h_weyl_entry]
  have h_block_one : (W * g) 1 1 = g 0 1 := by simp [sl2_mul_apply, h_weyl_entry_3, h_weyl_entry]
  have det_bound_divisibility := sl2_det_eq_one g
  by_cases hc : g 1 0 = 0
  ·
    have block_sign_matrix : g 0 0 * g 1 1 = 1 := by linear_combination det_bound_divisibility + g 0 1 * hc
    have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one block_sign_matrix
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left block_sign_matrix
    rw [cocycle_lower_zero hc, cocycle_lower_nonzero (frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant ▸ left_ne_zero_of_mul_eq_one block_sign_matrix), block_matrix_product_first_entry, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one, hc, neg_zero,
      zero_div, R.additive_pair_v_zero, one_mul, ← mul_assoc, R.one_mul_weyl_element_cocycle_identities_2 hd, ha, div_inv_eq_mul]
  by_cases ha : g 0 0 = 0
  ·
    have hb : g 0 1 = -(g 1 0)⁻¹ := by
      field_simp
      linear_combination -det_bound_divisibility + g 1 1 * ha
    rw [cocycle_lower_nonzero hc, cocycle_lower_zero (frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant.trans ha), h_upper_unipotent_apply, h_block_one, ha, zero_div, R.additive_pair_v_zero, one_mul, ← mul_assoc,
      R.one_mul_weyl_element_cocycle_identities_3 hc, hb, neg_mul_neg, div_eq_mul_inv]
  ·
    have hs : -(g 0 0 / g 1 0) ≠ 0 := neg_ne_zero.2 (div_ne_zero ha hc)
    have ht : -(g 1 0)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hc)
    have hleft : (-(g 0 0 / g 1 0))⁻¹ = -g 1 0 / g 0 0 := by field_simp
    have hmid : -(g 0 0 / g 1 0) * (-(g 1 0)⁻¹)⁻¹ = g 0 0 := by field_simp
    have hright : -g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2 + g 1 1 / g 1 0 = g 0 1 / g 0 0 := by
      field_simp
      linear_combination det_bound_divisibility
    rw [cocycle_lower_nonzero hc, cocycle_lower_nonzero (frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant ▸ ha), block_matrix_product_first_entry, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one]
    symm
    calc weyl_element u v 1 * (v (g 0 0 / g 1 0) * weyl_element u v (g 1 0) * v (g 1 1 / g 1 0))
        = weyl_element u v 1 * v (g 0 0 / g 1 0) * weyl_element u v (g 1 0) * v (g 1 1 / g 1 0) := by group
      _ = u (-(g 0 0 / g 1 0)) * (weyl_element u v 1 * weyl_element u v (g 1 0)) * v (g 1 1 / g 1 0) := by
        rw [R.one_commutes_v]; group
      _ = v (-g 1 0 / g 0 0) * weyl_element u v (-(g 0 0 / g 1 0)) * (v (-g 1 0 / g 0 0) * normalized_weyl_element u v (-(g 1 0)⁻¹)) *
          v (g 1 1 / g 1 0) := by
        rw [R.u_from hs, R.one_mul_weyl_element_cocycle_identities_3 hc, hleft]; group
      _ = v (-g 1 0 / g 0 0) * (weyl_element u v (-(g 0 0 / g 1 0)) * normalized_weyl_element u v (-(g 1 0)⁻¹)) *
          (v (-g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2) * v (g 1 1 / g 1 0)) := by
        rw [R.v_commutes ht]; group
      _ = v (-g 1 0 / g 0 0) * weyl_element u v (g 0 0) * v (g 0 1 / g 0 0) := by
        rw [R.mul_weyl_element_cocycle_identities hs ht, hmid, ← R.additive, hright]

private def cocycle_hom_subgroup (R : additive_pair_structure u v) : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {x | ∀ g, sl2_to_group_homomorphism u v (x * g) = sl2_to_group_homomorphism u v x * sl2_to_group_homomorphism u v g}
  one_mem' g := by rw [one_mul, R.cocycle_one_eq_one, one_mul]
  mul_mem' {x y} hx hy g := by rw [mul_assoc, hx, hy, hx, mul_assoc]
  inv_mem' {x} hx g := by
    have h₁ := hx (x⁻¹ * g)
    have h₂ := hx x⁻¹
    rw [mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel, R.cocycle_one_eq_one] at h₂
    rw [h₁, ← mul_assoc, eq_inv_of_mul_eq_one_right h₂.symm, inv_mul_cancel, one_mul]

private theorem sl2_rep_map_mul_homomorphism (R : additive_pair_structure u v) (x g : SpecialLinearGroup (Fin 2) F) :
    sl2_to_group_homomorphism u v (x * g) = sl2_to_group_homomorphism u v x * sl2_to_group_homomorphism u v g := by
  have h_vanishes_2 : ∀ β : F, upper_unipotent_probabilistic_independence_bounds β ∈ R.cocycle_hom_subgroup := fun β g => by
    rw [R.cocycle_scalar_mul, cocycle_of]
  have h_weyl_in_cocycle : weyl_element special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds (1 : F) ∈ R.cocycle_hom_subgroup := fun g => by
    rw [R.cocycle_one_mul, R.cocycle_one]
  have h_psi_sub_deriv : ∀ a : F, special_linear_group_lower_triangular a ∈ R.cocycle_hom_subgroup := fun a => by
    rw [← R.cocycle_hom_subgroup.mul_mem_cancel_right h_weyl_in_cocycle, ← weyl_one_commutes_with_elementary]
    exact R.cocycle_hom_subgroup.mul_mem h_weyl_in_cocycle (h_vanishes_2 _)
  have htop : ⊤ ≤ R.cocycle_hom_subgroup := by
    rw [← sl2_generated_by_elementary_over_local_ring_probabilistic_independence_bounds_2, Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    exacts [h_psi_sub_deriv a, h_vanishes_2 b]
  exact htop (Subgroup.mem_top x) g

private theorem sl2_rep_map_generator (R : additive_pair_structure u v) (a : F) : sl2_to_group_homomorphism u v (special_linear_group_lower_triangular a) = u a := by
  have h := congrArg (sl2_to_group_homomorphism u v) (weyl_one_commutes_with_elementary a)
  rw [R.sl2_rep_map_mul_homomorphism, R.sl2_rep_map_mul_homomorphism, R.cocycle_one, cocycle_of, R.one_commutes_v, neg_neg] at h
  exact (mul_right_cancel h).symm
end additive_pair_structure

theorem sl2_rep_extension_exists {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (boolean_component_weight : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, weyl_element u v t * u a = v (-a / t ^ 2) * weyl_element u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, weyl_element u v t * v b = u (-(t ^ 2 * b)) * weyl_element u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, weyl_element u v s * (weyl_element u v 1)⁻¹ * (weyl_element u v t * (weyl_element u v 1)⁻¹) =
      weyl_element u v (s * t) * (weyl_element u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G, (∀ a, ρ (special_linear_group_lower_triangular a) = u a) ∧ ∀ b, ρ (upper_unipotent_probabilistic_independence_bounds b) = v b :=
  have R : additive_pair_structure u v := ⟨hu, boolean_component_weight, h₁, h₂, h₃⟩
  ⟨MonoidHom.mk' (sl2_to_group_homomorphism u v) R.sl2_rep_map_mul_homomorphism, R.sl2_rep_map_generator, additive_pair_structure.cocycle_of⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds

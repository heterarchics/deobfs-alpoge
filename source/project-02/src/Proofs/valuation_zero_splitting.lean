import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace valuation_zero_splitting

section valuation_subring_data_reduced_basis_valuation

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F)
include hC

theorem valuation_zero_nonzero_element {a : F} (ha : P.upper_tail_sup 0 a) (frame_derivative_formula : P.val a ≠ 0) : a ≠ 0 ∧ P.to_fin_conversion a = 0 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact frame_derivative_formula ((P.val_eq_zero_iff_nonunit hC ha).mpr (Or.inl rfl))
  exact ⟨ha0, (P.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC ha0 ha).mp frame_derivative_formula⟩

theorem valuation_zero_mul {a a' : F} (ha : P.upper_tail_sup 0 a) (ha' : P.upper_tail_sup 0 a') : P.upper_tail_sup 0 (a * a') := by
  simpa using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ha ha'

theorem valuation_zero_linear_combination {x x' a1 a2 : F} (e : k) (hx : P.upper_tail_sup 0 x) (hx' : P.upper_tail_sup 0 x') (h1 : P.upper_tail_sup 0 a1)
    (h2 : P.upper_tail_sup 0 a2) :
    P.val (algebraMap k F e + x * a1 + x' * a2) = e + P.val x * P.val a1 + P.val x' * P.val a2 := by
  have hA := hC.multiplicative_to_additive_valuation k F P 0
  have g1 := valuation_zero_mul hC P hx h1
  have g2 := valuation_zero_mul hC P hx' h2
  have ge := P.zero_algebraMap hC.trivial_on_base e
  rw [P.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (hA _ _ ge g1) g2,
    P.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx ge g1,
    P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx,
    P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx hx h1,
    P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx hx' h2]

theorem valuation_difference_formula_valuation_zero_splitting {x x' : F} {r : k} (hx : P.upper_tail_sup 0 x) (hxx : x * x' = algebraMap k F (r ^ 2))
    (hr : r ≠ 0) (frame_derivative_formula : P.val x ≠ 0) (hsub : P.to_fin_conversion (x - algebraMap k F (P.val x)) = 1) :
    P.to_fin_conversion (x - x') = if P.val x = r ∨ P.val x = -r then 1 else 0 := by
  have : CharZero k := alg_closed_char_zero_with_transcendental_ext.char_zero_k (F := F)
  obtain ⟨hx0, hxo⟩ := valuation_zero_nonzero_element hC P hx frame_derivative_formula
  have independent_on_Z : ∀ s : k, P.upper_tail_sup 0 (x - algebraMap k F s) := fun s =>
    P.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hx (P.zero_algebraMap hC.trivial_on_base s)
  have complex_sign_to_zmod2 : ∀ s : k, P.val (x - algebraMap k F s) = P.val x - s := fun s => by
    rw [P.val_subtraction hC hx (P.zero_algebraMap hC.trivial_on_base s),
      P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
  have add_order_eq_n : ∀ s : k, P.to_fin_conversion (x - algebraMap k F s) = if P.val x = s then 1 else 0 := by
    intro s
    split_ifs with h
    · rw [← h]
      exact hsub
    · exact (valuation_zero_nonzero_element hC P (independent_on_Z s) (by rw [complex_sign_to_zmod2]; exact sub_ne_zero.mpr h)).2
  have kernel_nonzero : ∀ s : k, x - algebraMap k F s ≠ 0 := by
    intro s h
    by_cases hs : P.val x = s
    · have h1 := add_order_eq_n s
      rw [ite_eq_left hs, h, P.valuation_alt_zero_maps_to_zero] at h1
      exact absurd h1 (by norm_num)
    · exact (valuation_zero_nonzero_element hC P (independent_on_Z s) (by rw [complex_sign_to_zmod2]; exact sub_ne_zero.mpr hs)).1 h
  have H_product_rule : x * (x - x') = (x - algebraMap k F r) * (x - algebraMap k F (-r)) := by
    rw [mul_sub, hxx, map_neg, map_pow]
    ring
  have hdiff : x - x' ≠ 0 := by
    intro h
    rw [h, mul_zero] at H_product_rule
    exact mul_ne_zero (kernel_nonzero r) (kernel_nonzero (-r)) H_product_rule.symm
  have key := congrArg P.to_fin_conversion H_product_rule
  rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ hx0 hdiff, hC.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ (kernel_nonzero r) (kernel_nonzero (-r)), hxo, add_order_eq_n, add_order_eq_n,
    zero_add] at key
  rw [key]
  have h_r_le_r_prime : r ≠ -r := by
    intro h
    apply hr
    have h2 : (2 : k) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  by_cases h1 : P.val x = r <;> by_cases h2 : P.val x = -r
  · exact absurd (h1.symm.trans h2) h_r_le_r_prime
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
    norm_num

theorem frame_identity (X : Frame k F) {x x' a : F} {s : k} (hx : P.upper_tail_sup 0 x) (hxs : P.val x = s) (hs : s ≠ 0)
    (hsub : P.to_fin_conversion (x - algebraMap k F s) = 1) (hxx : x * x' = algebraMap k F (s ^ 2)) (ha : P.upper_tail_sup 0 a) :
    2 * s ^ 2 * X.residue_map_abbrev P (a / (x / X.D x * x * (x - x'))) = P.val a := by
  have : CharZero k := alg_closed_char_zero_with_transcendental_ext.char_zero_k (F := F)
  set z := x - algebraMap k F s with hz
  have hDz : X.D z = X.D x := by rw [hz, map_sub, Derivation.map_algebraMap, sub_zero]
  have norm_nonneg_z : z ≠ 0 := fun h => by
    rw [h, P.valuation_alt_zero_maps_to_zero] at hsub
    exact absurd hsub (by norm_num)
  obtain ⟨hD0, hK⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hsub
  rw [hDz] at hD0 hK
  obtain ⟨hx0, hxo⟩ := valuation_zero_nonzero_element hC P hx (by rw [hxs]; exact hs)
  have hw : P.upper_tail_sup 0 (x + algebraMap k F s) := hC.multiplicative_to_additive_valuation k F P 0 _ _ hx (P.zero_algebraMap hC.trivial_on_base s)
  have hwv : P.val (x + algebraMap k F s) = 2 * s := by
    rw [P.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx hx (P.zero_algebraMap hC.trivial_on_base s),
      P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx, hxs]
    ring
  obtain ⟨hw0, hwo⟩ := valuation_zero_nonzero_element hC P hw (by rw [hwv]; exact mul_ne_zero two_ne_zero hs)
  have H_product_rule : x * (x - x') = z * (x + algebraMap k F s) := by
    rw [mul_sub, hxx, hz, map_pow]
    ring
  have hf : a / (x / X.D x * x * (x - x')) = a * X.D x / (x * z * (x + algebraMap k F s)) := by
    rw [show x / X.D x * x * (x - x') = x * (x * (x - x')) / X.D x by ring, H_product_rule]
    field_simp
  have degree_bound_eq_2 : P.upper_tail_sup (-(X.K P) - 1) (a * X.D x / (x * z * (x + algebraMap k F s))) := by
    by_cases ha0 : a = 0
    · left
      rw [ha0]
      simp
    · right
      have hao : 0 ≤ P.to_fin_conversion a := (P.iff_le_valuation ha0).mp ha
      rw [P.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio (mul_ne_zero ha0 hD0) (mul_ne_zero (mul_ne_zero hx0 norm_nonneg_z) hw0),
        hC.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ ha0 hD0, hC.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ (mul_ne_zero hx0 norm_nonneg_z) hw0,
        hC.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ hx0 norm_nonneg_z, hxo, hsub, hwo, hK]
      omega
  rw [hf, hC.frame_eval_formula k F X P z _ hsub degree_bound_eq_2, hDz]
  have h1 : a * X.D x / (x * z * (x + algebraMap k F s)) * z / X.D x = a / (x * (x + algebraMap k F s)) := by
    field_simp
  have h2 : P.to_fin_conversion (x * (x + algebraMap k F s)) = 0 := by
    rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ hx0 hw0, hxo, hwo, add_zero]
  rw [h1, P.embedding_commutes_with_rational_function hC ha (mul_ne_zero hx0 hw0) h2,
    P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx hx hw, hxs, hwv]
  field_simp

end valuation_subring_data_reduced_basis_valuation

section Ring

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation)
  (b : Valuation Ω ℝ≥0) {O : Set F} {x x' : F} {y y' : valuation_subring_data_reduced_basis_valuation Ω F} {r : Ω}
  (hO : ∀ a ∈ O, y.upper_tail_sup 0 a ∧ y'.upper_tail_sup 0 a ∧ b (y.val a) ≤ 1 ∧ b (y'.val a) ≤ 1)
  (h_x_ne_zero : x ∈ O) (h_x_in_o : x' ∈ O)
  (frame_derivative_formula : y.val x = r ∧ y'.val x = -r ∧ y.val x' = r ∧ y'.val x' = -r)
include hC hO h_x_ne_zero h_x_in_o frame_derivative_formula

theorem exponential_weight_set {e : Ω} {a1 a2 : F} (h1 : a1 ∈ O) (h2 : a2 ∈ O) :
    y.val (algebraMap Ω F e + x * a1 + x' * a2) = e + r * y.val a1 + r * y.val a2 ∧
    y'.val (algebraMap Ω F e + x * a1 + x' * a2) = e - r * y'.val a1 - r * y'.val a2 := by
  obtain ⟨hv1, global_presentation_existence_conjecture_trivial, h_projection_2, h_four_le_v⟩ := frame_derivative_formula
  constructor
  · rw [valuation_zero_linear_combination hC y e (hO x h_x_ne_zero).1 (hO x' h_x_in_o).1 (hO a1 h1).1 (hO a2 h2).1, hv1, h_projection_2]
  · rw [valuation_zero_linear_combination hC y' e (hO x h_x_ne_zero).2.1 (hO x' h_x_in_o).2.1 (hO a1 h1).2.1 (hO a2 h2).2.1, global_presentation_existence_conjecture_trivial, h_four_le_v]
    ring

theorem diff_val_bounded_by_r (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'') {a : F} (ha : a ∈ O) :
    b (y.val a - y'.val a) ≤ b r := by
  obtain ⟨e, -, a1, h1, a2, h2, rfl⟩ := hsplit a ha
  obtain ⟨e1, e2⟩ := exponential_weight_set hC b hO h_x_ne_zero h_x_in_o frame_derivative_formula (e := e) h1 h2
  rw [e1, e2, show e + r * y.val a1 + r * y.val a2 - (e - r * y'.val a1 - r * y'.val a2) =
    r * ((y.val a1 + y'.val a1) + (y.val a2 + y'.val a2)) by ring, Valuation.map_mul]
  refine mul_le_of_le_one_right (by simp) ?_
  obtain ⟨-, -, exponential_size_bound, b_ge_one⟩ := hO a1 h1
  obtain ⟨-, -, product_le_exponential, padic_valuation_prop⟩ := hO a2 h2
  exact Valuation.map_add_le _ (Valuation.map_add_le _ exponential_size_bound b_ge_one) (Valuation.map_add_le _ product_le_exponential padic_valuation_prop)

theorem norm_sum_le_sup (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'') (e : Ω) {a1 a2 : F} (h1 : a1 ∈ O) (h2 : a2 ∈ O) :
    b (y.val (algebraMap Ω F e + x * a1 + x' * a2) + y'.val (algebraMap Ω F e + x * a1 + x' * a2) - 2 * e)
      ≤ b (r ^ 2) := by
  obtain ⟨e1, e2⟩ := exponential_weight_set hC b hO h_x_ne_zero h_x_in_o frame_derivative_formula (e := e) h1 h2
  rw [e1, e2, show e + r * y.val a1 + r * y.val a2 + (e - r * y'.val a1 - r * y'.val a2) - 2 * e =
    r * (y.val a1 - y'.val a1) + r * (y.val a2 - y'.val a2) by ring, map_pow, sq]
  refine Valuation.map_add_le _ ?_ ?_ <;> rw [Valuation.map_mul] <;>
    exact mul_le_mul_of_nonneg_left (diff_val_bounded_by_r hC b hO h_x_ne_zero h_x_in_o frame_derivative_formula hsplit ‹_›) (by simp)

theorem decomposition_iff_val_bound (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'')
    (hconst : ∀ e, b e ≤ 1 → algebraMap Ω F e ∈ O) (bound_add_diophantine_approximation_bounds_7 : ∀ a ∈ O, ∀ a' ∈ O, a + a' ∈ O)
    (hmul : ∀ a ∈ O, ∀ a' ∈ O, a * a' ∈ O) (hxx : x * x' = algebraMap Ω F (r ^ 2)) (hr : r ≠ 0)
    (hb2 : b 2 = 1) {a : F} (ha : a ∈ O) :
    (∃ a' ∈ O, ∃ a'' ∈ O, a = x * a' + x' * a'') ↔ b (y.val a + y'.val a) ≤ b (r ^ 2) := by
  constructor
  · rintro ⟨a1, h1, a2, h2, rfl⟩
    have h := norm_sum_le_sup hC b hO h_x_ne_zero h_x_in_o frame_derivative_formula hsplit 0 h1 h2
    simpa using h
  · intro hle
    obtain ⟨e, -, a1, h1, a2, h2, rfl⟩ := hsplit a ha
    have hs := norm_sum_le_sup hC b hO h_x_ne_zero h_x_in_o frame_derivative_formula hsplit e h1 h2
    have he : b e ≤ b (r ^ 2) := by
      have h3 := Valuation.map_sub_le b hle hs
      rw [sub_sub_cancel, Valuation.map_mul, hb2, one_mul] at h3
      exact h3
    have norm_inv_two_real_le_one : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have hq : b (e / r ^ 2) ≤ 1 := by
      rw [Valuation.map_div]
      exact div_le_one_of_le₀ he (by simp)
    refine ⟨a1, h1, a2 + x * algebraMap Ω F (e / r ^ 2), bound_add_diophantine_approximation_bounds_7 _ h2 _ (hmul _ h_x_ne_zero _ (hconst _ hq)), ?_⟩
    have hk : x' * (x * algebraMap Ω F (e / r ^ 2)) = algebraMap Ω F e := by
      rw [← mul_assoc, mul_comm x' x, hxx, ← map_mul, mul_div_cancel₀ _ norm_inv_two_real_le_one]
    linear_combination -hk

end Ring

end valuation_zero_splitting

open valuation_zero_splitting in
theorem main_result_179 : local_implication_double_a := by
  intro hK _ L Ω F _ _ _ _ _ _ t hB X b S M hpre β hβ c hc
  have hC := hK.def_X
  have : CharZero Ω := alg_closed_char_zero_with_transcendental_ext.char_zero_k (F := F)
  have : CharZero L := hB.char
  have infimum_related_value : full_reduction_structure_axioms X b.1 M := hK.model.fill L Ω F t hB X b S M hpre
  obtain ⟨over_field, huniq, -, -⟩ := hK.model.coord L Ω F t hB X b S M hpre β
  obtain ⟨-, -, h_coord, -⟩ := hK.model.coord L Ω F t hB X b S M hpre (S.H_dominates_image β)
  obtain ⟨-, hsplit⟩ := hK.model.split L Ω F t hB X b S M hpre β
  obtain ⟨c', hc0, hcb, hc'⟩ := (hpre.par β).2.2 hβ
  obtain rfl : c = c' := (algebraMap Ω F).injective (hc.symm.trans hc')
  obtain ⟨r, rfl⟩ := hB.exists_rational_root c (k := 2) two_pos
  have hr0 : r ≠ 0 := fun h => hc0 (by rw [h]; ring)
  have b_pos_2 : 0 < b.1 r := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hr0)
  have h_b_lt_one : b.1 r < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [one_pow, ← map_pow]; exact hcb)
  have h_basis_ext : b.1 (r ^ 2) < b.1 r := by
    rw [map_pow, sq]
    exact mul_lt_of_lt_one_right b_pos_2 h_b_lt_one
  have h_x_ne_zero : M.par β ∈ M.computable_with_exp_bound β := (hpre.par β).1
  have h_x_in_o : M.par (S.H_dominates_image β) ∈ M.computable_with_exp_bound β := M.module_map_invariance β ▸ (hpre.par (S.H_dominates_image β)).1
  have hvx : M.v (S.H_dominates_image β).1 (M.par β) = b.1 (r ^ 2) := by
    have h := congrArg (M.v (S.H_dominates_image β).1) hc
    rw [Valuation.map_mul, h_coord, mul_one, hpre.ext] at h
    exact h
  have hmid : ∀ s : Ω, b.1 s = b.1 r → M.approx_condition_D b.1 β s := fun s hs =>
    ⟨hs ▸ h_b_lt_one, fun _ => hvx ▸ hs ▸ h_basis_ext⟩
  obtain ⟨y, ⟨hy, hyv⟩, h_y_le_u_sq⟩ := huniq r (hmid r rfl)
  obtain ⟨y', ⟨hy', h_unique_eq⟩, h_uniq_result⟩ := huniq (-r) (hmid (-r) (Valuation.map_neg _ _))
  have h_r_le_r_prime : r ≠ -r := by
    intro h
    apply hr0
    have h2 : (2 : Ω) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hbound : ∀ y'' : valuation_subring_data_reduced_basis_valuation Ω F, M.Over y'' β → ∀ a ∈ M.computable_with_exp_bound β, b.1 (y''.val a) ≤ 1 := by
    intro y'' h_destructured_2 a ha
    have h := (infimum_related_value.value β a ha).2 y'' h_destructured_2
    rw [← sub_add_cancel (y''.val a) (algebraMap L Ω (β.2.val (M.red β.1 a)))]
    exact Valuation.map_add_le _ h.le (b.b_algebraMap_le_one _)
  have hO : ∀ a ∈ M.computable_with_exp_bound β, y.upper_tail_sup 0 a ∧ y'.upper_tail_sup 0 a ∧ b.1 (y.val a) ≤ 1 ∧ b.1 (y'.val a) ≤ 1 :=
    fun a ha => ⟨ha.1 y hy, ha.1 y' hy', hbound y hy a ha, hbound y' hy' a ha⟩
  have h_par_val_product : ∀ y'' : valuation_subring_data_reduced_basis_valuation Ω F, M.Over y'' β → y''.val (M.par β) * y''.val (M.par (S.H_dominates_image β)) = r ^ 2 := by
    intro y'' h_destructured_2
    rw [← y''.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (h_x_ne_zero.1 y'' h_destructured_2) (h_x_in_o.1 y'' h_destructured_2), hc,
      y''.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
  have frame_derivative_formula : y.val (M.par β) = r ∧ y'.val (M.par β) = -r ∧ y.val (M.par (S.H_dominates_image β)) = r ∧
      y'.val (M.par (S.H_dominates_image β)) = -r := by
    refine ⟨hyv, h_unique_eq, ?_, ?_⟩
    · have h := h_par_val_product y hy
      rw [hyv] at h
      apply mul_left_cancel₀ hr0
      linear_combination h
    · have h := h_par_val_product y' hy'
      rw [h_unique_eq] at h
      apply mul_left_cancel₀ hr0
      linear_combination -h
  refine ⟨y, y', fun h => h_r_le_r_prime (hyv.symm.trans (h ▸ h_unique_eq)), hy, hy', ?_, ?_, ?_⟩
  ·
    intro y'' h_destructured_2
    obtain ⟨hm, hsub⟩ := over_field y'' h_destructured_2
    have hξ : y''.val (M.par β) ≠ 0 := by
      intro h0
      have h1 := hm.2 hβ
      rw [h0, Valuation.map_zero] at h1
      exact absurd h1 (not_lt.mpr (by simp))
    rw [valuation_difference_formula_valuation_zero_splitting hC y'' (h_x_ne_zero.1 y'' h_destructured_2) hc hr0 hξ hsub]
    have hiff : (y''.val (M.par β) = r ∨ y''.val (M.par β) = -r) ↔ (y'' = y ∨ y'' = y') := by
      constructor
      · rintro (h | h)
        · exact Or.inl (h_y_le_u_sq y'' ⟨h_destructured_2, h⟩)
        · exact Or.inr (h_uniq_result y'' ⟨h_destructured_2, h⟩)
      · rintro (rfl | rfl)
        · exact Or.inl hyv
        · exact Or.inr h_unique_eq
    by_cases h : y''.val (M.par β) = r ∨ y''.val (M.par β) = -r
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  ·
    intro a ha
    have hb2 : b.1 2 = 1 := by
      have h := b.b_algebraMap_ne_zero (a := (2 : L)) two_ne_zero
      rwa [map_ofNat] at h
    exact decomposition_iff_val_bound hC b.1 hO h_x_ne_zero h_x_in_o frame_derivative_formula hsplit (fun e he => M.alg_map_mem_valuation_ideal hC hpre.tocompatible_valuation_axioms β he)
      (fun a ha a' ha' => (M.ring hC β).add_mem ha ha') (fun a ha a' ha' => (M.ring hC β).mul_mem ha ha')
      hc hr0 hb2 ha
  ·
    intro y'' h_destructured_2 a ha
    rw [reduction_problem_data.gen, ite_eq_left hβ]
    rcases h_destructured_2 with rfl | h_destructured_2
    · have h := frame_identity hC y'' X (h_x_ne_zero.1 y'' hy) hyv hr0 (by have := (over_field y'' hy).2; rwa [hyv] at this) hc ha
      exact h
    · rw [Set.mem_singleton_iff] at h_destructured_2
      subst h_destructured_2
      have h := frame_identity hC y'' X (h_x_ne_zero.1 y'' hy') h_unique_eq (neg_ne_zero.mpr hr0)
        (by have := (over_field y'' hy').2; rwa [h_unique_eq] at this) (by rw [neg_sq]; exact hc) ha
      rwa [neg_sq] at h

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

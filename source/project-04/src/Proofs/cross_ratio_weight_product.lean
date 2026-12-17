import Proofs.tsp_pairing_lower_bound

set_option autoImplicit false

noncomputable section
namespace height_comparison_framework.extended_scheme_height_properties
open Finset Real

variable {K : Type} [Field K] {r m : ℕ}

def cross_mul_eq (y : Fin (m + 3) → K) (i : Fin (m + 3)) : K := (y i - y 1) * (y 2 - y 0) / ((y i - y 0) * (y 2 - y 1))

def trdeg_eq_via_adjoin_embedding (k : Fin m) : Fin (m + 3) := k.succ.succ.succ

def paired_difference_product (y : Fin (m + 3) → K) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : K := ∏ k, (y (τ (.inl k)) - y (τ (.inr k)))

def ordered_pair_difference_product (y : Fin (m + 3) → K) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : K :=
  (∏ i, ∏ j ∈ Ioi i, (y (τ (.inl j)) - y (τ (.inl i)))) * ∏ i, ∏ j ∈ Ioi i, (y (τ (.inr j)) - y (τ (.inr i)))

def loc_scale (y : Fin (m + 3) → K) : K := (y 2 - y 0) * (y 1 - y 0) / (y 2 - y 1)

def action_2 (y : Fin (m + 3) → K) : K := loc_scale y ^ (m + 1) / (∏ k : Fin (m + 2), (y k.succ - y 0)) ^ 2

theorem fin_two_ne_zero : (2 : Fin (m + 3)) ≠ 0 := Fin.succ_ne_zero (1 : Fin (m + 2))
theorem fin_one_ne_zero_height_bound_auxiliary : (1 : Fin (m + 3)) ≠ 0 := Fin.succ_ne_zero (0 : Fin (m + 2))
theorem fin_two_ne_one : (2 : Fin (m + 3)) ≠ 1 := fun h =>
  Fin.succ_ne_zero (0 : Fin (m + 1)) (Fin.succ_injective _ h)
theorem embed_gt_one (k : Fin m) : 1 < trdeg_eq_via_adjoin_embedding k := by
  rw [Fin.lt_def]; simp [trdeg_eq_via_adjoin_embedding]

variable {y : Fin (m + 3) → K} (hy : Function.Injective y)
include hy

theorem distinct_points_have_nonzero_difference {i j : Fin (m + 3)} (h : i ≠ j) : y i - y j ≠ 0 := sub_ne_zero.2 (hy.ne h)

theorem base_ratio_nonzero : loc_scale y ≠ 0 :=
  div_ne_zero (mul_ne_zero (distinct_points_have_nonzero_difference hy fin_two_ne_zero) (distinct_points_have_nonzero_difference hy fin_one_ne_zero_height_bound_auxiliary)) (distinct_points_have_nonzero_difference hy fin_two_ne_one)

theorem normalized_weight_product_nonzero : action_2 y ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (base_ratio_nonzero hy)) (pow_ne_zero _ (prod_ne_zero_iff.2 fun k _ => distinct_points_have_nonzero_difference hy k.succ_ne_zero))

theorem weight_difference_formula {i j : Fin (m + 3)} (hi : i ≠ 0) (hj : j ≠ 0) :
    cross_mul_eq y i - cross_mul_eq y j = loc_scale y * (y i - y j) / ((y i - y 0) * (y j - y 0)) := by
  have h1 := distinct_points_have_nonzero_difference hy hi
  have h2 := distinct_points_have_nonzero_difference hy hj
  have h3 := distinct_points_have_nonzero_difference hy fin_two_ne_one
  rw [cross_mul_eq, cross_mul_eq, loc_scale]
  field_simp
  ring

theorem weight_difference_nonzero {i j : Fin (m + 3)} (hi : i ≠ 0) (hj : j ≠ 0) (h : i ≠ j) : cross_mul_eq y i - cross_mul_eq y j ≠ 0 := by
  rw [weight_difference_formula hy hi hj]
  exact div_ne_zero (mul_ne_zero (base_ratio_nonzero hy) (distinct_points_have_nonzero_difference hy h)) (mul_ne_zero (distinct_points_have_nonzero_difference hy hi) (distinct_points_have_nonzero_difference hy hj))

omit hy in
theorem vandermonde_node_zero : cross_mul_eq y 0 = 0 := by simp [cross_mul_eq]

omit hy in
theorem vandermonde_node_one : cross_mul_eq y 1 = 0 := by simp [cross_mul_eq]

theorem vandermonde_node_two : cross_mul_eq y 2 = 1 := by
  rw [cross_mul_eq, mul_comm]
  exact div_self (mul_ne_zero (distinct_points_have_nonzero_difference hy fin_two_ne_zero) (distinct_points_have_nonzero_difference hy fin_two_ne_one))

theorem paired_nodes_differ (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (k : Fin r) : y (τ (.inl k)) - y (τ (.inr k)) ≠ 0 :=
  distinct_points_have_nonzero_difference hy (τ.injective.ne Sum.inl_ne_inr)

theorem discriminant_nonzero_height_bound_auxiliary (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : paired_difference_product y τ ≠ 0 := prod_ne_zero_iff.2 fun k _ => paired_nodes_differ hy τ k

theorem row_nonzero (f : Fin r → Fin (m + 3)) (hf : Function.Injective f) (i : Fin r) :
    ∀ j ∈ Ioi i, y (f j) - y (f i) ≠ 0 := fun _ hj => distinct_points_have_nonzero_difference hy (hf.ne (mem_Ioi.1 hj).ne')

theorem second_discriminant_nonzero (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : ordered_pair_difference_product y τ ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 (row_nonzero hy _ (τ.injective.comp Sum.inl_injective) i))
    (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 (row_nonzero hy _ (τ.injective.comp Sum.inr_injective) i))

theorem log_product_expansion_height_bound_auxiliary (v : AbsoluteValue K ℝ) (f : Fin r → Fin (m + 3)) (hf : Function.Injective f) :
    log (v (∏ i, ∏ j ∈ Ioi i, (y (f j) - y (f i)))) = ∑ i, ∑ j ∈ Ioi i, log (v (y (f j) - y (f i))) := by
  rw [map_prod, log_prod fun i _ => v.ne_zero (prod_ne_zero_iff.2 (row_nonzero hy f hf i))]
  refine sum_congr rfl fun i _ => ?_
  rw [map_prod, log_prod fun j hj => v.ne_zero (row_nonzero hy f hf i j hj)]

theorem distance_function_decomposition (v : AbsoluteValue K ℝ) {D : Fin (m + 3) → Fin (m + 3) → ℝ} {μ : Fin (m + 3) → ℝ}
    (hD : ∀ i j, i ≠ j → D i j = log (v (y i - y j)) + (μ i + μ j)) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) :
    cross_sum τ D = log (v (paired_difference_product y τ)) + ∑ i, μ i ∧ within_part_sum τ D = log (v (ordered_pair_difference_product y τ)) + (r - 1) * ∑ i, μ i := by
  have hl := τ.injective.comp Sum.inl_injective
  have hr := τ.injective.comp Sum.inr_injective
  have row : ∀ f : Fin r → Fin (m + 3), Function.Injective f → ∑ i, ∑ j ∈ Ioi i, D (f j) (f i) =
      ∑ i, ∑ j ∈ Ioi i, log (v (y (f j) - y (f i))) + ∑ i, ∑ j ∈ Ioi i, (μ (f j) + μ (f i)) := fun f hf => by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => hD _ _ (hf.ne (mem_Ioi.1 hj).ne')
  constructor
  · rw [← cross_sum_of_additive_kernel τ, paired_difference_product, map_prod, log_prod fun k _ => v.ne_zero (paired_nodes_differ hy τ k), cross_sum, cross_sum,
      ← sum_add_distrib]
    exact sum_congr rfl fun k _ => hD _ _ (τ.injective.ne Sum.inl_ne_inr)
  · have h := second_discriminant_nonzero hy τ
    rw [ordered_pair_difference_product] at h
    rw [← within_part_sum_of_additive_kernel τ, ordered_pair_difference_product, map_mul, log_mul (v.ne_zero (left_ne_zero_of_mul h)) (v.ne_zero (right_ne_zero_of_mul h)),
      log_product_expansion_height_bound_auxiliary hy v (fun k => τ (.inl k)) hl, log_product_expansion_height_bound_auxiliary hy v (fun k => τ (.inr k)) hr, within_part_sum, within_part_sum,
      row (fun k => τ (.inl k)) hl, row (fun k => τ (.inr k)) hr]
    ring

theorem main_inequality_bound_height_bound_auxiliary (hr : 5 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (v : AbsoluteValue K ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (fatou_component : ∀ a b, v (a + b) ≤ exp κ * max (v a) (v b)) :
    ∃ (p : Fin m → Fin (m + 3)) (τ₀ : Fin r ⊕ Fin r ≃ Fin (m + 3)), (∀ k, p k ≠ 0 ∧ p k < trdeg_eq_via_adjoin_embedding k) ∧
      ∀ (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (c : ℝ),
        (c ≤ 0 ∨ ∃ k, c ≤ |log (v (cross_mul_eq y (trdeg_eq_via_adjoin_embedding k) - cross_mul_eq y (p k)))|) →
        (r - 1) * (log (v (paired_difference_product y τ)) + ∑ k, log (v (cross_mul_eq y (trdeg_eq_via_adjoin_embedding k) - cross_mul_eq y (p k))) + c) ≤
          3 * log (v (ordered_pair_difference_product y τ₀)) + (r - 1) * log (v (action_2 y)) + 32 * r ^ 4 * κ := by
  classical
  set L : Fin (m + 3) → Fin (m + 3) → ℝ := fun i j => log (v (cross_mul_eq y i - cross_mul_eq y j)) with hL
  obtain ⟨Λ₀, le_max_left_3⟩ := Finite.exists_le fun q : Fin (m + 3) × Fin (m + 3) => |L q.1 q.2|
  obtain ⟨Λ, h_norm_nonzero, hΛ⟩ : ∃ Λ : ℝ, 0 < Λ ∧ ∀ i j, -Λ < L i j ∧ L i j < Λ :=
    ⟨Λ₀ + 1, by linarith [le_max_left_3 (0, 0), abs_nonneg (L 0 0)], fun i j => abs_lt.1 (by linarith [le_max_left_3 (i, j)])⟩
  obtain ⟨D, hD0, hD1, local_cont_diff_congruence⟩ : ∃ D : Fin (m + 3) → Fin (m + 3) → ℝ, (∀ i, D i i = -Λ) ∧
      (∀ i j, i ≠ j → i = 0 ∨ j = 0 → D i j = Λ) ∧ ∀ i j, i ≠ j → i ≠ 0 → j ≠ 0 → D i j = L i j :=
    ⟨fun i j => if i = j then -Λ else if i = 0 ∨ j = 0 then Λ else L i j, fun i => if_pos rfl,
      fun i j h h' => (if_neg h).trans (if_pos h'), fun i j h h1 h2 => (if_neg h).trans (if_neg (by tauto))⟩
  have hb : ∀ i j, -Λ ≤ D i j ∧ D i j ≤ Λ := fun i j => by
    by_cases h : i = j
    · rw [h, hD0]; constructor <;> linarith
    · by_cases h' : i = 0 ∨ j = 0
      · rw [hD1 i j h h']; constructor <;> linarith
      · rw [local_cont_diff_congruence i j h (by tauto) (by tauto)]; exact ⟨(hΛ i j).1.le, (hΛ i j).2.le⟩
  set μ : Fin (m + 3) → ℝ := fun i =>
    if i = 0 then Λ - log (v (loc_scale y)) / 2 else log (v (loc_scale y)) / 2 - log (v (y i - y 0)) with hμ
  have hD : ∀ i j, i ≠ j → D i j = log (v (y i - y j)) + (μ i + μ j) := fun i j h => by
    by_cases hi : i = 0
    · rw [hD1 i j h (.inl hi)]
      subst hi
      simp only [hμ, if_neg h.symm, if_true, v.map_sub (y 0)]
      ring
    · by_cases hj : j = 0
      · rw [hD1 i j h (.inr hj)]
        subst hj
        simp only [hμ, if_neg hi, if_true]
        ring
      · have h1 := v.ne_zero (base_ratio_nonzero hy)
        have h2 := v.ne_zero (distinct_points_have_nonzero_difference hy h)
        have h3 := v.ne_zero (distinct_points_have_nonzero_difference hy hi)
        have h4 := v.ne_zero (distinct_points_have_nonzero_difference hy hj)
        rw [local_cont_diff_congruence i j h hi hj]
        simp only [hL, hμ, if_neg hi, if_neg hj]
        rw [weight_difference_formula hy hi hj, map_div₀, map_mul, map_mul, log_div (mul_ne_zero h1 h2) (mul_ne_zero h3 h4),
          log_mul h1 h2, log_mul h3 h4]
        ring
  have symm : ∀ i j, D i j = D j i := fun i j => by
    by_cases h : i = j
    · rw [h]
    · rw [hD i j h, hD j i (Ne.symm h), v.map_sub, add_comm (μ i)]
  have lattice_hom_data : ∀ i j k, D i k ≤ max (D i j) (D j k) + κ := fun i j k => by
    have m1 := le_max_left (D i j) (D j k)
    have double_poly_map := le_max_right (D i j) (D j k)
    by_cases hik : i = k
    · rw [show D i k = -Λ by rw [hik, hD0]]; linarith [(hb i j).1]
    by_cases hij : i = j
    · rw [show D i k = D j k by rw [hij]]; linarith
    by_cases hjk : j = k
    · rw [show D i k = D i j by rw [hjk]]; linarith
    by_cases h0 : i = 0 ∨ j = 0
    · linarith [hD1 i j hij h0, (hb i k).2]
    by_cases hk : k = 0
    · linarith [hD1 j k hjk (.inr hk), (hb i k).2]
    obtain ⟨hi, hj⟩ := not_or.1 h0
    have p1 := v.pos (weight_difference_nonzero hy hi hj hij)
    have p2 := v.pos (weight_difference_nonzero hy hj hk hjk)
    have h := log_le_log (v.pos (weight_difference_nonzero hy hi hk hik))
      (sub_add_sub_cancel (cross_mul_eq y i) (cross_mul_eq y j) (cross_mul_eq y k) ▸ fatou_component (cross_mul_eq y i - cross_mul_eq y j) (cross_mul_eq y j - cross_mul_eq y k))
    rw [log_mul (exp_ne_zero _) (lt_max_of_lt_left p1).ne', log_exp] at h
    have e1 := local_cont_diff_congruence i j hij hi hj
    have e2 := local_cont_diff_congruence j k hjk hj hk
    rw [local_cont_diff_congruence i k hik hi hk]
    simp only [hL] at e1 e2 ⊢
    rcases max_choice (v (cross_mul_eq y i - cross_mul_eq y j)) (v (cross_mul_eq y j - cross_mul_eq y k)) with h' | h' <;> rw [h'] at h <;> linarith
  have : Nonempty (Fin r ⊕ Fin r ≃ Fin (m + 3)) := ⟨τ₁⟩
  obtain ⟨τ₀, exists_orthogonal_nilpotent_element⟩ := Finite.exists_min fun τ : Fin r ⊕ Fin r ≃ Fin (m + 3) => cross_sum τ D
  choose q hq of_target using fun k : Fin (m + 2) =>
    exists_min_image (Iio k.succ) (D k.succ) ⟨0, mem_Iio.2 k.succ_pos⟩
  simp only [mem_Iio] at hq of_target
  have zero_character_bounded_denominator : ∀ k : Fin (m + 2), 1 < k.succ → q k ≠ 0 := fun k hk h => by
    have := of_target k 1 hk
    rw [h, hD1 _ _ k.succ_ne_zero (.inr rfl), local_cont_diff_congruence _ _ hk.ne' k.succ_ne_zero fin_one_ne_zero_height_bound_auxiliary] at this
    linarith [(hΛ k.succ 1).2]
  have hp : ∀ k : Fin m, q k.succ.succ ≠ 0 ∧ q k.succ.succ < trdeg_eq_via_adjoin_embedding k := fun k => ⟨zero_character_bounded_denominator _ (embed_gt_one k), hq _⟩
  have h_generic : ∀ k : Fin m, D (trdeg_eq_via_adjoin_embedding k) (q k.succ.succ) = L (trdeg_eq_via_adjoin_embedding k) (q k.succ.succ) := fun k =>
    local_cont_diff_congruence _ _ (hp k).2.ne' (Fin.succ_ne_zero _) (hp k).1
  have h21 : D 2 1 = 0 := by
    rw [local_cont_diff_congruence _ _ fin_two_ne_one fin_two_ne_zero fin_one_ne_zero_height_bound_auxiliary]
    simp only [hL, vandermonde_node_two hy, vandermonde_node_one, sub_zero, map_one, log_one]
  have eval_sum_result : D 1 0 = Λ := hD1 _ _ fin_one_ne_zero_height_bound_auxiliary (.inr rfl)
  have sum_nonneg_2 : ∑ k : Fin (m + 2), D k.succ (q k) = Λ + ∑ k, L (trdeg_eq_via_adjoin_embedding k) (q k.succ.succ) := by
    have e0 : q 0 = 0 := by
      have := Fin.lt_def.1 (hq 0)
      exact Fin.ext (by simpa using this)
    have e1 : q (Fin.succ 0) = 1 := by
      have h1 := Fin.lt_def.1 (hq (Fin.succ 0))
      have h2 := Fin.val_ne_of_ne (zero_character_bounded_denominator (Fin.succ 0) (Fin.lt_def.2 (by
        simp only [Fin.val_succ, Fin.val_zero, Fin.val_one]; omega)))
      refine Fin.ext ?_
      simp only [Fin.val_succ, Fin.val_zero, Fin.val_one] at h1 h2 ⊢
      omega
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, e0, e1, ← sum_congr rfl fun k _ => h_generic k]
    change D 1 0 + (D 2 1 + ∑ k, D (trdeg_eq_via_adjoin_embedding k) (q k.succ.succ)) = _
    rw [eval_sum_result, h21, zero_add]
  have hw : log (v (action_2 y)) = 2 * ∑ i, μ i - 2 * Λ := by
    have h1 := v.ne_zero (base_ratio_nonzero hy)
    have h2 : ∀ k ∈ (univ : Finset (Fin (m + 2))), v (y k.succ - y 0) ≠ 0 := fun k _ =>
      v.ne_zero (distinct_points_have_nonzero_difference hy k.succ_ne_zero)
    rw [action_2, map_div₀, map_pow, map_pow, map_prod,
      log_div (pow_ne_zero _ h1) (pow_ne_zero _ (prod_ne_zero_iff.2 h2)), log_pow, log_pow, log_prod h2,
      Fin.sum_univ_succ μ]
    simp only [hμ, if_true, if_neg (Fin.succ_ne_zero _), sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  refine ⟨fun k => q k.succ.succ, τ₀, hp, fun τ c hc => ?_⟩
  obtain ⟨hi, lo, hlo, hhi, hc⟩ : ∃ hi lo : Fin (m + 3) × Fin (m + 3), lo.1 ≠ lo.2 ∧ (hi.1 ≠ 0 ∧ hi.2 ≠ 0) ∧
      c ≤ D hi.1 hi.2 - D lo.1 lo.2 := by
    rcases hc with hc | ⟨k, hc⟩
    · exact ⟨(2, 1), (2, 1), fin_two_ne_one, ⟨fin_two_ne_zero, fin_one_ne_zero_height_bound_auxiliary⟩, by rwa [sub_self]⟩
    · rcases le_abs.1 hc with hc | hc
      · exact ⟨(trdeg_eq_via_adjoin_embedding k, q k.succ.succ), (2, 1), fin_two_ne_one, ⟨Fin.succ_ne_zero k.succ.succ, (hp k).1⟩, by
          rwa [h21, h_generic, sub_zero]⟩
      · exact ⟨(2, 1), (trdeg_eq_via_adjoin_embedding k, q k.succ.succ), (hp k).2.ne', ⟨fin_two_ne_zero, fin_one_ne_zero_height_bound_auxiliary⟩, by
          rwa [h21, h_generic, zero_sub]⟩
  have main := lower_bound_on_tsp_cost hr τ₀ τ q hi lo D hκ symm (fun i j k => by rw [hD0]; exact (hb j k).1) (fun i j => (hb i j).2)
    (fun j hj => hD1 _ _ (Ne.symm hj) (.inl rfl)) lattice_hom_data exists_orthogonal_nilpotent_element of_target hlo hhi
  rw [coord_comp_apply, (distance_function_decomposition hy v hD τ).1, (distance_function_decomposition hy v hD τ₀).2, sum_nonneg_2, eval_sum_result] at main
  have h5 : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ r - 1 by linarith)
  rw [hw]
  simp only [hL] at main
  linarith

end height_comparison_framework.extended_scheme_height_properties

module
public import Proofs.integral_point_height_bounds
public import Proofs.binary_form_height_bound_2
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_3.matrix_filtration_data valuation_height_bounds_3.heights_valuations_kahler

private lemma coprime_rep_large_m_bound {G : ℕ → ℕ} (hsum : large_set_small_solution G) {n : ℕ} (hn : 3 ≤ n) {φ : ℤ[X]} {H : ℕ}
    {m : ℤ} (hsq : squarefree_degree_n_or_n_minus_one n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H)
    (hm : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m|) :
    {p : ℤ × ℤ | witt_vector_coefficient_evaluation n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G (n + 2 * n) := by
  by_contra hlt
  rw [not_le] at hlt
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hm
    exact (hm.trans_le' (by positivity)).false
  obtain ⟨p, hp, h_j_bound_2⟩ := hsum n hn (2 * n) φ H m _ hsq hH hm0 (fun p hp => hp) hlt
  obtain ⟨boolean_component_weight, -⟩ := hp
  have hbound := homogeneous_form_bound n φ H hH p.1 p.2
  rw [boolean_component_weight] at hbound
  have hpos : 0 < |m| := abs_pos.mpr hm0
  have h_alg_indep_apply : (0 : ℤ) ≤ H := by positivity
  have omega1_relation : 0 ≤ max |p.1| |p.2| := (abs_nonneg _).trans (le_max_left _ _)
  have h1 : |m| * |m| ≤ ((n + 1) * H * max |p.1| |p.2| ^ n) * ((n + 1) * H * max |p.1| |p.2| ^ n) :=
    mul_le_mul hbound hbound hpos.le (hpos.le.trans hbound)
  have h2 : ((n + 1) * H * max |p.1| |p.2| ^ n) * ((n + 1) * H * max |p.1| |p.2| ^ n) =
      (n + 1) ^ 2 * H ^ 2 * max |p.1| |p.2| ^ (2 * n) := by
    rw [mul_comm 2 n, pow_mul]; ring
  have h3 : (n + 1 : ℤ) ^ 2 * H ^ 2 * max |p.1| |p.2| ^ (2 * n) ≤
      (n + 1) ^ 2 * H ^ 2 * (G (n + 2 * n) * H ^ G (n + 2 * n) * |m|) := by
    gcongr
  have v_le_bound_expr : |m| ≤ (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc |m| * |m| ≤ (n + 1 : ℤ) ^ 2 * H ^ 2 * (G (n + 2 * n) * H ^ G (n + 2 * n) * |m|) := h1.trans (h2 ▸ h3)
      _ = (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) * |m| := by push_cast; ring
  exact absurd hm (not_lt.mpr v_le_bound_expr)

private lemma coprime_rep_small_m_bound {G : ℕ → ℕ} (hsum : large_set_small_solution G) {n : ℕ} (hn : 3 ≤ n) {φ : ℤ[X]} {H : ℕ}
    {m : ℤ} (hsq : squarefree_degree_n_or_n_minus_one n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H) (hm : m ≠ 0)
    (K : ℕ) (hK : |m| ≤ K) :
    {p : ℤ × ℤ | witt_vector_coefficient_evaluation n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤
      ((G (n + 1) + (2 * (G (n + 1) * H ^ G (n + 1) * K) + 1) ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = G (n + 1) * H ^ G (n + 1) * K := ⟨_, rfl⟩
  rw [← hB]
  set S := {p : ℤ × ℤ | witt_vector_coefficient_evaluation n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}
  set T := {p : ℤ × ℤ | (B : ℤ) < max |p.1| |p.2|}
  have h_vanishing_graded : (S ∩ T).encard ≤ G (n + 1) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨p, hp, h_j_bound_2⟩ := hsum n hn 1 φ H m _ hsq hH hm (fun p hp => hp.1) hlt
    rw [pow_one] at h_j_bound_2
    have hle : (G (n + 1) : ℤ) * H ^ G (n + 1) * |m| ≤ B := by
      rw [hB]
      push_cast
      gcongr
    exact absurd hp.2 (not_lt.mpr (h_j_bound_2.trans hle))
  have hsub : S \ T ⊆ ((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ ⟨-, hb⟩
    simp only [T, Set.mem_ofPred_eq, not_lt, max_le_iff, abs_le] at hb
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    exact hb
  have hcard : (Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B).card = (2 * B + 1) ^ 2 := by
    have h : (B : ℤ) + 1 - -(B : ℤ) = ((2 * B + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [Finset.card_product, Int.card_Icc, h, Int.toNat_natCast, sq]
  have hdiff : (S \ T).encard ≤ ((2 * B + 1) ^ 2 : ℕ) := by
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]
  rw [← Set.encard_sdiff_add_encard_inter S T, add_comm]
  push_cast at hdiff ⊢
  exact add_le_add h_vanishing_graded hdiff

private lemma inf_step_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {n b : ℕ} (hn : n ≤ b) :
    2 * n + 2 ≤ G^[2] b ∧ G (n + 1) ≤ G^[2] b ∧ G (n + 2 * n) ≤ G^[3] b ∧
      (n + 1) ^ 2 * G (n + 2 * n) ≤ G^[4] b ∧ G (n + 2 * n) + 2 ≤ G^[4] b := by
  have h0 : n ≤ G^[0] b := hn
  have h2 : 2 ≤ G^[1] b := (Nat.le_add_left 2 b).trans (hG.g_lower_bound_linear b)
  have hn1 : n + 1 ≤ G^[1] b := (Nat.add_le_add_right hn 1).trans (hG.iterate_G_sum_bound 1 b)
  have h2n : 2 * n ≤ G^[1] b := (by omega : 2 * n ≤ n + n).trans (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h0 h0)
  have h_arith_eq : n + 2 * n ≤ G^[2] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up h0 (by norm_num)) h2n
  have hsq : (n + 1) ^ 2 ≤ G^[2] b := hG.two_pow_q_le_C hn1 h2
  have hN : G (n + 2 * n) ≤ G^[3] b := hG.apply_G_le_next_iterate h_arith_eq
  exact ⟨hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h2n h2, hG.apply_G_le_next_iterate hn1, hN, hG.dual_scalar_mul_le (hG.up hsq (by norm_num)) hN,
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hN (hG.up h2 (by norm_num))⟩

theorem main_integral_theorem : lift_preserves_property_forward := by
  intro G G' hGG' hsum n hn φ H m hsq hH
  have hG := hGG'.1
  constructor
  ·
    obtain ⟨h2n, hN1, hN, step_bound, hN2⟩ := inf_step_bound hG (Nat.le_add_right n H)
    have h_second_component_15 : H ≤ G^[0] (n + H) := Nat.le_add_left H n
    have h2 : 2 ≤ G^[1] (n + H) := (Nat.le_add_left 2 _).trans (hG.g_lower_bound_linear _)
    have pow_monotone_bound : H ^ G (n + 1) ≤ G^[3] (n + H) := hG.two_pow_q_le_C (hG.up h_second_component_15 (by norm_num)) hN1
    have hHN : H ^ (G (n + 2 * n) + 2) ≤ G^[5] (n + H) := hG.two_pow_q_le_C (hG.up h_second_component_15 (by norm_num)) hN2
    have hK : (n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) ≤ G^[6] (n + H) :=
      hG.dual_scalar_mul_le (hG.up step_bound (by norm_num)) hHN
    have hA : G (n + 1) * H ^ G (n + 1) ≤ G^[4] (n + H) := hG.dual_scalar_mul_le (hG.up hN1 (by norm_num)) pow_monotone_bound
    have hB : G (n + 1) * H ^ G (n + 1) * ((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2)) ≤
        G^[7] (n + H) := hG.dual_scalar_mul_le (hG.up hA (by norm_num)) hK
    have h2B := hG.dual_scalar_mul_le (hG.up h2 (by norm_num)) hB
    have h_c_plus_8_le := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h2B (hG.up ((by norm_num : 1 ≤ 2).trans h2) (by norm_num))
    have h_param_bounds := hG.two_pow_q_le_C h_c_plus_8_le (hG.up h2 (by norm_num))
    have h_sum_bound_11 := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up hN1 (by norm_num)) h_param_bounds
    rcases eq_or_ne m 0 with rfl | hm0
    · exact (coprime_zero_set_cardinality_bound n φ hsq).trans (by exact_mod_cast hGG'.le h2n (by norm_num))
    by_cases h_det_norm_lower_bound : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m|
    · exact (coprime_rep_large_m_bound hsum hn hsq hH h_det_norm_lower_bound).trans (by exact_mod_cast hGG'.le hN (by norm_num))
    · rw [not_lt] at h_det_norm_lower_bound
      exact (coprime_rep_small_m_bound hsum hn hsq hH hm0 _ h_det_norm_lower_bound).trans (by exact_mod_cast hGG'.le h_sum_bound_11 (by norm_num))
  ·
    intro h_det_norm_lower_bound
    obtain ⟨-, -, hN, step_bound, hN2⟩ := inf_step_bound hG (le_refl n)
    have hle : (n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) ≤ G' n * H ^ G' n := by
      rcases Nat.eq_zero_or_pos H with rfl | h_h_pos
      · simp
      · exact Nat.mul_le_mul (hGG'.le step_bound (by norm_num)) (Nat.pow_le_pow_right h_h_pos (hGG'.le hN2 (by norm_num)))
    have hlt : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m| :=
      lt_of_le_of_lt (by exact_mod_cast hle) h_det_norm_lower_bound
    exact (coprime_rep_large_m_bound hsum hn hsq hH hlt).trans (by exact_mod_cast hGG'.le hN (by norm_num))

end valuation_height_bounds_3.Integral

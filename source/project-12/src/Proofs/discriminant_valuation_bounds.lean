import Proofs.discriminant_valuation_permutation
import Proofs.cross_ratio_valuation
import Proofs.ultrametric_valuation_complex

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem valuation_div_simplify (X m N : Γ) (hm : m ≠ 0) (hN : N ≠ 0) : X / N ^ 2 / (m / N) = X / (m * N) := by
  have hmN : m / N ≠ 0 := div_ne_zero hm hN
  apply mul_right_cancel₀ (mul_ne_zero hm hN)
  rw [div_mul_cancel₀ X (mul_ne_zero hm hN)]
  rw [show m * N = m / N * N ^ 2 by rw [pow_two, ← mul_assoc, div_mul_cancel₀ m hN]]
  rw [← mul_assoc, div_mul_cancel₀ _ hmN, div_mul_cancel₀ X (pow_ne_zero 2 hN)]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem disc_four_val_decomposition [CharZero F] {b : Fin 4 → F} (s : valuation_family_main_theorem.sub_equiv_inductive D b) (side : Bool)
    (hR : valuation_family_main_theorem.def_valuation_family_main_theorem_9 D v δ (valuation_family_main_theorem.conditional_swap side b)) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (h_m_le_j : v (b j) = max (v (b 2)) (v (b 3))) :
    max_valuation_of_d D v b = valuation_family_main_theorem.transition_coefficient_ratio D v b * (max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3))) := by
  have boolean_component_weight : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (boolean_component_weight 0)) (le_max_left _ _))
  have exponential_inverse_for_level_two : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (boolean_component_weight 2)) (le_max_left _ _))
  have hN := max_of_four_vals v b
  have valuation_bound_submodule_2 : norm_sup v b ≠ 0 := by rw [hN]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hm1) (le_max_left _ _))
  have exists_orthogonal_nilpotent_element : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 := by
    rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h] <;> assumption
  rw [valuation_family_main_theorem.transition_coefficient_ratio, f_equals_max_valuation_div_square, min_pair_ratio, valuation_div_simplify _ _ _ exists_orthogonal_nilpotent_element valuation_bound_submodule_2, hN, min_mul_max, div_mul_cancel₀ _ (mul_ne_zero hm1 exponential_inverse_for_level_two)]

theorem disc_four_unit_valuation [CharZero F] {b : Fin 4 → F} (s : valuation_family_main_theorem.sub_equiv_inductive D b) (side : Bool)
    (hR : valuation_family_main_theorem.def_valuation_family_main_theorem_9 D v δ (valuation_family_main_theorem.conditional_swap side b)) {drop_first_var_aeval : K} {L : Γ} (hL : valuation_family_main_theorem.transition_coefficient_ratio D v b = L)
    (hk : v (algebraMap K F drop_first_var_aeval) = L) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (h_m_le_j : v (b j) = max (v (b 2)) (v (b 3))) :
    v (cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i j) = 1 := by
  have boolean_component_weight : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := disc_four_val_decomposition D v δ s side hR hi hj hmi h_m_le_j
  have htop := (valuation_bounds_with_side_condition D v δ s side hR).1 i j hi hj hmi h_m_le_j
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (boolean_component_weight 0)) (le_max_left _ _))
  have exponential_inverse_for_level_two : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (boolean_component_weight 2)) (le_max_left _ _))
  have h_e_eq_zero : max_valuation_of_d D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.coprime_quadruple_derivative_nonzero 0 1 (by decide)))) (d_valuation_bounded_by_max D v b 0 1))
  have h_coeff_ne_zero_3 : valuation_family_main_theorem.transition_coefficient_ratio D v b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hE; exact h_e_eq_zero hE
  rw [cross_ratio_quotient_valuation_derivation_core, map_div₀, map_mul, map_mul, valuation_symmetry_valuation_derivation_core D v b j i, htop, hE, hmi, h_m_le_j, hk, ← hL,
    mul_comm (valuation_family_main_theorem.transition_coefficient_ratio D v b)]
  exact div_self (mul_ne_zero (mul_ne_zero hm1 exponential_inverse_for_level_two) h_coeff_ne_zero_3)


theorem disc_four_diff_val_lt_one [CharZero F] {b : Fin 4 → F} (s : valuation_family_main_theorem.sub_equiv_inductive D b) (side : Bool)
    (hR : valuation_family_main_theorem.def_valuation_family_main_theorem_9 D v δ (valuation_family_main_theorem.conditional_swap side b)) {drop_first_var_aeval : K} {L : Γ} (hL : valuation_family_main_theorem.transition_coefficient_ratio D v b = L)
    (hk : v (algebraMap K F drop_first_var_aeval) = L) {i j i' j' : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hi' : i' = 0 ∨ i' = 1) (hj' : j' = 2 ∨ j' = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (h_m_le_j : v (b j) = max (v (b 2)) (v (b 3)))
    (model_delta_bound : v (b i') = max (v (b 0)) (v (b 1))) (h_m_eq_j : v (b j') = max (v (b 2)) (v (b 3))) :
    v (cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i j - cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i' j') < 1 := by
  have boolean_component_weight : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := disc_four_val_decomposition D v δ s side hR hi hj hmi h_m_le_j
  rw [hL] at hE
  obtain ⟨-, derivation_pair_in_closure, total_scale⟩ := valuation_bounds_with_side_condition D v δ s side hR
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (boolean_component_weight 0)) (le_max_left _ _))
  have exponential_inverse_for_level_two : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (boolean_component_weight 2)) (le_max_left _ _))
  have h_e_eq_zero : max_valuation_of_d D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.coprime_quadruple_derivative_nonzero 0 1 (by decide)))) (d_valuation_bounded_by_max D v b 0 1))
  have l_pos : L ≠ 0 := by intro h0; rw [h0, zero_mul] at hE; exact h_e_eq_zero hE
  have transition_matrix_existence : algebraMap K F drop_first_var_aeval ≠ 0 := by
    intro h0; rw [h0, map_zero] at hk; exact l_pos hk.symm
  have e : cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i j - cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i' j' =
      pairwise_wronskian D b i' i / (b i * b i' * algebraMap K F drop_first_var_aeval) - pairwise_wronskian D b j' j / (b j * b j' * algebraMap K F drop_first_var_aeval) := by
    have h1 := s.ne i
    have h2 := s.ne j
    have h3 := s.ne i'
    have h4 := s.ne j'
    simp only [cross_ratio_quotient_valuation_derivation_core, pairwise_wronskian]
    field_simp
    ring
  rw [e]
  refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
  · by_cases hii : i' = i
    · rw [hii]; simp [pairwise_wronskian]
    have hp : v (pairwise_wronskian D b i' i) = v (pairwise_wronskian D b 0 1) := by
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
      · exact absurd rfl hii
      · exact valuation_symmetry_valuation_derivation_core D v b 1 0
      · rfl
      · exact absurd rfl hii
    rw [map_div₀, map_mul, map_mul, hp, hmi, model_delta_bound, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero hm1 hm1) l_pos))).2
    apply mul_lt_mul_left_cancel_strict (a := max (v (b 2)) (v (b 3)))
    calc max (v (b 2)) (v (b 3)) * v (pairwise_wronskian D b 0 1) < max (v (b 0)) (v (b 1)) * max_valuation_of_d D v b := derivation_pair_in_closure
      _ = max (v (b 2)) (v (b 3)) * (max (v (b 0)) (v (b 1)) * max (v (b 0)) (v (b 1)) * L) := by
        rw [hE]; ac_rfl
  · by_cases j_eq_j_prime : j' = j
    · rw [j_eq_j_prime]; simp [pairwise_wronskian]
    have hp : v (pairwise_wronskian D b j' j) = v (pairwise_wronskian D b 2 3) := by
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact absurd rfl j_eq_j_prime
      · exact valuation_symmetry_valuation_derivation_core D v b 3 2
      · rfl
      · exact absurd rfl j_eq_j_prime
    rw [map_div₀, map_mul, map_mul, hp, h_m_le_j, h_m_eq_j, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero exponential_inverse_for_level_two exponential_inverse_for_level_two) l_pos))).2
    apply mul_lt_mul_left_cancel_strict (a := max (v (b 0)) (v (b 1)))
    calc max (v (b 0)) (v (b 1)) * v (pairwise_wronskian D b 2 3) < max (v (b 2)) (v (b 3)) * max_valuation_of_d D v b := total_scale
      _ = max (v (b 0)) (v (b 1)) * (max (v (b 2)) (v (b 3)) * max (v (b 2)) (v (b 3)) * L) := by
        rw [hE]; ac_rfl

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem dir_weight_eq_global_weight (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.base_valuation (algebraMap K F c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  have n1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have norm_of_two_eq_half : S.base_valuation (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  apply le_antisymm
  · rw [lex_order_le_iff_lex_order_valuation_injectivity n1 norm_of_two_eq_half]; exact Or.inr ⟨S.size d _, by rw [S.valuation_int_zero, S.const d c]⟩
  · rw [lex_order_le_iff_lex_order_valuation_injectivity norm_of_two_eq_half n1]; exact Or.inr ⟨(S.size d _).symm, by rw [S.valuation_int_zero, S.const d c]⟩

theorem dir_weight_max_inequality (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) {i : Fin 4} (k : Fin 4)
    (h : S.w d (b i) = max (S.w d (b k)) (S.w d (b i)) ∨ S.w d (b i) = max (S.w d (b i)) (S.w d (b k))) :
    S.base_valuation (b k) ≤ S.base_valuation (b i) := by
  apply w_monotone_in_direction S d
  rcases h with h | h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

end

theorem ultrametric_flatness_existence_statement_valuation_derivation_core_3 : h_permutation_agree.ultrametric_flatness_existence_statement_valuation_derivation_core_2 := by
  intro K F _ _ _ _ _ _ D S b X L drop_first_var_aeval s hN _ hF hSt hk
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, -, hF0, h_exists_f⟩ := hF
  obtain ⟨l_pos, h_theta_3, -⟩ := hSt
  have factorial_divisibility_preservation : ∀ d, S.w d (algebraMap K F drop_first_var_aeval) = L := fun d => by rw [dir_weight_eq_global_weight, hk]
  obtain ⟨⟨s0, r_nonneg, -⟩, -⟩ := hF0
  have h_has_fderiv_2 : ∀ d, ∃ sd, valuation_family_main_theorem.def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (valuation_family_main_theorem.conditional_swap sd b) := fun d => by
    obtain ⟨⟨sd, h_has_fderiv_2, -⟩, -⟩ := h_exists_f d
    exact ⟨sd, h_has_fderiv_2⟩
  have ex : ∀ w : Valuation F Γ, ∃ i j, (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧
      w (b i) = max (w (b 0)) (w (b 1)) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
    intro w
    obtain ⟨i, hi, hmi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ w (b i) = max (w (b 0)) (w (b 1)) := by
      rcases max_choice (w (b 0)) (w (b 1)) with h | h
      · exact ⟨0, Or.inl rfl, h.symm⟩
      · exact ⟨1, Or.inr rfl, h.symm⟩
    obtain ⟨j, hj, h_m_le_j⟩ : ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · exact ⟨2, Or.inl rfl, h.symm⟩
      · exact ⟨3, Or.inr rfl, h.symm⟩
    exact ⟨i, j, hi, hj, hmi, h_m_le_j⟩
  have up : ∀ d i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → S.w d (b i) = max (S.w d (b 0)) (S.w d (b 1)) →
      S.w d (b j) = max (S.w d (b 2)) (S.w d (b 3)) →
      S.base_valuation (b i) = max (S.base_valuation (b 0)) (S.base_valuation (b 1)) ∧ S.base_valuation (b j) = max (S.base_valuation (b 2)) (S.base_valuation (b 3)) := by
    intro d i j hi hj hmi h_m_le_j
    constructor
    · have a0 : S.base_valuation (b 0) ≤ S.base_valuation (b i) := w_monotone_in_direction S d (by rw [hmi]; exact le_max_left _ _)
      have a1 : S.base_valuation (b 1) ≤ S.base_valuation (b i) := w_monotone_in_direction S d (by rw [hmi]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a0 a1)
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · have a2 : S.base_valuation (b 2) ≤ S.base_valuation (b j) := w_monotone_in_direction S d (by rw [h_m_le_j]; exact le_max_left _ _)
      have a3 : S.base_valuation (b 3) ≤ S.base_valuation (b j) := w_monotone_in_direction S d (by rw [h_m_le_j]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a2 a3)
      rcases hj with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
  obtain ⟨i0, ring_int_embedding, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hj0, coeff_sigma_fst_ne_zero, h_kronecker_delta⟩ := ex S.base_valuation
  have permuted_u_nonzero : S.base_valuation (cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i0 ring_int_embedding) = 1 := disc_four_unit_valuation D S.base_valuation S.δ0 s s0 r_nonneg l_pos hk kernel_preservation_bounded_height_polynomials_and_eigenform_exi hj0 coeff_sigma_fst_ne_zero h_kronecker_delta
  have kernel_induced_distance : ∀ d, S.w d (cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i0 ring_int_embedding) ≤ 1 := by
    intro d
    obtain ⟨i, j, hi, hj, hmi, h_m_le_j⟩ := ex (S.w d)
    obtain ⟨sd, hR⟩ := h_has_fderiv_2 d
    obtain ⟨u1, primrec_snd_unpair⟩ := up d i j hi hj hmi h_m_le_j
    have h1 : S.w d (cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i j) = 1 := disc_four_unit_valuation D (S.w d) (S.δ d) s sd hR (h_theta_3 d) (factorial_divisibility_preservation d) hi hj hmi h_m_le_j
    have h2 : S.w d (cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i0 ring_int_embedding - cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i j) < 1 :=
      lt_one_implies_w_lt_one S d (disc_four_diff_val_lt_one D S.base_valuation S.δ0 s s0 r_nonneg l_pos hk kernel_preservation_bounded_height_polynomials_and_eigenform_exi hj0 hi hj coeff_sigma_fst_ne_zero h_kronecker_delta u1 primrec_snd_unpair)
    calc S.w d (cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i0 ring_int_embedding) = S.w d ((cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i0 ring_int_embedding - cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i j) + cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i j) := by
          rw [sub_add_cancel]
      _ ≤ max (S.w d (cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i0 ring_int_embedding - cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i j)) (S.w d (cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i j)) := (S.w d).map_add _ _
      _ ≤ 1 := max_le h2.le h1.le
  obtain ⟨c, hc⟩ := S.regular _ kernel_induced_distance
  have hc1 : S.base_valuation (algebraMap K F c) = 1 := by
    have e2 : algebraMap K F c = cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i0 ring_int_embedding - (cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i0 ring_int_embedding - algebraMap K F c) := by ring
    rw [e2, Valuation.map_sub_eq_of_lt_left S.base_valuation (by rw [permuted_u_nonzero]; exact hc), permuted_u_nonzero]
  have derivation_valuation_transfer_from_hypotheses : ‖c‖ = 1 := by
    have a := (hN c 1).1 (by rw [hc1, map_one, map_one])
    have b' := (hN 1 c).1 (by rw [hc1, map_one, map_one])
    simp at a b'
    exact le_antisymm a b'
  have zero_is_symplectic : valuation_close_to_constant D b drop_first_var_aeval c S.base_valuation := by
    intro i j hi hj hmi h_m_le_j
    have h2 := disc_four_diff_val_lt_one D S.base_valuation S.δ0 s s0 r_nonneg l_pos hk hi hj kernel_preservation_bounded_height_polynomials_and_eigenform_exi hj0 hmi h_m_le_j coeff_sigma_fst_ne_zero h_kronecker_delta
    calc S.base_valuation (cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i j - algebraMap K F c)
        = S.base_valuation ((cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i j - cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i0 ring_int_embedding) + (cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i0 ring_int_embedding - algebraMap K F c)) := by ring_nf
      _ ≤ max _ _ := S.base_valuation.map_add _ _
      _ < 1 := max_lt h2 hc
  refine ⟨c, derivation_valuation_transfer_from_hypotheses, zero_is_symplectic, fun d i j hi hj hmi h_m_le_j => ?_⟩
  obtain ⟨u1, primrec_snd_unpair⟩ := up d i j hi hj hmi h_m_le_j
  exact lt_one_implies_w_lt_one S d (zero_is_symplectic i j hi hj u1 primrec_snd_unpair)

end bounded_height_framework.valuation_derivation_core

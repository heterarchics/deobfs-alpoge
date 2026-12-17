import Proofs.cross_product_height

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_theorems_and_valuation_conditions

open NumberField Height MvPolynomial Module

namespace homogeneous_vanishing_height_bounds_2

theorem homogeneous_deg0_eval_zero_implies_zero {F : Type} [Field F] {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : G.IsHomogeneous 0) (hz : eval z G = 0) : G = 0 := by
  by_contra h
  have h0 : G = C (G.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (hG.totalDegree h)
  rw [h0, eval_C] at hz
  exact h (h0.trans (by rw [hz, map_zero]))

theorem homogeneous_nonzero_degree_from_vanishing {F : Type} [Field F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    {z : Fin 3 → F} (hG : G.IsHomogeneous N) (aeval_homogeneous_scaling_span_integrality_transcendence : non_degeneracy_on_finset Λ G) (hz : eval z G = 0) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · have h0 := homogeneous_deg0_eval_zero_implies_zero hG hz
    obtain ⟨c, hc, -⟩ := aeval_homogeneous_scaling_span_integrality_transcendence (fun _ => 1) (by intro h; simpa using congrFun h 0) (by simp [h0])
    simp [h0] at hc
  · exact h

theorem fin_cons_eq_vec_cons {F : Type} (z : Fin 3 → F) (y : Fin 1 → Fin 3 → F) :
    (Fin.cons z y : Fin 2 → Fin 3 → F) = ![z, y 0] := by
  ext i : 1
  fin_cases i <;> rfl

theorem monotone_in_second_argument {q m m' : ℕ} (h : m ≤ m') : power_tower_exp q m ≤ power_tower_exp q m' := by
  unfold power_tower_exp power_tower_base
  gcongr

theorem height_bound_multivariate_poly {F : Type} [Field F] [NumberField F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    (hN : 0 < N)
    (h_deg : log_height_of_polynomial_family (row_add_scaled Λ G) ≤ log_height_of_polynomial_family (fun _ : Unit => G) + finrank ℚ F * Real.log N) :
    (power_tower_exp 3 (N - 1 + Λ.card) : ℝ) * (log_height_of_polynomial_family (row_add_scaled Λ G) + finrank ℚ F) ≤
      ((power_tower_exp 3 (N + 2) * (N + 1) : ℕ) : ℝ) * (log_height_of_polynomial_family (fun _ : Unit => G) + finrank ℚ F) := by
  have hh : 0 ≤ log_height_of_polynomial_family (fun _ : Unit => G) := logHeight_nonneg _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have nonvanishing_log_representation : Real.log N ≤ N := by linarith [Real.log_le_sub_one_of_pos hN']
  have hcard : N - 1 + Λ.card ≤ N + 2 := by
    have := Λ.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  have hm : (power_tower_exp 3 (N - 1 + Λ.card) : ℝ) ≤ power_tower_exp 3 (N + 2) := by exact_mod_cast monotone_in_second_argument hcard
  have h1 : log_height_of_polynomial_family (row_add_scaled Λ G) + finrank ℚ F ≤
      (N + 1) * (log_height_of_polynomial_family (fun _ : Unit => G) + finrank ℚ F) := by
    have : (finrank ℚ F : ℝ) * Real.log N ≤ finrank ℚ F * N := mul_le_mul_of_nonneg_left nonvanishing_log_representation hd
    nlinarith [mul_nonneg hN'.le hh]
  calc (power_tower_exp 3 (N - 1 + Λ.card) : ℝ) * (log_height_of_polynomial_family (row_add_scaled Λ G) + finrank ℚ F)
      ≤ power_tower_exp 3 (N - 1 + Λ.card) * ((N + 1) * (log_height_of_polynomial_family (fun _ : Unit => G) + finrank ℚ F)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ ≤ power_tower_exp 3 (N + 2) * ((N + 1) * (log_height_of_polynomial_family (fun _ : Unit => G) + finrank ℚ F)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = ((power_tower_exp 3 (N + 2) * (N + 1) : ℕ) : ℝ) * (log_height_of_polynomial_family (fun _ : Unit => G) + finrank ℚ F) := by
        push_cast
        ring

end homogeneous_vanishing_height_bounds_2

open homogeneous_vanishing_height_bounds_2 in
theorem three_variable_height_bound_main : homogeneous_vanishing_height_bounds_2 := by
  intro h_covariance h_gen_result intro_vars h_intro_9 h_extra_21 hCoeff N F _ _ Λ G z q y hG aeval_homogeneous_scaling_span_integrality_transcendence hΛ hz hq htan hli
  have hN : 0 < N := homogeneous_nonzero_degree_from_vanishing hG aeval_homogeneous_scaling_span_integrality_transcendence hz
  obtain rfl : q = 1 := le_antisymm (h_gen_result N F Λ G z q y hG aeval_homogeneous_scaling_span_integrality_transcendence hz htan hli) hq
  refine ⟨rfl, ?_⟩
  have hy : y = fun _ => y 0 := funext fun j => congrArg y (Subsingleton.elim j 0)
  have h_lift_preserves_pair : LinearIndependent F ![z, y 0] := by rwa [fin_cons_eq_vec_cons] at hli
  obtain ⟨c, hc, hzy⟩ := intro_vars N F Λ G z (y 0) hG aeval_homogeneous_scaling_span_integrality_transcendence hz (htan 0) h_lift_preserves_pair
  have complex_sign_to_zmod2 := h_extra_21 F Λ G z (y 0) c hc hΛ hzy
  rw [← hy] at complex_sign_to_zmod2
  obtain ⟨hhom, h_generic⟩ := h_intro_9 N F Λ G hN hG aeval_homogeneous_scaling_span_integrality_transcendence
  have is_unit_preserved_under_ring_map := h_covariance 3 (N - 1 + Λ.card) (Fin 3 × Fin 3) F (row_add_scaled Λ G) hhom h_generic z
  have hcast : ((N - 1 + Λ.card : ℕ) : ℝ) = (N : ℝ) - 1 + Λ.card := by
    rw [Nat.cast_add, Nat.cast_sub hN, Nat.cast_one]
  rw [hcast] at is_unit_preserved_under_ring_map
  linarith [height_bound_multivariate_poly hN (hCoeff N F Λ G hN hG)]

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_theorems_and_valuation_conditions

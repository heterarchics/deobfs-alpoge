import Proofs.sieve_bilinear_implication_chain

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function)

private theorem injective_map_nonzero_count_bound {σ B : Type} [Fintype σ] [Fintype B]
    {top : B → σ} (htop : Function.Injective top) (o : σ → ℕ) :
    nonzero_order_count top o ≤ ∑ α, o α := by
  classical
  unfold nonzero_order_count
  calc (Finset.univ.filter fun β => o (top β) ≠ 0).card
      ≤ ∑ β ∈ Finset.univ.filter (fun β => o (top β) ≠ 0), o (top β) := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun β hβ =>
          Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hβ).2
    _ ≤ ∑ β, o (top β) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ α ∈ Finset.univ.image top, o α :=
        (Finset.sum_image fun _ _ _ _ h => htop h).symm
    _ ≤ ∑ α, o α := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

section Units
variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}

private theorem U_at_least_100 (hN : L.lifting_hypotheses) : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.U_at_least_100.1

private theorem lam_ge_one_parameter_bounds_inequalities (hN : L.lifting_hypotheses) : (1 : ℝ) ≤ L.S.lam :=
  (one_le_pow₀ (by linarith [U_at_least_100 hN])).trans hN.lam.1

private theorem log_bound_by_S_squared (hN : L.lifting_hypotheses) : (L.ρ : ℝ) ≤ 2 * (L.U : ℝ) ^ 9 * L.S.lam := by
  have hu := U_at_least_100 hN
  have h₁ : 1 ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (lam_ge_one_parameter_bounds_inequalities hN)
  have h₂ : (L.ρ : ℝ) < (L.U : ℝ) ^ 9 * L.S.lam + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

private theorem U15_rho_bound (hN : L.lifting_hypotheses) : (L.U : ℝ) ^ 15 * L.ρ ≤ L.S.cubic_rational_function_identity := by
  exact_mod_cast hN.low.1

private theorem eta_product_bound (hN : L.lifting_hypotheses) : 8 * (L.S.cubic_rational_function_identity : ℝ) * L.S.η ≤ 1 := by
  have h := hN.low.2.2.1
  have hη := L.S.h_eta_pos_3
  have h₀ : 0 ≤ 8 * (L.S.cubic_rational_function_identity : ℝ) * L.S.η := by positivity
  have h₁ := Real.sq_sqrt h₀
  unfold algebraic_cocycle_data.transpose_2 at h
  nlinarith [Real.sqrt_nonneg (8 * (L.S.cubic_rational_function_identity : ℝ) * L.S.η)]

private theorem U36_one_plus_U_bound (hN : L.lifting_hypotheses) : (L.U : ℝ) ^ 36 * (1 + L.U) ≤ L.J :=
  le_trans (mul_le_mul_of_nonneg_left (by linarith [hN.size.2.2.1, hN.size.2.2.2])
    (pow_nonneg (by linarith [U_at_least_100 hN]) 36)) hN.size.1

private theorem j_at_least_one (hN : L.lifting_hypotheses) : 1 ≤ L.J := by
  have hu := U_at_least_100 hN
  have h₁ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  nlinarith [U36_one_plus_U_bound hN]

private theorem top_nonneg_main_estimates_and_descent_3 (hN : L.lifting_hypotheses) : 0 ≤ L.top := by
  have := j_at_least_one hN
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.top
  positivity

end Units

section Bounds
variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}

private theorem sqrt_sum_bound_main_estimates_and_descent (hN : L.lifting_hypotheses) {μ : ℝ}
    (hμ : μ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) :
    √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) + √(2 * (L.U : ℝ) ^ 13 * μ) ≤
      (L.U : ℝ) ^ 13 * (L.ε / 2) := by
  have hu := U_at_least_100 hN
  have hl := lam_ge_one_parameter_bounds_inequalities hN
  have hη := L.S.h_eta_pos_3
  have hrm := eta_product_bound hN
  have hρ := U15_rho_bound hN
  have e₁ : √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) ≤ 1 := by
    have h₁ : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.cubic_rational_function_identity :=
      le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (by norm_num : 13 ≤ 15)) (Nat.cast_nonneg _)) hρ
    have h₂ : 4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right h₁ hη.le]
    exact (Real.sqrt_le_sqrt h₂).trans_eq Real.sqrt_one
  have e₂ : √(2 * (L.U : ℝ) ^ 13 * μ) ≤ (L.U : ℝ) ^ 8 * L.S.lam / 4 := by
    have h₂ : 2 * (L.U : ℝ) ^ 13 * μ ≤ ((L.U : ℝ) ^ 8 * L.S.lam / 4) ^ 2 := by
      calc 2 * (L.U : ℝ) ^ 13 * μ ≤ 2 * (L.U : ℝ) ^ 13 * (L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) := by
            gcongr
        _ = 4 / 5 * (L.U : ℝ) ^ 14 * (L.S.lam : ℝ) ^ 2 := by ring
        _ ≤ (L.U : ℝ) ^ 2 / 16 * (L.U : ℝ) ^ 14 * (L.S.lam : ℝ) ^ 2 := by
          have h : (4 / 5 : ℝ) ≤ (L.U : ℝ) ^ 2 / 16 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
            (by positivity)
        _ = ((L.U : ℝ) ^ 8 * L.S.lam / 4) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq (by positivity))
  have e₃ : 1 ≤ (L.U : ℝ) ^ 8 * L.S.lam / 4 := by
    have : (100 : ℝ) ≤ (L.U : ℝ) ^ 8 := hu.trans (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have e₄ : (L.U : ℝ) ^ 13 * (L.ε / 2) = (L.U : ℝ) ^ 8 * L.S.lam / 2 := by
    have : (L.U : ℝ) ≠ 0 := by positivity
    unfold auxiliary_structure_sieve_bilinear_intersection_axioms.ε
    field_simp
  rw [e₄]
  linarith

private theorem real_inequality_bound_log_real_inequality_bounds (hN : L.lifting_hypotheses) :
    error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 13 * L.h / 3 := by
  have hu := U_at_least_100 hN
  have hl := lam_ge_one_parameter_bounds_inequalities hN
  have hρ := U15_rho_bound hN
  have hc := L.S.f_prime_additive.nonneg
  have filter_eval_clear_denominator := hN.error_term_def
  unfold error_term_bound_sieve_bilinear_intersection_axioms auxiliary_structure_sieve_bilinear_intersection_axioms.h
  push_cast
  set u : ℝ := (L.U : ℝ) with h_u_exists_2
  set ρ : ℝ := (L.ρ : ℝ) with rho_def_2
  set lam : ℝ := (L.S.lam : ℝ) with h_lam_def
  set R : ℝ := (L.S.cubic_rational_function_identity : ℝ) with h_rho_def
  have h_u0_le_u : 0 < u := by linarith
  have nonvanishing_log_representation : Real.log (2 * u ^ 13 * (u ^ 13 * ρ)) ≤ 2 * u ^ 13 * (u ^ 13 * ρ) :=
    Real.log_le_self (by positivity)
  have h₁ : L.S.c₀ * (u ^ 13 * ρ) ^ 2 * Real.log (2 * u ^ 13 * (u ^ 13 * ρ)) ≤
      2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) := by
    calc _ ≤ L.S.c₀ * (u ^ 13 * ρ) ^ 2 * (2 * u ^ 13 * (u ^ 13 * ρ)) := by gcongr
      _ = _ := by ring
  have h₂ : u ^ 45 * ρ ^ 3 ≤ R ^ 3 := by
    calc u ^ 45 * ρ ^ 3 = (u ^ 15 * ρ) ^ 3 := by ring
      _ ≤ R ^ 3 := pow_le_pow_left₀ (by positivity) hρ 3
  have h₃ : L.S.c₀ * u ^ 105 * ρ ^ 3 ≤ L.J := by
    calc L.S.c₀ * u ^ 105 * ρ ^ 3 = u ^ 60 * (L.S.c₀ * (u ^ 45 * ρ ^ 3)) := by ring
      _ ≤ u ^ 60 * (L.S.c₀ * R ^ 3) := by gcongr
      _ ≤ L.J := filter_eval_clear_denominator
  have h₄ : 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) ≤ L.S.c₀ * u ^ 105 * ρ ^ 3 := by
    have : (2 : ℝ) ≤ u ^ 53 :=
      le_trans (by norm_num) (hu.trans (le_self_pow₀ (by linarith) (by norm_num)))
    calc 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) ≤ u ^ 53 * (L.S.c₀ * u ^ 52 * ρ ^ 3) := by gcongr
      _ = _ := by ring
  have hJ₁ := j_at_least_one hN
  have h₅ : L.J ≤ u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 := by
    have e : u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 = u ^ 10 * lam ^ 2 / 3 * L.J := by
      field_simp
    have : 1 ≤ u ^ 10 * lam ^ 2 / 3 := by
      have h₆ : (100 : ℝ) ≤ u ^ 10 := hu.trans (le_self_pow₀ (by linarith) (by norm_num))
      have h₇ : 1 ≤ lam ^ 2 := one_le_pow₀ hl
      nlinarith
    rw [e]
    nlinarith
  linarith

private theorem top_plus_c0_bound (hN : L.lifting_hypotheses) :
    (L.U : ℝ) ^ 13 * L.top + error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤
      (L.U : ℝ) ^ 14 * L.top := by
  have hu := U_at_least_100 hN
  have hl := lam_ge_one_parameter_bounds_inequalities hN
  have left_kernel_of_one_minus_eps := j_at_least_one hN
  have hm := real_inequality_bound_log_real_inequality_bounds hN
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.h at hm
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.top
  set u : ℝ := (L.U : ℝ) with h_u_exists_2
  set lam : ℝ := (L.S.lam : ℝ) with h_lam_def
  have h_u0_le_u : 0 < u := by linarith
  have e : u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 = u ^ 10 * (lam ^ 2 * L.J) / 3 := by
    field_simp
  rw [e] at hm
  have hp : 0 ≤ lam ^ 2 * L.J := by positivity
  have h₁ : u ^ 10 * (lam ^ 2 * L.J) / 3 ≤ u ^ 14 * (lam ^ 2 * L.J) := by
    have h₃ : u ^ 10 ≤ u ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₄ := mul_le_mul_of_nonneg_right h₃ hp
    have h₅ : 0 ≤ u ^ 10 * (lam ^ 2 * L.J) := by positivity
    linarith
  have h₂ : u ^ 13 * (u * lam ^ 2 * L.J) + u ^ 14 * (lam ^ 2 * L.J) ≤
      u ^ 14 * (u * lam ^ 2 * L.J) := by
    have e₁ : u ^ 13 * (u * lam ^ 2 * L.J) = u ^ 14 * (lam ^ 2 * L.J) := by ring
    have e₂ : u ^ 14 * (u * lam ^ 2 * L.J) = u * (u ^ 14 * (lam ^ 2 * L.J)) := by ring
    rw [e₁, e₂]
    nlinarith [mul_nonneg (pow_nonneg h_u0_le_u.le 14) hp]
  linarith

private theorem recursive_bound_chain (hN : L.lifting_hypotheses) {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2} (hs : log_house s ≤ 2 * L.J) :
    (L.U : ℝ) ^ 13 * L.top + 4 * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * log_house s +
        2 * ((L.U : ℝ) ^ 13 * L.ρ) * degree_dependent_constant A.F +
        error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 45 * L.top := by
  have hu := U_at_least_100 hN
  have hl := lam_ge_one_parameter_bounds_inequalities hN
  have left_kernel_of_one_minus_eps := j_at_least_one hN
  have hρ := log_bound_by_S_squared hN
  have hfl := hN.size.2.1
  have hm := top_plus_c0_bound hN
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.top at hm ⊢
  set u : ℝ := (L.U : ℝ) with h_u_exists_2
  set ρ : ℝ := (L.ρ : ℝ) with rho_def_2
  set lam : ℝ := (L.S.lam : ℝ) with h_lam_def
  have h_u0_le_u : 0 < u := by linarith
  have h_q_pow_le_rho : 0 ≤ ρ := Nat.cast_nonneg _
  have hq : 0 ≤ lam ^ 2 * L.J := by positivity
  have h₁ : (u ^ 13 * ρ) ^ 2 ≤ 4 * u ^ 44 * lam ^ 2 := by
    calc (u ^ 13 * ρ) ^ 2 ≤ (u ^ 13 * (2 * u ^ 9 * lam)) ^ 2 := by gcongr
      _ = 4 * u ^ 44 * lam ^ 2 := by ring
  have h₂ : 4 * (u ^ 13 * ρ) ^ 2 * log_house s ≤ 32 * u ^ 44 * (lam ^ 2 * L.J) := by
    calc 4 * (u ^ 13 * ρ) ^ 2 * log_house s ≤ 4 * (u ^ 13 * ρ) ^ 2 * (2 * L.J) := by gcongr
      _ ≤ 4 * (4 * u ^ 44 * lam ^ 2) * (2 * L.J) := by gcongr
      _ = 32 * u ^ 44 * (lam ^ 2 * L.J) := by ring
  have h₃ : 2 * (u ^ 13 * ρ) * degree_dependent_constant A.F ≤ 4 * u ^ 44 * (lam ^ 2 * L.J) := by
    have h₄ : u ^ 22 ≤ u ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₅ : lam ≤ lam ^ 2 := by nlinarith
    calc 2 * (u ^ 13 * ρ) * degree_dependent_constant A.F ≤ 2 * (u ^ 13 * ρ) * L.J := by gcongr
      _ ≤ 2 * (u ^ 13 * (2 * u ^ 9 * lam)) * L.J := by gcongr
      _ = 4 * u ^ 22 * (lam * L.J) := by ring
      _ ≤ 4 * u ^ 44 * (lam ^ 2 * L.J) := by gcongr
  have h₆ : u ^ 14 * (u * lam ^ 2 * L.J) ≤ u ^ 44 * (lam ^ 2 * L.J) := by
    have : u ^ 15 ≤ u ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc u ^ 14 * (u * lam ^ 2 * L.J) = u ^ 15 * (lam ^ 2 * L.J) := by ring
      _ ≤ u ^ 44 * (lam ^ 2 * L.J) := by gcongr
  have h₇ : 37 * (u ^ 44 * (lam ^ 2 * L.J)) ≤ u ^ 45 * (u * lam ^ 2 * L.J) := by
    have : (37 : ℝ) ≤ u ^ 2 := by nlinarith
    calc 37 * (u ^ 44 * (lam ^ 2 * L.J)) ≤ u ^ 2 * (u ^ 44 * (lam ^ 2 * L.J)) := by gcongr
      _ = u ^ 45 * (u * lam ^ 2 * L.J) := by ring
  have h₈ : 0 ≤ u ^ 13 * (u * lam ^ 2 * L.J) := by positivity
  linarith

private theorem s_plus_U13_bound (hN : L.lifting_hypotheses) {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2} (hs : log_house s ≤ 2 * L.J) :
    log_house s + (L.U : ℝ) ^ 13 + 1 ≤ 3 * L.J := by
  have hu := U_at_least_100 hN
  have left_kernel_of_one_minus_eps := U36_one_plus_U_bound hN
  have h₁ : (L.U : ℝ) ^ 13 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₂ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have h₃ : 0 ≤ (L.U : ℝ) ^ 36 * L.U := by positivity
  nlinarith

private theorem inequality_bound_mu_one_half (hN : L.lifting_hypotheses) :
    4 * ((L.U : ℝ) ^ 13 * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η +
      2 * (L.U : ℝ) ^ 13 * (3 * L.J) ≤ L.μ₁ / 2 := by
  have hu := U_at_least_100 hN
  have hρ := U15_rho_bound hN
  have left_kernel_of_one_minus_eps := j_at_least_one hN
  have hη := L.S.h_eta_pos_3
  have htop := top_nonneg_main_estimates_and_descent_3 hN
  obtain ⟨-, hμ, hμ', -⟩ := hN.sieve_constant
  set u : ℝ := (L.U : ℝ) with h_u_exists_2
  set ρ : ℝ := (L.ρ : ℝ) with rho_def_2
  have h_u0_le_u : 0 < u := by linarith
  have h₁ : 4 * (u ^ 13 * ρ) * (u ^ 14 * L.top) / L.S.η ≤ L.μ₁ / 4 := by
    have h₂ : 4 * (u ^ 27 * ρ) ≤ 10 * (u ^ 14 * L.S.cubic_rational_function_identity) := by
      have h₃ : u ^ 27 * ρ ≤ u ^ 12 * L.S.cubic_rational_function_identity := by
        calc u ^ 27 * ρ = u ^ 12 * (u ^ 15 * ρ) := by ring
          _ ≤ u ^ 12 * L.S.cubic_rational_function_identity := by gcongr
      have h₄ : u ^ 12 * (L.S.cubic_rational_function_identity : ℝ) ≤ u ^ 14 * L.S.cubic_rational_function_identity := by
        gcongr
        · linarith
        · norm_num
      have h₅ : 0 ≤ u ^ 14 * (L.S.cubic_rational_function_identity : ℝ) := by positivity
      linarith
    calc 4 * (u ^ 13 * ρ) * (u ^ 14 * L.top) / L.S.η = 4 * (u ^ 27 * ρ) * (L.top / L.S.η) := by
          ring
      _ ≤ 10 * (u ^ 14 * L.S.cubic_rational_function_identity) * (L.top / L.S.η) := by gcongr
      _ = 40 * L.S.cubic_rational_function_identity * (u ^ 14 * L.top) / L.S.η / 4 := by ring
      _ ≤ L.μ₁ / 4 := by gcongr
  have h₅ : 2 * u ^ 13 * (3 * L.J) ≤ L.μ₁ / 4 := by
    have h₆ : (24 : ℝ) ≤ u ^ 2 := by nlinarith
    have h₇ : 0 ≤ u ^ 13 * L.J := by positivity
    calc 2 * u ^ 13 * (3 * L.J) = 6 * (u ^ 13 * L.J) := by ring
      _ ≤ u ^ 2 / 4 * (u ^ 13 * L.J) := by gcongr; linarith
      _ = u ^ 15 * L.J / 4 := by ring
      _ ≤ u ^ 15 * L.J ^ 2 / 4 := by gcongr; nlinarith
      _ ≤ L.μ₁ / 4 := by gcongr
  linarith

end Bounds

theorem hypothesis_triple_3_holds : hypothesis_triple_3 := by
  intro embedding_bounds_implies_sieve_2 prop_chain_4 monomial_ordering_and_counting_main_result A n L hN 𝒜 σ _ _ _ _ B _ Z w o top bot y g c m hle hsum intertwining_structured_decomposition_partition_3 hy
    h_intro_116
  have hM := embedding_bounds_implies_sieve_2 L.S
  have hU₀ : 0 < L.U := by have := hN.U_at_least_100.1; omega
  obtain ⟨-, -, -, -, h_main_result_16⟩ := monomial_ordering_and_counting_main_result L.S o hle
  obtain ⟨hint, top_val_eq⟩ := h_main_result_16 top bot intertwining_structured_decomposition_partition_3
  have extended_node_to_base : ∀ v : Fin (L.U ^ 13), |(-(((v : ℕ) : ℤ) + 1))| ≤ ((L.U ^ 13 : ℕ) : ℤ) :=
    fun v => by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_le_of_lt v.2
  have hex : Nonempty (A.step_function_structure_matrix_step_filtration_foundations (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1))
      fun v => g v • y) :=
    L.S.f_prime_additive.base_structure_exists.sieve_bilinear_field (L.U ^ 13) L.ρ (L.U ^ 13) _ _ (fun v v' h => Fin.ext (by simpa using h))
      extended_node_to_base (Nat.one_le_pow _ _ hU₀) fun v => ⟨hy.1.map_submodule_by_linear (g v), asymptotic_bounds_and_scaling.group_action_preserves_bounded hy.2.1 (g v)⟩
  obtain ⟨C⟩ := hex
  refine ⟨C, fun s hs hsN => ?_⟩
  have s_ne_shifted : ∀ v : Fin (L.U ^ 13), s ≠ ((-(((v : ℕ) : ℤ) + 1) : ℤ) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) := fun v => hsN v v.2
  have h_sum_eq_9 : ∑ v : Fin (L.U ^ 13), A.D (g v • y) ≤ (L.U : ℝ) ^ 13 * L.top := by
    have h_etale_chart : ∀ v, A.D (g v • y) = A.D y := fun v => A.degree_invariant_under_torsor (g v) hy.1
    rw [Finset.sum_congr rfl fun v _ => h_etale_chart v, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left hy.2.2 (by positivity)
  have hX : ∑ v : Fin (L.U ^ 13), A.D (g v • y) + error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤
      (L.U : ℝ) ^ 14 * L.top := by
    have := top_plus_c0_bound hN
    linarith
  have hT : log_house s + ((L.U ^ 13 : ℕ) : ℝ) + 1 ≤ 3 * L.J := by
    push_cast
    exact s_plus_U13_bound hN hs
  have hμ : (nonzero_order_count top o : ℝ) * L.S.κ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2) := by
    have h₁ : (nonzero_order_count top o : ℝ) ≤ L.U := by
      exact_mod_cast (injective_map_nonzero_count_bound (intertwining_structured_decomposition_partition_3.1.comp Sum.inl_injective) o).trans hsum
    exact mul_le_mul h₁ hN.lam.2.2 L.S.kappa_nonneg (Nat.cast_nonneg _)
  have last_component_5 := prop_chain_4 L.S Z w (index_indicator o) top bot C s (c * L.ε) (95 * L.π) m
    ((L.U : ℝ) ^ 14 * L.top) (3 * L.J) (nonzero_order_count top o * L.S.κ) intertwining_structured_decomposition_partition_3.1 hint top_val_eq.le s_ne_shifted
    hN.low.2.2.2 hX hT h_intro_116
  have hH := L.S.f_prime_additive.base_structure_exists.height C s s_ne_shifted
  refine ⟨⟨hH.1, hH.2.1, hH.2.2.trans ?_⟩, ?_⟩
  · have := recursive_bound_chain hN hs
    push_cast at this ⊢
    linarith
  · have h_sum_bound_4 : ((L.U ^ 13 : ℕ) : ℝ) * (c * L.ε) + √(4 * (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) * L.S.η) +
        √(2 * ((L.U ^ 13 : ℕ) : ℝ) * (nonzero_order_count top o * L.S.κ)) ≤
        (L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2) := by
      have := sqrt_sum_bound_main_estimates_and_descent hN hμ
      push_cast
      linarith
    have hwt : m + (4 * (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η +
        2 * ((L.U ^ 13 : ℕ) : ℝ) * (3 * L.J)) ≤ m + L.μ₁ / 2 := by
      have := inequality_bound_mu_one_half hN
      push_cast
      linarith
    exact hM.mono last_component_5 hwt fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans h_sum_bound_4⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

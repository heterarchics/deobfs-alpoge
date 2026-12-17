import Proofs.valuation_dichotomy_properties

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex
open Classical bounded_height_framework.valuation_derivation_framework Equiv

namespace valuation_power_bound_chain

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem perm_preserves_eighth_power_condition {u : Fin 4 → F} (h : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Equiv.Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, hij⟩ := h.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem valuation_product_perm_sq_E7_div (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    valuation_lt_r w (u ∘ σ) E = w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ^ 7 := by
  unfold valuation_lt_r
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u]

theorem valuation_perturbation_equal (w : Valuation F Γ) (v : Fin 4 → F) (E E' : F)
    (h : valuation_lt_r w v (E - E') < valuation_lt_r w v E) : valuation_lt_r w v E' = valuation_lt_r w v E := by
  have key : ∀ X, valuation_lt_r w v X = (w ((∏ i, v i) ^ 2 / v 0) * w X ^ 7) ^ 7 := by
    intro X
    unfold valuation_lt_r
    simp only [map_pow, map_mul, div_eq_mul_inv, mul_pow]
    ac_rfl
  have hlt : w (E - E') < w E := by
    by_contra hc
    push Not at hc
    rw [key, key] at h
    exact absurd h (not_lt.2 (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hc 7)) 7))
  have hE : w E' = w E := by
    have := Valuation.map_sub_eq_of_lt_left w hlt
    rwa [sub_sub_cancel] at this
  rw [key, key, hE]

theorem derivation_valuation_perm_equality {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q) (hN : permutation_existence_and_bound) (hS : nonzero_symmetric_valuation)
    (k : Fin 4) (hr : perm_invariant_valuation_property D w δ q u k) (σ : Equiv.Perm (Fin 4)) (E : F) (hσ : σ 0 = k)
    (hE : solution_form D w δ q (u ∘ σ) E) : valuation_lt_r w (u ∘ σ) E = total_rank_sum D w δ u := by
  obtain ⟨τ, schwarz_lemma_monotonicity, hτ, h_e_eq_zero, norm_sq_eq_x⟩ := hr
  have boolean_component_weight := perm_preserves_eighth_power_condition hu τ
  obtain ⟨-, hN2⟩ := hN K F D (u ∘ τ) boolean_component_weight w δ q h2 hA hF
  obtain ⟨r_nonneg, r_sigma_pos, -⟩ := hS K F D u hu w δ q h2 hA hF
  have hcomp : (u ∘ τ) ∘ (τ⁻¹ * σ) = u ∘ σ := by
    funext i
    simp
  have h0 : (τ⁻¹ * σ) 0 = 0 := by
    simp [Equiv.Perm.mul_apply, hσ, ← hτ]
  have hle := (hN2 schwarz_lemma_monotonicity h_e_eq_zero).2 (τ⁻¹ * σ) E h0 (by rwa [hcomp])
  rw [r_sigma_pos τ] at hle
  have h_r_nonneg : 0 < total_rank_sum D w δ u := zero_lt_iff.2 r_nonneg
  have aeval_homogeneous_scaling_span_integrality_transcendence : w 2 ^ 49 * total_rank_sum D w δ u < total_rank_sum D w δ u :=
    mul_lt_of_lt_one_left h_r_nonneg (pow_lt_one₀ zero_le h2 (by norm_num))
  have heq := valuation_perturbation_equal w (u ∘ τ) schwarz_lemma_monotonicity E (lt_of_le_of_lt hle (by rw [norm_sq_eq_x]; exact aeval_homogeneous_scaling_span_integrality_transcendence))
  calc valuation_lt_r w (u ∘ σ) E = valuation_lt_r w (u ∘ τ) E := by rw [valuation_product_perm_sq_E7_div, valuation_product_perm_sq_E7_div, hσ, hτ]
    _ = total_rank_sum D w δ u := heq.trans norm_sq_eq_x

theorem derivation_quotient_rule_valuation_power_bound_chain {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : derivative_ratio_valuation_dichotomy_main D (a / b) = D a / a - D b / b := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem valuation_power_inequality_transfer {N X Y m c m' : Γ} (hN : N ≠ 0) (h : N * X ≤ c * Y)
    (hm : m * c ^ 7 ≤ m' * N ^ 7) : m * X ^ 7 ≤ m' * Y ^ 7 := by
  have h7 : (N * X) ^ 7 ≤ (c * Y) ^ 7 := pow_le_pow_left' h 7
  have key : m * X ^ 7 * N ^ 7 ≤ m' * Y ^ 7 * N ^ 7 := by
    calc m * X ^ 7 * N ^ 7 = m * (N * X) ^ 7 := by rw [mul_pow]; ac_rfl
      _ ≤ m * (c * Y) ^ 7 := mul_le_mul_right h7 m
      _ = m * c ^ 7 * Y ^ 7 := by rw [mul_pow, mul_assoc]
      _ ≤ m' * N ^ 7 * Y ^ 7 := mul_le_mul_left hm _
      _ = m' * Y ^ 7 * N ^ 7 := by rw [mul_right_comm]
  have field_extension_transfer : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have := mul_le_mul_left key (N ^ 7)⁻¹
  rwa [mul_inv_cancel_right₀ field_extension_transfer, mul_inv_cancel_right₀ field_extension_transfer] at this

theorem valuation_max_power_inequality {N X eigenvalue_condition_pullback homogeneous_valuation_norm_bounds m c1 c2 m1 max_val_second_pair : Γ} (hN : N ≠ 0)
    (h : N * X ≤ max (c1 * eigenvalue_condition_pullback) (c2 * homogeneous_valuation_norm_bounds)) (hm1 : m * c1 ^ 7 ≤ m1 * N ^ 7)
    (exponential_inverse_for_level_two : m * c2 ^ 7 ≤ max_val_second_pair * N ^ 7) : m * X ^ 7 ≤ max (m1 * eigenvalue_condition_pullback ^ 7) (max_val_second_pair * homogeneous_valuation_norm_bounds ^ 7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (valuation_power_inequality_transfer hN h hm1)
  · exact le_max_of_le_right (valuation_power_inequality_transfer hN h exponential_inverse_for_level_two)

theorem valuation_bound_c7_le_N7 {p a c N : Γ} (ha : a ≤ N) (hc : c ≤ N) :
    p * a * c ^ 7 ≤ p * c * N ^ 7 := by
  calc p * a * c ^ 7 = p * c * (a * c ^ 6) := by
        rw [show (7 : ℕ) = 6 + 1 from rfl, pow_succ]; ac_rfl
    _ ≤ p * c * (N * N ^ 6) := mul_le_mul_right (mul_le_mul' ha (pow_le_pow_left' hc 6)) _
    _ = p * c * N ^ 7 := by rw [← pow_succ']

theorem valuation_linear_combination_max_bound {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {s membership_implies_cauchy decomposition_preserved_under_polynomial_op twisted_action_on_triple ub X P Q : F} (e : s * X = -(twisted_action_on_triple * P + ub * Q)) (hs : N ≤ w s)
    (hi : w membership_implies_cauchy ≤ N) (hj : w decomposition_preserved_under_polynomial_op ≤ N) (ha : w twisted_action_on_triple ≤ N) (hb : w ub ≤ N) :
    w membership_implies_cauchy * w decomposition_preserved_under_polynomial_op * w X ^ 7 ≤ max (w membership_implies_cauchy * w twisted_action_on_triple * w P ^ 7) (w decomposition_preserved_under_polynomial_op * w ub * w Q ^ 7) := by
  have h1 : N * w X ≤ max (w twisted_action_on_triple * w P) (w ub * w Q) := by
    calc N * w X ≤ w s * w X := mul_le_mul_left hs _
      _ = w (twisted_action_on_triple * P + ub * Q) := by rw [← map_mul, e, Valuation.map_neg]
      _ ≤ max (w (twisted_action_on_triple * P)) (w (ub * Q)) := Valuation.map_add _ _ _
      _ = max (w twisted_action_on_triple * w P) (w ub * w Q) := by rw [map_mul, map_mul]
  exact valuation_max_power_inequality hN h1 (valuation_bound_c7_le_N7 hj ha)
    (by rw [mul_comm (w membership_implies_cauchy) (w decomposition_preserved_under_polynomial_op)]; exact valuation_bound_c7_le_N7 hi hb)

theorem valuation_sum_strictly_less {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ)
    (hn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) (h0 : w (u 0) = norm_sup w u) :
    w (u 0 + u 1) < norm_sup w u := by
  by_contra hc
  rw [not_lt] at hc
  have hW : ∀ k, w (u k) ≤ norm_sup w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have hN : norm_sup w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → F, ∀ i, x i = D (u i) / u i := ⟨_, fun _ => rfl⟩
  have hom : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) = x i - x j := fun i j => by
    rw [hx, hx]
    exact derivation_quotient_rule_valuation_power_bound_chain D (hu.ne i) (hu.ne j)
  have h_tendsto_sum : ∀ i, u i * x i = D (u i) := fun i => by
    rw [hx]
    exact mul_div_cancel₀ _ (hu.ne i)
  have h_sum_zero_2 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hsum : u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 = 0 := by
    rw [h_tendsto_sum 0, h_tendsto_sum 1, h_tendsto_sum 2, h_tendsto_sum 3]
    simpa using congrArg D h_sum_zero_2
  obtain ⟨T, hT⟩ : ∃ T : Fin 4 → Fin 4 → Γ,
      ∀ i j, T i j = w (u i) * w (u j) * w (x i - x j) ^ 7 := ⟨_, fun _ _ => rfl⟩
  have hTs : ∀ i j, T j i = T i j := fun i j => by
    rw [hT, hT, mul_comm (w (u j)), Valuation.map_sub_swap]
  have hpp : ∀ i j, bounded_height_framework.valuation_dichotomy_main.pp D w u i j = T i j / norm_sup w u ^ 2 := fun i j => by
    rw [bounded_height_framework.valuation_dichotomy_main.pp, hom, map_mul, map_mul, map_pow, hT]
  have h_off_diag_zero : (u 0 + u 1) * (x 1 - x 2) = -(u 0 * (x 0 - x 1) + u 3 * (x 3 - x 2)) := by
    linear_combination hsum - x 2 * h_sum_zero_2
  have dot_product_expand : (u 0 + u 1) * (x 1 - x 3) = -(u 0 * (x 0 - x 1) + u 2 * (x 2 - x 3)) := by
    linear_combination hsum - x 3 * h_sum_zero_2
  have h_linear_identity : (u 0 + u 1) * (x 0 - x 2) = -(u 1 * (x 1 - x 0) + u 3 * (x 3 - x 2)) := by
    linear_combination hsum - x 2 * h_sum_zero_2
  have h_linear_rel : (u 0 + u 1) * (x 0 - x 3) = -(u 1 * (x 1 - x 0) + u 2 * (x 2 - x 3)) := by
    linear_combination hsum - x 3 * h_sum_zero_2
  have h12 : T 1 2 ≤ max (T 0 1) (T 2 3) := by
    have := valuation_linear_combination_max_bound w hN h_off_diag_zero hc (hW 1) (hW 2) (hW 0) (hW 3)
    rw [mul_comm (w (u 1)) (w (u 0)), Valuation.map_sub_swap w (x 3) (x 2)] at this
    simpa only [hT] using this
  have h13 : T 1 3 ≤ max (T 0 1) (T 2 3) := by
    have := valuation_linear_combination_max_bound w hN dot_product_expand hc (hW 1) (hW 3) (hW 0) (hW 2)
    rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
    simpa only [hT] using this
  have h_height_bound_7 : T 0 2 ≤ max (T 0 1) (T 2 3) := by
    have := valuation_linear_combination_max_bound w hN h_linear_identity hc (hW 0) (hW 2) (hW 1) (hW 3)
    rw [Valuation.map_sub_swap w (x 1) (x 0), Valuation.map_sub_swap w (x 3) (x 2)] at this
    simpa only [hT] using this
  have sum_ne_zero : T 0 3 ≤ max (T 0 1) (T 2 3) := by
    have := valuation_linear_combination_max_bound w hN h_linear_rel hc (hW 0) (hW 3) (hW 1) (hW 2)
    rw [Valuation.map_sub_swap w (x 1) (x 0), mul_comm (w (u 3)) (w (u 2))] at this
    simpa only [hT] using this
  have hd : ∀ i, T i i ≤ max (T 0 1) (T 2 3) := fun i => by simp [hT]
  have key : ∀ i j, T i j ≤ max (T 0 1) (T 2 3) := by
    intro i j
    have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    all_goals first
      | exact hd _
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact h12 | exact h13 | exact h_height_bound_7 | exact sum_ne_zero
      | (rw [hTs 0 1]; exact le_max_left _ _)
      | (rw [hTs 2 3]; exact le_max_right _ _)
      | (rw [hTs 1 2]; exact h12) | (rw [hTs 1 3]; exact h13)
      | (rw [hTs 0 2]; exact h_height_bound_7) | (rw [hTs 0 3]; exact sum_ne_zero)
  have log_height_division_bound : ∀ a b : Γ, a ≤ b → a / norm_sup w u ^ 2 ≤ b / norm_sup w u ^ 2 := fun a b h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left h _
  have hle : bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
    refine Finset.sup_le fun c _ => ?_
    simp only [bounded_height_framework.valuation_dichotomy_main.cross_pair_norm, hpp]
    rcases le_max_iff.1 (key c.1 c.2) with h | h
    · exact le_max_of_le_left (log_height_division_bound _ _ h)
    · exact le_max_of_le_right (log_height_division_bound _ _ h)
  exact absurd hn (not_lt.2 hle)

theorem permutation_invariant_valuation_power_bound_chain_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem derivation_inverse_negation_valuation_power_bound_chain {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) (hx : x ≠ 0) : derivative_ratio_valuation_dichotomy_main D x⁻¹ = -derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem pp_symmetric_valuation_power_bound_chain {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    bounded_height_framework.valuation_dichotomy_main.pp D w u j i = bounded_height_framework.valuation_dichotomy_main.pp D w u i j := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [show u j / u i = (u i / u j)⁻¹ from (inv_div _ _).symm,
    derivation_inverse_negation_valuation_power_bound_chain D _ (div_ne_zero hi hj), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem pp_permutation_equivariance_valuation_power_bound_chain {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    bounded_height_framework.valuation_dichotomy_main.pp D w (u ∘ σ) i j = bounded_height_framework.valuation_dichotomy_main.pp D w u (σ i) (σ j) := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [permutation_invariant_valuation_power_bound_chain_2]
  rfl

theorem permutation_invariant_valuation_power_bound_chain {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_permutation_equivariance_valuation_power_bound_chain]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [pp_permutation_equivariance_valuation_power_bound_chain] using this

theorem not_when_v1_lt_v0 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (h : w (v 1) < w (v 0)) : ¬ witt_congruence_pair D w v := by
  intro hN
  have := hN.2.1
  rw [Valuation.map_add_eq_of_lt_left w h] at this
  exact absurd h (not_lt.2 this.le)

theorem not_all_rotations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hN : ¬ witt_congruence_pair D w v) (h2 : w (v 2) < w (v 0))
    (h3 : w (v 3) < w (v 0)) : ∀ i, ¬ witt_congruence_pair D w (good_tuple_drop i v) := by
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · have e : good_tuple_drop 0 v = v := by
      funext k
      simp [good_tuple_drop]
    rwa [e]
  · exact not_when_v1_lt_v0 D w _ (by simpa [good_tuple_drop, Equiv.swap_apply_of_ne_of_ne] using h2)
  · exact not_when_v1_lt_v0 D w _ (by simpa [good_tuple_drop, Equiv.swap_apply_of_ne_of_ne] using h3)

theorem valuation_case_split_four_tuple {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ)
    (hn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) (h0 : w (u 0) = norm_sup w u)
    (height_zero_one_bound : w (u 0 + u 1) < norm_sup w u) (δ q : F → F) :
    w (u 1) = norm_sup w u ∧
    ((witt_congruence_pair D w u ∧ w (u 2) = w (u 3) ∧ solution_form D w δ q u (normalized_cross_term D δ q u / u 0) ∧
        solution_form D w δ q (u ∘ swap 0 1) (normalized_cross_term D δ q (u ∘ swap 0 1) / u 1)) ∨
      (¬ witt_congruence_pair D w u ∧ w (u 2) < norm_sup w u ∧ w (u 3) < norm_sup w u ∧ w (u 0 + u 1) = min_pair_ratio w u * norm_sup w u ∧
        solution_form D w δ q u (specific_cross_term D δ q u / u 0) ∧
        solution_form D w δ q (u ∘ swap 0 1) (specific_cross_term D δ q (u ∘ swap 0 1) / u 1))) := by
  have kernel_nonzero_3 := hu.ne
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have h_poly_coeff_nonneg : norm_sup w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 0)
  have h1 : w (u 1) = norm_sup w u := by
    refine le_antisymm (hle 1) ?_
    by_contra hc
    push Not at hc
    have e := Valuation.map_add_eq_of_lt_left w (show w (u 1) < w (u 0) by rwa [h0])
    rw [e, h0] at height_zero_one_bound
    exact lt_irrefl _ height_zero_one_bound
  have hsum : u 2 = -(u 0 + u 1) - u 3 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    linear_combination e
  have hsum' : u 0 + u 1 = -(u 2 + u 3) := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    linear_combination e
  have cons_le_sum_pairs : (u ∘ swap 0 1) 0 = u 1 := by simp
  have hv1 : (u ∘ swap 0 1) 1 = u 0 := by simp
  have global_presentation_existence_conjecture_trivial : (u ∘ swap 0 1) 2 = u 2 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have h_projection : (u ∘ swap 0 1) 3 = u 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have hnA : norm_sup w (u ∘ swap 0 1) = norm_sup w u := permutation_invariant_valuation_power_bound_chain_2 w u _
  have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ swap 0 1) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := permutation_invariant_valuation_power_bound_chain D w u _
  have hnn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ swap 0 1) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    have e2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
    have ratio_bilinear_derivation_difference : (swap (0 : Fin 4) 1) 3 = 3 := by decide
    rw [pp_permutation_equivariance_valuation_power_bound_chain, pp_permutation_equivariance_valuation_power_bound_chain, swap_apply_left, swap_apply_right, e2, ratio_bilinear_derivation_difference,
      pp_symmetric_valuation_power_bound_chain D w u 0 1 (kernel_nonzero_3 0) (kernel_nonzero_3 1)]
  refine ⟨h1, ?_⟩
  rcases lt_or_ge (w (u 0 + u 1)) (w (u 3)) with h3 | h3
  · left
    have hN : witt_congruence_pair D w u := ⟨hn, by rwa [h1], h3⟩
    have norm_times_unit : witt_congruence_pair D w (u ∘ swap 0 1) := by
      refine ⟨by rw [hnn, hep]; exact hn, ?_, ?_⟩
      · rw [cons_le_sum_pairs, hv1, add_comm, h0]; exact height_zero_one_bound
      · rw [cons_le_sum_pairs, hv1, h_projection, add_comm]; exact h3
    refine ⟨hN, ?_, Or.inl ⟨hN, rfl⟩, Or.inl ⟨norm_times_unit, by rw [cons_le_sum_pairs]⟩⟩
    rw [hsum, sub_eq_add_neg, Valuation.map_add_eq_of_lt_right w
      (by rwa [Valuation.map_neg, Valuation.map_neg]), Valuation.map_neg]
  · right
    have hN : ¬ witt_congruence_pair D w u := fun h => absurd h.2.2 (not_lt.2 h3)
    have h_g3_fixed : w (u 3) < norm_sup w u := lt_of_le_of_lt h3 height_zero_one_bound
    have h_two_pow_bound : w (u 2) ≤ w (u 0 + u 1) := by
      rw [hsum]
      refine (Valuation.map_sub w _ _).trans ?_
      rw [Valuation.map_neg]
      exact max_le le_rfl h3
    have h2' : w (u 2) < norm_sup w u := lt_of_le_of_lt h_two_pow_bound height_zero_one_bound
    have hM : w (u 0 + u 1) = max (w (u 2)) (w (u 3)) := by
      refine le_antisymm ?_ (max_le h_two_pow_bound h3)
      rw [hsum', Valuation.map_neg]
      exact Valuation.map_add w _ _
    have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u * norm_sup w u = max (w (u 2)) (w (u 3)) := by
      unfold min_pair_ratio
      rw [h0, h1, max_self, min_eq_right (max_le h2'.le h_g3_fixed.le), div_mul_cancel₀ _ h_poly_coeff_nonneg]
    have norm_times_unit : ¬ witt_congruence_pair D w (u ∘ swap 0 1) := fun h => by
      have := h.2.2
      rw [cons_le_sum_pairs, hv1, h_projection, add_comm] at this
      exact absurd this (not_lt.2 h3)
    refine ⟨hN, h2', h_g3_fixed, by rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hM], Or.inr ⟨?_, Or.inl ⟨h0, rfl⟩⟩,
      Or.inr ⟨?_, Or.inl ⟨by rw [cons_le_sum_pairs, hnA, h1], by rw [cons_le_sum_pairs]⟩⟩⟩
    · exact not_all_rotations D w u hN (by rwa [h0]) (by rwa [h0])
    · exact not_all_rotations D w _ norm_times_unit (by rwa [cons_le_sum_pairs, global_presentation_existence_conjecture_trivial, h1]) (by rwa [cons_le_sum_pairs, h_projection, h1])

theorem valuation_div_two_bound_valuation_power_bound_chain {F : Type} [Field F] (w : Valuation F Γ) (x : F) (y : Γ)
    (h : w x ≤ w 2 * y) : w (x / 2) ≤ y := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, div_zero, map_zero]
    exact zero_le
  · have hw : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
    rw [map_div₀, div_le_iff₀ hw, mul_comm]
    exact h

theorem delta_vanishes_at_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have h := hA.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem delta_one_valuation_bound_valuation_power_bound_chain {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hA.mul 1 1
  simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, Nat.cast_ofNat] at h
  exact h

theorem delta_neg_one_valuation_bound_valuation_power_bound_chain {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, delta_vanishes_at_zero hA, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (delta_one_valuation_bound_valuation_power_bound_chain hA)

theorem symbol_antisymmetric_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : symbol D δ g h = δ g / g * derivative_ratio_valuation_dichotomy_main D h - δ h / h * derivative_ratio_valuation_dichotomy_main D g := by
  simp only [symbol, derivative_ratio_valuation_dichotomy_main]
  ring

theorem symbol_properties_under {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) :
    (∀ g g' h : F, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h) ≤ w (derivative_ratio_valuation_dichotomy_main D h)) ∧
    (∀ g h : F, delta_symbol_half D δ g h = -delta_symbol_half D δ h g) ∧
    (∀ g : F, w (delta_symbol_half D δ g 1) ≤ w (derivative_ratio_valuation_dichotomy_main D g) ∧ w (delta_symbol_half D δ g (-1)) ≤ w (derivative_ratio_valuation_dichotomy_main D g)) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 → 1 + h ≠ 0 →
      w ((1 + h) * delta_symbol_half D δ g (1 + h) - h * delta_symbol_half D δ g h) ≤ max 1 (w h) * w (derivative_ratio_valuation_dichotomy_main D g)) ∧
    (∀ g : F, g ≠ 0 → g ≠ 1 → w (g - 1) * w (delta_symbol_half D δ g (g - 1)) ≤ max (w g) 1 * w (derivative_ratio_valuation_dichotomy_main D g)) := by
  have exists_lift_with_decomposition : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g g' h hg hg' hh
    have e : delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h =
        ((δ (g * g') - g * δ g' - g' * δ g) / (g * g') * derivative_ratio_valuation_dichotomy_main D h) / 2 := by
      simp only [delta_symbol_half, symbol_antisymmetric_formula, derivative_ratio_valuation_dichotomy_main, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    apply valuation_div_two_bound_valuation_power_bound_chain
    have hm := hA.mul g g'
    rw [exists_lift_with_decomposition] at hm
    have hpos : (0 : Γ) < w (g * g') :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    rw [map_mul]
    refine mul_le_mul_left ?_ _
    rw [map_div₀, div_le_iff₀ hpos, map_mul]
    exact hm
  · intro g h
    simp only [delta_symbol_half, symbol]
    ring
  · intro g
    constructor
    · have e : delta_symbol_half D δ g 1 = (-(δ 1) * derivative_ratio_valuation_dichotomy_main D g) / 2 := by
        simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, Derivation.map_one_eq_zero, mul_zero, zero_sub, mul_one]
        ring
      rw [e]
      apply valuation_div_two_bound_valuation_power_bound_chain
      rw [map_mul, Valuation.map_neg]
      exact mul_le_mul_left (delta_one_valuation_bound_valuation_power_bound_chain hA) _
    · have e : delta_symbol_half D δ g (-1) = (δ (-1) * derivative_ratio_valuation_dichotomy_main D g) / 2 := by
        simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
          zero_sub, mul_neg, mul_one]
        ring
      rw [e]
      apply valuation_div_two_bound_valuation_power_bound_chain
      rw [map_mul]
      exact mul_le_mul_left (delta_neg_one_valuation_bound_valuation_power_bound_chain hA) _
  · intro g h hg hh h1
    have e : (1 + h) * delta_symbol_half D δ g (1 + h) - h * delta_symbol_half D δ g h = (-(δ (1 + h) - δ h) * derivative_ratio_valuation_dichotomy_main D g) / 2 := by
      simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    apply valuation_div_two_bound_valuation_power_bound_chain
    have ha := hA.add 1 h
    rw [exists_lift_with_decomposition, map_one] at ha
    have hb : w (δ (1 + h) - δ h) ≤ w 2 * max 1 (w h) := by
      have e2 : δ (1 + h) - δ h = (δ (1 + h) - δ 1 - δ h) + δ 1 := by ring
      rw [e2]
      exact Valuation.map_add_le w ha
        ((delta_one_valuation_bound_valuation_power_bound_chain hA).trans (le_mul_of_one_le_right zero_le (le_max_left _ _)))
    rw [map_mul, Valuation.map_neg, ← mul_assoc]
    exact mul_le_mul_left hb _
  · intro g hg hg1
    have inv_g_succ_le_one : g - 1 ≠ 0 := sub_ne_zero.2 hg1
    have e : (g - 1) * delta_symbol_half D δ g (g - 1) = ((δ g - δ (g - 1)) * derivative_ratio_valuation_dichotomy_main D g) / 2 := by
      simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, map_sub, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [← map_mul, e]
    apply valuation_div_two_bound_valuation_power_bound_chain
    have ha := hA.add (g - 1) 1
    rw [exists_lift_with_decomposition, map_one, sub_add_cancel] at ha
    have hm : max (w (g - 1)) 1 ≤ max (w g) 1 := by
      refine max_le ?_ (le_max_right _ _)
      have := Valuation.map_sub w g 1
      rwa [map_one] at this
    have hb : w (δ g - δ (g - 1)) ≤ w 2 * max (w g) 1 := by
      have e2 : δ g - δ (g - 1) = (δ g - δ (g - 1) - δ 1) + δ 1 := by ring
      rw [e2]
      exact Valuation.map_add_le w (ha.trans (mul_le_mul_right hm _))
        ((delta_one_valuation_bound_valuation_power_bound_chain hA).trans (le_mul_of_one_le_right zero_le (le_max_right _ _)))
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left hb _

theorem valuation_power_bound_four_tuple {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (h0 : w (u 0) = norm_sup w u) :
    valuation_lt_r w u (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2 / u 0) ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u ^ 14 := by
  unfold valuation_lt_r
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  apply pow_le_pow_left' _ 7
  by_cases hu0 : u 0 = 0
  · simp [hu0]
  have hX : (∏ i, u i) ^ 2 * (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
      (u 1 / u 0) ^ 2 * ((u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7) ^ 2 / u 0 ^ 4) := by
    rw [Fin.prod_univ_four]
    field_simp
  have hb : w (u 1) ≤ norm_sup w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  have hA : norm_sup w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 hu0
  have h23 : bounded_height_framework.valuation_dichotomy_main.pp D w u 2 3 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := le_max_right _ _
  rw [hX]
  simp only [map_mul, map_div₀, map_pow, h0]
  calc (w (u 1) / norm_sup w u) ^ 2 * ((w (u 2) * w (u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7) ^ 2 / norm_sup w u ^ 4)
      ≤ 1 * ((w (u 2) * w (u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7) ^ 2 / norm_sup w u ^ 4) := by
        gcongr ?_ * _
        exact pow_le_one' ((div_le_one₀ (zero_lt_iff.2 hA)).2 hb) 2
    _ = bounded_height_framework.valuation_dichotomy_main.pp D w u 2 3 ^ 2 := by
        unfold bounded_height_framework.valuation_dichotomy_main.pp
        rw [one_mul, div_pow, ← pow_mul, map_mul, map_mul, map_pow]
    _ ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u ^ 2 := pow_le_pow_left' h23 2

theorem strict_valuation_bound_four_tuple {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F)
    (hn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) (h0 : w (u 0) = norm_sup w u)
    (morphism_evaluation_at_points : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u = bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u) (hR : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u ≠ 0) :
    valuation_lt_r w u (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2 / u 0) < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
  have hle := valuation_power_bound_four_tuple D u w h0
  rw [morphism_evaluation_at_points] at hR ⊢
  by_cases quadratic_form_real_part_nonnegativity : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u = 0
  · rw [quadratic_form_real_part_nonnegativity, zero_pow (by norm_num)] at hle
    exact lt_of_le_of_lt hle (zero_lt_iff.2 hR)
  · refine lt_of_le_of_lt hle (lt_of_lt_of_le ?_ (le_max_of_le_left (le_max_left _ _)))
    rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul, sq]
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hn (zero_lt_iff.2 quadratic_form_real_part_nonnegativity)) zero_le
      (by norm_num)

theorem algebraic_rational_identity_valuation_power_bound_chain {F : Type} [Field F]
    (b h h_elem_2 fU spec_inclusion_localization f1 f_element h_f_elem_2 j C_r2_times_combined_plus_T_pow h_a_b_prop open_ball perm_cond_hyp f_witness : F) (hb1 : 1 + b ≠ 0) (norm_le_one_2 : 1 + h ≠ 0)
    (ho : f_witness ^ 2 = b ^ 2 * open_ball ^ 2 / (1 + b) ^ 2) :
    (b ^ 2 * h_elem_2 + b * (C_r2_times_combined_plus_T_pow + h_a_b_prop) * (open_ball - (C_r2_times_combined_plus_T_pow + h_a_b_prop))) / (1 + b) ^ 2
        - (b ^ 2 * fU + b * C_r2_times_combined_plus_T_pow * (open_ball - C_r2_times_combined_plus_T_pow)) / (1 + b) ^ 2 - f_witness ^ 2
        - (b * h_a_b_prop * (open_ball - 2 * C_r2_times_combined_plus_T_pow - h_a_b_prop)
          + b ^ 2 * (h ^ 2 * (h_f_elem_2 - j ^ 2) + h * open_ball * (perm_cond_hyp - open_ball)) / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * j ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      b ^ 2 / (1 + b) ^ 2 * ((h_elem_2 - fU - spec_inclusion_localization) + (spec_inclusion_localization - f1 - f_element) + (f1 - open_ball ^ 2)
        + ((1 + h) ^ 2 * f_element - h ^ 2 * h_f_elem_2 - h * open_ball * (perm_cond_hyp - open_ball)) / (1 + h) ^ 2) := by
  rw [ho]
  field_simp
  ring

theorem symmetric_valuation_power_bound_chain {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : submodule_x D δ q g h = submodule_x D δ q h g := by
  unfold submodule_x delta_symbol_half symbol
  ring

theorem multiplicative_valuation_power_bound_chain {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : derivative_ratio_valuation_dichotomy_main D (g * g') = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D g' := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem negation_invariant_valuation_power_bound_chain {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem special_quadratic_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b : F) (hx : x ≠ 0) (hb : b ≠ 0) (hbx : 1 + b = -x) :
    derivative_ratio_valuation_dichotomy_main D x ^ 2 = b ^ 2 * derivative_ratio_valuation_dichotomy_main D b ^ 2 / (1 + b) ^ 2 := by
  have hb' : b = -x - 1 := by linear_combination hbx
  have hD : D b = -D x := by rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  unfold derivative_ratio_valuation_dichotomy_main
  rw [hbx, hD]
  field_simp


theorem main_valuation_inequality_four_tuple {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q) (hL : entropy_admissibility)
    (hN : witt_congruence_pair D w u) (h0 : w (u 0) = norm_sup w u) (h1 : w (u 1) = norm_sup w u)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    w (normalized_cross_term D δ q (u ∘ swap 0 1) - normalized_cross_term D δ q u - derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2
        - (b * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * (derivative_ratio_valuation_dichotomy_main D b - 2 * derivative_ratio_valuation_dichotomy_main D U - derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (submodule_x D δ q b h - delta_symbol_half D δ b h ^ 2) + h * derivative_ratio_valuation_dichotomy_main D b * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * delta_symbol_half D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) ≤
      w 2 * w b ^ 2 * max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
        (max (size D w δ (-1) b) (max (w (delta_symbol_half D δ b (1 + h))) (w (derivative_ratio_valuation_dichotomy_main D b)))) ^ 2 := by
  obtain ⟨-, hN1, h_scaled_bound_5⟩ := hN
  have kernel_nonzero_3 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have height_zero_one_bound : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := kernel_nonzero_3 0
  have hu1 := kernel_nonzero_3 1
  have hu2 := kernel_nonzero_3 2
  have hu3 := kernel_nonzero_3 3
  have hp : ∀ i, 0 < w (u i) := fun i => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (kernel_nonzero_3 i))
  set A := u 0 / u 1 with ha_def_2
  have h_poly_coeff_nonneg : A ≠ 0 := div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 1)
  have h_bound_26 : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 (kernel_nonzero_3 1)) (kernel_nonzero_3 3)
  have corollary_Q : b ≠ 0 := by rw [hb]; exact div_ne_zero height_zero_one_bound (kernel_nonzero_3 3)
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 height_zero_one_bound) (kernel_nonzero_3 1)
  have hA1 : 1 + h = -A := by rw [hH, ha_def_2]; field_simp; ring
  have h_w_ne_zero : w A = 1 := by
    rw [ha_def_2, map_div₀, h0, h1]; exact div_self (by rw [← h1]; exact (hp 1).ne')
  have val_neg_one_x : w (1 + h) = 1 := by rw [hA1, Valuation.map_neg, h_w_ne_zero]
  have linear_map_diff : w h < 1 := by
    rw [hH, map_div₀, Valuation.map_neg, div_lt_one₀ (hp 1)]; exact hN1
  have hwb : w b < 1 := by
    rw [hb, map_div₀, div_lt_one₀ (hp 3)]; exact h_scaled_bound_5
  have h_one_add : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hwb
  have hb1 : 1 + b ≠ 0 := fun e => by rw [e, map_zero] at h_one_add; exact zero_ne_one h_one_add
  have norm_le_one_2 : 1 + h ≠ 0 := fun e => by rw [e, map_zero] at val_neg_one_x; exact zero_ne_one val_neg_one_x
  have hbx : 1 + b = -(u 2 / u 3) := by
    have e : u 0 + u 1 = -u 2 - u 3 := by linear_combination hsum
    rw [hb, e]; field_simp; ring
  have h_val_bound_23 : -u 0 / u 3 = U * A := by
    rw [hU, ha_def_2]; field_simp
  have hAn : (-1) * (1 + h) = A := by rw [hA1]; ring
  have quadratic_identity := special_quadratic_identity D (u 2 / u 3) b (div_ne_zero (kernel_nonzero_3 2) (kernel_nonzero_3 3)) corollary_Q hbx
  have hom := multiplicative_valuation_power_bound_chain D U A h_bound_26 h_poly_coeff_nonneg
  have h_e_eq_zero : normalized_cross_term D δ q u =
      (b ^ 2 * submodule_x D δ q U b + b * derivative_ratio_valuation_dichotomy_main D U * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D U)) / (1 + b) ^ 2 := by
    rw [hb, hU]; rfl
  have fourier_parity : normalized_cross_term D δ q (u ∘ swap 0 1) =
      (b ^ 2 * submodule_x D δ q (U * A) b + b * derivative_ratio_valuation_dichotomy_main D (U * A) * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D (U * A)))
        / (1 + b) ^ 2 := by
    rw [← h_val_bound_23, hb, add_comm (u 0)]; rfl
  obtain h_intro_35 := hL K F D u hu w δ q h2 hA hF
  have L1 := (h_intro_35 U b A h_bound_26 corollary_Q h_poly_coeff_nonneg).1
  have L2 := (h_intro_35 (-1) b (1 + h) (by norm_num) corollary_Q norm_le_one_2).1
  rw [hAn] at L2
  have pade_approximation_main := (h_intro_35 U b U h_bound_26 corollary_Q h_bound_26).2.1
  have analytic_coordinate_subalgebra := (h_intro_35 b h b corollary_Q height_bound_with_discriminant_height_and_lattice_definitions corollary_Q).2.2.2 linear_map_diff.le val_neg_one_x
  have key : normalized_cross_term D δ q (u ∘ swap 0 1) - normalized_cross_term D δ q u - derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2
        - (b * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * (derivative_ratio_valuation_dichotomy_main D b - 2 * derivative_ratio_valuation_dichotomy_main D U - derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (submodule_x D δ q b h - delta_symbol_half D δ b h ^ 2) + h * derivative_ratio_valuation_dichotomy_main D b * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * delta_symbol_half D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      b ^ 2 / (1 + b) ^ 2 * ((submodule_x D δ q (U * A) b - submodule_x D δ q U b - submodule_x D δ q A b)
        + (submodule_x D δ q A b - submodule_x D δ q (-1) b - submodule_x D δ q (1 + h) b)
        + (submodule_x D δ q (-1) b - derivative_ratio_valuation_dichotomy_main D b ^ 2)
        + ((1 + h) ^ 2 * submodule_x D δ q b (1 + h) - h ^ 2 * submodule_x D δ q b h
          - h * derivative_ratio_valuation_dichotomy_main D b * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D b)) / (1 + h) ^ 2) := by
    rw [fourier_parity, h_e_eq_zero, hom, symmetric_valuation_power_bound_chain D δ q (1 + h) b]
    exact algebraic_rational_identity_valuation_power_bound_chain _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb1 norm_le_one_2 quadratic_identity
  set M := max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
    (max (size D w δ (-1) b) (max (w (delta_symbol_half D δ b (1 + h))) (w (derivative_ratio_valuation_dichotomy_main D b)))) with hM
  have sU : size D w δ U b ≤ M := le_max_of_le_left (le_max_left _ _)
  have sc_from_ack_two : size D w δ A b ≤ M := le_max_of_le_left (le_max_right _ _)
  have s1 : size D w δ (-1) b ≤ M := le_max_of_le_right (le_max_left _ _)
  have sj : w (delta_symbol_half D δ b (1 + h)) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have group_span_via_action : w (derivative_ratio_valuation_dichotomy_main D b) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h_size_bound_11 : size D w δ (1 + h) b ≤ M := by
    have hj : delta_symbol_half D δ (1 + h) b = -delta_symbol_half D δ b (1 + h) := by unfold delta_symbol_half symbol; ring
    have ho : derivative_ratio_valuation_dichotomy_main D (1 + h) = derivative_ratio_valuation_dichotomy_main D A := by rw [hA1, negation_invariant_valuation_power_bound_chain]
    unfold size
    rw [hj, Valuation.map_neg, ho]
    refine max_le sj (max_le ?_ group_span_via_action)
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) sc_from_ack_two
  have weighted_finsupp_sum_def : w (submodule_x D δ q (U * A) b - submodule_x D δ q U b - submodule_x D δ q A b) ≤ w 2 * M ^ 2 :=
    L1.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le sU sc_from_ack_two) 2))
  have E2 : w (submodule_x D δ q A b - submodule_x D δ q (-1) b - submodule_x D δ q (1 + h) b) ≤ w 2 * M ^ 2 :=
    L2.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le s1 h_size_bound_11) 2))
  have lie_adjugation_intertwining : w (submodule_x D δ q (-1) b - derivative_ratio_valuation_dichotomy_main D b ^ 2) ≤ w 2 * M ^ 2 :=
    pade_approximation_main.trans (mul_le_mul' le_rfl (pow_le_pow_left' group_span_via_action 2))
  have weight_decomposition_proximity : w (((1 + h) ^ 2 * submodule_x D δ q b (1 + h) - h ^ 2 * submodule_x D δ q b h
      - h * derivative_ratio_valuation_dichotomy_main D b * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D b)) / (1 + h) ^ 2) ≤ w 2 * M ^ 2 := by
    rw [map_div₀, map_pow, val_neg_one_x, one_pow, div_one]
    refine analytic_coordinate_subalgebra.trans ?_
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl (max_le sj group_span_via_action)) group_span_via_action
  rw [key, map_mul, map_div₀, map_pow, map_pow, h_one_add, one_pow, div_one]
  have hS := Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w weighted_finsupp_sum_def E2) lie_adjugation_intertwining) weight_decomposition_proximity
  calc w b ^ 2 * _ ≤ w b ^ 2 * (w 2 * M ^ 2) := mul_le_mul' le_rfl hS
    _ = w 2 * w b ^ 2 * M ^ 2 := by rw [mul_left_comm, mul_assoc]

theorem power_formula (w : Valuation F Γ) (u : Fin 4 → F) (X : F) :
    valuation_lt_r w u (X / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w X ^ 7) ^ 7 := by
  unfold valuation_lt_r
  congr 1
  rw [← map_pow, ← map_mul]
  congr 1
  ring

theorem valuation_bound_inequality_valuation_power_bound_chain {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) (g b h : F) (hg : g ≠ 0) (hb : b ≠ 0)
    (hh : h ≠ 0) (e : g * h = -1 * b) :
    w (delta_symbol_half D δ b h) ≤ max (w (delta_symbol_half D δ g b)) (w (derivative_ratio_valuation_dichotomy_main D b)) := by
  obtain ⟨C1, galois_ring_of_integers, ring_hom_commutes, -, -⟩ := symbol_properties_under D w δ hA
  have e1 := C1 g h b hg hh hb
  have e2 := C1 (-1) b b (neg_ne_zero.2 one_ne_zero) hb hb
  have ratio_bilinear_derivation_difference := (ring_hom_commutes b).2
  have h_place_height_2 : delta_symbol_half D δ b b = 0 := by
    unfold delta_symbol_half symbol
    simp
  rw [e] at e1
  have key : delta_symbol_half D δ b h = -(-delta_symbol_half D δ g b + (delta_symbol_half D δ (-1 * b) b - delta_symbol_half D δ (-1) b - delta_symbol_half D δ b b)
      + delta_symbol_half D δ (-1) b + delta_symbol_half D δ b b - (delta_symbol_half D δ (-1 * b) b - delta_symbol_half D δ g b - delta_symbol_half D δ h b)) := by
    rw [galois_ring_of_integers b h]
    ring
  have hm : w (derivative_ratio_valuation_dichotomy_main D b) ≤ max (w (delta_symbol_half D δ g b)) (w (derivative_ratio_valuation_dichotomy_main D b)) := le_max_right _ _
  rw [key, Valuation.map_neg]
  refine w.map_sub_le (w.map_add_le (w.map_add_le
    (w.map_add_le ?_ (e2.trans hm)) ?_) ?_) (e1.trans hm)
  · rw [Valuation.map_neg]
    exact le_max_left _ _
  · rw [galois_ring_of_integers (-1) b, Valuation.map_neg]
    exact ratio_bilinear_derivation_difference.trans hm
  · rw [h_place_height_2, Valuation.map_zero]
    exact zero_le

theorem valuation_strict_bound_rational_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (δ : F → F)
    (hA : approximation_sequence 2 w δ) (hN : witt_congruence_pair D w u) (h0 : w (u 0) = norm_sup w u) (h1 : w (u 1) = norm_sup w u)
    (morphism_evaluation_at_points : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u = bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u) (hR : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    valuation_lt_r w u (b ^ 2 * h ^ 2 * delta_symbol_half D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) / u 0) <
      bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
  obtain ⟨hn, l_ne_one, h_witness_21⟩ := hN
  have h_last_intro_2 : witt_congruence_pair D w u := ⟨hn, l_ne_one, h_witness_21⟩
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have height_zero_one_bound : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 = -(u 2 + u 3) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hw0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hw1 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hu1
  have h_decomp_5 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have corollary_Q : b ≠ 0 := by rw [hb]; exact div_ne_zero height_zero_one_bound hu3
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 height_zero_one_bound) hu1
  have he : u 1 / u 3 * h = -1 * b := by
    rw [hH, hb]
    field_simp
  have left_kernel_of_one_minus_eps := valuation_bound_inequality_valuation_power_bound_chain D w δ hA (u 1 / u 3) b h (div_ne_zero hu1 hu3) corollary_Q height_bound_with_discriminant_height_and_lattice_definitions he
  have h23 : w (u 2) = w (u 3) := by
    have hlt : w (u 2 + u 3) < w (u 3) := by
      rw [← Valuation.map_neg, ← hsum]
      exact h_witness_21
    have := Valuation.map_sub_eq_of_lt_left w hlt
    rwa [show u 3 - (u 2 + u 3) = -u 2 by ring, Valuation.map_neg] at this
  have val_neg_one_x : w (1 + h) = 1 := by
    rw [show 1 + h = -(u 0 / u 1) by rw [hH]; field_simp; ring, Valuation.map_neg, map_div₀,
      h0, h1, div_self (by rw [← h1]; exact hw1)]
  have h_one_add : w (1 + b) = 1 := by
    rw [show 1 + b = -(u 2 / u 3) by rw [hb, hsum]; field_simp; ring, Valuation.map_neg,
      map_div₀, h23, div_self h_decomp_5]
  have as_ideal_in_x : w (b ^ 2 * h ^ 2 * delta_symbol_half D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) =
      w (b * h * delta_symbol_half D δ b h) ^ 2 := by
    rw [show b ^ 2 * h ^ 2 * delta_symbol_half D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      (b * h * delta_symbol_half D δ b h) ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) by ring, map_div₀, map_mul,
      map_pow, map_pow, map_pow, val_neg_one_x, h_one_add, one_pow, one_mul, div_one]
  rw [power_formula]
  rcases le_max_iff.1 left_kernel_of_one_minus_eps with left_kernel_of_one_minus_eps | left_kernel_of_one_minus_eps
  ·
    have w_product_eq_sum : w (b * h * delta_symbol_half D δ (u 1 / u 3) b) = w ((u 0 + u 1) * sum_ratio_term D δ u) := by
      have e : ∀ J : F, (u 0 + u 1) / u 3 * (-(u 0 + u 1) / u 1) * J =
          -((u 0 + u 1) * ((u 0 + u 1) * J / (u 1 * u 3))) := by
        intro J
        field_simp
      unfold sum_ratio_term
      rw [hb, hH, e, Valuation.map_neg]
    have hX : w (b * h * delta_symbol_half D δ b h) ^ 2 ≤ w ((u 0 + u 1) * sum_ratio_term D δ u) ^ 2 := by
      refine pow_le_pow_left' ?_ 2
      rw [← w_product_eq_sum, map_mul, map_mul (w) (b * h)]
      exact mul_le_mul' le_rfl left_kernel_of_one_minus_eps
    have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u = w ((∏ i, u i) * sum_ratio_term D δ u ^ 7) * norm_sup w u ^ 3 := by
      unfold bounded_height_framework.valuation_dichotomy_main.case_bound
      rw [if_pos h_last_intro_2]
    have reduce_polynomial_identity_to_S : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w (b * h * delta_symbol_half D δ b h) ^ 2) ^ 7 ≤
        bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u ^ 2 * w ((u 0 + u 1) / u 0) ^ 14 := by
      calc _ ≤ w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w ((u 0 + u 1) * sum_ratio_term D δ u) ^ 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hX 7)
        _ = _ := by
          rw [hjs, ← h0]
          simp only [← map_pow, ← map_mul]
          congr 1
          field_simp
    have ht : w ((u 0 + u 1) / u 0) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hw0), h0, ← h1]
      exact l_ne_one
    have case_bound_le_total : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u ^ 14 ≤ bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
      rw [morphism_evaluation_at_points]
      unfold bounded_height_framework.valuation_dichotomy_main.key_bound
      exact le_max_of_le_right (le_max_right _ _)
    rw [as_ideal_in_x]
    refine lt_of_le_of_lt (pow_le_pow_left' reduce_polynomial_identity_to_S 7) ?_
    by_cases hj : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u = 0
    · rw [hj, zero_pow two_ne_zero, zero_mul, zero_pow (by norm_num)]
      exact zero_lt_iff.2 hR
    · rw [mul_pow, ← pow_mul, ← pow_mul]
      refine lt_of_lt_of_le (mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.2 hj) _)
        (pow_lt_one₀ zero_le ht (by norm_num))) ?_
      exact case_bound_le_total
  ·
    have hbe : b = -(u 2 / u 3) - 1 := by
      rw [hb, hsum]
      field_simp
      ring
    have h_param_power_bound : D b = -D (u 2 / u 3) := by
      rw [hbe, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    have linear_map_diff : w h ≤ 1 := by
      rw [hH, map_div₀, Valuation.map_neg, div_le_one₀ (zero_lt_iff.2 hw1)]
      exact l_ne_one.le
    have ratio_maps_to_one : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self h_decomp_5]
    have hom : w (b * h * derivative_ratio_valuation_dichotomy_main D b) ≤ w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by
      have e : b * h * derivative_ratio_valuation_dichotomy_main D b = -(h * (u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by
        unfold derivative_ratio_valuation_dichotomy_main
        rw [h_param_power_bound]
        field_simp
      rw [e, Valuation.map_neg, map_mul, map_mul, ratio_maps_to_one, mul_one]
      exact mul_le_of_le_one_left zero_le linear_map_diff
    have hX : w (b ^ 2 * h ^ 2 * delta_symbol_half D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) ≤
        w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2) := by
      rw [as_ideal_in_x, map_pow]
      refine pow_le_pow_left' (le_trans ?_ hom) 2
      rw [map_mul, map_mul (w) (b * h)]
      exact mul_le_mul' le_rfl left_kernel_of_one_minus_eps
    refine lt_of_le_of_lt ?_ (strict_valuation_bound_four_tuple D u w δ hn h0 morphism_evaluation_at_points hR)
    rw [power_formula]
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hX 7)) 7

theorem valuation_power_identity_valuation_power_bound_chain (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) :
    valuation_lt_r w u (Y / u 0) = w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) ^ 7 := by
  unfold valuation_lt_r
  rw [Fin.prod_univ_four]
  congr 2
  ring

theorem valuation_sum_bound_valuation_power_bound_chain_2 (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) (R : Γ)
    (hX : valuation_lt_r w u (X / u 0) < R) (hY : valuation_lt_r w u (Y / u 0) < R) : valuation_lt_r w u ((X + Y) / u 0) < R := by
  have key : ∀ Z, valuation_lt_r w u (Z / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w Z ^ 7) ^ 7 := by
    intro Z
    unfold valuation_lt_r
    congr 1
    rw [← map_pow, ← map_mul]
    congr 1
    ring
  rw [key] at hX hY ⊢
  rcases le_total (w X) (w Y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' ((w.map_add X Y).trans (max_le h le_rfl)) 7)) 7) hY
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' ((w.map_add X Y).trans (max_le le_rfl h)) 7)) 7) hX

theorem valuation_bound_from_power_leq (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) (c R : Γ)
    (hY : w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) ≤ c) (hc : c ^ 7 < R) :
    valuation_lt_r w u (Y / u 0) < R := by
  rw [valuation_power_identity_valuation_power_bound_chain]
  exact lt_of_le_of_lt (pow_le_pow_left' hY 7) hc

theorem valuation_bound_from_power_lt (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) (c R : Γ)
    (hY : w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) < c) (hc : c ^ 7 ≤ R) :
    valuation_lt_r w u (Y / u 0) < R := by
  rw [valuation_power_identity_valuation_power_bound_chain]
  exact lt_of_lt_of_le (pow_lt_pow_left₀ hY zero_le (by norm_num)) hc

theorem valuation_product_bound_valuation_power_bound_chain_2 (w : Valuation F Γ) (V W M : F) (c : Γ) (e : V = W * M) (hW : w W ≤ 1)
    (hM : w M ≤ c) : w V ≤ c := by
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' hW).trans hM

theorem valuation_triple_product_bound_valuation_power_bound_chain (w : Valuation F Γ) (V W M K : F) (c : Γ) (e : V = W * M * K)
    (hW : w W ≤ 1) (hM : w M < c) (hK : 0 < w K) : w V < c * w K := by
  rw [e, map_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (mul_le_of_le_one_left' hW) le_rfl)
    (mul_lt_mul_of_pos_right hM hK)

theorem valuation_power_bound_q (w : Valuation F Γ) (q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2) (V g N : F)
    (e : V = q g ^ 7 * N) : w V ≤ w (g ^ 14 * N) := by
  rw [e, map_mul, map_mul, map_pow, map_pow, show 14 = 2 * 7 from rfl, pow_mul]
  exact mul_le_mul' (pow_le_pow_left' (hq g) 7) le_rfl

theorem valuation_strict_bound_complex_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (hF : q_add_mul_structure w δ q) (hN : witt_congruence_pair D w u) (h0 : w (u 0) = norm_sup w u) (h1 : w (u 1) = norm_sup w u)
    (morphism_evaluation_at_points : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u = bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u) (hR : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    valuation_lt_r w u ((b * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * (derivative_ratio_valuation_dichotomy_main D b - 2 * derivative_ratio_valuation_dichotomy_main D U - derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (submodule_x D δ q b h - delta_symbol_half D δ b h ^ 2) + h * derivative_ratio_valuation_dichotomy_main D b * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2 / u 0) < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have norm_of_two_eq_half := hu.ne 2
  have degree_triple := hu.ne 3
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  obtain ⟨obtain_first_component, hb1, h_growth_bound_5⟩ := hN
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.2 (hw hx)
  have h_val_bound_24 : w (u 3) ≤ w (u 0) :=
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)).trans_eq h0.symm
  have h_w_eq : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) + -u 3 := by linear_combination hsum
    have h' : w (-(u 0 + u 1)) < w (-u 3) := by
      rw [Valuation.map_neg, Valuation.map_neg]
      exact h_growth_bound_5
    rw [e, Valuation.map_add_eq_of_lt_right w h', Valuation.map_neg]
  have w_ratio_eq_one : w (u 2 / u 3) = 1 := by rw [map_div₀, h_w_eq, div_self (hw degree_triple)]
  have u0_div_u1_eq_one : w (u 0 / u 1) = 1 := by rw [map_div₀, h0, ← h1, div_self (hw n1)]
  have jacobian_of_scaled_basis : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, ← h1, div_self (hw n1)]
  have h_ratio_le_one : w (u 3 / u 0) ≤ 1 := by
    rw [map_div₀]
    exact (div_le_one₀ (hpos n0)).2 h_val_bound_24
  have h_ratio_lt_one_2 : w ((u 0 + u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (hpos degree_triple)).2 h_growth_bound_5
  have lift_exists : w ((u 0 + u 1) / u 0) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (hpos n0)).2 (hb1.trans_eq (h1.trans h0.symm))
  have bound_n_H : w b < 1 := hb ▸ h_ratio_lt_one_2
  have one_point_to_flag : w h < 1 := by
    rw [hH, neg_div, Valuation.map_neg, map_div₀]
    exact (div_lt_one₀ (hpos n1)).2 hb1
  have h_w_inv_one_plus_b : w ((1 + b)⁻¹) = 1 := by rw [map_inv₀, Valuation.map_one_add_of_lt w bound_n_H, inv_one]
  have h_w_inv_one_plus_h : w ((1 + h)⁻¹) = 1 := by rw [map_inv₀, Valuation.map_one_add_of_lt w one_point_to_flag, inv_one]
  have between_points_inequality : w (2 : F) ≤ 1 := by
    have := w.map_add 1 1
    rwa [map_one, max_self, one_add_one_eq_two] at this
  have corollary_Q : b ≠ 0 := by
    rw [hb]
    exact div_ne_zero hs0 degree_triple
  have h_bound_26 : U ≠ 0 := by
    rw [hU]
    exact div_ne_zero (neg_ne_zero.2 n1) degree_triple
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
    rw [hH]
    exact div_ne_zero (neg_ne_zero.2 hs0) n1
  have h1b : 1 + b ≠ 0 := fun e => by
    have := h_w_inv_one_plus_b
    rw [e, inv_zero, map_zero] at this
    exact zero_ne_one this
  have h_derivation_taylor : 1 + h ≠ 0 := fun e => by
    have := h_w_inv_one_plus_h
    rw [e, inv_zero, map_zero] at this
    exact zero_ne_one this
  have h_param_power_bound : D b = -(u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by
    have e : b = -(u 2 / u 3) - 1 := by
      rw [hb]
      field_simp
      linear_combination hsum
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold derivative_ratio_valuation_dichotomy_main
    field_simp
  have h_derivative_extension : D h = -(u 0 / u 1) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) := by
    have e : h = -(u 0 / u 1) - 1 := by
      rw [hH]
      field_simp
      ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold derivative_ratio_valuation_dichotomy_main
    field_simp
  have hUo : derivative_ratio_valuation_dichotomy_main D U = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by
    simp only [derivative_ratio_valuation_dichotomy_main, hU, neg_div, map_neg, div_neg, neg_neg]
  have h_log_quotient_split : ∀ g k : F, g ≠ 0 → k ≠ 0 → derivative_ratio_valuation_dichotomy_main D (g / k) = derivative_ratio_valuation_dichotomy_main D g - derivative_ratio_valuation_dichotomy_main D k := by
    intro g k hg hk
    simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have h_bounded_poly : derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D b = -derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by
    have e : h = b / U := by
      rw [hH, hb, hU]
      field_simp
    rw [e, h_log_quotient_split b U corollary_Q h_bound_26, hUo]
    ring
  have group_convolution_form : submodule_x D δ q b h - delta_symbol_half D δ b h ^ 2 =
      q b / b ^ 2 * derivative_ratio_valuation_dichotomy_main D h ^ 2 + q h / h ^ 2 * derivative_ratio_valuation_dichotomy_main D b ^ 2 + derivative_ratio_valuation_dichotomy_main D b * derivative_ratio_valuation_dichotomy_main D h := by
    unfold submodule_x
    ring
  have h_approximation_4 : derivative_ratio_valuation_dichotomy_main D b = -(u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) / b := by
    rw [show derivative_ratio_valuation_dichotomy_main D b = D b / b from rfl, h_param_power_bound]
  have h_o_le_h : derivative_ratio_valuation_dichotomy_main D h = -(u 0 / u 1) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / h := by
    rw [show derivative_ratio_valuation_dichotomy_main D h = D h / h from rfl, h_derivative_extension]
  rw [group_convolution_form, h_bounded_poly, hUo, h_approximation_4, h_o_le_h]
  have ratio_bound : w (u 2 / u 0) ≤ 1 := by
    rw [map_div₀, h_w_eq]
    exact (div_le_one₀ (hpos n0)).2 h_val_bound_24
  have hp : ∀ i j, bounded_height_framework.valuation_dichotomy_main.pp D w u i j = w (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7 / u 0 ^ 2) := by
    intro i j
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    rw [← h0, map_div₀, map_pow]
  have h_x_nonzero : w (u 0 * u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7 / u 0 ^ 2) ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
    rw [← hp]
    exact le_max_left _ _
  have valuation_nonneg_2 : w (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7 / u 0 ^ 2) ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
    rw [← hp]
    exact le_max_right _ _
  have valuation_bound_4 : w (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 0 ^ 2) ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
    rw [← hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have h_lt_trans_2 := h_x_nonzero.trans_lt obtain_first_component
  have h_lt_trans := valuation_nonneg_2.trans_lt obtain_first_component
  have h_pow_pos_2 : 0 < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := lt_of_le_of_lt zero_le obtain_first_component
  have coordinate_satisfies_H : (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u) ^ 7 < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
    have hle : (bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
      rw [morphism_evaluation_at_points]
      exact le_max_of_le_left (le_max_left _ _)
    rcases eq_or_ne (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u) 0 with e | e
    · rw [e, mul_zero, zero_pow (by norm_num)]
      exact zero_lt_iff.2 hR
    · exact lt_of_lt_of_le (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right obtain_first_component (zero_lt_iff.2 e))
        zero_le (by norm_num)) hle
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = w (u 3) / w (u 0) := by
    unfold min_pair_ratio
    rw [h1, ← h0, max_self, h_w_eq, max_self, min_eq_right h_val_bound_24]
  obtain ⟨rho_lift_mul, h_rho_cond_2⟩ : ∃ rho_lift_mul : F, rho_lift_mul = ((u 0 + u 1) / u 0) ^ 7 / (u 3 / u 0) ^ 5 := ⟨_, rfl⟩
  have hz2 : (bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * w rho_lift_mul) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
    have hle : ((w (u 0 + u 1) / norm_sup w u) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7 ≤
        bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
      rw [morphism_evaluation_at_points]
      exact le_max_of_le_left (le_max_right _ _)
    have e : (w (u 0 + u 1) / norm_sup w u) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5 =
        bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * w rho_lift_mul := by
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting, ← h0, h_rho_cond_2, sq]
      simp only [div_eq_mul_inv, map_mul, map_pow, map_inv₀]
      ac_rfl
    rwa [e] at hle
  have hK1 : w rho_lift_mul ≤ 1 := by
    rw [h_rho_cond_2, show ((u 0 + u 1) / u 0) ^ 7 / (u 3 / u 0) ^ 5 =
      ((u 0 + u 1) / u 3) ^ 5 * ((u 0 + u 1) / u 0) ^ 2 by field_simp, map_mul, map_pow,
      map_pow]
    exact mul_le_one' (pow_le_one₀ zero_le h_ratio_lt_one_2.le) (pow_le_one₀ zero_le lift_exists.le)
  have hK0 : 0 < w rho_lift_mul := by
    rw [h_rho_cond_2]
    exact hpos (div_ne_zero (pow_ne_zero _ (div_ne_zero hs0 n0))
      (pow_ne_zero _ (div_ne_zero degree_triple n0)))
  suffices hS : valuation_lt_r w u ((-(u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * (1 + b)⁻¹ ^ 2
      + -(2 * b * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * (1 + b)⁻¹ ^ 2
      + -(b * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 2) * (1 + b)⁻¹ ^ 2
      + q b * (u 0 / u 1) ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 2 * (1 + h)⁻¹ ^ 2 * (1 + b)⁻¹ ^ 2
      + q h * (u 2 / u 3) ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2 * (1 + h)⁻¹ ^ 2 * (1 + b)⁻¹ ^ 2
      + b * h * (u 2 / u 3) * (u 0 / u 1) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * (1 + h)⁻¹ ^ 2
        * (1 + b)⁻¹ ^ 2
      + b * h * (u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * (1 + h)⁻¹ ^ 2
        * (1 + b)⁻¹ ^ 2) / u 0) < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u by
    convert hS using 3
    field_simp
    ring
  generalize (1 + b)⁻¹ = tuple_x at h_w_inv_one_plus_b ⊢
  generalize (1 + h)⁻¹ = ch at h_w_inv_one_plus_h ⊢
  generalize derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) = w_coord_val at h_x_nonzero h_lt_trans_2 ⊢
  generalize derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = f_witness at valuation_nonneg_2 h_lt_trans ⊢
  generalize derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) = linear_sum_le_q1 at valuation_bound_4 ⊢
  subst hb hH
  refine valuation_sum_bound_valuation_power_bound_chain_2 w u _ _ _ (valuation_sum_bound_valuation_power_bound_chain_2 w u _ _ _ (valuation_sum_bound_valuation_power_bound_chain_2 w u _ _ _
    (valuation_sum_bound_valuation_power_bound_chain_2 w u _ _ _ (valuation_sum_bound_valuation_power_bound_chain_2 w u _ _ _
      (valuation_sum_bound_valuation_power_bound_chain_2 w u _ _ _ ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · refine valuation_bound_from_power_leq w u _ _ _ (valuation_product_bound_valuation_power_bound_chain_2 w _
      (-((u 2 / u 3) ^ 7 * tuple_x ^ 14 * (u 1 / u 0) * (u 2 / u 0) * (u 3 / u 0)))
      (u 0 * u 1 * w_coord_val ^ 7 / u 0 ^ 2 * (u 2 * u 3 * f_witness ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_) coordinate_satisfies_H
    · field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, w_ratio_eq_one, h_w_inv_one_plus_b, jacobian_of_scaled_basis, one_pow, one_mul, mul_one]
      exact mul_le_one' ratio_bound h_ratio_le_one
    · rw [map_mul]
      exact mul_le_mul' h_x_nonzero valuation_nonneg_2
  · refine valuation_bound_from_power_lt w u _ _ _ (valuation_triple_product_bound_valuation_power_bound_chain w _
      (-(2 ^ 7 * tuple_x ^ 14 * (u 2 / u 3) ^ 2 * (u 3 / u 0)))
      (u 0 * u 1 * w_coord_val ^ 7 / u 0 ^ 2 * (u 1 * u 3 * linear_sum_le_q1 ^ 7 / u 0 ^ 2)) rho_lift_mul _ ?_ ?_ ?_ hK0) hz2
    · rw [h_rho_cond_2]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, w_ratio_eq_one, h_w_inv_one_plus_b, one_pow, mul_one]
      exact mul_le_one' (pow_le_one₀ zero_le between_points_inequality) h_ratio_le_one
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl valuation_bound_4) (mul_lt_mul_of_pos_right h_lt_trans_2 h_pow_pos_2)
  · refine valuation_bound_from_power_lt w u _ _ _ (valuation_triple_product_bound_valuation_power_bound_chain w _
      (-(tuple_x ^ 14 * (u 2 / u 3) ^ 2 * (u 3 / u 0) ^ 2))
      (u 0 * u 1 * w_coord_val ^ 7 / u 0 ^ 2 * (u 0 * u 1 * w_coord_val ^ 7 / u 0 ^ 2)) rho_lift_mul _ ?_ ?_ ?_ hK0) hz2
    · rw [h_rho_cond_2]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, w_ratio_eq_one, h_w_inv_one_plus_b, one_pow, one_mul, mul_one]
      exact pow_le_one₀ zero_le h_ratio_le_one
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_lt_trans_2.le) (mul_lt_mul_of_pos_right h_lt_trans_2 h_pow_pos_2)
  · refine valuation_bound_from_power_lt w u _ _ _ (lt_of_le_of_lt (valuation_power_bound_q w q hF.bound _ ((u 0 + u 1) / u 3)
      ((u 0 / u 1) ^ 14 * w_coord_val ^ 14 * ch ^ 14 * tuple_x ^ 14 * (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) ?_)
      (valuation_triple_product_bound_valuation_power_bound_chain w _ ((u 0 / u 1) ^ 14 * ch ^ 14 * tuple_x ^ 14 * (u 2 / u 3) ^ 2 * rho_lift_mul)
      (u 0 * u 1 * w_coord_val ^ 7 / u 0 ^ 2 * (u 0 * u 1 * w_coord_val ^ 7 / u 0 ^ 2)) rho_lift_mul _ ?_ ?_ ?_ hK0)) hz2
    · ring
    · rw [h_rho_cond_2]
      field_simp
    · simp only [map_mul, map_pow, u0_div_u1_eq_one, w_ratio_eq_one, h_w_inv_one_plus_b, h_w_inv_one_plus_h, one_pow, one_mul]
      exact hK1
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_lt_trans_2.le) (mul_lt_mul_of_pos_right h_lt_trans_2 h_pow_pos_2)
  · refine valuation_bound_from_power_leq w u _ _ _ (le_trans (valuation_power_bound_q w q hF.bound _ (-(u 0 + u 1) / u 1)
      ((u 2 / u 3) ^ 14 * f_witness ^ 14 * ch ^ 14 * tuple_x ^ 14 * (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) ?_)
      (valuation_product_bound_valuation_power_bound_chain_2 w _ ((u 2 / u 3) ^ 14 * ch ^ 14 * tuple_x ^ 14 * ((u 0 + u 1) / u 0) ^ 14
        * (u 0 / u 1) ^ 12)
      (u 2 * u 3 * f_witness ^ 7 / u 0 ^ 2 * (u 2 * u 3 * f_witness ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_)) coordinate_satisfies_H
    · ring
    · field_simp
    · simp only [map_mul, map_pow, u0_div_u1_eq_one, w_ratio_eq_one, h_w_inv_one_plus_b, h_w_inv_one_plus_h, one_pow, one_mul, mul_one]
      exact pow_le_one₀ zero_le lift_exists.le
    · rw [map_mul]
      exact mul_le_mul' valuation_nonneg_2 valuation_nonneg_2
  · refine valuation_bound_from_power_leq w u _ _ _ (valuation_product_bound_valuation_power_bound_chain_2 w _
      (-((u 2 / u 3) ^ 8 * (u 0 / u 1) ^ 13 * ch ^ 14 * tuple_x ^ 14 * ((u 0 + u 1) / u 3) ^ 5
        * ((u 0 + u 1) / u 0) ^ 9))
      (u 0 * u 1 * w_coord_val ^ 7 / u 0 ^ 2 * (u 2 * u 3 * f_witness ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_) coordinate_satisfies_H
    · field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, u0_div_u1_eq_one, w_ratio_eq_one, h_w_inv_one_plus_b, h_w_inv_one_plus_h, one_pow, one_mul]
      exact mul_le_one' (pow_le_one₀ zero_le h_ratio_lt_one_2.le) (pow_le_one₀ zero_le lift_exists.le)
    · rw [map_mul]
      exact mul_le_mul' h_x_nonzero valuation_nonneg_2
  · refine valuation_bound_from_power_lt w u _ _ _ (valuation_triple_product_bound_valuation_power_bound_chain w _
      (-((u 2 / u 3) ^ 8 * (u 0 / u 1) ^ 6 * ch ^ 14 * tuple_x ^ 14 * ((u 0 + u 1) / u 3)
        * ((u 0 + u 1) / u 0) ^ 6))
      (u 2 * u 3 * f_witness ^ 7 / u 0 ^ 2 * (u 1 * u 3 * linear_sum_le_q1 ^ 7 / u 0 ^ 2)) rho_lift_mul _ ?_ ?_ ?_ hK0) hz2
    · rw [h_rho_cond_2]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, u0_div_u1_eq_one, w_ratio_eq_one, h_w_inv_one_plus_b, h_w_inv_one_plus_h, one_pow, one_mul]
      exact mul_le_one' h_ratio_lt_one_2.le (pow_le_one₀ zero_le lift_exists.le)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl valuation_bound_4) (mul_lt_mul_of_pos_right h_lt_trans h_pow_pos_2)

theorem valuation_power_inequality_w2 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (c x R : Γ)
    (hR : R ≠ 0) (hx : (c * x ^ 14) ^ 7 ≤ R) : (c * (w 2 * x ^ 2) ^ 7) ^ 7 < R := by
  have e : (c * (w 2 * x ^ 2) ^ 7) ^ 7 = w 2 ^ 49 * (c * x ^ 14) ^ 7 := by
    rw [mul_pow (w 2), ← pow_mul, mul_left_comm, mul_pow (w 2 ^ 7), ← pow_mul]
  rw [e]
  by_cases hy : (c * x ^ 14) ^ 7 = 0
  · rw [hy, mul_zero]
    exact zero_lt_iff.2 hR
  · exact lt_of_lt_of_le
      (mul_lt_of_lt_one_left (zero_lt_iff.2 hy) (pow_lt_one₀ zero_le h2 (by norm_num))) hx

theorem valuation_sum_bound_valuation_power_bound_chain_3 {F : Type} [Field F] (w : Valuation F Γ) (a x y z : F) (m : Γ)
    (e : a = x + y + z) (hx : w x ≤ m) (hy : w y ≤ m) (hz : w z ≤ m) : w a ≤ m := by
  rw [e]
  exact w.map_add_le (w.map_add_le hx hy) hz

theorem valuation_power_unit_identity {F : Type} [Field F] (w : Valuation F Γ) (X Y Z : F) (n : ℕ)
    (morphism_evaluation_at_points : w Z = 1) (e : X = Y * Z ^ n) : w X = w Y := by
  rw [e, map_mul, map_pow, morphism_evaluation_at_points, one_pow, mul_one]

theorem valuation_strict_bound_product_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hN : witt_congruence_pair D w u) (h0 : w (u 0) = norm_sup w u)
    (h1 : w (u 1) = norm_sup w u)
    (morphism_evaluation_at_points : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u = bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u) (hR : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    (w ((∏ i, u i) ^ 2 / u 0 ^ 8) *
      (w 2 * w b ^ 2 * max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
        (max (size D w δ (-1) b) (max (w (delta_symbol_half D δ b (1 + h))) (w (derivative_ratio_valuation_dichotomy_main D b)))) ^ 2) ^ 7) ^ 7 <
      bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
  obtain ⟨hmul, hanti, house_one_le_one_house_function_and_theta_polynomials, hshift, -⟩ := symbol_properties_under D w δ hA
  have hN' := hN
  obtain ⟨hnn, h_nn_bound, hnn_remaining⟩ := hN'
  have hu0 : u 0 ≠ 0 := hu.ne 0
  have hu1 : u 1 ≠ 0 := hu.ne 1
  have hu2 : u 2 ≠ 0 := hu.ne 2
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have hs : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hpos : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) - u 3 := by linear_combination hsum
    rw [e, Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])]
  have hle : ∀ i, w (u i / u 0) ≤ 1 := by
    intro i
    rw [map_div₀, div_le_one₀ (hpos _ hu0), h0]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have eval_sum_result : w (u 1 / u 0) = 1 := by
    rw [map_div₀, h0, h1, div_self (h0 ▸ (Valuation.ne_zero_iff w).2 hu0)]
  have h32 : w (u 2 / u 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 hu3)]
  have hb1 : w b < 1 := by
    rw [hb, map_div₀, div_lt_one₀ (hpos _ hu3)]
    exact hnn_remaining
  have norm_le_one_2 : w h < 1 := by
    rw [hH, map_div₀, Valuation.map_neg, div_lt_one₀ (hpos _ hu1)]
    exact h_nn_bound
  have b_ne_zero_x : b ≠ 0 := by rw [hb]; exact div_ne_zero hs hu3
  have hUne : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 hu1) hu3
  have h_nonvanishing_4 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hs) hu1
  have h_one_add_h : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; try ring
  have h_derivation_taylor : 1 + h ≠ 0 := by rw [h_one_add_h]; exact neg_ne_zero.2 (div_ne_zero hu0 hu1)
  have h_exists_3 : b = h * U := by rw [hb, hH, hU]; field_simp; try ring
  set j := delta_symbol_half D δ (u 1 / u 3) b with hj
  set m := max (w j) (w (derivative_ratio_valuation_dichotomy_main D b)) with hm
  have h_place_height_2 : delta_symbol_half D δ b b = 0 := by simp [bounded_height_framework.valuation_dichotomy_main.delta_symbol_half, bounded_height_framework.derivation_valuation_complex.symbol]
  have hm1 : w (delta_symbol_half D δ (-1) b) ≤ w (derivative_ratio_valuation_dichotomy_main D b) := by
    rw [hanti, Valuation.map_neg]
    exact (house_one_le_one_house_function_and_theta_polynomials b).2
  have term_kaddes : w (delta_symbol_half D δ U b) ≤ m := by
    have e : U = u 1 / u 3 * (-1) := by rw [hU]; ring
    have hx := hmul (u 1 / u 3) (-1) b (div_ne_zero hu1 hu3) (by norm_num) b_ne_zero_x
    rw [← e] at hx
    exact valuation_sum_bound_valuation_power_bound_chain_3 w _ j (delta_symbol_half D δ (-1) b) _ m (by ring) (le_max_left _ _)
      (hm1.trans (le_max_right _ _)) (hx.trans (le_max_right _ _))
  have h_intro_46 : w (delta_symbol_half D δ b h) ≤ m := by
    have hx := hmul h U b h_nonvanishing_4 hUne b_ne_zero_x
    rw [← h_exists_3] at hx
    rw [hanti, Valuation.map_neg]
    refine valuation_sum_bound_valuation_power_bound_chain_3 w _ (delta_symbol_half D δ b b) (-delta_symbol_half D δ U b)
      (-(delta_symbol_half D δ b b - delta_symbol_half D δ h b - delta_symbol_half D δ U b))
      m (by ring) (by rw [h_place_height_2, map_zero]; exact zero_le) (by rw [Valuation.map_neg]; exact term_kaddes)
      (by rw [Valuation.map_neg]; exact hx.trans (le_max_right _ _))
  have w_le_m : w (delta_symbol_half D δ b (1 + h)) ≤ m := by
    have hx := hshift b h b_ne_zero_x h_nonvanishing_4 h_derivation_taylor
    rw [max_eq_left norm_le_one_2.le, one_mul] at hx
    have e : w (delta_symbol_half D δ b (1 + h)) = w ((1 + h) * delta_symbol_half D δ b (1 + h)) := by
      rw [map_mul, Valuation.map_one_add_of_lt w norm_le_one_2, one_mul]
    rw [e]
    refine valuation_sum_bound_valuation_power_bound_chain_3 w _ (h * delta_symbol_half D δ b h) ((1 + h) * delta_symbol_half D δ b (1 + h) - h * delta_symbol_half D δ b h) 0 m
      (by ring) ?_ (hx.trans (le_max_right _ _)) (by rw [map_zero]; exact zero_le)
    rw [map_mul]
    exact (mul_le_of_le_one_left' norm_le_one_2.le).trans h_intro_46
  have h_pair_weight : w (delta_symbol_half D δ (u 0 / u 1) b) ≤ m := by
    have e : u 0 / u 1 = -1 * (1 + h) := by rw [h_one_add_h]; ring
    have hx := hmul (-1) (1 + h) b (by norm_num) h_derivation_taylor b_ne_zero_x
    rw [← e] at hx
    refine valuation_sum_bound_valuation_power_bound_chain_3 w _ (delta_symbol_half D δ (-1) b) (delta_symbol_half D δ (1 + h) b) _ m (by ring)
      (hm1.trans (le_max_right _ _)) ?_ (hx.trans (le_max_right _ _))
    rw [hanti, Valuation.map_neg]
    exact w_le_m
  set Y := max (max (w (b * j)) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))))
    (max (w (b * derivative_ratio_valuation_dichotomy_main D U)) (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)))) with hY
  have h_b_eq : b = -(u 2 / u 3) - 1 := by rw [hb]; field_simp; linear_combination hsum
  have h_w_eq_3 : w (b * derivative_ratio_valuation_dichotomy_main D b) = w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by
    have e1 : b * derivative_ratio_valuation_dichotomy_main D b = -D (u 2 / u 3) := by
      unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
      rw [mul_div_cancel₀ _ b_ne_zero_x]
      rw [h_b_eq, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero]
    have e2 : derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) * (u 2 / u 3) = D (u 2 / u 3) := by
      unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
      field_simp
    rw [e1, Valuation.map_neg, ← e2, map_mul, h32, mul_one]
  have map_witt_vector_eq : ∀ x, x ≤ m → w b * x ≤ Y := by
    intro x hx
    refine (mul_le_mul_right hx (w b)).trans ?_
    rw [hm, Monotone.map_max (fun _ _ h => mul_le_mul_right h (w b)), ← map_mul, ← map_mul,
      h_w_eq_3]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
  have h_preimage_compl : w b * w (derivative_ratio_valuation_dichotomy_main D U) ≤ Y := by
    rw [← map_mul]
    exact le_max_of_le_right (le_max_left _ _)
  have coord_weight_bound : w b * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ≤ Y :=
    (mul_le_of_le_one_left' hb1.le).trans (le_max_of_le_right (le_max_right _ _))
  have h_neg_one_in_module : w b * w (derivative_ratio_valuation_dichotomy_main D (-1 : F)) ≤ Y := by
    have : derivative_ratio_valuation_dichotomy_main D (-1 : F) = 0 := by simp [bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main]
    rw [this, map_zero, mul_zero]
    exact zero_le
  have h_deriv_on_ratfunc : ∀ x y : Γ, w b * max x y = max (w b * x) (w b * y) :=
    fun x y => Monotone.map_max (fun _ _ h => mul_le_mul_right h (w b))
  set M := max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
    (max (size D w δ (-1) b) (max (w (delta_symbol_half D δ b (1 + h))) (w (derivative_ratio_valuation_dichotomy_main D b)))) with matrix_def_proof
  have hM : w b * M ≤ Y := by
    rw [matrix_def_proof]
    simp only [bounded_height_framework.valuation_dichotomy_main.size, h_deriv_on_ratfunc, max_le_iff]
    and_intros
    all_goals first
      | exact map_witt_vector_eq _ ‹_›
      | exact h_preimage_compl
      | exact coord_weight_bound
      | exact h_neg_one_in_module
      | exact map_witt_vector_eq _ (le_max_right _ _)
      | exact map_witt_vector_eq _ (hm1.trans (le_max_right _ _))
  set c := w ((∏ i, u i) ^ 2 / u 0 ^ 8) with hc
  have hpp : ∀ i k, bounded_height_framework.valuation_dichotomy_main.pp D w u i k = w (u i * u k * derivative_ratio_valuation_dichotomy_main D (u i / u k) ^ 7 / u 0 ^ 2) := by
    intro i k
    rw [bounded_height_framework.valuation_dichotomy_main.pp, map_div₀, map_pow, h0]
  have hpn : ∀ i k, bounded_height_framework.valuation_dichotomy_main.pp D w u i k ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := fun i k =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2)
      (Finset.mem_univ (i, k))
  have hA' : (c * w (b * j) ^ 14) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
    have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u =
        w ((∏ i, u i) * bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D δ u ^ 7 * u 0 ^ 3) := by
      rw [bounded_height_framework.valuation_dichotomy_main.case_bound, ite_cond_eq_true _ _ (eq_true hN), ← h0]
      simp only [map_mul, map_pow]
    have e : c * w (b * j) ^ 14 = bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u ^ 2 := by
      rw [hjs, hc, ← map_pow, ← map_mul, ← map_pow]
      refine valuation_power_unit_identity w _ _ (u 1 / u 0) 14 eval_sum_result ?_
      rw [bounded_height_framework.valuation_dichotomy_main.sum_ratio_term, ← hb, ← hj, hb]
      field_simp
      try ring
    rw [e, ← pow_mul, morphism_evaluation_at_points, bounded_height_framework.valuation_dichotomy_main.key_bound]
    exact le_max_of_le_right (le_max_right _ _)
  have hB' : (c * w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 14) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
    have e : c * w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 14 = bounded_height_framework.valuation_dichotomy_main.pp D w u 2 3 ^ 2 := by
      rw [hpp, hc, ← map_pow, ← map_mul, ← map_pow]
      refine valuation_power_unit_identity w _ _ (u 1 / u 0) 2 eval_sum_result ?_
      rw [Fin.prod_univ_four]
      field_simp
      try ring
    have hp : bounded_height_framework.valuation_dichotomy_main.pp D w u 2 3 ^ 2 ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
      have h_coeff_eq_9 : bounded_height_framework.valuation_dichotomy_main.pp D w u 2 3 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := le_max_right _ _
      rw [sq]
      exact mul_le_mul' (h_coeff_eq_9.trans hnn.le) h_coeff_eq_9
    rw [e, morphism_evaluation_at_points, bounded_height_framework.valuation_dichotomy_main.key_bound]
    exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left' hp 7))
  have hD' : (c * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 14) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
    have e : c * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 14 ≤ bounded_height_framework.valuation_dichotomy_main.pp D w u 0 1 ^ 2 := by
      rw [hpp, hc, ← map_pow, ← map_mul, ← map_pow]
      have e' : (∏ i, u i) ^ 2 / u 0 ^ 8 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 14 =
          (u 0 * u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7 / u 0 ^ 2) ^ 2 *
            ((u 2 / u 0) ^ 2 * (u 3 / u 0) ^ 2) := by
        rw [Fin.prod_univ_four]
        field_simp
        try ring
      rw [e', map_mul]
      refine mul_le_of_le_one_right' ?_
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_right' (pow_le_one' (hle 3) 2)).trans (pow_le_one' (hle 2) 2)
    have hp : bounded_height_framework.valuation_dichotomy_main.pp D w u 0 1 ^ 2 ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
      have h_coeff_eq_9 : bounded_height_framework.valuation_dichotomy_main.pp D w u 0 1 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := le_max_left _ _
      rw [sq]
      exact mul_le_mul' (h_coeff_eq_9.trans hnn.le) h_coeff_eq_9
    rw [morphism_evaluation_at_points, bounded_height_framework.valuation_dichotomy_main.key_bound]
    exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left' (e.trans hp) 7))
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = w (u 3 / u 0) := by
    have hmax : max (w (u 0)) (w (u 1)) = norm_sup w u := by rw [h0, h1, max_self]
    have h_approx_const_eq : w (u 3) ≤ norm_sup w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
    rw [bounded_height_framework.derivation_valuation_complex.min_pair_ratio, hmax, h23, max_self, min_eq_right h_approx_const_eq, map_div₀, h0]
  have hC' : (c * w (b * derivative_ratio_valuation_dichotomy_main D U) ^ 14) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
    have h_sum_le_l : derivative_ratio_valuation_dichotomy_main D U = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by
      rw [hU, neg_div]
      unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
      rw [Derivation.map_neg, neg_div_neg_eq]
    have e1 : c * w (b * derivative_ratio_valuation_dichotomy_main D U) ^ 14 ≤ w (((u 0 + u 1) / u 0) ^ 7 *
        (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 / (u 3 / u 0) ^ 5) := by
      rw [hc, ← map_pow, ← map_mul, h_sum_le_l]
      have e' : (∏ i, u i) ^ 2 / u 0 ^ 8 * (b * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 14 =
          ((u 0 + u 1) / u 0) ^ 7 * (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 /
            (u 3 / u 0) ^ 5 * ((u 2 / u 3) ^ 2 * b ^ 7) := by
        rw [Fin.prod_univ_four, hb]
        field_simp
        try ring
      rw [e', map_mul w _ ((u 2 / u 3) ^ 2 * b ^ 7), map_mul w ((u 2 / u 3) ^ 2),
        map_pow w (u 2 / u 3),
        h32, one_pow, one_mul, map_pow w b]
      exact mul_le_of_le_one_right' (pow_le_one' hb1.le 7)
    have e2 : w (((u 0 + u 1) / u 0) ^ 7 * (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 /
        (u 3 / u 0) ^ 5) ≤
          (w (u 0 + u 1) / norm_sup w u) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5 := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_pow, ← hpp, eval2_homogeneous_scaling_compatible_embedding_lifting, map_div₀ w (u 0 + u 1),
        h0]
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hpn 1 3) 2) _) _
    rw [morphism_evaluation_at_points, bounded_height_framework.valuation_dichotomy_main.key_bound]
    exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' (e1.trans e2) 7))
  have hlt : ∀ x y : Γ, (c * (w 2 * x ^ 2) ^ 7) ^ 7 < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u →
      (c * (w 2 * y ^ 2) ^ 7) ^ 7 < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u →
      (c * (w 2 * max x y ^ 2) ^ 7) ^ 7 < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
    intro x y hx hy
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy]; exact hy
    · rw [max_eq_left hxy]; exact hx
  calc (c * (w 2 * w b ^ 2 * M ^ 2) ^ 7) ^ 7 = (c * (w 2 * (w b * M) ^ 2) ^ 7) ^ 7 := by
        rw [mul_pow (w b) M, ← mul_assoc]
    _ ≤ (c * (w 2 * Y ^ 2) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
          (mul_le_mul_right (pow_le_pow_left' hM 2) _) 7) _) 7
    _ < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
      rw [hY]
      exact hlt _ _ (hlt _ _ (valuation_power_inequality_w2 w h2 c _ _ hR hA') (valuation_power_inequality_w2 w h2 c _ _ hR hB'))
        (hlt _ _ (valuation_power_inequality_w2 w h2 c _ _ hR hC') (valuation_power_inequality_w2 w h2 c _ _ hR hD'))

theorem negation_invariance_valuation_power_bound_chain_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem symmetry_valuation_power_bound_chain {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : submodule_x D δ q g h = submodule_x D δ q h g := by
  unfold submodule_x delta_symbol_half symbol
  ring

theorem valuation_symmetry_of_opaque_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (delta_symbol_half D δ g h) = w (delta_symbol_half D δ h g) := by
  rw [show delta_symbol_half D δ g h = -delta_symbol_half D δ h g by unfold delta_symbol_half symbol; ring, Valuation.map_neg]

theorem main_valuation_inequality_valuation_power_bound_chain {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q) (hL : entropy_admissibility)
    (h0 : w (u 0) = norm_sup w u) (h1 : w (u 1) = norm_sup w u) (height_zero_one_bound : w (u 0 + u 1) < norm_sup w u)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    w (specific_cross_term D δ q (u ∘ swap 0 1) - specific_cross_term D δ q u - derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2
        - (h ^ 2 * (submodule_x D δ q B h - delta_symbol_half D δ B h ^ 2) + h * derivative_ratio_valuation_dichotomy_main D B * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D B)) / (1 + h) ^ 2
        - h ^ 2 * delta_symbol_half D δ B h ^ 2 / (1 + h) ^ 2) ≤
      w 2 * max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (delta_symbol_half D δ B (1 + h))) (w (derivative_ratio_valuation_dichotomy_main D B)))) ^ 2 := by
  have hL' := hL K F D u hu w δ q h2 hA hF
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hoff : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hUne : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 hu1) hu3
  have h_b_stable : B ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.2 hu2) hu3
  have h_nonvanishing_4 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hoff) hu1
  have h_result_6 : u 0 / u 1 ≠ 0 := div_ne_zero hu0 hu1
  have h_derivation_taylor : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
  have h_one_plus_ne : 1 + h ≠ 0 := by rw [h_derivation_taylor]; exact neg_ne_zero.2 h_result_6
  have hA1 : u 0 / u 1 = -1 * (1 + h) := by rw [h_derivation_taylor]; ring
  have h_val_bound_23 : -u 0 / u 3 = U * (u 0 / u 1) := by rw [hU]; field_simp
  have hw1 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hu1
  have val_neg_one_x : w (1 + h) = 1 := by
    rw [h_derivation_taylor, Valuation.map_neg, Valuation.map_div, h0, ← h1, div_self hw1]
  have linear_map_diff : w h ≤ 1 := by
    rw [hH, Valuation.map_div, Valuation.map_neg]
    exact div_le_one_of_le₀ (height_zero_one_bound.trans_eq h1.symm).le zero_le
  have hom : derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = derivative_ratio_valuation_dichotomy_main D B := by rw [hB, neg_div, negation_invariance_valuation_power_bound_chain_2]
  have h_coord_rewrite : derivative_ratio_valuation_dichotomy_main D (1 + h) = derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) := by rw [h_derivation_taylor, negation_invariance_valuation_power_bound_chain_2]
  have h_total_degree : specific_cross_term D δ q (u ∘ swap 0 1) = submodule_x D δ q (-u 0 / u 3) B := by
    rw [hB]; unfold specific_cross_term; simp [Equiv.swap_apply_def]
  have log_height_bound_2 : specific_cross_term D δ q u = submodule_x D δ q U B := by rw [hU, hB]; rfl
  obtain ⟨e1, -, -, -⟩ := hL' U B (u 0 / u 1) hUne h_b_stable h_result_6
  obtain ⟨e2, ratio_bilinear_derivation_difference, -, -⟩ := hL' (-1) B (1 + h) (neg_ne_zero.2 one_ne_zero) h_b_stable h_one_plus_ne
  obtain ⟨-, -, -, bounded_rational_projection_from_linear_map⟩ := hL' B h 1 h_b_stable h_nonvanishing_4 one_ne_zero
  have h_bounded_projection := bounded_rational_projection_from_linear_map linear_map_diff val_neg_one_x
  set M := max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
    (max (size D w δ (-1) B) (max (w (delta_symbol_half D δ B (1 + h))) (w (derivative_ratio_valuation_dichotomy_main D B)))) with hM
  have hMU : size D w δ U B ≤ M := le_max_of_le_left (le_max_left _ _)
  have h_in_z_a : size D w δ (u 0 / u 1) B ≤ M := le_max_of_le_left (le_max_right _ _)
  have m_le_threshold : size D w δ (-1) B ≤ M := le_max_of_le_right (le_max_left _ _)
  have h_m_sq_bound : w (delta_symbol_half D δ B (1 + h)) ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have finite_prod_swap : w (derivative_ratio_valuation_dichotomy_main D B) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h_size_bound_3 : size D w δ (1 + h) B ≤ M := by
    have h_proj_bound : w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ≤ M :=
      le_trans (by unfold size; exact le_max_of_le_right (le_max_left _ _)) h_in_z_a
    unfold size
    rw [valuation_symmetry_of_opaque_expression, h_coord_rewrite]
    exact max_le h_m_sq_bound (max_le h_proj_bound finite_prod_swap)
  have g23_has_valuation_one : w (submodule_x D δ q (U * (u 0 / u 1)) B - submodule_x D δ q U B - submodule_x D δ q (u 0 / u 1) B) ≤
      w 2 * M ^ 2 :=
    e1.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hMU h_in_z_a) 2))
  have product_le_exponential : w (submodule_x D δ q (-1 * (1 + h)) B - submodule_x D δ q (-1) B - submodule_x D δ q (1 + h) B) ≤
      w 2 * M ^ 2 :=
    e2.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le m_le_threshold h_size_bound_3) 2))
  have card_le_two_pow_threshold : w (submodule_x D δ q (-1) B - derivative_ratio_valuation_dichotomy_main D B ^ 2) ≤ w 2 * M ^ 2 :=
    ratio_bilinear_derivation_difference.trans (mul_le_mul' le_rfl (pow_le_pow_left' finite_prod_swap 2))
  have complex_expression_le_bound : w (((1 + h) ^ 2 * submodule_x D δ q B (1 + h) - h ^ 2 * submodule_x D δ q B h
      - h * derivative_ratio_valuation_dichotomy_main D B * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D B)) / (1 + h) ^ 2) ≤ w 2 * M ^ 2 := by
    rw [Valuation.map_div, map_pow, val_neg_one_x, one_pow, div_one]
    refine h_bounded_projection.trans ?_
    rw [mul_assoc, sq]
    exact mul_le_mul' le_rfl (mul_le_mul' (max_le h_m_sq_bound finite_prod_swap) finite_prod_swap)
  have hc : (1 + h) ^ 2 * submodule_x D δ q B (1 + h) / (1 + h) ^ 2 = submodule_x D δ q B (1 + h) := by
    field_simp
  rw [h_total_degree, h_val_bound_23, log_height_bound_2, hom]
  refine le_trans (le_of_eq (congrArg w ?_))
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w g23_has_valuation_one product_le_exponential) card_le_two_pow_threshold) complex_expression_le_bound)
  rw [← hA1, symmetry_valuation_power_bound_chain D δ q (1 + h) B]
  linear_combination (-1 : F) * hc

theorem power_seven_bound (a b c z : Γ) (hab : a ≤ c * b) (hc : c < 1) (hb : b ^ 7 ≤ z) (hz : z ≠ 0) :
    a ^ 7 < z := by
  by_cases corollary_Q : b = 0
  · have ha : a = 0 := le_antisymm (by simpa [corollary_Q] using hab) zero_le
    rw [ha, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hz
  · have hlt : a < b := lt_of_le_of_lt hab (mul_lt_of_lt_one_left (zero_lt_iff.2 corollary_Q) hc)
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hb

theorem valuation_division_le_one {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (hy : y ≠ 0)
    (h : w x ≤ w y) : w (x / y) ≤ 1 := by
  rw [map_div₀]
  by_contra hc
  have hc' := not_le.1 hc
  have hy' : 0 < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  have := mul_lt_mul_of_pos_right hc' hy'
  rw [one_mul, div_mul_cancel₀ _ hy'.ne'] at this
  exact absurd h (not_le.2 this)

theorem neg_ratio_bound_valuation_power_bound_chain {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hbc : b + c ≠ 0) (hB1 : w (-b / c - 1) = max (w (-b / c)) 1) :
    w (delta_symbol_half D δ (-b / c) ((-b / c - 1) * (-a / c)⁻¹)) ≤
      max (w (delta_symbol_half D δ (a / c) (b / c))) (max (w (derivative_ratio_valuation_dichotomy_main D (a / c))) (w (derivative_ratio_valuation_dichotomy_main D (b / c)))) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := symbol_properties_under D w δ hA
  have hB0 : -b / c ≠ 0 := div_ne_zero (neg_ne_zero.2 hb) hc
  have h_bound_26 : -a / c ≠ 0 := div_ne_zero (neg_ne_zero.2 ha) hc
  have const_coeff_one : -b / c - 1 ≠ 0 := by
    rw [div_sub_one hc]
    exact div_ne_zero (fun e => hbc (by linear_combination -e)) hc
  have h_lift_seq_eq_limit : -b / c ≠ 1 := fun e => const_coeff_one (by rw [e, sub_self])
  have hac : a / c ≠ 0 := div_ne_zero ha hc
  have hbc' : b / c ≠ 0 := div_ne_zero hb hc
  have hom : derivative_ratio_valuation_dichotomy_main D (-b / c) = derivative_ratio_valuation_dichotomy_main D (b / c) := by
    rw [neg_div]
    unfold derivative_ratio_valuation_dichotomy_main
    rw [map_neg, neg_div_neg_eq]
  have ps_val_galois : w (derivative_ratio_valuation_dichotomy_main D (-b / c)) ≤
      max (w (delta_symbol_half D δ (a / c) (b / c))) (max (w (derivative_ratio_valuation_dichotomy_main D (a / c))) (w (derivative_ratio_valuation_dichotomy_main D (b / c)))) := by
    rw [hom]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h_w_coord_bound_2 : w (derivative_ratio_valuation_dichotomy_main D (a / c)) ≤
      max (w (delta_symbol_half D δ (a / c) (b / c))) (max (w (derivative_ratio_valuation_dichotomy_main D (a / c))) (w (derivative_ratio_valuation_dichotomy_main D (b / c)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h_main_2 : w (delta_symbol_half D δ (a / c) (b / c)) ≤
      max (w (delta_symbol_half D δ (a / c) (b / c))) (max (w (derivative_ratio_valuation_dichotomy_main D (a / c))) (w (derivative_ratio_valuation_dichotomy_main D (b / c)))) :=
    le_max_left _ _
  have imaginary_part_inequality : w (delta_symbol_half D δ (-b / c - 1) (-b / c)) ≤
      max (w (delta_symbol_half D δ (a / c) (b / c))) (max (w (derivative_ratio_valuation_dichotomy_main D (a / c))) (w (derivative_ratio_valuation_dichotomy_main D (b / c)))) := by
    have h_rank_bound := h5 (-b / c) hB0 h_lift_seq_eq_limit
    rw [hB1] at h_rank_bound
    have hpos : (0 : Γ) < max (w (-b / c)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [h2, Valuation.map_neg]
    exact (le_of_mul_le_mul_left h_rank_bound hpos).trans ps_val_galois
  have main_implication_one_holds_number_theoretic_transfer : w (delta_symbol_half D δ 1 (-b / c)) ≤
      max (w (delta_symbol_half D δ (a / c) (b / c))) (max (w (derivative_ratio_valuation_dichotomy_main D (a / c))) (w (derivative_ratio_valuation_dichotomy_main D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).1.trans ps_val_galois
  have analytic_equiv_property_implication : w (delta_symbol_half D δ (-1) (-b / c)) ≤
      max (w (delta_symbol_half D δ (a / c) (b / c))) (max (w (derivative_ratio_valuation_dichotomy_main D (a / c))) (w (derivative_ratio_valuation_dichotomy_main D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).2.trans ps_val_galois
  have ha4 : w (delta_symbol_half D δ (-1) (a / c)) ≤
      max (w (delta_symbol_half D δ (a / c) (b / c))) (max (w (derivative_ratio_valuation_dichotomy_main D (a / c))) (w (derivative_ratio_valuation_dichotomy_main D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).2.trans h_w_coord_bound_2
  have h_entropy_bound_6 : w (delta_symbol_half D δ (b / c) (a / c)) ≤
      max (w (delta_symbol_half D δ (a / c) (b / c))) (max (w (derivative_ratio_valuation_dichotomy_main D (a / c))) (w (derivative_ratio_valuation_dichotomy_main D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact h_main_2
  have e1 := (h1 (-b / c - 1) (-a / c)⁻¹ (-b / c) const_coeff_one (inv_ne_zero h_bound_26) hB0).trans ps_val_galois
  have e2 := (h1 (-a / c)⁻¹ (-a / c) (-b / c) (inv_ne_zero h_bound_26) h_bound_26 hB0).trans ps_val_galois
  have ratio_bilinear_derivation_difference := (h1 (-1) (a / c) (-b / c) (by norm_num) hac hB0).trans ps_val_galois
  have bounded_rational_projection_from_linear_map := (h1 (-1) (b / c) (a / c) (by norm_num) hbc' hac).trans h_w_coord_bound_2
  rw [inv_mul_cancel₀ h_bound_26] at e2
  rw [show -1 * (a / c) = -a / c by ring] at ratio_bilinear_derivation_difference
  rw [show -1 * (b / c) = -b / c by ring] at bounded_rational_projection_from_linear_map
  have key : delta_symbol_half D δ (-b / c) ((-b / c - 1) * (-a / c)⁻¹) =
      -((delta_symbol_half D δ ((-b / c - 1) * (-a / c)⁻¹) (-b / c) - delta_symbol_half D δ (-b / c - 1) (-b / c)
          - delta_symbol_half D δ (-a / c)⁻¹ (-b / c)) + delta_symbol_half D δ (-b / c - 1) (-b / c)
        + (delta_symbol_half D δ 1 (-b / c) - (delta_symbol_half D δ 1 (-b / c) - delta_symbol_half D δ (-a / c)⁻¹ (-b / c)
            - delta_symbol_half D δ (-a / c) (-b / c))
          - ((delta_symbol_half D δ (-a / c) (-b / c) - delta_symbol_half D δ (-1) (-b / c) - delta_symbol_half D δ (a / c) (-b / c))
            + delta_symbol_half D δ (-1) (-b / c)
            - ((delta_symbol_half D δ (-b / c) (a / c) - delta_symbol_half D δ (-1) (a / c) - delta_symbol_half D δ (b / c) (a / c))
              + delta_symbol_half D δ (-1) (a / c) + delta_symbol_half D δ (b / c) (a / c))))) := by
    rw [h2 (-b / c) ((-b / c - 1) * (-a / c)⁻¹), h2 (a / c) (-b / c)]
    ring
  rw [key, Valuation.map_neg]
  exact w.map_add_le (w.map_add_le e1 imaginary_part_inequality) (w.map_sub_le (w.map_sub_le main_implication_one_holds_number_theoretic_transfer e2)
    (w.map_sub_le (w.map_add_le ratio_bilinear_derivation_difference analytic_equiv_property_implication) (w.map_add_le (w.map_add_le bounded_rational_projection_from_linear_map ha4) h_entropy_bound_6)))


theorem simplified_term_dominance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (δ : F → F)
    (hA : approximation_sequence 2 w δ) (hn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) (hN : ¬ witt_congruence_pair D w u)
    (h0 : w (u 0) = norm_sup w u) (h1 : w (u 1) = norm_sup w u) (h2' : w (u 2) < norm_sup w u)
    (h_g3_fixed : w (u 3) < norm_sup w u) (eval2_homogeneous_scaling_compatible_embedding_lifting : w (u 0 + u 1) = min_pair_ratio w u * norm_sup w u)
    (morphism_evaluation_at_points : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u = bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u) (hR : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    valuation_lt_r w u (h ^ 2 * delta_symbol_half D δ B h ^ 2 / (1 + h) ^ 2 / u 0) < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have height_zero_one_bound : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have theta_nonvanishing : norm_sup w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 hu0
  have hm : max (w (u 2)) (w (u 3)) < norm_sup w u := max_lt h2' h_g3_fixed
  have hsN : min_pair_ratio w u * norm_sup w u = max (w (u 2)) (w (u 3)) := by
    unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
    rw [h0, h1, max_self, min_eq_right hm.le, div_mul_cancel₀ _ theta_nonvanishing]
  have linear_map_diff : w h = min_pair_ratio w u := by
    rw [hH, map_div₀, Valuation.map_neg, eval2_homogeneous_scaling_compatible_embedding_lifting, h1, mul_div_cancel_right₀ _ theta_nonvanishing]
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
    rw [hH]
    exact div_ne_zero (neg_ne_zero.2 height_zero_one_bound) hu1
  have hs1 : w h < 1 := by
    rw [linear_map_diff]
    by_contra hc
    have := mul_le_mul' (not_lt.1 hc) (le_refl (norm_sup w u))
    rw [one_mul, hsN] at this
    exact absurd hm (not_lt.2 this)
  have h_derivation_taylor : w (1 + h) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rw [map_one]; exact hs1), map_one]
  have b_le_approximation : B - 1 = (u 0 + u 1) / u 3 := by
    rw [hB, div_sub_one hu3]
    congr 1
    linear_combination -hsum
  have hB1 : w (B - 1) = max (w B) 1 := by
    have h_decomp_5 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
    apply mul_right_cancel₀ h_decomp_5
    rw [b_le_approximation, map_div₀, div_mul_cancel₀ _ h_decomp_5, eval2_homogeneous_scaling_compatible_embedding_lifting, hsN, ← max_mul_mul_right, one_mul, hB,
      map_div₀, Valuation.map_neg, div_mul_cancel₀ _ h_decomp_5]
  have card_bound_4 : h = (B - 1) * U⁻¹ := by
    rw [b_le_approximation, hH, hU, inv_div]
    field_simp
  have j_eq_j_prime : w (delta_symbol_half D δ B h) ≤ max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) := by
    have := neg_ratio_bound_valuation_power_bound_chain D w δ hA (u 1) (u 2) (u 3) hu1 hu2 hu3 (hu.off 2 3 (by decide))
      (by rw [← hB]; exact hB1)
    rw [card_bound_4, hB, hU]
    exact this
  rw [morphism_evaluation_at_points]
  have norm_nonneg_z : bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u ≠ 0 := morphism_evaluation_at_points ▸ hR
  have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u = bounded_height_framework.valuation_dichotomy_main.product_weight D w δ u := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound
    simp only [hN, h0, ↓reduceIte]
  have hzJ : (bounded_height_framework.valuation_dichotomy_main.product_weight D w δ u ^ 2) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u := by
    rw [← pow_mul, ← hjs]
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have coordinate_satisfies_H : (bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u := by
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hs0 : min_pair_ratio w u ≠ 0 := by
    rw [← linear_map_diff]
    exact (Valuation.ne_zero_iff w).2 height_bound_with_discriminant_height_and_lattice_definitions
  have hz2 : (w h ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u := by
    have e : (w (u 0 + u 1) / norm_sup w u) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5 =
        w h ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2 := by
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting, mul_div_cancel_right₀ _ theta_nonvanishing, linear_map_diff,
        show min_pair_ratio w u ^ 7 = min_pair_ratio w u ^ 2 * min_pair_ratio w u ^ 5 by rw [← pow_add],
        mul_right_comm (min_pair_ratio w u ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero 5 hs0)]
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound
    rw [e]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have norm_sq_eq_x : valuation_lt_r w u (h ^ 2 * delta_symbol_half D δ B h ^ 2 / (1 + h) ^ 2 / u 0) =
      (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w (delta_symbol_half D δ B h) ^ 2) ^ 7) ^ 7 := by
    unfold valuation_lt_r
    rw [Fin.prod_univ_four]
    congr 1
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 * (h ^ 2 * delta_symbol_half D δ B h ^ 2 / (1 + h) ^ 2 / u 0) ^ 7 / u 0 =
      (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * delta_symbol_half D δ B h ^ 2 / (1 + h) ^ 2) ^ 7 by ring,
      map_mul]
    congr 1
    simp only [map_pow, map_div₀, map_mul, h_derivation_taylor, one_pow, div_one]
  rw [norm_sq_eq_x]
  have hle : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w (delta_symbol_half D δ B h) ^ 2) ^ 7) ^ 7 ≤
      (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
        (w h ^ 2 * max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)))
        (max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ^ 2) ^ 7) ^ 7 :=
    pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' j_eq_j_prime 2)) 7)) 7
  refine lt_of_le_of_lt hle ?_
  have key : ∀ z : F, w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w z ^ 2) ^ 7 =
      w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * z ^ 2) ^ 7) := by
    intro z
    simp only [map_mul, map_pow]
  have left_kernel_of_one_minus_eps : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ^ 2) ^ 7) ^ 7 < bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u := by
    rw [key]
    refine power_seven_bound _ (bounded_height_framework.valuation_dichotomy_main.product_weight D w δ u ^ 2) (w h ^ 14) _ (le_of_eq ?_)
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hzJ norm_nonneg_z
    have hk : bounded_height_framework.valuation_dichotomy_main.product_weight D w δ u =
        w (u 0 * u 1 * u 2 * u 3 * delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) := by
      unfold bounded_height_framework.valuation_dichotomy_main.product_weight
      rw [Fin.prod_univ_four, map_div₀ w _ (u 0 ^ 4), map_pow w (u 0), h0]
    rw [hk, show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 *
        (h ^ 2 * delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3) ^ 2) ^ 7 =
        h ^ 14 * (u 0 * u 1 * u 2 * u 3 * delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) ^ 2 by
      ring]
    simp only [map_mul, map_pow]
  have h13 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2) ^ 7) ^ 7 < bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u := by
    rw [key]
    have hp : bounded_height_framework.valuation_dichotomy_main.pp D w u 1 3 = w (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 0 ^ 2) := by
      unfold bounded_height_framework.valuation_dichotomy_main.pp
      rw [map_div₀ w _ (u 0 ^ 2), map_pow w (u 0), h0]
    have hpe : bounded_height_framework.valuation_dichotomy_main.pp D w u 1 3 ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have h_pow_le_pow_6 : w (u 2 / u 0) ≤ 1 := valuation_division_le_one w _ _ hu0 (by rw [h0]; exact h2'.le)
    refine power_seven_bound _ (w h ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2) (w h ^ 12) _ ?_
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hz2 norm_nonneg_z
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2) ^ 7 =
        (u 2 / u 0) ^ 2 * h ^ 12 * (h ^ 2 * (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2) by
      field_simp]
    simp only [map_mul, map_pow]
    rw [← hp]
    calc w (u 2 / u 0) ^ 2 * w h ^ 12 * (w h ^ 2 * bounded_height_framework.valuation_dichotomy_main.pp D w u 1 3 ^ 2)
        ≤ 1 * w h ^ 12 * (w h ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2) :=
          mul_le_mul' (mul_le_mul' (pow_le_one₀ zero_le h_pow_le_pow_6) le_rfl)
            (mul_le_mul' le_rfl (pow_le_pow_left' hpe 2))
      _ = w h ^ 12 * (w h ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2) := by rw [one_mul]
  have h23 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 2) ^ 7) ^ 7 < bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u := by
    rw [key]
    have hp : bounded_height_framework.valuation_dichotomy_main.pp D w u 2 3 = w (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7 / u 0 ^ 2) := by
      unfold bounded_height_framework.valuation_dichotomy_main.pp
      rw [map_div₀ w _ (u 0 ^ 2), map_pow w (u 0), h0]
    have hpn : bounded_height_framework.valuation_dichotomy_main.pp D w u 2 3 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := le_max_right _ _
    have eval_sum_result : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, h1, div_self theta_nonvanishing]
    refine power_seven_bound _ (bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u) (w h ^ 14) _ ?_
      (pow_lt_one₀ zero_le hs1 (by norm_num)) coordinate_satisfies_H norm_nonneg_z
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2) ^ 7 =
        (u 1 / u 0) ^ 2 * h ^ 14 * (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
      field_simp]
    simp only [map_mul, map_pow]
    rw [← hp, eval_sum_result, one_pow, one_mul]
    exact mul_le_mul' le_rfl (by rw [sq]; exact mul_le_mul' (hpn.trans hn.le) hpn)
  rcases max_choice (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) with e | e
  · rw [e]
    exact left_kernel_of_one_minus_eps
  · rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) with e' | e'
    · rw [e, e']
      exact h13
    · rw [e, e']
      exact h23

theorem neg_quotient {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) : derivative_ratio_valuation_dichotomy_main D (-x / y) = derivative_ratio_valuation_dichotomy_main D (x / y) := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [neg_div, map_neg, neg_div_neg_eq]

theorem valuation_ratio_le_one_valuation_power_bound_chain (x y : Γ) (h : x ≤ y) : x / y ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (div_le_one₀ (zero_lt_iff.2 hy)).2 h

theorem valuation_product_bound_valuation_power_bound_chain_3 {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (m : Γ) (hc : w c ≤ 1)
    (hx : w x ≤ m) (hy : w y ≤ m) : w (c * (x * y)) ≤ m ^ 2 := by
  rw [map_mul, map_mul]
  calc w c * (w x * w y) ≤ 1 * (m * m) := mul_le_mul' hc (mul_le_mul' hx hy)
    _ = m ^ 2 := by rw [one_mul, sq]

theorem full_term_dominance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (hF : q_add_mul_structure w δ q) (hn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) (hN : ¬ witt_congruence_pair D w u)
    (h0 : w (u 0) = norm_sup w u) (h1 : w (u 1) = norm_sup w u) (h2' : w (u 2) < norm_sup w u)
    (h_g3_fixed : w (u 3) < norm_sup w u) (eval2_homogeneous_scaling_compatible_embedding_lifting : w (u 0 + u 1) = min_pair_ratio w u * norm_sup w u)
    (morphism_evaluation_at_points : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u = bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u) (hR : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    valuation_lt_r w u ((h ^ 2 * (submodule_x D δ q B h - delta_symbol_half D δ B h ^ 2) + h * derivative_ratio_valuation_dichotomy_main D B * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D B))
      / (1 + h) ^ 2 / u 0) < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
  have kernel_nonzero_3 := hu.ne
  have hu0 := kernel_nonzero_3 0
  have hu1 := kernel_nonzero_3 1
  have hu2 := kernel_nonzero_3 2
  have hu3 := kernel_nonzero_3 3
  have hnA : norm_sup w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 0)
  have h_norm_sup_pos : 0 < norm_sup w u := zero_lt_iff.2 hnA
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
    rw [hH]; exact div_ne_zero (neg_ne_zero.2 (hu.off 0 1 (by decide))) (kernel_nonzero_3 1)
  have hB0 : B ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.2 (kernel_nonzero_3 2)) (kernel_nonzero_3 3)
  have hw01 : w (u 0 * u 1) = norm_sup w u ^ 2 := by rw [map_mul, h0, h1, sq]
  have hs : w h ≤ 1 := by
    rw [hH, map_div₀, Valuation.map_neg]
    exact valuation_ratio_le_one_valuation_power_bound_chain _ _ ((w.map_add _ _).trans (max_le (h0.trans h1.symm).le le_rfl))
  have h_derivation_taylor : w (1 + h) = 1 := by
    have e : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, h0, h1, div_self hnA]
  have h_derivative_extension : w (h * derivative_ratio_valuation_dichotomy_main D h) = w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) := by
    have idempotent_commutes_with_a : h * derivative_ratio_valuation_dichotomy_main D h = D h := by unfold derivative_ratio_valuation_dichotomy_main; field_simp
    have hq : u 0 / u 1 ≠ 0 := div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 1)
    have e_map_i_idempotent : derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * (u 0 / u 1) = D (u 0 / u 1) := by unfold derivative_ratio_valuation_dichotomy_main; field_simp
    have matrix_dim : D h = -(derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * (u 0 / u 1)) := by
      have e1 : h = -(u 0 / u 1) - 1 := by rw [hH]; field_simp; ring
      rw [e_map_i_idempotent, e1, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    rw [idempotent_commutes_with_a, matrix_dim, Valuation.map_neg, map_mul, map_div₀ w (u 0), h0, h1, div_self hnA, mul_one]
  have h_bounded_height_3n : w (derivative_ratio_valuation_dichotomy_main D B) = w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by rw [hB, neg_quotient]
  have h_choose_property : w (q B / B ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow]; exact valuation_ratio_le_one_valuation_power_bound_chain _ _ (hF.bound B)
  have h_choose_q : w (q h / h ^ 2 * h ^ 2) ≤ 1 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 height_bound_with_discriminant_height_and_lattice_definitions)]
    exact (hF.bound h).trans (pow_le_one' hs 2)
  have denominator_bound_bound_expression_positivity : h ^ 2 * (submodule_x D δ q B h - delta_symbol_half D δ B h ^ 2) + h * derivative_ratio_valuation_dichotomy_main D B * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D B) =
      q B / B ^ 2 * ((h * derivative_ratio_valuation_dichotomy_main D h) * (h * derivative_ratio_valuation_dichotomy_main D h)) + (q h / h ^ 2 * h ^ 2) * (derivative_ratio_valuation_dichotomy_main D B * derivative_ratio_valuation_dichotomy_main D B)
      + h * ((h * derivative_ratio_valuation_dichotomy_main D h) * derivative_ratio_valuation_dichotomy_main D B) + 1 * ((h * derivative_ratio_valuation_dichotomy_main D h) * derivative_ratio_valuation_dichotomy_main D B)
      - h * (derivative_ratio_valuation_dichotomy_main D B * derivative_ratio_valuation_dichotomy_main D B) := by
    unfold submodule_x; ring
  have as_ideal_in_x : w ((h ^ 2 * (submodule_x D δ q B h - delta_symbol_half D δ B h ^ 2) + h * derivative_ratio_valuation_dichotomy_main D B * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D B))
      / (1 + h) ^ 2) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) ^ 2 := by
    rw [map_div₀, map_pow, h_derivation_taylor, one_pow, div_one, denominator_bound_bound_expression_positivity]
    have hx : w (h * derivative_ratio_valuation_dichotomy_main D h) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
      rw [h_derivative_extension]; exact le_max_left _ _
    have hy : w (derivative_ratio_valuation_dichotomy_main D B) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
      rw [h_bounded_height_3n]; exact le_max_right _ _
    refine w.map_sub_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
    · exact valuation_product_bound_valuation_power_bound_chain_3 w _ _ _ _ h_choose_property hx hx
    · exact valuation_product_bound_valuation_power_bound_chain_3 w _ _ _ _ h_choose_q hy hy
    · exact valuation_product_bound_valuation_power_bound_chain_3 w _ _ _ _ hs hx hy
    · exact valuation_product_bound_valuation_power_bound_chain_3 w _ _ _ _ (by rw [map_one]) hx hy
    · exact valuation_product_bound_valuation_power_bound_chain_3 w _ _ _ _ hs hy hy
  generalize (h ^ 2 * (submodule_x D δ q B h - delta_symbol_half D δ B h ^ 2) + h * derivative_ratio_valuation_dichotomy_main D B * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D B))
      / (1 + h) ^ 2 = X at as_ideal_in_x ⊢
  have mv_polynomial_split_var_equiv : (∏ i, u i) ^ 2 * (X / u 0) ^ 7 / u 0 =
      (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (u 1 / u 0) ^ 4 * X ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hρ : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, h1, div_self hnA]
  have hc : w (u 2 * u 3 / (u 0 * u 1)) ≤ 1 := by
    rw [map_div₀]
    refine valuation_ratio_le_one_valuation_power_bound_chain _ _ ?_
    rw [map_mul, map_mul, h0, h1]
    exact mul_le_mul' h2'.le h_g3_fixed.le
  have h_pp_dichotomy_eq : bounded_height_framework.valuation_dichotomy_main.pp D w u 0 1 = w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    rw [← hw01, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have h_valuation_dichotomy_eq : bounded_height_framework.valuation_dichotomy_main.pp D w u 2 3 =
      w (u 2 * u 3 / (u 0 * u 1)) * w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    rw [← hw01, ← map_div₀, ← map_pow, ← map_mul]
    congr 1
    ring
  have hY : w ((∏ i, u i) ^ 2 * (X / u 0) ^ 7 / u 0) ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u ^ 2 := by
    rw [mv_polynomial_split_var_equiv, map_mul, map_mul, map_pow, map_pow, map_pow, hρ, one_pow, mul_one]
    have pp_le_max : bounded_height_framework.valuation_dichotomy_main.pp D w u 0 1 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := le_max_left _ _
    have h_pp_le : bounded_height_framework.valuation_dichotomy_main.pp D w u 2 3 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := le_max_right _ _
    refine (mul_le_mul' le_rfl (pow_le_pow_left' as_ideal_in_x 7)).trans ?_
    rcases le_total (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) with hab | hab
    · rw [max_eq_left hab]
      calc w (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 2) ^ 7
          ≤ 1 * (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7) ^ 2 := by
            refine mul_le_mul' (pow_le_one' hc 2) (le_of_eq ?_)
            rw [← pow_mul, ← pow_mul]
        _ ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u ^ 2 := by
            rw [one_mul, ← h_pp_dichotomy_eq]; exact pow_le_pow_left' pp_le_max 2
    · rw [max_eq_right hab]
      calc w (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 2) ^ 7
          = bounded_height_framework.valuation_dichotomy_main.pp D w u 2 3 ^ 2 := by
            rw [h_valuation_dichotomy_eq, mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u ^ 2 := pow_le_pow_left' h_pp_le 2
  have hz : (bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
    rw [morphism_evaluation_at_points]; unfold bounded_height_framework.valuation_dichotomy_main.key_bound; exact le_trans (le_max_left _ _) (le_max_left _ _)
  unfold valuation_lt_r
  refine lt_of_le_of_lt (pow_le_pow_left' hY 7) ?_
  rcases eq_or_ne (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u) 0 with quadratic_form_real_part_nonnegativity | quadratic_form_real_part_nonnegativity
  · rw [quadratic_form_real_part_nonnegativity]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact zero_lt_iff.2 hR
  · have hlt : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u ^ 2 < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
      rw [sq]; exact mul_lt_mul_of_pos_right hn (zero_lt_iff.2 quadratic_form_real_part_nonnegativity)
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hz

theorem neg_first_arg_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (delta_symbol_half D δ (-x) y) ≤ max (w (delta_symbol_half D δ x y)) (w (derivative_ratio_valuation_dichotomy_main D y)) := by
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, -, -⟩ := symbol_properties_under D w δ hA
  have e1 := c1 (-1) x y (by norm_num) hx hy
  have e2 : w (delta_symbol_half D δ (-1) y) ≤ w (derivative_ratio_valuation_dichotomy_main D y) := by
    rw [c2 (-1) y, Valuation.map_neg]
    exact (matrix_divisibility_implies_subspace_preservation y).2
  rw [neg_one_mul] at e1
  have e : delta_symbol_half D δ (-x) y =
      (delta_symbol_half D δ (-x) y - delta_symbol_half D δ (-1) y - delta_symbol_half D δ x y) + delta_symbol_half D δ (-1) y + delta_symbol_half D δ x y := by ring
  rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact e1.trans (le_max_right _ _)
  · exact e2.trans (le_max_right _ _)
  · exact le_max_left _ _

theorem negation_invariance_valuation_power_bound_chain_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem size_terms_bound_by_ratios {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (δ : F → F)
    (hA : approximation_sequence 2 w δ) (h0 : w (u 0) = norm_sup w u) (h1 : w (u 1) = norm_sup w u)
    (h2' : w (u 2) < norm_sup w u) (h_g3_fixed : w (u 3) < norm_sup w u) (eval2_homogeneous_scaling_compatible_embedding_lifting : w (u 0 + u 1) = min_pair_ratio w u * norm_sup w u)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (delta_symbol_half D δ B (1 + h))) (w (derivative_ratio_valuation_dichotomy_main D B)))) ≤
      max (max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))))
        (max (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)))) := by
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index⟩ := symbol_properties_under D w δ hA
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have norm_of_two_eq_half := hu.ne 2
  have degree_triple := hu.ne 3
  have h_u0_u1_ne_zero : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have u_sum_ne_zero : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have valuation_bound_submodule_2 : norm_sup w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 n0
  have hm : w (u 0 + u 1) = max (w (u 2)) (w (u 3)) := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, bounded_height_framework.derivation_valuation_complex.min_pair_ratio, h0, h1, max_self, min_eq_right (max_le h2'.le h_g3_fixed.le),
      div_mul_cancel₀ _ valuation_bound_submodule_2]
  have eB : B = -(u 2 / u 3) := by rw [hB, neg_div]
  have nat_equiv_unit_finsupp : U = -(u 1 / u 3) := by rw [hU, neg_div]
  have exponential_growth_bounds_4 : B ≠ 0 := by rw [eB]; exact neg_ne_zero.2 (div_ne_zero norm_of_two_eq_half degree_triple)
  have ratio_ne_zero_x : u 1 / u 3 ≠ 0 := div_ne_zero n1 degree_triple
  have h_norm_sq_eq : u 2 / u 3 ≠ 0 := div_ne_zero norm_of_two_eq_half degree_triple
  have lie_subalgebra_construction : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 h_u0_u1_ne_zero) n1
  have h_one_add_h : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
  have one_plus_h_ne_zero : 1 + h ≠ 0 := by rw [h_one_add_h]; exact neg_ne_zero.2 (div_ne_zero n0 n1)
  have h_w_inv_one_plus_h : w (1 + h) = 1 := by
    rw [h_one_add_h, Valuation.map_neg, map_div₀, h0, h1, div_self valuation_bound_submodule_2]
  have one_point_to_flag : w h ≤ 1 := by
    have e : h = (1 + h) - 1 := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (le_of_eq h_w_inv_one_plus_h) (le_of_eq (map_one w)))
  have h_nhd_mem : w (derivative_ratio_valuation_dichotomy_main D B) = w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by rw [eB, negation_invariance_valuation_power_bound_chain_3]
  have C_r2_times_combined_plus_T_pow : w (derivative_ratio_valuation_dichotomy_main D U) = w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by rw [nat_equiv_unit_finsupp, negation_invariance_valuation_power_bound_chain_3]
  have product_finite_type_cond : derivative_ratio_valuation_dichotomy_main D (-1 : F) = 0 := by unfold derivative_ratio_valuation_dichotomy_main; simp
  have jx : w (delta_symbol_half D δ (u 1 / u 3) B) ≤
      max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
    rw [c2 (u 1 / u 3) B, Valuation.map_neg, eB]
    have := neg_first_arg_bound D w δ hA (u 2 / u 3) (u 1 / u 3) h_norm_sq_eq ratio_ne_zero_x
    rwa [c2 (u 2 / u 3), Valuation.map_neg] at this
  have b_minus_one_eq : B - 1 = (u 0 + u 1) / u 3 := by
    rw [hB, eq_div_iff degree_triple, sub_mul, div_mul_cancel₀ _ degree_triple]
    linear_combination -hsum
  have h_b_ne_one : B ≠ 1 := by
    intro e
    have e' : B - 1 = 0 := by rw [e, sub_self]
    rw [b_minus_one_eq] at e'
    exact div_ne_zero h_u0_u1_ne_zero degree_triple e'
  have h_decomp_5 : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 degree_triple)
  have hmax : max (w B) 1 ≤ w (B - 1) := by
    rw [b_minus_one_eq, map_div₀, hm, eB, Valuation.map_neg, map_div₀]
    refine max_le ((div_le_div_iff_of_pos_right h_decomp_5).2 (le_max_left _ _)) ?_
    rw [← div_self h_decomp_5.ne']
    exact (div_le_div_iff_of_pos_right h_decomp_5).2 (le_max_right _ _)
  have h_w_le : w (delta_symbol_half D δ B (B - 1)) ≤ w (derivative_ratio_valuation_dichotomy_main D B) := by
    have hpos : 0 < w (B - 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (sub_ne_zero.2 h_b_ne_one))
    have := (shifted_cl_index B exponential_growth_bounds_4 h_b_ne_one).trans (mul_le_mul_left hmax _)
    by_contra hc
    exact absurd this (not_le.2 (mul_lt_mul_of_pos_left (not_le.1 hc) hpos))
  have h_weight_bound_3 : w (delta_symbol_half D δ h B) ≤ max (max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)))
      (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
    have h_ratio_eq : h * (u 1 / u 3) = -(B - 1) := by
      rw [hH, b_minus_one_eq]
      field_simp
    have d1 := c1 h (u 1 / u 3) B lie_subalgebra_construction ratio_ne_zero_x exponential_growth_bounds_4
    rw [h_ratio_eq] at d1
    have a1 : w (delta_symbol_half D δ (-(B - 1)) B) ≤ w (derivative_ratio_valuation_dichotomy_main D B) := by
      refine (neg_first_arg_bound D w δ hA (B - 1) B (sub_ne_zero.2 h_b_ne_one) exponential_growth_bounds_4).trans (max_le ?_ le_rfl)
      rw [c2, Valuation.map_neg]
      exact h_w_le
    have e : delta_symbol_half D δ h B = delta_symbol_half D δ (-(B - 1)) B - delta_symbol_half D δ (u 1 / u 3) B -
        (delta_symbol_half D δ (-(B - 1)) B - delta_symbol_half D δ h B - delta_symbol_half D δ (u 1 / u 3) B) := by ring
    rw [e, ← h_nhd_mem]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ?_ ?_)) ?_)
    · exact a1.trans (le_max_right _ _)
    · exact jx.trans (le_max_left _ _)
    · exact d1.trans (le_max_right _ _)
  have pair_element_weight_bound_2 : w (delta_symbol_half D δ B (1 + h)) ≤ max (max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)))
      (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
    have d := four_element_fin_vector B h exponential_growth_bounds_4 lie_subalgebra_construction one_plus_h_ne_zero
    rw [max_eq_left one_point_to_flag, one_mul, h_nhd_mem] at d
    have h_intro_46 : w (h * delta_symbol_half D δ B h) ≤ w (delta_symbol_half D δ h B) := by
      rw [map_mul, c2 B h, Valuation.map_neg]
      exact mul_le_of_le_one_left zero_le one_point_to_flag
    have e : (1 + h) * delta_symbol_half D δ B (1 + h) =
        ((1 + h) * delta_symbol_half D δ B (1 + h) - h * delta_symbol_half D δ B h) + h * delta_symbol_half D δ B h := by ring
    calc w (delta_symbol_half D δ B (1 + h)) = w ((1 + h) * delta_symbol_half D δ B (1 + h)) := by rw [map_mul, h_w_inv_one_plus_h, one_mul]
      _ ≤ _ := by
        rw [e]
        exact (w.map_add _ _).trans (max_le (d.trans (le_max_right _ _))        (h_intro_46.trans h_weight_bound_3))
  have w_upper_bound : w (delta_symbol_half D δ (u 0 / u 1) B) ≤ max (max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)))
      (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
    have e : u 0 / u 1 = -(1 + h) := by rw [h_one_add_h, neg_neg]
    rw [e]
    refine (neg_first_arg_bound D w δ hA (1 + h) B one_plus_h_ne_zero exponential_growth_bounds_4).trans (max_le ?_ ?_)
    · rw [c2 (1 + h) B, Valuation.map_neg]
      exact pair_element_weight_bound_2
    · rw [h_nhd_mem]
      exact le_max_right _ _
  have unit_from_witt_vector : w (delta_symbol_half D δ U B) ≤ max (max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)))
      (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
    rw [nat_equiv_unit_finsupp]
    refine (neg_first_arg_bound D w δ hA (u 1 / u 3) B ratio_ne_zero_x exponential_growth_bounds_4).trans
      (max_le (jx.trans (le_max_left _ _)) ?_)
    rw [h_nhd_mem]
    exact le_max_right _ _
  have weight_inequality : w (delta_symbol_half D δ (-1) B) ≤ w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by
    rw [c2 (-1) B, Valuation.map_neg, ← h_nhd_mem]
    exact (matrix_divisibility_implies_subspace_preservation B).2
  have up : max (max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))))
      (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) ≤
      max (max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))))
        (max (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)))) :=
    max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _))
  unfold size
  rw [h_nhd_mem, C_r2_times_combined_plus_T_pow, product_finite_type_cond, map_zero]
  refine max_le (max_le (max_le (unit_from_witt_vector.trans up) (max_le ?_ ?_))
      (max_le (w_upper_bound.trans up) (max_le ?_ ?_)))
    (max_le (max_le (weight_inequality.trans ?_) (max_le zero_le ?_)) (max_le (pair_element_weight_bound_2.trans up) ?_))
  all_goals simp only [le_max_iff, le_refl, true_or, or_true]

theorem power_seven_chain_inequality (c x T t R : Γ) (ht : t < 1) (hR : R ≠ 0) (hT : c * x ^ 14 ≤ T)
    (hTR : T ^ 7 ≤ R) : (c * (t * x ^ 2) ^ 7) ^ 7 < R := by
  have e : c * (t * x ^ 2) ^ 7 = t ^ 7 * (c * x ^ 14) := by
    rw [mul_pow, ← pow_mul, mul_left_comm]
  rcases eq_or_ne T 0 with h0 | h0
  · have hc : c * x ^ 14 = 0 := le_antisymm (h0 ▸ hT) zero_le
    rw [e, hc, mul_zero, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hR
  · have h_t_pos_2 : 0 < T := zero_lt_iff.2 h0
    have hlt : c * (t * x ^ 2) ^ 7 < T := by
      rw [e]
      calc t ^ 7 * (c * x ^ 14) ≤ t ^ 7 * T := mul_le_mul_right hT _
        _ < T := mul_lt_of_lt_one_left h_t_pos_2 (pow_lt_one₀ zero_le ht (by norm_num))
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hTR

theorem product_size_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u)
    (hN : ¬ witt_congruence_pair D w u) (h0 : w (u 0) = norm_sup w u) (h1 : w (u 1) = norm_sup w u)
    (h2' : w (u 2) < norm_sup w u) (h_g3_fixed : w (u 3) < norm_sup w u) (eval2_homogeneous_scaling_compatible_embedding_lifting : w (u 0 + u 1) = min_pair_ratio w u * norm_sup w u)
    (morphism_evaluation_at_points : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u = bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u) (hR : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    (w ((∏ i, u i) ^ 2 / u 0 ^ 8) *
      (w 2 * max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (delta_symbol_half D δ B (1 + h))) (w (derivative_ratio_valuation_dichotomy_main D B)))) ^ 2) ^ 7) ^ 7 <
      bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := by
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have norm_of_two_eq_half := hu.ne 2
  have degree_triple := hu.ne 3
  have valuation_bound_submodule_2 : norm_sup w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 n0
  have h_pos_n : 0 < norm_sup w u := zero_lt_iff.2 valuation_bound_submodule_2
  have hscv : min_pair_ratio w u = max (w (u 2)) (w (u 3)) / norm_sup w u := by
    rw [bounded_height_framework.derivation_valuation_complex.min_pair_ratio, h0, h1, max_self, min_eq_right (max_le h2'.le h_g3_fixed.le)]
  have h_sc_ne_zero : min_pair_ratio w u ≠ 0 := by
    intro e
    rw [e, zero_mul] at eval2_homogeneous_scaling_compatible_embedding_lifting
    exact hu.off 0 1 (by decide) ((Valuation.zero_iff w).1 eval2_homogeneous_scaling_compatible_embedding_lifting)
  have hpe : ∀ i j, bounded_height_framework.valuation_dichotomy_main.pp D w u i j ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := fun i j => by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have hpn : ∀ x, x ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u → x ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w u →
      x ^ 2 ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := fun x a b => by
    rw [pow_two]
    exact mul_le_mul' b a
  have theta_power_homogeneous_poly : ∀ i, w (u i) ≤ norm_sup w u → w (u i / u 0) ≤ 1 := fun i hi => by
    rw [map_div₀, h0, ← div_self valuation_bound_submodule_2]
    exact (div_le_div_iff_of_pos_right h_pos_n).2 hi
  have hb := size_terms_bound_by_ratios D u hu w δ hA h0 h1 h2' h_g3_fixed eval2_homogeneous_scaling_compatible_embedding_lifting U B h hU hB hH
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_mul_right (pow_le_pow_left₀ zero_le
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hb 2) _) 7) _) 7) ?_
  have fin : ∀ X T : Γ, w ((∏ i, u i) ^ 2 / u 0 ^ 8) * X ^ 14 ≤ T →
      T ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u →
      (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w 2 * X ^ 2) ^ 7) ^ 7 < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u :=
    fun X T hT hTR => power_seven_chain_inequality _ X T _ _ h2 hR hT (by rw [morphism_evaluation_at_points]; exact hTR)
  have j_invariant_shifted_product : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ^ 14 ≤
      bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u ^ 2 := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3) ^ 14 =
      ((∏ i, u i) * delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) ^ 2 by ring)
    simp only [bounded_height_framework.valuation_dichotomy_main.case_bound, hN, h0, ↓reduceIte]
    rw [bounded_height_framework.valuation_dichotomy_main.product_weight, ← h0]
    simp only [map_mul, map_pow, map_div₀] at e ⊢
    exact e.le
  have matrix_offdiag_right : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 14 ≤
      bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 14 =
      (u 1 / u 0) ^ 2 * (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 14 =
        w (u 1 / u 0) ^ 2 * bounded_height_framework.valuation_dichotomy_main.pp D w u 2 3 ^ 2 := by
      rw [bounded_height_framework.valuation_dichotomy_main.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    rw [e2, map_div₀, h0, h1, div_self valuation_bound_submodule_2, one_pow, one_mul]
    exact hpn _ (le_max_right _ _) (hpe 2 3)
  have constant_six_twentyfifths : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 14 ≤
      bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 14 =
      (u 2 / u 0 * (u 3 / u 0)) ^ 2 * (u 0 * u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 14 =
        w (u 2 / u 0 * (u 3 / u 0)) ^ 2 * bounded_height_framework.valuation_dichotomy_main.pp D w u 0 1 ^ 2 := by
      rw [bounded_height_framework.valuation_dichotomy_main.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    have hq : w (u 2 / u 0 * (u 3 / u 0)) ≤ 1 := by
      rw [map_mul]
      exact mul_le_one' (theta_power_homogeneous_poly 2 h2'.le) (theta_power_homogeneous_poly 3 h_g3_fixed.le)
    rw [e2]
    calc w (u 2 / u 0 * (u 3 / u 0)) ^ 2 * bounded_height_framework.valuation_dichotomy_main.pp D w u 0 1 ^ 2
        ≤ 1 * bounded_height_framework.valuation_dichotomy_main.pp D w u 0 1 ^ 2 := mul_le_mul_left (pow_le_one₀ zero_le hq) _
      _ = bounded_height_framework.valuation_dichotomy_main.pp D w u 0 1 ^ 2 := one_mul _
      _ ≤ _ := hpn _ (le_max_left _ _) (hpe 0 1)
  have matrix_offdiag_left : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 14 ≤
      (min_pair_ratio w u * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) ^ 2 := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 14 =
      (u 2 / u 0) ^ 2 * (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 14 =
        w (u 2 / u 0) ^ 2 * bounded_height_framework.valuation_dichotomy_main.pp D w u 1 3 ^ 2 := by
      rw [bounded_height_framework.valuation_dichotomy_main.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    have ratio_le_divided_power : w (u 2 / u 0) ≤ min_pair_ratio w u := by
      rw [map_div₀, h0, hscv]
      exact (div_le_div_iff_of_pos_right h_pos_n).2 (le_max_left _ _)
    rw [e2, mul_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le ratio_le_divided_power 2) (pow_le_pow_left₀ zero_le (hpe 1 3) 2)
  have integrality_of_jacobian_radical_rat : (bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u ^ 2) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u := by
    rw [← pow_mul]
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound
    exact le_max_of_le_right (le_max_right _ _)
  have h_z_mem_e : (bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u := by
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound
    exact le_max_of_le_left (le_max_left _ _)
  have key_bound_power : ((min_pair_ratio w u * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) ^ 2) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u := by
    have e : (w (u 0 + u 1) / norm_sup w u) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5 =
        (min_pair_ratio w u * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) ^ 2 := by
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting, mul_div_cancel_right₀ _ valuation_bound_submodule_2, div_eq_iff (pow_ne_zero 5 h_sc_ne_zero), mul_pow,
        mul_right_comm, ← pow_add]
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound
    rw [← e]
    exact le_max_of_le_left (le_max_right _ _)
  rcases max_choice (max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)))) with e | e <;> rw [e]
  · rcases max_choice (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) with e' | e' <;>
      rw [e']
    · exact fin _ _ j_invariant_shifted_product integrality_of_jacobian_radical_rat
    · exact fin _ _ matrix_offdiag_left key_bound_power
  · rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) with e' | e' <;> rw [e']
    · exact fin _ _ matrix_offdiag_right h_z_mem_e
    · exact fin _ _ constant_six_twentyfifths h_z_mem_e

theorem division_formula (w : Valuation F Γ) (u : Fin 4 → F) (X : F) :
    valuation_lt_r w u (X / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w X ^ 7) ^ 7 := by
  unfold valuation_lt_r
  congr 1
  rw [← map_pow, ← map_mul]
  congr 1
  ring

theorem valuation_sum_bound_valuation_power_bound_chain_4 (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) (R : Γ)
    (hX : valuation_lt_r w u (X / u 0) < R) (hY : valuation_lt_r w u (Y / u 0) < R) : valuation_lt_r w u ((X + Y) / u 0) < R := by
  rw [division_formula] at hX hY ⊢
  rcases le_total (w X) (w Y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' ((w.map_add X Y).trans (max_le h le_rfl)) 7)) 7) hY
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' ((w.map_add X Y).trans (max_le le_rfl h)) 7)) 7) hX

theorem valuation_bound_from_val_valuation_power_bound_chain (w : Valuation F Γ) (u : Fin 4 → F) (X : F) (x R : Γ) (hX : w X ≤ x)
    (hx : (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * x ^ 7) ^ 7 < R) : valuation_lt_r w u (X / u 0) < R := by
  rw [division_formula]
  exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hX 7)) 7) hx

theorem valuation_discriminant_bound_valuation_power_bound_chain (w : Valuation F Γ) (u : Fin 4 → F) (Δ a X J : F) (x R : Γ)
    (ha : valuation_lt_r w u (a / u 0) < R) (hX : valuation_lt_r w u (X / u 0) < R) (left_kernel_of_one_minus_eps : valuation_lt_r w u (J / u 0) < R)
    (hE : w (Δ - a - X - J) ≤ x) (hx : (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * x ^ 7) ^ 7 < R) :
    valuation_lt_r w u (Δ / u 0) < R := by
  have e : Δ = ((a + X) + J) + (Δ - a - X - J) := by ring
  rw [e]
  exact valuation_sum_bound_valuation_power_bound_chain_4 w u _ _ R (valuation_sum_bound_valuation_power_bound_chain_4 w u _ _ R (valuation_sum_bound_valuation_power_bound_chain_4 w u _ _ R ha hX) left_kernel_of_one_minus_eps)
    (valuation_bound_from_val_valuation_power_bound_chain w u _ x R hE hx)

theorem derivation_symmetric_bound_step {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q) (hN : permutation_existence_and_bound) (hS : nonzero_symmetric_valuation)
    (hr : perm_invariant_valuation_property D w δ q u 0) (H0 H1 : F) (height_zero_one_bound : w (u 0) = w (u 1))
    (h_e_eq_zero : solution_form D w δ q u (H0 / u 0)) (fourier_parity : solution_form D w δ q (u ∘ swap 0 1) (H1 / u 1))
    (hlt : valuation_lt_r w u ((H1 - H0) / u 0) < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u) : perm_invariant_valuation_property D w δ q u 1 := by
  have r_nonneg : valuation_lt_r w u (H0 / u 0) = bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u :=
    derivation_valuation_perm_equality D u hu w δ q h2 hA hF hN hS 0 hr (Equiv.refl _) (H0 / u 0) rfl h_e_eq_zero
  have hneg : valuation_lt_r w u (H0 / u 0 - H1 / u 0) = valuation_lt_r w u ((H1 - H0) / u 0) := by
    rw [show H0 / u 0 - H1 / u 0 = -((H1 - H0) / u 0) by ring]
    unfold valuation_lt_r
    rw [Odd.neg_pow ⟨3, by norm_num⟩, mul_neg, neg_div, Valuation.map_neg]
  have hR1 := valuation_perturbation_equal w u (H0 / u 0) (H1 / u 0) (by rw [hneg, r_nonneg]; exact hlt)
  refine ⟨swap 0 1, H1 / u 1, by simp, fourier_parity, ?_⟩
  rw [valuation_product_perm_sq_E7_div, ← r_nonneg, ← hR1]
  unfold valuation_lt_r
  simp only [swap_apply_left, map_div₀, map_mul, map_pow, height_zero_one_bound]

end valuation_power_bound_chain

theorem valuation_power_bound_chain : valuation_ordering_transfer := by
  intro h_local_analytic_frac K F _ _ _ _ _ D u hu w δ q h2 hA hF hn h0 hr
  obtain ⟨⟨-, hL, -, -⟩, hS, -, h_intro_7, -, -⟩ := h_local_analytic_frac
  have hS' := hS K F D u hu w δ q h2 hA hF
  have hR := hS'.1
  have morphism_evaluation_at_points := hS'.2.2 hn
  have height_zero_one_bound := valuation_power_bound_chain.valuation_sum_strictly_less D u hu w hn h0
  obtain ⟨h1, hc⟩ := valuation_power_bound_chain.valuation_case_split_four_tuple D u hu w hn h0 height_zero_one_bound δ q
  have he : w (u 0) = w (u 1) := h0.trans h1.symm
  rcases hc with ⟨hN, -, h_e_eq_zero, fourier_parity⟩ | ⟨hN, h2', h_g3_fixed, eval2_homogeneous_scaling_compatible_embedding_lifting, h_e_eq_zero, fourier_parity⟩
  · refine valuation_power_bound_chain.derivation_symmetric_bound_step D u hu w δ q h2 hA hF h_intro_7 hS hr _ _ he h_e_eq_zero fourier_parity ?_
    exact valuation_power_bound_chain.valuation_discriminant_bound_valuation_power_bound_chain w u _ _ _ _ _ _
      (valuation_power_bound_chain.strict_valuation_bound_four_tuple D u w δ hn h0 morphism_evaluation_at_points hR)
      (valuation_power_bound_chain.valuation_strict_bound_complex_expression D u hu w δ q hF hN h0 h1 morphism_evaluation_at_points hR _ _ _ rfl rfl rfl)
      (valuation_power_bound_chain.valuation_strict_bound_rational_expression D u hu w δ hA hN h0 h1 morphism_evaluation_at_points hR _ _ _ rfl rfl rfl)
      (valuation_power_bound_chain.main_valuation_inequality_four_tuple D u hu w δ q h2 hA hF hL hN h0 h1 _ _ _ rfl rfl rfl)
      (valuation_power_bound_chain.valuation_strict_bound_product_max D u hu w δ h2 hA hN h0 h1 morphism_evaluation_at_points hR _ _ _ rfl rfl rfl)
  · refine valuation_power_bound_chain.derivation_symmetric_bound_step D u hu w δ q h2 hA hF h_intro_7 hS hr _ _ he h_e_eq_zero fourier_parity ?_
    exact valuation_power_bound_chain.valuation_discriminant_bound_valuation_power_bound_chain w u _ _ _ _ _ _
      (valuation_power_bound_chain.strict_valuation_bound_four_tuple D u w δ hn h0 morphism_evaluation_at_points hR)
      (valuation_power_bound_chain.full_term_dominance D u hu w δ q hF hn hN h0 h1 h2' h_g3_fixed eval2_homogeneous_scaling_compatible_embedding_lifting morphism_evaluation_at_points hR _ _ _ rfl rfl rfl)
      (valuation_power_bound_chain.simplified_term_dominance D u hu w δ hA hn hN h0 h1 h2' h_g3_fixed eval2_homogeneous_scaling_compatible_embedding_lifting morphism_evaluation_at_points hR _ _ _ rfl rfl rfl)
      (valuation_power_bound_chain.main_valuation_inequality_valuation_power_bound_chain D u hu w δ q h2 hA hF hL h0 h1 height_zero_one_bound _ _ _ rfl rfl rfl)
      (valuation_power_bound_chain.product_size_power_bound D u hu w δ h2 hA hn hN h0 h1 h2' h_g3_fixed eval2_homogeneous_scaling_compatible_embedding_lifting morphism_evaluation_at_points hR _ _ _ rfl rfl rfl)

end bounded_height_framework.valuation_dichotomy_main

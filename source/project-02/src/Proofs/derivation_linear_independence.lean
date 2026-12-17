module
public import Proofs.derivation_kernel_vanishing
public import Proofs.valuation_height_bounds
public import Proofs.valuation_weight_height
public import Proofs.prime_power_weight_support

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup
open Fintype (card)

namespace valuation_weight_and_derivation_bounds
open recurrence_cost_and_monotonicity

theorem linear_bound_valuation_weight_and_derivation_bounds {a a' k L : ℕ} (ha : a ≤ a') (hk : k ≤ 10) (hL : 1 ≤ L) :
    L + 2 * threshold_power a k ≤ threshold_power a' 11 * L := by
  have h1 : threshold_power a k ≤ threshold_power a' 10 := binom_mono ha hk
  have h2 : threshold_power a' 11 = 1000 * (a' + 1) * threshold_power a' 10 := tower_succ_step_height_bound_roth_theorem a' 10
  have h3 : 1 ≤ threshold_power a' 10 := opaque_fn_positive a' 10
  have h4 : 3 * threshold_power a' 10 ≤ threshold_power a' 11 := by rw [h2]; nlinarith
  nlinarith

theorem f_a9_times_L_plus_f_a1_le_f_a11_times_L {a' L : ℕ} (hL : 1 ≤ L) : threshold_power a' 9 * (L + threshold_power a' 1) ≤ threshold_power a' 11 * L := by
  have h1 : threshold_power a' 9 * threshold_power a' 1 = threshold_power a' 10 := (tower_add_split a' 9 1).symm
  have h2 : threshold_power a' 11 = 1000 * (a' + 1) * threshold_power a' 10 := tower_succ_step_height_bound_roth_theorem a' 10
  have h3 : threshold_power a' 9 ≤ threshold_power a' 10 := function_monotone_in_k a' (by norm_num)
  have h4 : 2 * threshold_power a' 10 ≤ threshold_power a' 11 := by rw [h2]; nlinarith [opaque_fn_positive a' 10]
  nlinarith

theorem sum_of_counting_terms_bound {a' L : ℕ} (h1 : 1 ≤ a') (h : a' ≤ L) :
    a' ^ 2 * (a' + 2) * (2 * size (L + threshold_power a' 6) + 4 * a') ≤ 2 ^ size (threshold_power a' 11 * L) := by
  set P := L + threshold_power a' 6 with h_p_def_4
  have hP2 : 2 ≤ P := by have := opaque_fn_positive a' 6; omega
  have hPL : P + 1 ≤ threshold_power a' 11 * L := by
    have := linear_bound_valuation_weight_and_derivation_bounds (a := a') (k := 6) le_rfl (by norm_num) (by omega : 1 ≤ L)
    have := opaque_fn_positive a' 6
    omega
  set Q := 2 ^ P with q_zero_eq
  have q_ge_four : 4 ≤ Q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP2
  have hS : size P = 2 ^ Q := rfl
  have hPQ : P < Q := Nat.lt_two_pow_self
  have h_q_lt_two_pow : Q < 2 ^ Q := Nat.lt_two_pow_self
  have haS : a' ≤ 2 ^ Q := by omega
  have hbound : a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by
    rw [hS]
    have hS1 : 1 ≤ 2 ^ Q := Nat.one_le_two_pow
    have e1 : a' ^ 2 ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left haS 2
    have e2 : a' + 2 ≤ 3 * 2 ^ Q := by omega
    have eval_one_neg_three_sum_twelve : 2 * 2 ^ Q + 4 * a' ≤ 6 * 2 ^ Q := by omega
    calc a' ^ 2 * (a' + 2) * (2 * 2 ^ Q + 4 * a') ≤ (2 ^ Q) ^ 2 * (3 * 2 ^ Q) * (6 * 2 ^ Q) :=
          Nat.mul_le_mul (Nat.mul_le_mul e1 e2) eval_one_neg_three_sum_twelve
      _ = 18 * (2 ^ Q) ^ 4 := by ring
      _ ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by norm_num; exact Nat.mul_le_mul_right _ (by norm_num)
  have exp_nilpotent_intertiner : 4 * Q + 5 ≤ 2 ^ (2 * Q) := by
    have : Q + 1 ≤ 2 ^ Q := h_q_lt_two_pow
    calc 4 * Q + 5 ≤ (Q + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 2 ^ (2 * Q) := by rw [← pow_mul, mul_comm]
  have hsize : 2 ^ (2 * Q) ≤ size (threshold_power a' 11 * L) := by
    have : size (P + 1) = 2 ^ (2 * Q) := by
      simp only [size, q_zero_eq, pow_succ]; ring_nf
    rw [← this]; exact size_monotone_inductive_step_arithmetic hPL
  calc a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := hbound
    _ = 2 ^ (4 * Q + 5) := by rw [← pow_mul, ← pow_add, mul_comm Q 4, add_comm]
    _ ≤ 2 ^ 2 ^ (2 * Q) := Nat.pow_le_pow_right (by norm_num) exp_nilpotent_intertiner
    _ ≤ 2 ^ size (threshold_power a' 11 * L) := Nat.pow_le_pow_right (by norm_num) hsize

theorem g_r_a_at_least_six (r a : ℕ) : 6 ≤ tower_exponent_bound_height_bound_roth_theorem r a := by
  have h3 : 3 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    (by omega : 3 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc 6 ≤ 2 ^ 3 := by norm_num
    _ ≤ tower_exponent_bound_height_bound_roth_theorem r a     := Nat.pow_le_pow_right (by norm_num) h3


variable {𝒢 : Germ ℚ}

theorem field_hom_val_nonzero_implies_nonzero {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {x : K} (h : z.val x ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  apply h
  unfold pointed_stalk_hom.val
  simp only [z.A.zero_mem, dite_true]
  exact map_zero z.φ

theorem sum_derivations_apply_pointwise_growth_derivations_and_transcendence {K α : Type} [Field K] [CharZero K] (s : Finset α) (g : α → Derivation ℚ K K) (x : K) :
    (∑ b ∈ s, g b) x = ∑ b ∈ s, g b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem derivation_aeval_zero {K γ : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (y : γ → K)
    (hy : ∀ k, D (y k) = 0) (P : MvPolynomial γ ℤ) : D (MvPolynomial.aeval y P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C z => rw [MvPolynomial.aeval_C, eq_intCast (algebraMap ℤ K) z, D.map_intCast]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => rw [map_mul, MvPolynomial.aeval_X, D.leibniz, hp, hy, smul_zero, smul_zero, add_zero]

theorem linear_indep_derivations_transfer (hR : germ_closure_properties_height_bound_roth_theorem_2) (h_jacobian_comp : wit_jacobian_composition) {a X L : ℕ} {ι : Type} [Fintype ι]
    (f : ι → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) (h2' : 𝒢.valuation_compatibility_state_machine_expansion a X (L + threshold_power a 2) 2)
    (hf : 𝒢.lifting_hypotheses a X L f) (hD : LinearIndependent ℚ (𝒢.row_at_label 𝒢.D f).row) :
    LinearIndependent 𝒢.K (Matrix.of fun i l => 𝒢.D i (f l)).row := by
  have hreg : ∀ i l, 𝒢.is_wth_power_form X (L + threshold_power a 2) ((Matrix.of fun i l => 𝒢.D i (f l)) i l) := fun i l =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) h2 (hf.2 l).1 (fun j => (germ_derivation_independent_embedding hR 𝒢 hX).2 i j)
  have hrank := (h_jacobian_comp ℚ 𝒢 a X (L + threshold_power a 2) h2').1 (Fin 𝒢.s) ι _ hf.1 hreg
  rw [linearIndependent_iff_card_eq_finrank_span] at hD ⊢
  rw [Set.finrank] at hD ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hD ⊢
  rw [← hrank]
  exact hD

theorem linear_indep_derivations_extended (hR : germ_closure_properties_height_bound_roth_theorem_2) (h_jacobian_comp : wit_jacobian_composition) (h_dual_derivations : germ_dual_derivations)
    (hC : independent_derivations_injectivity_height_bound_roth_theorem_2) {a X L r n : ℕ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (I : Fin r → ι)
    (y : Fin n → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) (h2' : 𝒢.valuation_compatibility_state_machine_expansion a X (L + threshold_power a 2) 2)
    (h3 : 𝒢.valuation_compatibility_state_machine_expansion a X L 3) (hf : 𝒢.lifting_hypotheses a X L f) (hD : LinearIndependent ℚ (𝒢.row_at_label 𝒢.D f).row)
    (hb : 𝒢.is_t_function_of_n X L v u) (hr : r ≤ a) (hn : n ≤ a) (det_ratio_eq : wronskian_determinant_diophantine_approximation_framework_2_2 v (f ∘ I) ≠ 0)
    (hy : ∀ k, 𝒢.is_wth_power_form X L (y k) ∧ ∀ i, v i (y k) = 0) (halg : separated_polynomial_existence a y (f ∘ I) f) :
    LinearIndependent ℚ (𝒢.row_at_label u y).row := by
  have ht : 𝒢.lifting_hypotheses a X L (f ∘ I) := ⟨by simpa using hr, fun k => hf.2 (I k)⟩
  have frame_derivative_formula : 𝒢.independent_pair_structure X L v := derivation_family_reindex hb.1 Sum.inl Sum.inl_injective
  obtain ⟨P, hP⟩ := h_dual_derivations ℚ 𝒢 a X L (Fin r) (f ∘ I) v h3 ht frame_derivative_formula det_ratio_eq
  dsimp only at hP
  have h_matrix_identity_2 := hP.2.2.2.2.1
  have height_of_finite_family_nonneg : ∀ k, f (I k) ≠ 0 := fun k => field_hom_val_nonzero_implies_nonzero _ (ht.2 k).2
  have h_sum_eval_vanishes : ∀ i k, (∑ b, P i b • v b) (f (I k)) = 0 ↔ i ≠ k := by
    intro i k
    have := h_matrix_identity_2 i k
    simp only [Function.comp_apply] at this
    rw [this]
    split_ifs with h <;> simp [h, height_of_finite_family_nonneg]
  have h_sum_eval_zero : ∀ i k, (∑ b, P i b • v b) (y k) = 0 := by
    intro i k
    rw [sum_derivations_apply_pointwise_growth_derivations_and_transcendence]
    simp [(hy k).2]
  have h_forall_b_y : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ k, d (y k) = 0) → (∀ i, d (f (I i)) = 0) → d = 0 := by
    intro d hdy hdt
    have bilinear_form_action_on_basis : ∀ l, d (f l) = 0 := by
      intro l
      obtain ⟨G, -, hG, bounded_integral_power_and_root⟩ := halg l
      exact implicit_function_derivative_vanishing_valuation_weight_and_derivation_bounds hC y (f ∘ I) (fun i => ∑ b, P i b • v b) h_sum_eval_vanishes h_sum_eval_zero G hG (f l) bounded_integral_power_and_root d hdy hdt
    have house_zero_eq_zero_house_function_and_theta_polynomials := (Fintype.linearIndependent_iff.1 (linear_indep_derivations_transfer hR h_jacobian_comp f hX h2 h2' hf hD))
      (fun i => d (𝒢.T i)) (by
        funext l
        have := congrArg (fun e : Derivation ℚ 𝒢.K 𝒢.K => e (f l)) ((hR ℚ 𝒢 0 0 0).2.2.1 d)
        simp only [sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Derivation.smul_apply, smul_eq_mul, bilinear_form_action_on_basis l] at this
        simp [Finset.sum_apply, Matrix.row, this])
    exact derivation_zero_on_pair hR 𝒢 d house_zero_eq_zero_house_function_and_theta_polynomials
  have hN : LinearIndependent 𝒢.K (Matrix.of fun b k => u b (y k)).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_vanishing_6 : ∀ k, (∑ b, c b • u b) (y k) = 0 := by
      intro k
      have := congrFun hc k
      simpa [sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Finset.sum_apply, Matrix.row] using this
    have hd := h_forall_b_y ((∑ b, c b • u b) - ∑ i, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b)
      (fun k => by simp [h_vanishing_6 k, h_sum_eval_zero])
      (fun k => by
        have hk := fun i => h_matrix_identity_2 i k
        simp only [Function.comp_apply] at hk
        rw [Derivation.sub_apply, sum_derivations_apply_pointwise_growth_derivations_and_transcendence Finset.univ
          (fun i => ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b) (f (I k))]
        simp only [Derivation.smul_apply, smul_eq_mul, hk, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        rw [div_mul_cancel₀ _ (height_of_finite_family_nonneg k), sub_self])
    have he := sub_eq_zero.1 hd
    have hA : ∑ b' : Fin r, (-∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) * P i b') • v b' =
        -∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b := by
      simp only [neg_smul, Finset.sum_neg_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
    have hsum : ∑ j, (Sum.elim (fun b' : Fin r => -∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) * P i b') c j) •
        Sum.elim v u j = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hA, neg_add_eq_zero]
      exact he.symm
    have derivation_comb_zero := Fintype.linearIndependent_iff.1 hb.1.1 _ hsum
    intro b
    exact derivation_comb_zero (Sum.inr b)
  have h_valuation_subring_cond : ∀ b k, 𝒢.is_wth_power_form X (L + threshold_power a 2) ((Matrix.of fun b k => u b (y k)) b k) := fun b k =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (y k) (u b) h2 (hy k).1 (fun i => hb.1.2 (Sum.inr b) i)
  have hrank := (h_jacobian_comp ℚ 𝒢 a X (L + threshold_power a 2) h2').1 β (Fin n) _ (by simpa using hn) h_valuation_subring_cond
  rw [linearIndependent_iff_card_eq_finrank_span] at hN ⊢
  rw [Set.finrank] at hN ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hN ⊢
  change _ = (Matrix.map (Matrix.of fun b k => u b (y k)) 𝒢.z.val).rank
  rw [hrank]
  exact hN

theorem J_at_least_one_valuation_weight_and_derivation_bounds {J T : ℝ} {X : ℕ} (hX : 2 ≤ X) (hT : 2 ≤ T) (left_kernel_of_one_minus_eps : T * Real.log X ≤ J) : 1 ≤ J := by
  have h_log_x_ge_one : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h_log_two_nonneg : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  nlinarith

theorem h_le_three_g_sq_J {g a J h s : ℝ} (hh : h ≤ g * Real.log 2 + 2 * g * s) (hs : s ≤ a * J) (h_sum_le_tower : a ≤ g)
    (hg : 1 ≤ g) (left_kernel_of_one_minus_eps : 1 ≤ J) : h ≤ 3 * g ^ 2 * J := by
  have linear_le_tower : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : g * Real.log 2 ≤ g ^ 2 * J := by nlinarith
  have h2 : 2 * g * s ≤ 2 * g ^ 2 * J := by
    have e1 : 2 * g * s ≤ 2 * g * (a * J) := mul_le_mul_of_nonneg_left hs (by linarith)
    have e2 : 2 * g * (a * J) ≤ 2 * g * (g * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_sum_le_tower (by linarith)) (by linarith)
    have eval_one_neg_three_sum_twelve : 2 * g * (g * J) = 2 * g ^ 2 * J := by ring
    linarith
  linarith

theorem nat_sub_mul_inequality {N g a' J : ℝ} (hN : N ≤ 2 * g) (hg : 6 ≤ g) (h_g4_le_a : g ^ 4 ≤ a') (left_kernel_of_one_minus_eps : 0 ≤ J) :
    N * (3 * g ^ 2 * J) ≤ a' * J := by
  have h1 : N * (3 * g ^ 2 * J) ≤ 2 * g * (3 * g ^ 2 * J) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have h2 : 6 * g ^ 3 ≤ g ^ 4 := by
    have : 0 ≤ g ^ 3 := by positivity
    nlinarith
  have h3 : 2 * g * (3 * g ^ 2 * J) = 6 * g ^ 3 * J := by ring
  have h4 : 6 * g ^ 3 * J ≤ a' * J := mul_le_mul_of_nonneg_right (h2.trans h_g4_le_a) left_kernel_of_one_minus_eps
  linarith

theorem J_over_a_prime_le_bound {J k a' nβ S B : ℝ} (hk : 0 < k) (hka : k ≤ a') (beta_ne_zero : 0 ≤ nβ) (hβ : nβ ≤ a') (hS : -B ≤ S)
    (hB : 0 ≤ B) (h_sq_bound_2 : a' ^ 2 * B ≤ J) : J / a' ≤ 2 * J / k + nβ * S := by
  have ha' : 0 < a' := hk.trans_le hka
  have left_kernel_of_one_minus_eps : 0 ≤ J := le_trans (by positivity) h_sq_bound_2
  have h1 : nβ * (-B) ≤ nβ * S := mul_le_mul_of_nonneg_left hS beta_ne_zero
  have h2 : -(a' * B) ≤ nβ * (-B) := by nlinarith
  have h3 : 2 * J / a' ≤ 2 * J / k := div_le_div_of_nonneg_left (by linarith) hk hka
  have h4 : a' * B ≤ J / a' := by
    rw [le_div_iff₀ ha']; nlinarith
  have h5 : 2 * J / a' = J / a' + J / a' := by ring
  linarith

theorem a_prime_sq_bound_by_J {a' : ℕ} {J lx subtype_s_mem_T T : ℝ} (rank_subset_le : Real.log 2 ≤ lx) (ha' : 1 ≤ (a' : ℝ))
    (hT : (a' : ℝ) ^ 2 * (a' + 2) * (2 * subtype_s_mem_T + 4 * a') ≤ T) (left_kernel_of_one_minus_eps : T * lx ≤ J) :
    (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (subtype_s_mem_T * lx) + 2 * Real.log (a' + 1))) ≤ J := by
  have h_log_two_nonneg : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have lx_nonneg : 0 ≤ lx := by linarith
  have height_log_bound_2 : Real.log (a' + 1) ≤ 2 * a' * lx := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < a' + 1)
    nlinarith
  have hB : (a' + 2) * (2 * (subtype_s_mem_T * lx) + 2 * Real.log (a' + 1)) ≤ (a' + 2) * (2 * subtype_s_mem_T + 4 * a') * lx := by
    have : (0 : ℝ) ≤ a' + 2 := by positivity
    nlinarith
  calc (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (subtype_s_mem_T * lx) + 2 * Real.log (a' + 1)))
      ≤ (a' : ℝ) ^ 2 * ((a' + 2) * (2 * subtype_s_mem_T + 4 * a') * lx) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (a' : ℝ) ^ 2 * (a' + 2) * (2 * subtype_s_mem_T + 4 * a') * lx := by ring
    _ ≤ T * lx := mul_le_mul_of_nonneg_right hT lx_nonneg
    _ ≤ J := left_kernel_of_one_minus_eps

theorem nonneg_log_expression {M : ℕ} (hM : 1 ≤ M) (a' : ℕ) :
    0 ≤ ((a' : ℝ) + 2) * (2 * Real.log M + 2 * Real.log (a' + 1)) := by
  have h1 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have h2 : 0 ≤ Real.log ((a' : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg a' : (0 : ℝ) ≤ a')])
  positivity

end valuation_weight_and_derivation_bounds

theorem lift_preserves_property_e_instance : valuation_weight_and_derivation_bounds := by
  intro hP hB hR h_jacobian_comp h_dual_derivations hC hM h_reg_cond h_quadratic_bound_4 𝒢 a a' k X L r J ι β _ _ _ f v u hk hka quadratic_form_bound_by_rank h_intro_hypothesis_2 h_alg halg cl_plus_aj_bound
  obtain ⟨h_pos_zero_two, b_witness_2, hb, -⟩ := h_alg
  obtain ⟨I, n, y, det_ratio_eq, hna, hy, hyh, h_yh⟩ := halg
  have h_g_le_a : 𝒢.s ≤ a' := h_intro_hypothesis_2.1
  have h_le : a' ≤ L := h_intro_hypothesis_2.2.1
  have l_pos : 0 < L := h_intro_hypothesis_2.2.2.1
  have hX : 2 ≤ X := h_intro_hypothesis_2.2.2.2.1
  have h_result_14 := (hR ℚ 𝒢 a' X L).2.2.2.2.2.2 _ J h_intro_hypothesis_2
  have h_card_le_6 : 𝒢.s ≤ card ι := by
    have := b_witness_2.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  have hsa : 𝒢.s ≤ a := h_card_le_6.trans h_pos_zero_two.1.1
  have h_sum_le_tower : a ≤ tower_exponent_bound_height_bound_roth_theorem r a := (hM.1 r r a a le_rfl le_rfl).2.2.1
  have h_exponent_ge_six : 6 ≤ tower_exponent_bound_height_bound_roth_theorem r a := valuation_weight_and_derivation_bounds.g_r_a_at_least_six r a
  have hg2 : tower_exponent_bound_height_bound_roth_theorem r a ^ 2 ≤ a' := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans quadratic_form_bound_by_rank
  have h_bound_in_sphere : tower_exponent_bound_height_bound_roth_theorem r a ≤ a' := (Nat.le_self_pow (by norm_num) _).trans quadratic_form_bound_by_rank
  have h2g : 2 * tower_exponent_bound_height_bound_roth_theorem r a ≤ a' := by
    have : 2 * tower_exponent_bound_height_bound_roth_theorem r a ≤ tower_exponent_bound_height_bound_roth_theorem r a ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have h_le_trans : a ≤ a' := h_sum_le_tower.trans h_bound_in_sphere
  have h_a_ge_one : 1 ≤ a' := by omega
  have hβ : card β ≤ a' := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have hr : r ≤ a := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have valuation_compat : 𝒢.valuation_compatibility_state_machine_expansion a X L 2 := (h_result_14.2 a L 0 hsa (h_le_trans.trans h_le) l_pos).2.1 2
    (by have := valuation_weight_and_derivation_bounds.linear_bound_valuation_weight_and_derivation_bounds (k := 2) h_le_trans (by norm_num) l_pos; omega)
  have h_valuation_compat_2 : 𝒢.valuation_compatibility_state_machine_expansion a X (L + threshold_power a 2) 2 := (h_result_14.2 a (L + threshold_power a 2) 0 hsa (by omega) (by omega)).2.1 2
    (by have := valuation_weight_and_derivation_bounds.linear_bound_valuation_weight_and_derivation_bounds (k := 2) h_le_trans (by norm_num) l_pos; omega)
  have valuation_compat_expansion : 𝒢.valuation_compatibility_state_machine_expansion a X L 3 := (h_result_14.2 a L 0 hsa (h_le_trans.trans h_le) l_pos).2.1 3
    (by have := valuation_weight_and_derivation_bounds.linear_bound_valuation_weight_and_derivation_bounds (k := 3) h_le_trans (by norm_num) l_pos; omega)
  have valuation_compat_state_2 : 𝒢.valuation_compatibility_state_machine_expansion a' X L 6 := (h_result_14.2 a' L 0 h_g_le_a h_le l_pos).2.1 6
    (by have := valuation_weight_and_derivation_bounds.linear_bound_valuation_weight_and_derivation_bounds (k := 6) (le_refl a') (by norm_num) l_pos; omega)
  have hrows := valuation_weight_and_derivation_bounds.linear_indep_derivations_extended hR h_jacobian_comp h_dual_derivations hC f v u I y hX valuation_compat h_valuation_compat_2 valuation_compat_expansion h_pos_zero_two.1 b_witness_2 hb hr hna
    det_ratio_eq hy h_yh
  obtain ⟨N, τ, existence_n_tau⟩ := h_reg_cond ℚ 𝒢 a a' X L r ι (Fin n) β f y I v u hg2 hsa valuation_compat_state_2 h_pos_zero_two.1 hb (by simpa using hna)
    (fun k => ⟨(hy k).1, _, rfl⟩) (fun k => ⟨_, rfl⟩) (fun i k => (hy k).2 i) det_ratio_eq hrows h_yh
  dsimp only at existence_n_tau
  obtain ⟨hτ, h_tau_5, h_prop2, hlifts⟩ := existence_n_tau
  have hM1 : 1 ≤ X ^ size (L + threshold_power a' 6) := Nat.one_le_pow _ _ (by omega)
  have h_height_lift := valuation_weight_and_derivation_bounds.height_lift_bound (𝒢.z.val ∘ f)
    (𝒢.z.val ∘ fun l => MvPolynomial.aeval y (τ l)) (𝒢.row_at_label v f) (𝒢.row_at_label u f)
    (𝒢.row_at_label u fun l => MvPolynomial.aeval y (τ l)) (2 * J / k) (valuation_weight_and_derivation_bounds.prime_power_rational_value a' (X ^ size (L + threshold_power a' 6)))
    (valuation_weight_and_derivation_bounds.weight_nonzero_valuation_weight_and_derivation_bounds a' _ hM1) (valuation_weight_and_derivation_bounds.weight_minus_one_finite_support a' _)
    (fun w c hc => valuation_weight_and_derivation_bounds.germ_deriv_existence hP hB hM1 f _ v u (fun l => (h_pos_zero_two.1.2 l).2)
      (fun l => (h_tau_5.2 l).2) hlifts w c hc) cl_plus_aj_bound
  have hJ1 : 1 ≤ J := by
    refine valuation_weight_and_derivation_bounds.J_at_least_one_valuation_weight_and_derivation_bounds hX ?_ h_result_14.1
    have : 2 ≤ 2 ^ size (threshold_power a' 11 * L) :=
      Nat.le_self_pow (by have := recurrence_cost_and_monotonicity.floor_exp_lower_bound (threshold_power a' 11 * L); omega) 2
    exact_mod_cast this
  have h_log_height_sum : ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ a' * J := by
    have hyA : ∀ k, y k ∈ 𝒢.z.A := fun k => (hy k).1.1
    have house_one_le_one_house_function_and_theta_polynomials : ∀ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ 3 * (tower_exponent_bound_height_bound_roth_theorem r a : ℝ) ^ 2 * J := by
      intro l
      rw [(valuation_weight_and_derivation_bounds.valuation_commutes_with_aeval_algebraic_independence_derivations_2 𝒢.z y hyA (τ l)).2]
      exact valuation_weight_and_derivation_bounds.h_le_three_g_sq_J (valuation_weight_and_derivation_bounds.log_height_one_of_mv_poly_eval (hτ l) _) hyh (by exact_mod_cast h_sum_le_tower)
        (by exact_mod_cast (by omega : 1 ≤ tower_exponent_bound_height_bound_roth_theorem r a)) hJ1
    calc ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l)))
        ≤ ∑ _l : Fin N, 3 * (tower_exponent_bound_height_bound_roth_theorem r a : ℝ) ^ 2 * J := Finset.sum_le_sum fun l _ => house_one_le_one_house_function_and_theta_polynomials l
      _ = N * (3 * (tower_exponent_bound_height_bound_roth_theorem r a : ℝ) ^ 2 * J) := by simp
      _ ≤ a' * J := valuation_weight_and_derivation_bounds.nat_sub_mul_inequality (by exact_mod_cast (by simpa using h_tau_5.1 : N ≤ 2 * tower_exponent_bound_height_bound_roth_theorem r a))
          (by exact_mod_cast h_exponent_ge_six) (by exact_mod_cast quadratic_form_bound_by_rank) (by linarith only [hJ1])
  have hgate := h_quadratic_bound_4 𝒢 a' X (L + threshold_power a' 1) J (Fin N) (Fin r) β (fun l => MvPolynomial.aeval y (τ l)) v u
    (by omega) ((h_result_14.2 a' (L + threshold_power a' 1) _ h_g_le_a (by omega) (by omega)).1 (valuation_weight_and_derivation_bounds.f_a9_times_L_plus_f_a1_le_f_a11_times_L l_pos))
    ⟨recurrence_cost_and_monotonicity.finite_set_monotone (by omega) h2g le_rfl le_rfl h_tau_5, h_log_height_sum⟩
    ⟨recurrence_cost_and_monotonicity.germ_deriv_approx_monotone (by omega) le_rfl (by omega) hb.1, hb.2⟩
    (fun i l => valuation_weight_and_derivation_bounds.derivation_aeval_zero (v i) y (fun k => (hy k).2 i) (τ l)) h_prop2
  apply hgate
  refine valuation_weight_and_derivation_bounds.germ_bound_monotone_decreasing ?_ h_height_lift
  have h_sq_bound_2 := valuation_weight_and_derivation_bounds.a_prime_sq_bound_by_J (a' := a') (J := J) (lx := Real.log X) (subtype_s_mem_T := size (L + threshold_power a' 6))
    (T := ((2 ^ size (threshold_power a' 11 * L) : ℕ) : ℝ)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
    (by exact_mod_cast h_a_ge_one) (by exact_mod_cast valuation_weight_and_derivation_bounds.sum_of_counting_terms_bound h_a_ge_one h_le) h_result_14.1
  have h_log_nonneg_4 : Real.log ((X ^ size (L + threshold_power a' 6) : ℕ) : ℝ) = size (L + threshold_power a' 6) * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [← h_log_nonneg_4] at h_sq_bound_2
  have hB0 := valuation_weight_and_derivation_bounds.nonneg_log_expression hM1 a'
  exact valuation_weight_and_derivation_bounds.J_over_a_prime_le_bound (by exact_mod_cast hk) (by exact_mod_cast hka.trans h_le_trans) (Nat.cast_nonneg _)
    (by exact_mod_cast hβ) (valuation_weight_and_derivation_bounds.sum_log_weight_lower_bound a' _ hM1) hB0 h_sq_bound_2

end bounded_height_framework.V.height_bound_roth_theorem

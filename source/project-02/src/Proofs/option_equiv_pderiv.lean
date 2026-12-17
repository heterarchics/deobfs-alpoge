import Proofs.roth_theorem_height

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial NumberField Module Height bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds
open Fintype (card)

namespace option_polynomial_equiv_lemmas

theorem option_equiv_eval_const {σ F : Type} [CommRing F] (w : σ → F) (t : F) (Q : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ Q).eval₂ (aeval w).toRingHom t = aeval (fun o => o.elim t w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp

theorem option_equiv_pderiv_none {σ : Type} (Q : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none Q) = Polynomial.derivative (optionEquivLeft ℤ σ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C n => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rcases o with _ | s
    · simp [Derivation.leibniz, hp, optionEquivLeft_X_none, Polynomial.derivative_mul] <;> ring
    · simp [Derivation.leibniz, hp, optionEquivLeft_X_some, Polynomial.derivative_mul, pderiv_X] <;> ring

theorem pderiv_none_vanishing {σ F : Type} [CommRing F] {w : σ → F} {t : F} {Q : MvPolynomial (Option σ) ℤ}
    (h : ∀ k, aeval w ((optionEquivLeft ℤ σ Q).coeff k) = 0) : aeval (fun o => o.elim t w) (pderiv none Q) = 0 := by
  rw [← option_equiv_eval_const, option_equiv_pderiv_none, ← Polynomial.eval_map, ← Polynomial.derivative_map]
  have h0 : (optionEquivLeft ℤ σ Q).map (aeval w).toRingHom = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact h k
  rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero]

theorem option_elim_injective_option_polynomial_equiv_lemmas {σ ν : Type} (l : ν) :
    Function.Injective (fun o : Option σ => o.elim (Sum.inr l) Sum.inl : Option σ → σ ⊕ ν) := by
  intro o o' h
  rcases o with _ | s <;> rcases o' with _ | s' <;> simp_all

theorem pderiv_inr_vanishes {σ ν : Type} (R : ν → MvPolynomial (Option σ) ℤ) {i j : ν} (h : i ≠ j) :
    pderiv (Sum.inr j) (rename_option_to_sum R i) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars ?_
  intro hj
  unfold rename_option_to_sum at hj
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ (R i) hj)
  rcases o with _ | s
  · simp at ho; exact h ho
  · simp at ho

theorem option_elim_compose_option_polynomial_equiv_lemmas {σ F : Type} {r : ℕ} (x : σ ⊕ Fin r → F) (l : Fin r) :
    x ∘ (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) = fun o => o.elim (x (.inr l)) (x ∘ Sum.inl) := by
  funext o
  rcases o with _ | s <;> rfl

section Point
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {r : ℕ} {R : Fin r → MvPolynomial (Option σ) ℤ}
  {x : σ ⊕ Fin r → F} {V : σ → σ ⊕ Fin r → F}

theorem option_equiv_eval_vanishes (htan : trivial_square_zero_spec (rename_option_to_sum R) x V) (l : Fin r) :
    (optionEquivLeft ℤ σ (R l)).eval₂ (aeval (x ∘ Sum.inl)).toRingHom (x (.inr l)) = 0 := by
  rw [option_equiv_eval_const, ← option_elim_compose_option_polynomial_equiv_lemmas, ← aeval_rename]
  exact htan.1 l

theorem not_div_X0_implies_nonzero_coeff0 (htan : trivial_square_zero_spec (rename_option_to_sum R) x V) (l : Fin r) :
    ∃ k, aeval (x ∘ Sum.inl) ((optionEquivLeft ℤ σ (R l)).coeff k) ≠ 0 := by
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  apply htan.2.1
  refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
  rw [Matrix.of_apply]
  by_cases hj : l = j
  · subst hj
    rw [show pderiv (Sum.inr l) (rename_option_to_sum R l) =
        rename (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) (pderiv none (R l)) from
        pderiv_rename (option_elim_injective_option_polynomial_equiv_lemmas l) none (R l), aeval_rename, option_elim_compose_option_polynomial_equiv_lemmas]
    exact pderiv_none_vanishing cubic_diophantine_bound_for_helper_fn
  · rw [pderiv_inr_vanishes R hj, map_zero]

end Point

theorem degree_bound_monotone_option_polynomial_equiv_lemmas (h_alg_indep_basis : polynomial_l1_norm_height) {σ : Type} {r g g' : ℕ} {R : Fin r → MvPolynomial (Option σ) ℤ}
    (hg : g ≤ g') (h : ∀ l, bounded_height_number_field_structure g (R l)) (l : Fin r) : bounded_height_number_field_structure g' (rename_option_to_sum R l) := by
  obtain ⟨hmono, -⟩ := h_alg_indep_basis (Option σ) (σ ⊕ Fin r) g g' (R l) 0
  obtain ⟨-, -, -, -, -, -, -, -, -, h_aeval_eq_20, -⟩ := h_alg_indep_basis (Option σ) (σ ⊕ Fin r) g' g' (R l) 0
  exact h_aeval_eq_20 (hmono hg (h l)) _

theorem degree_bound_transfer_option_polynomial_equiv_lemmas (h_alg_indep_basis : polynomial_l1_norm_height) {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ} (h : bounded_height_number_field_structure g P) :
    bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, pow_k_eq_16, -⟩ := h_alg_indep_basis σ σ g g 0 0
  exact pow_k_eq_16 P h

theorem sum_log_terms_bounded {a β E N K1 K2 d r : ℕ} (hE : 1 ≤ E) (h_k_exists : E ^ 2 + 2 * E + 3 ≤ 11 ^ 161)
    (hN : N ≤ 2 ^ ((a + β + 2) * a)) (hK1 : K1 ≤ 2 ^ (((a + β + 2) * E + 1) * E))
    (hK2 : 1 + r * K2 ≤ 2 ^ (β + (a + β + 2) * E + 1)) (hd : d ≤ 2 ^ a) :
    N * K1 * (1 + r * K2) * d ≤ exponential_bound_height_bound_roth_theorem a β := by
  have h1 : (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a ≤
      (β + 1) * ((a + 2) * (a + E ^ 2 + E) + E + 1 + a) := by
    calc _ ≤ (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a +
          ((a * β + β) * (a + E ^ 2 + E) + β * (E + a)) := Nat.le_add_right _ _
      _ = _ := by ring
  have h_abs_bound_2 : a + E ^ 2 + E ≤ (a + 11) * (E ^ 2 + E + 1) := by
    calc _ ≤ (a + E ^ 2 + E) + (a * E ^ 2 + a * E + 10 * E ^ 2 + 10 * E + 11) := Nat.le_add_right _ _
      _ = _ := by ring
  have h2b : E + 1 + a ≤ (a + 11) ^ 2 * (E + 2) := by
    calc _ ≤ (E + 1 + a) + (a ^ 2 * E + 2 * a ^ 2 + 22 * a * E + 43 * a + 120 * E + 241) := Nat.le_add_right _ _
      _ = _ := by ring
  have h2 : (a + 2) * (a + E ^ 2 + E) + E + 1 + a ≤ (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) := by
    have c_lt_two_pow : (a + 2) * (a + E ^ 2 + E) ≤ (a + 11) * ((a + 11) * (E ^ 2 + E + 1)) :=
      Nat.mul_le_mul (by omega) h_abs_bound_2
    calc _ ≤ (a + 11) * ((a + 11) * (E ^ 2 + E + 1)) + (a + 11) ^ 2 * (E + 2) := by
          linarith [c_lt_two_pow, h2b]
      _ = _ := by ring
  have h3 : (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) ≤ (a + 11) ^ 163 := by
    calc (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) ≤ (a + 11) ^ 2 * 11 ^ 161 := Nat.mul_le_mul_left _ h_k_exists
      _ ≤ (a + 11) ^ 2 * (a + 11) ^ 161 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a + 11) ^ 163 := by rw [← pow_add]
  have exp_nilpotent_intertiner : (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a ≤
      (a + 11) ^ 163 * (β + 1) :=
    h1.trans ((Nat.mul_le_mul_left _ (h2.trans h3)).trans (mul_comm _ _).le)
  unfold exponential_bound_height_bound_roth_theorem
  calc N * K1 * (1 + r * K2) * d ≤ 2 ^ ((a + β + 2) * a) * 2 ^ (((a + β + 2) * E + 1) * E) *
        2 ^ (β + (a + β + 2) * E + 1) * 2 ^ a := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hN hK1) hK2) hd
    _ = 2 ^ ((a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ((a + 11) ^ 163 * (β + 1)) := Nat.pow_le_pow_right two_pos exp_nilpotent_intertiner

end option_polynomial_equiv_lemmas

open option_polynomial_equiv_lemmas in
theorem alias_of_main_bound : option_polynomial_equiv_lemmas := by
  intro h_norm_bound_4 h_alg_indep_basis formally_smooth_4 hQ h_w_exists_3 hR F σ _ _ _ _ a β r R x V hP alpha_mul_w_zero place_log_bound _ _
  obtain ⟨hda, hr, hRb, -, htan⟩ := hP
  have reduce_polynomial_identity_to_S : matrix_reduction_step 0 (tower_growth_function_number_field_approximation_and_witt_vectors 0) (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] := ⟨(h_norm_bound_4 0).1, fun _ => le_rfl⟩
  have h_tower_growth_bound : ∀ b, (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] b ≤ (b + 2) ^ (11 ^ 18) := fun b => by
    have := (h_norm_bound_4 0).2.1 9 b
    rwa [zero_add, zero_add, show 2 * 9 = 18 from rfl] at this
  have h_height_bound_16 := hQ _ _ _ reduce_polynomial_identity_to_S
  have a_mem_q := h_w_exists_3 _ _ _ reduce_polynomial_identity_to_S
  have h_poly_identity := hR _ _ _ reduce_polynomial_identity_to_S
  obtain ⟨E, fourier_parity, h_k_exists, approx_comap_prop⟩ : ∃ E, 1 ≤ E ∧ E ^ 2 + 2 * E + 3 ≤ 11 ^ 161 ∧ ∀ b, (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] b ≤ (b + 2) ^ E :=
    ⟨11 ^ 18, Nat.one_le_pow _ _ (by norm_num), by norm_num, h_tower_growth_bound⟩
  generalize (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] = G at h_height_bound_16 a_mem_q h_poly_identity approx_comap_prop
  obtain ⟨d, hd⟩ : ∃ d, finrank ℚ F = d := ⟨_, rfl⟩
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  rw [hd] at hda
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have finrank_pos_3 : (0 : ℝ) < d := by linarith
  have h_det_ne_zero_17 : (d : ℝ) ≠ 0 := finrank_pos_3.ne'
  have h_approx_bound_16 : ∀ y : F, ht y = logHeight₁ y / d := fun y => by rw [← hd]; unfold ht; rfl
  obtain ⟨S, hS⟩ : ∃ S, ∑ s, logHeight₁ (x (Sum.inl s)) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  obtain ⟨T, hT⟩ : ∃ T, ∑ l, logHeight₁ (x l) = T := ⟨_, rfl⟩
  have e : ∀ (K U : ℝ), K * (1 + U / d) * d = K * (d + U) := fun K U => by
    rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ h_det_ne_zero_17]
  have bounded_integral_power_and_root : ∀ j, logHeight₁ (x (.inr j)) ≤ (G (2 ^ β) : ℝ) * d * (1 + S) := by
    intro j
    have h := h_poly_identity (2 ^ β) F σ (x ∘ Sum.inl) (x (.inr j)) (optionEquivLeft ℤ σ (R j))
      (degree_bound_transfer_option_polynomial_equiv_lemmas h_alg_indep_basis (hRb j)) (not_div_X0_implies_nonzero_coeff0 htan j) (option_equiv_eval_vanishes htan j)
    simp only [h_approx_bound_16, Function.comp_apply] at h
    rw [← Finset.sum_div, hS, div_le_iff₀ finrank_pos_3, e] at h
    have h_min_spec : (0 : ℝ) ≤ G (2 ^ β) := Nat.cast_nonneg _
    nlinarith [mul_nonneg (mul_nonneg h_min_spec hS0) (sub_nonneg.2 hdR)]
  have h_t_upper_bound : T ≤ S + r * ((G (2 ^ β) : ℝ) * d * (1 + S)) := by
    have h2 : ∑ j : Fin r, logHeight₁ (x (.inr j)) ≤ r * ((G (2 ^ β) : ℝ) * d * (1 + S)) := by
      calc _ ≤ ∑ _j : Fin r, ((G (2 ^ β) : ℝ) * d * (1 + S)) := Finset.sum_le_sum fun j _ => bounded_integral_power_and_root j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hT, Fintype.sum_sum_type, hS]
    linarith
  have hg : card σ + r ≤ a + 2 ^ β := by omega
  have h_circuit_bound := a_mem_q (a + 2 ^ β) σ (Fin r) F (rename_option_to_sum R) x V
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact hg) (degree_bound_monotone_option_polynomial_equiv_lemmas h_alg_indep_basis (Nat.le_add_left _ _) hRb) htan
  have det_ratio_eq : ∀ I : σ → σ ⊕ Fin r, logHeight₁ (cauchy_determinant x V I) ≤
      (G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S)) := by
    intro I
    have h := h_height_bound_16 (G (a + 2 ^ β)) F (σ ⊕ Fin r) x (cauchy_determinant x V I) (h_circuit_bound.2.2 I)
    simp only [h_approx_bound_16] at h
    rw [← Finset.sum_div, hT, div_le_iff₀ finrank_pos_3, e] at h
    have hK : (0 : ℝ) ≤ G (G (a + 2 ^ β)) := Nat.cast_nonneg _
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have h_min_spec : (0 : ℝ) ≤ G (2 ^ β) := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hdR hS0, mul_nonneg (mul_nonneg hr0 h_min_spec) (mul_nonneg finrank_pos_3.le (by linarith : (0:ℝ) ≤ 1 + S))]
  have hsum : height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x V) (fun I s => x (I s)) alpha_mul_w_zero place_log_bound ≤
      (((card σ + r) ^ card σ : ℕ) : ℝ) * ((G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S))) := by
    calc _ ≤ ∑ I : σ → σ ⊕ Fin r, logHeight₁ (cauchy_determinant x V I) := formally_smooth_4 F (σ → σ ⊕ Fin r) σ _ _ alpha_mul_w_zero place_log_bound
      _ ≤ ∑ _I : σ → σ ⊕ Fin r, (G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S)) :=
          Finset.sum_le_sum fun I _ => det_ratio_eq I
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
  have hpa : a < 2 ^ a := Nat.lt_two_pow_self
  have hq : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have hm : 2 ^ (a + β + 2) = 2 ^ a * 2 ^ β * 4 := by rw [pow_add, pow_add]; norm_num
  have hg2 : a + 2 ^ β + 2 ≤ 2 ^ (a + β + 2) := by rw [hm]; nlinarith
  have tau_eval_bound : 1 ≤ (a + β + 2) * E := by nlinarith
  have h_thousand_le : G (a + 2 ^ β) ≤ 2 ^ ((a + β + 2) * E) :=
    (approx_comap_prop _).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hg2 E)
  have h_two_pow_bound : 2 ≤ 2 ^ ((a + β + 2) * E) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) tau_eval_bound
  have hK1 : G (G (a + 2 ^ β)) ≤ 2 ^ (((a + β + 2) * E + 1) * E) := by
    refine (approx_comap_prop _).trans ?_
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ E
    rw [pow_succ]
    omega
  have hK2 : 1 + r * G (2 ^ β) ≤ 2 ^ (β + (a + β + 2) * E + 1) := by
    have h1 : G (2 ^ β) ≤ 2 ^ ((a + β + 2) * E) :=
      (approx_comap_prop _).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) E)
    have h2 : r * G (2 ^ β) ≤ 2 ^ β * 2 ^ ((a + β + 2) * E) := Nat.mul_le_mul hr h1
    have h3 : 1 ≤ 2 ^ β * 2 ^ ((a + β + 2) * E) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [pow_succ, pow_add]
    generalize r * G (2 ^ β) = u at h2 ⊢
    generalize 2 ^ β * 2 ^ ((a + β + 2) * E) = v at h2 h3 ⊢
    omega
  have hN : (card σ + r) ^ card σ ≤ 2 ^ ((a + β + 2) * a) := by
    rw [pow_mul]
    calc (card σ + r) ^ card σ ≤ (2 ^ (a + β + 2)) ^ card σ := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 ^ (a + β + 2)) ^ a := Nat.pow_le_pow_right (by positivity) (by omega)
  have h_moller_cond : d ≤ 2 ^ a := by omega
  have hC := sum_log_terms_bounded fourier_parity h_k_exists hN hK1 hK2 h_moller_cond
  have cone_element_from_finset : (((card σ + r) ^ card σ * G (G (a + 2 ^ β)) * (1 + r * G (2 ^ β)) * d : ℕ) : ℝ) ≤
      (exponential_bound_height_bound_roth_theorem a β : ℝ) := by exact_mod_cast hC
  have nonvanishing_log_representation : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := Int.cast_le.mpr h1
    simpa using h2)
  rw [hS]
  calc height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x V) (fun I s => x (I s)) alpha_mul_w_zero place_log_bound ≤ _ := hsum
    _ = (((card σ + r) ^ card σ * G (G (a + 2 ^ β)) * (1 + r * G (2 ^ β)) * d : ℕ) : ℝ) * (1 + S) := by
        push_cast; ring
    _ ≤ (exponential_bound_height_bound_roth_theorem a β : ℝ) * (1 + S) := mul_le_mul_of_nonneg_right cone_element_from_finset (by linarith)
    _ ≤ Real.log |(discr F : ℝ)| + (exponential_bound_height_bound_roth_theorem a β : ℝ) * (1 + S) := by linarith

end bounded_height_framework.V.height_bound_roth_theorem

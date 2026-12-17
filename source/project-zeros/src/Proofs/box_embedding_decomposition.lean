module

public import Proofs.zeta_approximation_sieve
public import Proofs.rational_approximation_bound
public import Proofs.entropy_density_lifting_bounds
import Proofs.modular_reduction_balance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem a_measurable {q : σ → ℕ} [∀ α, NeZero (q α)] {X : product_finite_type → Box q} (hX : uniform_random_variable X) (α : σ) :
    uniform_random_variable fun o => X o α := by
  exact ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := fun β o => X o β)).mp hX).1 α

theorem unit_empty_sigma_not_equal (e : root_continuity_and_factorization Unit Empty σ) : ¬ e.is_up (e.lo ()) := by
  rintro ⟨π, h⟩
  simp [root_continuity_and_factorization.up, root_continuity_and_factorization.lo] at h

theorem unit_empty_sigma_exhaustive (e : root_continuity_and_factorization Unit Empty σ) (α : σ) : α = e.up () ∨ α = e.lo () := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨⟨⟩, i⟩ | x
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact x.elim

theorem box_pair_preserves_property (e : root_continuity_and_factorization Unit Empty σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : product_finite_type → Box q}
    (hX : uniform_random_variable X) : uniform_random_variable (shifted_pair (fun o => X o (e.up ())) (fun o => X o (e.lo ()))) := by
  have kernel_nonzero_2 : e.up () ≠ e.lo () := fun h => unit_empty_sigma_not_equal e ⟨(), h⟩
  have hbij : Function.Bijective fun b : Box q => (b (e.up ()), b (e.lo ())) := by
    constructor
    · intro b b' h
      simp only [Prod.mk.injEq] at h
      funext α
      rcases unit_empty_sigma_exhaustive e α with rfl | rfl
      · exact h.1
      · exact h.2
    · rintro ⟨x, y⟩
      refine ⟨Function.update (Function.update (0 : Box q) (e.up ()) x) (e.lo ()) y, ?_⟩
      simp [Function.update_of_ne kernel_nonzero_2]
  exact independent_family_measure.indep_equiv_map hX (Equiv.ofBijective _ hbij)

theorem y_map_decomposition_via_embedding (e : root_continuity_and_factorization Unit Empty σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {sc : sieve_parameter_context}
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (st α)) (s : ℤ) (X : product_finite_type → Box q) :
    (preimage_2 (e.rel_update s) (e.box_translation_preserves_uniform_fiber_cardinality s) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X =
      (J (e.up ())).Y (fun o => e.rel_update s (X o) (e.up ())) ⊞₂ (J (e.lo ())).Y (fun o => X o (e.lo ())) := by
  have hlo : (fun o => e.rel_update s (X o) (e.lo ())) = fun o => X o (e.lo ()) :=
    funext fun o => root_continuity_and_factorization.box_translation_fixes_unconstrained e s (X o) (e.lo ()) (unit_empty_sigma_not_equal e)
  show (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => e.rel_update s (X o)) = _
  rw [binary_tree_evaluation_decomposition e]
  exact congrArg (_ ⊞₂ ·) (congrArg (J (e.lo ())).Y hlo)

theorem existence_approximate_zmod_lifts (e : root_continuity_and_factorization Unit Empty σ) {sc : sieve_parameter_context} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (st α)) {X : product_finite_type → Box q} (hX : uniform_random_variable X)
    {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E₁ E₂ : product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (shifted_pair E₁ E₂) ∧
      probability_x (fun o => E₁ o ≠ slice_by_fixed_q _ (lift_vec_to_O fun o => X o (e.up ())) o) ≤ sc.τ ∧
      probability_x (fun o => E₂ o ≠ slice_by_fixed_q _ (lift_vec_to_O fun o => X o (e.lo ())) o) ≤ sc.τ := by
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have h_find_spec : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
  have commuting_prod_ne_zero : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  have hq : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (q α) ≤ sc.τ := by
    intro α
    have zero_character_bounded_denominator : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_le_iff₀ zero_character_bounded_denominator]
    push_cast
    linarith only [h_find_spec, commuting_prod_ne_zero, (J α).hat]
  obtain ⟨E₁, E₂, hE, h₁, h₂, -⟩ := field_reduction_pair (box_pair_preserves_property e hX) ((P : ℕ) ^ sc.n)
  exact ⟨E₁, E₂, hE, h₁.trans (hq _), h₂.trans (hq _)⟩

theorem thirty_over_T_bound {T : ℝ} (hT : 100 ≤ T) : 30 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_log_abs_norm : Real.log 100 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have h4 : 4 * Real.log 30 ≤ 3 * Real.log 100 := by
    have h1 : Real.log ((30 : ℝ) ^ 4) ≤ Real.log ((100 : ℝ) ^ 3) :=
      Real.log_le_log (by norm_num) (by norm_num)
    simpa [Real.log_pow] using h1
  have h_log_nonneg_30 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have e1 : 30 / T = Real.exp (Real.log 30 - Real.log T) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log valuation_subring_integral]
  have e2 : ((1 / 3 : ℝ)) ^ 5 = 1 / 243 := by norm_num
  rw [e1, Real.rpow_def_of_pos valuation_subring_integral, e2]
  apply Real.exp_le_exp.2
  linarith

theorem at_power {T G t Λ : ℝ} (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (ht : 1 ≤ t) (hΛ : (t * G * T) ^ 1000 ≤ Λ) :
    (G * T ^ 2) ^ 10 ≤ Λ ∧
    (t * ((G + G + 1 / (G * T ^ 2)) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 1) * T) ^ 100 ≤ Λ ∧
    ((t * ((G + G + 1 / (G * T ^ 2)) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 1) * T) ^ 10 +
        (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 2000 * (3 * G) * (2 * (3 * G) / (1 / T))) /
      ((8 * (3 * G) * T ^ 2)⁻¹ * Λ) ≤ 1 / 4 ∧
    T ^ 6 ≤ Λ / 100 := by
  have hG : 100 ≤ G := hT.trans h_ideal_gen_prop
  have valuation_subring_integral : 0 ≤ T := by linarith
  have h_min_spec : 0 ≤ G := by linarith
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  have htT : 1 ≤ t * T := by nlinarith
  have g_le_t : 1 ≤ t * G := by nlinarith
  have scaled_denominator_result : G ≤ t * G * T := by
    calc G = G * 1 := by ring
      _ ≤ G * (t * T) := mul_le_mul_of_nonneg_left htT h_min_spec
      _ = t * G * T := by ring
  have eval_nonzero : T ≤ t * G * T := by
    calc T = T * 1 := by ring
      _ ≤ T * (t * G) := mul_le_mul_of_nonneg_left g_le_t valuation_subring_integral
      _ = t * G * T := by ring
  have h_mul_le_mul_8 : t * T ≤ t * G * T := by
    calc t * T = t * T * 1 := by ring
      _ ≤ t * T * G := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = t * G * T := by ring
  have subordinate_pair : 100 * 100 ≤ G * T := mul_le_mul hG hT (by norm_num) h_min_spec
  have gt_le_mul_gt : G * T ≤ t * G * T := by
    calc G * T = G * T * 1 := by ring
      _ ≤ G * T * t := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = t * G * T := by ring
  have h_gt_bound : G * T ^ 2 ≤ (t * G * T) ^ 2 := by
    have e : G * T ^ 2 = (G * T) * T := by ring
    rw [e, sq]
    exact mul_le_mul gt_le_mul_gt eval_nonzero valuation_subring_integral (by positivity)
  have gt_sq_pos : 0 < G * T ^ 2 := by positivity
  have one_le_gt2 : 1 ≤ G * T ^ 2 := by nlinarith
  have hK : 2000 * (3 * G) * (2 * (3 * G) / (1 / T)) = 36000 * (G * (G * T)) := by
    have log_lower_bound : T ≠ 0 := by positivity
    field_simp
    ring
  have hK1 : G * (G * T) ≤ (t * G * T) ^ 2 := by
    rw [sq]; exact mul_le_mul scaled_denominator_result gt_le_mul_gt (by positivity) (by positivity)
  have hc0 : 0 < 8 * (3 * G) * T ^ 2 := by positivity
  have hcx : 8 * (3 * G) * T ^ 2 ≤ 24 * (t * G * T) ^ 2 := by nlinarith
  have hinv : 1 / (G * T ^ 2) ≤ 1 := by rw [div_le_iff₀ gt_sq_pos]; linarith
  have sigma_zero_result : 0 ≤ 1 / (G * T ^ 2) := by positivity
  have l_pos : 0 ≤ Real.log (G * T ^ 2) := Real.log_nonneg one_le_gt2
  have l_x_prime_eq : Real.log (G * T ^ 2) ≤ (t * G * T) ^ 2 := by
    have := Real.log_le_sub_one_of_pos gt_sq_pos
    linarith
  rw [hK]
  generalize Real.log (G * T ^ 2) = L at l_pos l_x_prime_eq ⊢
  generalize 1 / (G * T ^ 2) = I at hinv sigma_zero_result ⊢
  generalize 8 * (3 * G) * T ^ 2 = c at hc0 hcx ⊢
  generalize t * G * T = x at scaled_denominator_result eval_nonzero h_mul_le_mul_8 gt_le_mul_gt h_gt_bound hK1 hcx l_x_prime_eq hΛ ⊢
  have hx : 10000 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have h_submodule_pow_le : ∀ {a b : ℕ}, a ≤ b → x ^ a ≤ x ^ b := fun h => pow_le_pow_right₀ hx1 h
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_x_le_shift : x ≤ x ^ 4 := by simpa using h_submodule_pow_le (a := 1) (b := 4) (by norm_num)
  have H_product_rule : (10 : ℝ) ^ 4 * (G + G + 1) * L ≤ x * (3 * x) * x ^ 2 :=
    mul_le_mul (mul_le_mul (by linarith [show (10 : ℝ) ^ 4 = 10000 by norm_num]) (by linarith)
      (by positivity) hx0) l_x_prime_eq l_pos (by positivity)
  have hB0 : 0 ≤ G + G + 10 ^ 4 * (G + G + 1) * L := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 4) (by linarith : (0 : ℝ) ≤ G + G + 1)) l_pos
    linarith
  have hb_ne_zero : G + G + 10 ^ 4 * (G + G + 1) * L ≤ 5 * x ^ 4 := by
    have e : x * (3 * x) * x ^ 2 = 3 * x ^ 4 := by ring
    linarith
  generalize G + G + 10 ^ 4 * (G + G + 1) * L = B at hB0 hb_ne_zero ⊢
  have hS0 : 0 ≤ G + G + I + B + 1 := by linarith
  have filtered_set_2 : G + G + I + B + 1 ≤ 9 * x ^ 4 := by linarith
  have omega1_relation : 0 ≤ t * (G + G + I + B + 1) * T := by positivity
  have h_eval_eq_zero : t * (G + G + I + B + 1) * T ≤ x ^ 6 := by
    calc t * (G + G + I + B + 1) * T = (G + G + I + B + 1) * (t * T) := by ring
      _ ≤ (9 * x ^ 4) * x := mul_le_mul filtered_set_2 h_mul_le_mul_8 (by positivity) (by positivity)
      _ = 9 * x ^ 5 := by ring
      _ ≤ x * x ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x ^ 6 := by ring
  generalize t * (G + G + I + B + 1) * T = M at omega1_relation h_eval_eq_zero ⊢
  have hK2 : 36000 * (G * (G * T)) ≤ 4 * x ^ 4 := by
    have hx2 : 10000 ≤ x ^ 2 := by nlinarith
    have e : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ x ^ 2 - 9000)]
  generalize 36000 * (G * (G * T)) = K at hK2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (G * T ^ 2) ^ 10 ≤ (x ^ 2) ^ 10 := pow_le_pow_left₀ gt_sq_pos.le h_gt_bound 10
      _ = x ^ 20 := by ring
      _ ≤ x ^ 1000 := h_submodule_pow_le (by norm_num)
      _ ≤ Λ := hΛ
  · calc M ^ 100 ≤ (x ^ 6) ^ 100 := pow_le_pow_left₀ omega1_relation h_eval_eq_zero 100
      _ = x ^ 600 := by ring
      _ ≤ x ^ 1000 := h_submodule_pow_le (by norm_num)
      _ ≤ Λ := hΛ
  · have m_ge_ten : M ^ 10 ≤ x ^ 60 := by
      calc M ^ 10 ≤ (x ^ 6) ^ 10 := pow_le_pow_left₀ omega1_relation h_eval_eq_zero 10
        _ = x ^ 60 := by ring
    have h_sub_ne_zero : 9 * x ^ 4 ≤ x ^ 60 := by
      calc 9 * x ^ 4 ≤ x * x ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 5 := by ring
        _ ≤ x ^ 60 := h_submodule_pow_le (by norm_num)
    have hN : M ^ 10 + B + K ≤ 2 * x ^ 60 := by linarith
    have key : 4 * (M ^ 10 + B + K) * c ≤ Λ := by
      calc 4 * (M ^ 10 + B + K) * c ≤ 4 * (2 * x ^ 60) * (24 * x ^ 2) :=
            mul_le_mul (by linarith) hcx hc0.le (by positivity)
        _ = 192 * x ^ 62 := by ring
        _ ≤ x * x ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 63 := by ring
        _ ≤ x ^ 1000 := h_submodule_pow_le (by norm_num)
        _ ≤ Λ := hΛ
    rw [div_le_iff₀ (mul_pos (inv_pos.2 hc0) h_norm_nonzero)]
    calc M ^ 10 + B + K = 1 / 4 * (c⁻¹ * (4 * (M ^ 10 + B + K) * c)) := by
          rw [mul_comm (4 * (M ^ 10 + B + K)) c, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc0.ne', one_mul]; ring
      _ ≤ 1 / 4 * (c⁻¹ * Λ) := by gcongr
  · rw [le_div_iff₀ (by norm_num)]
    calc T ^ 6 * 100 ≤ x ^ 6 * x := mul_le_mul (pow_le_pow_left₀ valuation_subring_integral eval_nonzero 6) (by linarith) (by norm_num) (by positivity)
      _ = x ^ 7 := by ring
      _ ≤ x ^ 1000 := h_submodule_pow_le (by norm_num)
      _ ≤ Λ := hΛ

end spectral_character_approximation.canonical_submodule_pair.approximation_bounds

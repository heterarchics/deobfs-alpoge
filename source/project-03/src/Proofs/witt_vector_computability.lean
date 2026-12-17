import Proofs.phase_finite_order
import Proofs.height_bound_multivariable
import Proofs.empty_module_19

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations multivariable_power_series_bounds Height Module

variable {g M : ℕ}

theorem height_inequality_witt_vector_bound {e : ℕ} (he : e ≠ 0) (hL : complexity_bound_b g e ≤ M) (h₄ : 4 ∣ M) :
    relative_height_bound_gaussian_theta_transformations g M (dimension_formula_g g - 1 / e) fun d => iterated_bound_composition g M e * d := by
  have hpos : 0 < complexity_bound_a g := by
    unfold complexity_bound_a def_factorial_power_bound
    positivity
  have hlt : 512 * 4 ^ g * e * triangular_number_plus_one g * g ^ 2 * (g + 1).factorial < M := by
    unfold complexity_bound_b at hL
    omega
  have hM : M ≠ 0 := by omega
  obtain ⟨S, _, X, hA, decay, cubic_growth_dominance, s, n, hX⟩ := existence_of_fibration (g := g) (M := M)
    ((Nat.le_add_right _ _).trans hL) (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h₄))
  rintro Ω sym_implies L L' _ _ _ _ _ i y w ⟨κ, hy⟩ ⟨κ', hw⟩
  obtain ⟨χ, hχ, ne⟩ := exists_character_nonvanishing_mod_M theta_quasi_periodicity_holds theta_nonvanishing_holds hM h₄ sym_implies
  obtain ⟨ξ, hξ, h₀, h₁, h₂⟩ := hX Ω sym_implies
  have hD : 0 < dimension_formula_g g := by
    unfold dimension_formula_g
    omega
  have hle : 4 ^ g ≤ 4 * dimension_formula_g g * (4 ^ g * e) :=
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero he)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have card : Fintype.card (connected_decomposition_group_action (Fin g) 2) + (4 * dimension_formula_g g * (4 ^ g * e) - 4 ^ g) =
      4 * dimension_formula_g g * (4 ^ g * e) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have error_bound_expression_approximation_error_bounds_3_3 : ((4 ^ g * e : ℕ) : ℝ) * (16 * Real.pi * triangular_number_plus_one g * g ^ 2 / M ^ 2) <
      Real.pi / (32 * (g + 1).factorial) := by
    have a : ((512 * 4 ^ g * e * triangular_number_plus_one g * g ^ 2 * (g + 1).factorial : ℕ) : ℝ) < (M : ℝ) ^ 2 := by
      exact_mod_cast hlt.trans_le (Nat.le_self_pow two_ne_zero M)
    have b := mul_lt_mul_of_pos_left a Real.pi_pos
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast at b ⊢
    linarith
  have h := X.height_bound_main_multivariable_power_series_bounds hA (decay χ hχ) cubic_growth_dominance error_bound_expression_approximation_error_bounds_3_3 card L' i _ 1 (w ^ 4) s ξ hξ κ 1 (n * κ' ^ 4) (h₀.trans hy)
    (h₁.trans (funext fun _ => by simp)) (h₂.trans (funext fun f => by simp [hw, mul_pow, mul_assoc])) fun c => by
      rw [h₀, twisted_eval_symmetric_case sym_implies.1]
      exact mul_ne_zero (Complex.exp_ne_zero _) (ne c)
  have m : (0 : ℝ) < finrank L L' := Nat.cast_pos.2 finrank_pos
  have d : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have f : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by rw [← finrank_mul_finrank ℚ L L', Nat.cast_mul]
  have k : logHeight (algebraMap L L' ∘ y) = finrank L L' * logHeight y := by
    have := number_field_discriminant_height_bounds.entropy_height_bounds.log_height_ratio_invariant (algebraMap L L') y
    rw [f, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  rw [logHeight_pow, k, f, Nat.cast_sub hle] at h
  beta_reduce
  rw [normalized_log_height_gaussian_theta_transformations_3, div_add' _ _ _ m.ne', le_div_iff₀ m, iterated_bound_composition]
  generalize auxiliary_height_coefficient (exponential_bound_multivariable_power_series_bounds (tower_bound_b g M) (4 * dimension_formula_g g) 0 (4 ^ g * e)) = c at h ⊢
  push_cast at h
  have e₁ : (1 : ℝ) ≤ e := Nat.one_le_cast.2 (Nat.pos_of_ne_zero he)
  have e₂ : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  generalize (4 : ℝ) ^ g = E at h e₂
  have p := mul_nonneg (zero_le_one.trans e₂) (mul_nonneg m.le (logHeight_nonneg y))
  have q : (1 : ℝ) ≤ 4 * (E * e) := by nlinarith
  have r := le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (mul_pos d m).le) q
  have u : (e : ℝ) * (1 / e) = 1 := mul_one_div_cancel (by positivity)
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le q)
  have v : 4 * (E * e) * ((dimension_formula_g g - 1 / e) * logHeight y * finrank L L') =
      (4 * dimension_formula_g g * (E * e) - 4 * E * (e * (1 / e))) * (finrank L L' * logHeight y) := by ring
  rw [v, u]
  linarith

private theorem matrix_factorization_computability : Computable triangular_number_plus_one := by
  unfold triangular_number_plus_one
  fun_prop

theorem is_computable_matrix_quadratic_forms_2 : Computable₂ complexity_bound_b := by
  have h : ∀ g e R : ℕ × ℕ → ℕ, Computable g → Computable e → Computable R → (∀ p, triangular_number_plus_one (g p) = R p) →
      Computable fun p => complexity_bound_b (g p) (e p) := fun g e R _ _ _ hR => by
    simp only [complexity_bound_b, complexity_bound_a, def_factorial_power_bound, hR]
    repeat' with_reducible first
      | assumption | exact number_field_discriminant_height_bounds.computable_function_closure_3.const _ | apply number_field_discriminant_height_bounds.computable_function_closure_3.add | apply number_field_discriminant_height_bounds.computable_function_closure_3.mul | apply number_field_discriminant_height_bounds.computable_function_closure_3.pow | apply number_field_discriminant_height_bounds.computable_function_closure_3.computable_factorial_computable_function_closure_5
  exact h _ _ _ .fst .snd (matrix_factorization_computability.comp .fst) fun _ => rfl

theorem is_computable_matrix_quadratic_forms_3 : Computable fun x : ℕ × ℕ × ℕ => iterated_bound_composition x.1 x.2.1 x.2.2 := by
  have h₁ : ∀ g M R : ℕ × ℕ × ℕ → ℕ, Computable g → Computable M → Computable R → (∀ p, triangular_number_plus_one (g p) = R p) →
      Computable fun p => tower_bound_b (g p) (M p) := fun g M R _ _ _ hR => by
    simp only [tower_bound_b, hR]
    repeat' with_reducible first
      | assumption | exact number_field_discriminant_height_bounds.computable_function_closure_3.const _ | apply number_field_discriminant_height_bounds.computable_function_closure_3.add | apply number_field_discriminant_height_bounds.computable_function_closure_3.mul | apply number_field_discriminant_height_bounds.computable_function_closure_3.pow | apply number_field_discriminant_height_bounds.computable_function_closure_3.computable_factorial_computable_function_closure_5
  have h₂ : ∀ A k g e : ℕ × ℕ × ℕ → ℕ, Computable A → Computable k → Computable g → Computable e →
      Computable fun p => exponential_bound_multivariable_power_series_bounds (A p) (4 * k p) 0 (4 ^ g p * e p) := fun A k g e _ _ _ _ => by
    unfold exponential_bound_multivariable_power_series_bounds
    repeat' with_reducible first
      | assumption | exact number_field_discriminant_height_bounds.computable_function_closure_3.const _ | apply number_field_discriminant_height_bounds.computable_function_closure_3.add | apply number_field_discriminant_height_bounds.computable_function_closure_3.mul | apply number_field_discriminant_height_bounds.computable_function_closure_3.pow
  have h₃ : Computable dimension_formula_g := by
    unfold dimension_formula_g
    fun_prop
  have h₄ := h₂ _ _ _ _
    (h₁ _ _ _ .fst (Computable.fst.comp .snd) (matrix_factorization_computability.comp .fst) fun _ => rfl) (h₃.comp .fst) .fst
    (Computable.snd.comp .snd)
  exact (computability_instance.comp h₄).of_eq fun _ => rfl

end matrix_quadratic_forms

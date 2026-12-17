import Proofs.height_integer_relations
import Proofs.gauss_sum_quadratic_forms

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix vanishing_ideal_cone_geometry

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem ex_rational_finite_order (q : ℚ) : IsOfFinOrder (ex q) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨2 * q.den, by positivity, by
    rw [← zpow_natCast, ← ex_mul_pow, ← complex_exp_two_mul_integer q.num, ← Rat.cast_intCast (α := ℂ) q.num, ← Rat.den_mul_eq_num]
    push_cast
    rw [mul_assoc]⟩

theorem ex_symplectic_rational_finite_order {a b : V (Fin g)} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsOfFinOrder (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := sym_of_embed_pair_formula l l'
  rw [← h₂, ← h₄, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have ring_int_embedding : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert ex_rational_finite_order (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem theta_constant_factorization (h : symmetric_positive_definite_imaginary Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) :
    ∃ (u : ℂ) (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M), IsOfFinOrder u ∧ sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic Ω) (main_result_degree_four M l) = u * evaluate_quadratic_form M Ω r := by
  obtain ⟨n, r, e⟩ := gaussian_sum_decomposition_matrix_quadratic_forms_3 h M₀ hM l b
  refine ⟨_, r, ?_, (theta_shift_identity_matrix_quadratic_forms_2 h _ b).symm.trans e⟩
  rw [← ex_mul_pow]
  simpa using ex_rational_finite_order (n * (1 / M ^ (2 : ℕ)))

theorem eight_expansion (h : symmetric_positive_definite_imaginary Ω) (c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8) :
    evaluate_quadratic_form 8 Ω c = ex (-(∑ i, (c.1 i * c.2 i : ℕ)) / 64 : ℚ) * theta_series_with_characteristic Ω c := by
  have e := theta_shift_identity_matrix_quadratic_forms_2 h 0 c
  simp only [sqrt_eight_lambda_eta, sym_zero_right, zero_add, Complex.ofReal_zero, mul_zero, ex_zero, one_mul, evaluation_2, extend_derivations_to_adjoin, of_apply] at e
  simp only [evaluate_quadratic_form, ← e, cons_derivations, ex, Option.elim, one_mul, ← tsum_mul_left, theta_series_with_characteristic]
  refine tsum_congr fun l => ?_
  rw [← Complex.exp_add, ← mul_add]
  congr 2
  simp only [scaled_y0, dotProduct_add]
  push_cast
  rw [add_left_comm]
  congr 1
  simp only [dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [cast_to_complex]; push_cast; ring

theorem fourth_power_sum_decomposition (h : symmetric_positive_definite_imaginary Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    ∃ (u : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → ℂ) (s : _ → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (t : _ → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8), (∀ d, IsOfFinOrder (u d)) ∧
      (2 ^ g : ℕ) * evaluate_quadratic_form M Ω r ^ 4 = ∑ d, u d * (evaluate_quadratic_form M Ω (s d) * theta_series_with_characteristic Ω (t d) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → ℚ, ∀ a : Fin 4 → pair_of_rational_vectors (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, relation_data_fast_growing_bounds_algebraic Ω (replace_form (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + cross_term_matrix (project_to_tail b) (∑ j, a j) : ℚ) * ∏ i, relation_data_fast_growing_bounds_algebraic Ω (replace_form (a i + project_to_tail b)) := (linear_form_preservation h two_ne_zero).differentiable_division_holds
  have e := hc ![project_to_tail r + project_to_tail r, 0, 0, 0]
  have pair_of_fin2 : ((2 : ℕ) : ℚ)⁻¹ • (project_to_tail r + project_to_tail r) = project_to_tail r := by
    rw [← two_smul ℚ, Nat.cast_ofNat, inv_smul_smul₀ two_ne_zero]
  have even : relation_data_fast_growing_bounds_algebraic Ω (replace_form (-project_to_tail r)) = relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail r)) := (linear_form_preservation h two_ne_zero).even _
  have real {m : ℕ} (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) m) : replace_form (project_to_tail b) = scaled_y0 b := by ext <;> simp [replace_form, project_to_tail, scaled_y0]
  have sum (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : replace_form (project_to_tail r + project_to_tail r + project_to_tail b) = main_result_degree_four M (up r + up r) + scaled_y0 b := by
    rw [main_result_degree_four, isogeny_addition_formula, smul_add, ← eq_scaled_up]
    ext <;> simp [replace_form, project_to_tail, scaled_y0]
  have zero : main_result_degree_four (ν := Fin g) 8 0 = 0 := by rw [main_result_degree_four, zero_eq_zero_theta_exponential_symmetry, smul_zero]
  choose u s hu k using theta_constant_factorization h M₀ hM (up r + up r)
  choose u' t hu' k' using theta_constant_factorization h (M := 8) (by decide) (by decide) 0
  simp only [zero, sqrt_eight_lambda_eta, sym_zero_right, zero_add, Complex.ofReal_zero, mul_zero, ex_zero, one_mul,
    eight_expansion h] at k'
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, pair_of_fin2, add_sub_cancel_right, zero_sub, even,
    zero_add, real, sum, k', Fintype.card_fin] at e
  refine ⟨_, s, t, fun d => ((ex_rational_finite_order (c d + cross_term_matrix (project_to_tail d) (project_to_tail r + project_to_tail r))).mul ((ex_symplectic_rational_finite_order (is_rat_theta_exponential_symmetry_3 d)
    (b := main_result_degree_four M (up r + up r)) ⟨M, _, M₀, smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀) _⟩ (-1)).mul (hu d))).mul
      (((hu' d).mul (ex_rational_finite_order (-(∑ i, ((t d).1 i * (t d).2 i : ℕ)) / 64))).pow (n := 3)), ?_⟩
  rw [evaluate_quadratic_form, Nat.cast_pow]
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  have : relation_data_fast_growing_bounds_algebraic Ω (main_result_degree_four M (up r + up r) + scaled_y0 d) =
      ex ((-1 : ℤ) * sym (scaled_y0 d) (main_result_degree_four M (up r + up r))) * (u d * evaluate_quadratic_form M Ω (s d)) := by
    rw [← k, sqrt_eight_lambda_eta, ← mul_assoc, ← ex_additive_law]
    simp [ex_zero]
  rw [this]
  ring

end matrix_quadratic_forms_2

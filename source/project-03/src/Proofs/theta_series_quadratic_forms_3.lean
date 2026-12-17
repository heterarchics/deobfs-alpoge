import Proofs.theta_series_isogeny
import Proofs.theta_series_derivative

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrix_vector_pair g}

private theorem theta_series_uniform_bound (h : (Ω.map im).PosDef) (b : V (Fin g)) (m : List (Fin g)) (ρ : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ z : Fin g → ℂ, ‖z‖ ≤ ρ → ∀ l,
      ‖(m.map (prepend_relation b l)).prod * (ex (2 * (prepend_relation b l ⬝ᵥ z)) * term W b l)‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨ε, hε, K, hK⟩ := theta_term_decay_bound h b (m.length + Real.pi * (2 * ρ))
  obtain ⟨K', hK'⟩ := product_of_shifted_vectors_bound b m
  refine ⟨ε, hε, |K'| * Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * K, fun W hW z hz l => ?_⟩
  have h1 : ‖prepend_relation b l ⬝ᵥ z‖ ≤ ρ * ∑ i, (|b.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, add_comm]
    exact mul_le_mul ((norm_le_pi_norm z i).trans hz) ((norm_add_le _ _).trans (by simp)) (norm_nonneg _)
      ((norm_nonneg z).trans hz)
  have h2 : ‖ex (2 * (prepend_relation b l ⬝ᵥ z))‖ ≤
      Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * Real.exp (Real.pi * (2 * ρ) * ∑ i, |(l i : ℝ)|) := by
    rw [← Real.exp_add, complex_exp_norm_complex_exponential_fundamentals, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_neg]
    gcongr
    refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, mul_assoc, Complex.norm_two]
    gcongr
  have h3 := (hK' l).trans (mul_le_mul_of_nonneg_right (le_abs_self K') (Real.exp_pos _).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK W hW l) (by positivity))
  rw [norm_mul, norm_mul, add_mul, Real.exp_add]
  exact (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by positivity)).trans_eq
    (by ring)

private theorem theta_series_modular_reduction (z : Fin g → ℂ) (b : connected_decomposition_group_action (Fin g) M) : theta_series_with_shift_gaussian_theta_transformations_3 M Ω z b =
    bilinear_form_evaluation_matrix_quadratic_forms b * ∑' l, ex (2 * (prepend_relation (scaled_base_point b) l ⬝ᵥ z)) * term Ω (scaled_base_point b) l := by
  rw [theta_series_with_shift_gaussian_theta_transformations_3, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = prepend_relation (scaled_base_point b) l := by
    funext j; simp [prepend_relation, scaled_base_point]
  have e' : 2 * (prepend_relation (scaled_base_point b) l ⬝ᵥ fun j => z j + ((b.2 j : ℕ) : ℂ) / M) = embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point b).1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point b).2 +
      2 * (prepend_relation (scaled_base_point b) l ⬝ᵥ z) + (fun i => 2 * (l i : ℂ) + (scaled_base_point b).1 i) ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point b).2 := by
    simp only [dotProduct, prepend_relation, embed_real_to_complex_complex_exponential_fundamentals, scaled_base_point, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [e]
  rw [bilinear_form_evaluation_matrix_quadratic_forms, term, ← complex_exp_add_complex_exponential_fundamentals, ← complex_exp_add_complex_exponential_fundamentals, ex]
  congr 1
  linear_combination Real.pi * I * e'

private theorem theta_series_derivative_matrix_quadratic_forms_2 (h : (Ω.map im).PosDef) (D : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ)
    (b : connected_decomposition_group_action (Fin g) M) : HasDerivAt (fun s : ℂ => theta_series_with_shift_gaussian_theta_transformations_3 M (Ω + s • D) (z + s • w) b)
      (bilinear_form_evaluation_matrix_quadratic_forms b * (Real.pi * I * ∑' l, (prepend_relation (scaled_base_point b) l ⬝ᵥ D *ᵥ prepend_relation (scaled_base_point b) l + 2 * (prepend_relation (scaled_base_point b) l ⬝ᵥ w)) *
        (ex (2 * (prepend_relation (scaled_base_point b) l ⬝ᵥ z)) * term Ω (scaled_base_point b) l))) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := theta_series_uniform_bound h (scaled_base_point b) [] (‖z‖ + ‖w‖)
  have e (s : ℂ) (l) : ex (2 * (prepend_relation (scaled_base_point b) l ⬝ᵥ (z + s • w))) * term (Ω + s • D) (scaled_base_point b) l =
      ex (s * (prepend_relation (scaled_base_point b) l ⬝ᵥ D *ᵥ prepend_relation (scaled_base_point b) l + 2 * (prepend_relation (scaled_base_point b) l ⬝ᵥ w))) *
        (ex (2 * (prepend_relation (scaled_base_point b) l ⬝ᵥ z)) * term Ω (scaled_base_point b) l) := by
    simp only [term, ← complex_exp_add_complex_exponential_fundamentals, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : Fin g × Fin g, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [theta_series_modular_reduction, e]
  refine (has_deriv_at_sum_exp_series (lt_min one_pos (div_pos hε h0)) (summable_gaussian_decay.mul_left K) fun l s hs => ?_).const_mul _
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ h0] at hs
  rw [← e]
  simpa only [List.map_nil, List.prod_nil, one_mul] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : Fin g × Fin g => ‖D p.1 p.2‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.2.le) (z + s • w)
    ((norm_add_le _ _).trans (by
      rw [norm_smul]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg w) hs.1.le) _)) l

private theorem theta_directional_deriv_quotient (h : (Ω.map im).PosDef) (z : Fin g → ℂ) (b : connected_decomposition_group_action (Fin g) M) (e : Bool)
    (p : upper_triangle_indices g) : deriv (fun s : ℂ => theta_series_with_shift_gaussian_theta_transformations_3 M (Ω + s • symmetric_single_entry_matrix p) z b) 0 / (2 * Real.pi * I) =
      bilinear_form_evaluation_matrix_quadratic_forms b * theta_series_term_matrix_quadratic_forms e Ω z (scaled_base_point b) (.inr p) := by
  have form (x : Fin g → ℂ) : x ⬝ᵥ symmetric_single_entry_matrix p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
    simp [symmetric_single_entry_matrix, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := (theta_series_derivative_matrix_quadratic_forms_2 h (symmetric_single_entry_matrix p) z 0 b).deriv
  simp only [form, smul_zero, add_zero, dotProduct_zero, mul_zero, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h1, theta_series_term_matrix_quadratic_forms, basis_expansion_function]
  field_simp

theorem theta_term_summable_matrix_quadratic_forms (h : (Ω.map im).PosDef) (e : Bool) (z : Fin g → ℂ) (b : V (Fin g)) (t : extended_index_type_matrix_quadratic_forms_3 g) :
    Summable fun l => ‖basis_expansion_function e (prepend_relation b l) t * (ex (2 * (prepend_relation b l ⬝ᵥ z)) * term Ω b l)‖ := by
  have key (m : List (Fin g)) :
      Summable fun l => ‖(m.map (prepend_relation b l)).prod * (ex (2 * (prepend_relation b l ⬝ᵥ z)) * term Ω b l)‖ := by
    obtain ⟨ε, hε, K, hK⟩ := theta_series_uniform_bound h b m ‖z‖
    exact (summable_gaussian_decay.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      (hK Ω (fun _ _ => by simpa using hε.le) z le_rfl)
  rcases t with (e' | j) | p
  · by_cases q : e' = e
    · simpa only [basis_expansion_function, ite_eq_left q, List.map_nil, List.prod_nil] using key []
    · simpa only [basis_expansion_function, ite_eq_right q, zero_mul, norm_zero] using summable_zero
  · cases e
    · simp [basis_expansion_function]
    · simpa [basis_expansion_function] using key [j]
  · simpa [basis_expansion_function] using key [p.1.1, p.1.2]

theorem theta_lattice_shift_matrix_quadratic_forms (e : Bool) (z : Fin g → ℂ) (b : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    theta_series_term_matrix_quadratic_forms e Ω z (b + energy_vector l) = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym b (energy_vector l)) • theta_series_term_matrix_quadratic_forms e Ω z b := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul, theta_series_term_matrix_quadratic_forms, theta_series_term_matrix_quadratic_forms, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    basis_expansion_function e (prepend_relation b n) t * (ex (2 * (prepend_relation b n ⬝ᵥ z)) * term Ω b n)), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : prepend_relation (b + energy_vector l) n = prepend_relation b (n + l.1) := by
    funext i; simp [prepend_relation, energy_vector]; ring
  have e₂ : (fun i => 2 * (n i : ℂ) + (b + energy_vector l).1 i) ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (b + energy_vector l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym b (energy_vector l)) + (fun i => 2 * ((n + l.1) i : ℂ) + b.1 i) ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals b.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, embed_real_to_complex_complex_exponential_fundamentals, energy_vector, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e₁, e₂, ← add_assoc, complex_exp_add_complex_exponential_fundamentals _ (2 * _), complex_exp_two_mul_integer, mul_one,
    add_left_comm, complex_exp_add_complex_exponential_fundamentals]
  ring

theorem theta_inl_evaluation (h : symmetric_positive_definite_imaginary P.1) (b : connected_decomposition_group_action (Fin g) M) :
    derivative_coefficient_map M P (.inl b) = bilinear_form_evaluation_matrix_quadratic_forms b • theta_series_term_matrix_quadratic_forms false P.1 0 (scaled_base_point b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [derivative_coefficient_map, evaluation_map_matrix_quadratic_forms, theta_series_term_matrix_quadratic_forms, basis_expansion_function, theta_series_zero_linear_term, theta_series_modular_reduction]
  · simp [derivative_coefficient_map, evaluation_map_matrix_quadratic_forms, theta_series_term_matrix_quadratic_forms, basis_expansion_function]
  · exact theta_directional_deriv_quotient h.2 0 b false p

theorem theta_inr_evaluation (h : symmetric_positive_definite_imaginary P.1) (b : connected_decomposition_group_action (Fin g) M) :
    derivative_coefficient_map M P (.inr b) = bilinear_form_evaluation_matrix_quadratic_forms b • theta_series_term_matrix_quadratic_forms true P.1 P.2 (scaled_base_point b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [derivative_coefficient_map, evaluation_map_matrix_quadratic_forms, theta_series_term_matrix_quadratic_forms, basis_expansion_function, theta_series_modular_reduction]
  · have h1 := (theta_series_derivative_matrix_quadratic_forms_2 h.2 0 P.2 (Pi.single j 1) b).deriv
    simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, dotProduct_single, mul_one,
      mul_assoc (2 : ℂ), tsum_mul_left, ← Pi.single_smul', smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [derivative_coefficient_map, evaluation_map_matrix_quadratic_forms, Sum.elim_inr, h1, theta_series_term_matrix_quadratic_forms, basis_expansion_function, ite_true]
    field_simp
  · exact theta_directional_deriv_quotient h.2 P.2 b true p

theorem theta_shift_derivative (h : symmetric_positive_definite_imaginary P.1) (b : connected_decomposition_group_action (Fin g) M) (w : Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => theta_series_with_shift_gaussian_theta_transformations_3 M P.1 (P.2 + t • w) b)
      (2 * Real.pi * I * ∑ j, derivative_coefficient_map M P (.inr b) (.inl (.inr j)) * w j) 0 := by
  have h1 := theta_series_derivative_matrix_quadratic_forms_2 h.2 0 P.2 w b
  simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  convert h1 using 1
  have h2 := hasSum_sum (s := Finset.univ) fun j _ =>
    (theta_term_summable_matrix_quadratic_forms h.2 true P.2 (scaled_base_point b) (.inl (.inr j))).of_norm.hasSum.mul_right (w j)
  have h3 : ∑' l, prepend_relation (scaled_base_point b) l ⬝ᵥ w * (ex (2 * (prepend_relation (scaled_base_point b) l ⬝ᵥ P.2)) * term P.1 (scaled_base_point b) l) =
      ∑ j, theta_series_term_matrix_quadratic_forms true P.1 P.2 (scaled_base_point b) (.inl (.inr j)) * w j := by
    refine Eq.trans (tsum_congr fun l => ?_) h2.tsum_eq
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [basis_expansion_function, ite_true]; ring
  simp only [h3, theta_inr_evaluation h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

end matrix_quadratic_forms

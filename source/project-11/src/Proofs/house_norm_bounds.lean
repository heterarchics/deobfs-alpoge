import Proofs.place_height_structures
import Proofs.house_height_properties

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField bounded_height_framework MvPolynomial polynomial_norm_bounds

section Field
variable {F : Type} [Field F] [NumberField F]

namespace polynomial_norm_bounds
variable {σ : Type}

theorem norm_mul_le_mul_polynomial_norm_bounds {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : poly_house_sum_house_and_log_height_properties p ≤ a)
    (hq : poly_house_sum_house_and_log_height_properties q ≤ b) : poly_house_sum_house_and_log_height_properties (p * q) ≤ a * b :=
  (house_poly_mul_le_house_height_properties p q).trans (mul_le_mul hp hq (poly_house_sum_nonneg_house_and_log_height_properties q)
      ((poly_house_sum_nonneg_house_and_log_height_properties p).trans hp))

theorem norm_add_le_add_house_and_log_height_properties {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : poly_house_sum_house_and_log_height_properties p ≤ a)
    (hq : poly_house_sum_house_and_log_height_properties q ≤ b) : poly_house_sum_house_and_log_height_properties (p + q) ≤ a + b :=
  (house_poly_add_le_house_height_properties p q).trans (add_le_add hp hq)

theorem norm_sub_le_add_house_and_log_height_properties {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : poly_house_sum_house_and_log_height_properties p ≤ a)
    (hq : poly_house_sum_house_and_log_height_properties q ≤ b) : poly_house_sum_house_and_log_height_properties (p - q) ≤ a + b :=
  (house_poly_sub_le p q).trans (add_le_add hp hq)

theorem norm_pow_le_pow_house_and_log_height_properties {p : MvPolynomial σ (𝓞 F)} {a : ℝ} (hp : poly_house_sum_house_and_log_height_properties p ≤ a) (n : ℕ) :
    poly_house_sum_house_and_log_height_properties (p ^ n) ≤ a ^ n :=
  (house_poly_pow_le p n).trans (pow_le_pow_left₀ (poly_house_sum_nonneg_house_and_log_height_properties p) hp n)

theorem norm_X_pow_le_one_house_and_log_height_properties (v : σ) (n : ℕ) : poly_house_sum_house_and_log_height_properties ((X v : MvPolynomial σ (𝓞 F)) ^ n) ≤ 1 :=
  (norm_pow_le_pow_house_and_log_height_properties (poly_house_sum_X_le v) n).trans (by rw [one_pow])

theorem norm_const_le_exp (M : ℤ) : poly_house_sum_house_and_log_height_properties (C (M : 𝓞 F) : MvPolynomial σ (𝓞 F)) ≤
    Real.exp (bounded_height_framework.negation_vector M) := by
  rw [poly_house_sum_C]
  exact house_le_exp_height_house_height_properties M

end polynomial_norm_bounds

theorem house_le_matrix_norm {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ max_house_of_matrix_entries B := by
  unfold max_house_of_matrix_entries
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))

theorem max_norm_ge_one {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ max_house_of_matrix_entries B :=
  le_max_left _ _

variable {N q d : ℕ}

private theorem norm_of_derivative_entry_bound (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i : Fin N) (b : Fin (N - 1)) :
    poly_house_sum_house_and_log_height_properties (constant_one_embedding (𝓞 F) B f i b : MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ N * max_house_of_matrix_entries B := by
  unfold constant_one_embedding
  refine (poly_house_sum_finset_sum_le_house_and_log_height_properties _ _).trans ?_
  calc ∑ j : Fin N, poly_house_sum_house_and_log_height_properties (C (B f i j) * X (index_type_injections.y b j) : MvPolynomial (index_type_injections N q d) (𝓞 F))
      ≤ ∑ _j : Fin N, max_house_of_matrix_entries B * 1 := Finset.sum_le_sum fun j _ =>
        polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds
            (by rw [poly_house_sum_C]; exact house_le_matrix_norm B f i j)
          (poly_house_sum_X_le _)
    _ = N * max_house_of_matrix_entries B := by simp

private theorem norm_of_perm_entry_bound (j : Fin N) :
    poly_house_sum_house_and_log_height_properties (signed_minor_determinant (𝓞 F) j : MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold signed_minor_determinant
  have h1 : poly_house_sum_house_and_log_height_properties ((-1 : MvPolynomial (index_type_injections N q d) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (polynomial_norm_bounds.norm_pow_le_pow_house_and_log_height_properties (a := 1)
        (by rw [poly_house_sum_neg]; exact poly_house_sum_one_le) _).trans
      (by rw [one_pow])
  have h2 := gauss_norm_det_bound (Matrix.of fun b i : Fin (N - 1) =>
    (X (index_type_injections.y b (skip_index_height_and_lattice_definitions j i)) : MvPolynomial (index_type_injections N q d) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact poly_house_sum_X_le _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds h1 h2
    _ = _ := one_mul _

private theorem norm_of_product_bound (G : ℕ) (s : Finset (Fin q)) :
    poly_house_sum_house_and_log_height_properties (∏ f ∈ s, product_power_vars (𝓞 F) G f : MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ 1 :=
  (poly_house_sum_finset_prod_le _ _).trans <| Finset.prod_le_one₀ (fun _ _ => poly_house_sum_nonneg_house_and_log_height_properties _) fun _ _ =>
    (poly_house_sum_finset_prod_le _ _).trans <| Finset.prod_le_one₀ (fun _ _ => poly_house_sum_nonneg_house_and_log_height_properties _) fun _ _ =>
      polynomial_norm_bounds.norm_X_pow_le_one_house_and_log_height_properties _ _

private theorem norm_of_X_times_term_bound (G : ℕ) (g : Fin q) :
    poly_house_sum_house_and_log_height_properties (X (index_type_injections.A g) * product_exclude_one (𝓞 F) G g : MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ 1 :=
  (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le _) (norm_of_product_bound G _)).trans_eq
      (one_mul 1)

def auxiliary_bound_expression_witt_vector_filtration_2 (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (scaled_product_param N q d t + 1) * ((q_times_N N q t : ℝ) + 1) * max_house_of_matrix_entries B *
    Real.exp (bounded_height_framework.negation_vector M) ^ (linear_in_derived_param N q t + count_times_N_times_f N q t) * Real.exp (bounded_height_framework.negation_vector M₀)

theorem bound_by_auxiliary_expression {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (h_lift_growth_bound : Fin d → Fin q)
    (M M₀ : ℤ) (pair_element : ℕ) (j_eq_j_prime : pair_element ≤ d) (j₁ j₂ : Fin N) (x : variable_type_height_and_lattice_definitions N q d) :
    poly_house_sum_house_and_log_height_properties (define_auxiliary_polynomial_witt_vector_filtration_2 N q d t (𝓞 F) B h_lift_growth_bound M M₀ pair_element j₁ j₂ x) ≤ 2 * auxiliary_bound_expression_witt_vector_filtration_2 N q d t B M M₀ := by
  have hH : 1 ≤ max_house_of_matrix_entries B := max_norm_ge_one B
  have h_eval_eq_zero : 1 ≤ Real.exp (bounded_height_framework.negation_vector M) := Real.one_le_exp (polynomial_system_degree_bounds.polynomial_norm_bounds.floor_nonneg_2 M)
  have h_one_le_exp : 1 ≤ Real.exp (bounded_height_framework.negation_vector M₀) := Real.one_le_exp (polynomial_system_degree_bounds.polynomial_norm_bounds.floor_nonneg_2 M₀)
  have spectrum_map_composition_2 : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have h_rank_function : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have zmod_two_2 : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) h_rank_function
  have h_factorial_le : ((N - 1).factorial : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (scaled_product_param N q d t + 1) := one_le_pow₀ (by linarith)
  have h_sigma_eval_sub : (d : ℝ) ^ (scaled_product_param N q d t) ≤ ((d : ℝ) + 1) ^ (scaled_product_param N q d t + 1) :=
    (pow_le_pow_left₀ moller_character_formula (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have h_deriv_bound_2 : (pair_element : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (scaled_product_param N q d t + 1) :=
    (by have : (pair_element : ℝ) ≤ d := by exact_mod_cast j_eq_j_prime
        linarith : (pair_element : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have h_q_exists_3 : q ≤ q_times_N N q t := Nat.le_mul_of_pos_right q (by omega)
  have valuation_subring_integral_2 : (0 : ℝ) ≤ q_times_N N q t := Nat.cast_nonneg _
  have analytic_approx : (1 : ℝ) ≤ (q_times_N N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (bounded_height_framework.negation_vector M) ^ (linear_in_derived_param N q t) ≤ Real.exp (bounded_height_framework.negation_vector M) ^ (linear_in_derived_param N q t + count_times_N_times_f N q t) :=
    pow_le_pow_right₀ h_eval_eq_zero (Nat.le_add_right _ _)
  have hMg : Real.exp (bounded_height_framework.negation_vector M) ^ (count_times_N_times_f N q t) ≤ Real.exp (bounded_height_framework.negation_vector M) ^ (linear_in_derived_param N q t + count_times_N_times_f N q t) :=
    pow_le_pow_right₀ h_eval_eq_zero (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (bounded_height_framework.negation_vector M) ^ (linear_in_derived_param N q t + count_times_N_times_f N q t) := one_le_pow₀ h_eval_eq_zero
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (scaled_product_param N q d t + 1) → a₃ ≤ (q_times_N N q t : ℝ) + 1 →
      a₄ ≤ max_house_of_matrix_entries B → a₅ ≤ Real.exp (bounded_height_framework.negation_vector M) ^ (linear_in_derived_param N q t + count_times_N_times_f N q t) → a₆ ≤
          Real.exp (bounded_height_framework.negation_vector M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ auxiliary_bound_expression_witt_vector_filtration_2 N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ h5_witness h_coord_height
    unfold auxiliary_bound_expression_witt_vector_filtration_2
    gcongr
  have hP1 : 1 ≤ auxiliary_bound_expression_witt_vector_filtration_2 N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
        zero_le_one
      spectrum_map_composition_2 hD1 analytic_approx hH hM1 h_one_le_exp
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show poly_house_sum_house_and_log_height_properties (X (index_type_injections.n ρ i b) - X (index_type_injections.case_2 ρ) * constant_one_embedding (𝓞 F) B (h_lift_growth_bound ρ) i b :
        MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ _
    have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties (poly_house_sum_X_le (F := F) (index_type_injections.n ρ i b : index_type_injections N q d))
      (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le (F := F) (index_type_injections.case_2 ρ : index_type_injections N q d))
        (norm_of_derivative_entry_bound (d := d) B (h_lift_growth_bound ρ) i b))
    have := hP N 1 1 (max_house_of_matrix_entries B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
        (by linarith) zero_le_one
      zero_le_one h_rank_function hD1 analytic_approx le_rfl hM1 h_one_le_exp
    exact hb.trans (by nlinarith)
  · show poly_house_sum_house_and_log_height_properties (X (index_type_injections.n' ρ) - X (index_type_injections.case_2 ρ) * X index_type_injections.sc_nnreal : MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ _
    have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties (poly_house_sum_X_le (F := F) (index_type_injections.n' ρ : index_type_injections N q d))
      (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le (F := F) (index_type_injections.case_2 ρ : index_type_injections N q d))
        (poly_house_sum_X_le (F := F) (index_type_injections.sc_nnreal : index_type_injections N q d)))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show poly_house_sum_house_and_log_height_properties (X index_type_injections.constant_1 - (∑ ρ : Fin d, X (index_type_injections.case_2 ρ)) ^ scaled_product_param N q d t * X index_type_injections.sc_nnreal :
          MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ _
      have hs : poly_house_sum_house_and_log_height_properties (∑ ρ : Fin d, X (index_type_injections.case_2 ρ) : MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ d :=
        (poly_house_sum_finset_sum_le_house_and_log_height_properties _ _).trans ((Finset.sum_le_sum fun ρ _ => poly_house_sum_X_le _).trans
            (by simp))
      have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties (poly_house_sum_X_le (F := F) (index_type_injections.constant_1 : index_type_injections N q d))
        (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (polynomial_norm_bounds.norm_pow_le_pow_house_and_log_height_properties hs (scaled_product_param N q d t))
          (poly_house_sum_X_le (F := F) (index_type_injections.sc_nnreal : index_type_injections N q d)))
      have := hP 1 ((d : ℝ) ^ scaled_product_param N q d t) 1 1 1 1 zero_le_one
          (pow_nonneg moller_character_formula _) zero_le_one zero_le_one
        zero_le_one zero_le_one spectrum_map_composition_2 h_sigma_eval_sub analytic_approx hH hM1 h_one_le_exp
      exact hb.trans (by nlinarith)
    · show poly_house_sum_house_and_log_height_properties (X index_type_injections.constant_2 - X index_type_injections.constant_1 * ∏ f : Fin q, product_power_vars (𝓞 F) (diff_times_count N q t) f :
        MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ _
      have hp := norm_of_product_bound (F := F) (N := N) (q := q) (d := d) (diff_times_count N q t) Finset.univ
      have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties (poly_house_sum_X_le (F := F) (index_type_injections.constant_2 : index_type_injections N q d))
        (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le (F := F) (index_type_injections.constant_1 : index_type_injections N q d)) hp)
      exact hb.trans (by nlinarith)
  · show poly_house_sum_house_and_log_height_properties (C (M : 𝓞 F) ^ linear_in_derived_param N q t * constant_one_embedding (𝓞 F) B g i b -
      X (index_type_injections.u g i) ^ linear_in_derived_param N q t * X (index_type_injections.y' g i b) : MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ _
    have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties
      (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (polynomial_norm_bounds.norm_pow_le_pow_house_and_log_height_properties
        (polynomial_norm_bounds.norm_const_le_exp (σ := index_type_injections N q d) M) (linear_in_derived_param N q t))
        (norm_of_derivative_entry_bound (d := d) B g i b))
      (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds
        (polynomial_norm_bounds.norm_X_pow_le_one_house_and_log_height_properties (F := F) (index_type_injections.u g i : index_type_injections N q d) (linear_in_derived_param N q t))
        (poly_house_sum_X_le (F := F) (index_type_injections.y' g i b : index_type_injections N q d)))
    have := hP N 1 1 (max_house_of_matrix_entries B) (Real.exp (bounded_height_framework.negation_vector M) ^ linear_in_derived_param N q t) 1
        (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one h_rank_function hD1 analytic_approx le_rfl hMr h_one_le_exp
    have e : Real.exp (bounded_height_framework.negation_vector M) ^ linear_in_derived_param N q t * (N * max_house_of_matrix_entries B) =
        (N : ℝ) * 1 * 1 * max_house_of_matrix_entries B * Real.exp (bounded_height_framework.negation_vector M) ^ linear_in_derived_param N q t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show poly_house_sum_house_and_log_height_properties ((∑ g : Fin q, X (index_type_injections.A g) * product_exclude_one (𝓞 F) (diff_times_count N q t) g) -
        C (M : 𝓞 F) ^ count_times_N_times_f N q t : MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ _
      have hs : poly_house_sum_house_and_log_height_properties (∑ g : Fin q, X (index_type_injections.A g) * product_exclude_one (𝓞 F) (diff_times_count N q t) g :
          MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ q_times_N N q t :=
        (poly_house_sum_finset_sum_le_house_and_log_height_properties _ _).trans ((Finset.sum_le_sum fun g _ =>
            norm_of_X_times_term_bound _ _).trans
          (by simpa using h_q_exists_3))
      have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties hs (polynomial_norm_bounds.norm_pow_le_pow_house_and_log_height_properties
        (polynomial_norm_bounds.norm_const_le_exp (σ := index_type_injections N q d) M) (count_times_N_times_f N q t))
      have h1 := hP 1 1 (q_times_N N q t) 1 1 1 zero_le_one zero_le_one valuation_subring_integral_2 zero_le_one zero_le_one
          zero_le_one
        spectrum_map_composition_2 hD1 (by linarith) hH hM1 h_one_le_exp
      have h2 := hP 1 1 1 1 (Real.exp (bounded_height_framework.negation_vector M) ^ count_times_N_times_f N q t) 1 zero_le_one zero_le_one zero_le_one
          zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one spectrum_map_composition_2 hD1 analytic_approx hH hMg h_one_le_exp
      exact hb.trans (by nlinarith)
    · show poly_house_sum_house_and_log_height_properties (C (M₀ : 𝓞 F) * signed_minor_determinant (𝓞 F) j₁ - X index_type_injections.g * X index_type_injections.a :
          MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ _
      have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties
        (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (polynomial_norm_bounds.norm_const_le_exp (σ := index_type_injections N q d) M₀)
          (norm_of_perm_entry_bound (F := F) (q := q) (d := d) j₁))
        (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le (F := F) (index_type_injections.g : index_type_injections N q d))
          (poly_house_sum_X_le (F := F) (index_type_injections.a : index_type_injections N q d)))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (bounded_height_framework.negation_vector M₀))
          (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le h_factorial_le hD1 analytic_approx hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show poly_house_sum_house_and_log_height_properties (C (M₀ : 𝓞 F) * (signed_minor_determinant (𝓞 F) j₂ + C (pair_element : 𝓞 F) * signed_minor_determinant (𝓞 F) j₁) -
        X index_type_injections.g * X index_type_injections.var_four : MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ _
      have hx := polynomial_norm_bounds.norm_add_le_add_house_and_log_height_properties (norm_of_perm_entry_bound (F := F) (q := q) (d := d)
          j₂)
        (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (p := (C (pair_element : 𝓞 F) : MvPolynomial (index_type_injections N q d) (𝓞 F)))
            (a := (pair_element : ℝ))
          (by rw [poly_house_sum_C]; exact house_coe_le_nat (F := F) pair_element)
          (norm_of_perm_entry_bound (F := F) (q := q) (d := d) j₁))
      have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties
        (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (polynomial_norm_bounds.norm_const_le_exp (σ := index_type_injections N q d) M₀) hx)
        (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le (F := F) (index_type_injections.g : index_type_injections N q d))
          (poly_house_sum_X_le (F := F) (index_type_injections.var_four : index_type_injections N q d)))
      have := hP ((N - 1).factorial) ((pair_element : ℝ) + 1) 1 1 1 (Real.exp (bounded_height_framework.negation_vector M₀))
          (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one
              (Real.exp_pos _).le h_factorial_le h_deriv_bound_2 analytic_approx hH hM1 le_rfl
      have e : Real.exp (bounded_height_framework.negation_vector M₀) * (((N - 1).factorial : ℝ) + (pair_element : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((pair_element : ℝ) + 1) * 1 * 1 * 1 * Real.exp (bounded_height_framework.negation_vector M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show poly_house_sum_house_and_log_height_properties (X index_type_injections.var_six * X index_type_injections.a + X index_type_injections.var_seven * X index_type_injections.var_four - C (M₀ : 𝓞 F) :
          MvPolynomial (index_type_injections N q d) (𝓞 F)) ≤ _
      have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties (polynomial_norm_bounds.norm_add_le_add_house_and_log_height_properties
          (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le (F := F) (index_type_injections.var_six : index_type_injections N q d))
            (poly_house_sum_X_le (F := F) (index_type_injections.a : index_type_injections N q d)))
          (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le (F := F) (index_type_injections.var_seven : index_type_injections N q d))
            (poly_house_sum_X_le (F := F) (index_type_injections.var_four : index_type_injections N q d))))
        (polynomial_norm_bounds.norm_const_le_exp (σ := index_type_injections N q d) M₀)
      have := hP 2 1 1 1 1 (Real.exp (bounded_height_framework.negation_vector M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
          zero_le_one
        (Real.exp_pos _).le zmod_two_2 hD1 analytic_approx hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem lower_bound_by_exponential {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) :
    2 * auxiliary_bound_expression_witt_vector_filtration_2 N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((scaled_product_param N q d t + 1 : ℕ) : ℝ) * d +
      (((log_bound_height_and_lattice_definitions N q : ℕ) : ℝ) * 1 + (N : ℝ) * linear_in_derived_param N q t) + Real.log (max_house_of_matrix_entries B) +
      ((linear_in_derived_param N q t + count_times_N_times_f N q t : ℕ) : ℝ) * bounded_height_framework.negation_vector M + bounded_height_framework.negation_vector M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have h_continuous_2 : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (scaled_product_param N q d t + 1) ≤ Real.exp (((scaled_product_param N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hT : (q_times_N N q t : ℝ) + 1 ≤ Real.exp (((log_bound_height_and_lattice_definitions N q : ℕ) : ℝ) * 1 + (N : ℝ) * linear_in_derived_param N q t) := by
    have hq : q_times_N N q t + 1 ≤ 2 ^ log_bound_height_and_lattice_definitions N q :=
      lt_of_le_of_lt (Nat.mul_le_mul_right N (by omega)) (Nat.lt_pow_succ_log_self (by norm_num) _)
    refine le_trans ?_ (Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity)))
    rw [Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast hq) (pow_le_pow_left₀ (by norm_num) e2 _)
  have hH : max_house_of_matrix_entries B ≤ Real.exp (Real.log (max_house_of_matrix_entries B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (max_norm_ge_one B))).ge
  have h_alg_indep_apply : 0 ≤ max_house_of_matrix_entries B := le_trans zero_le_one (max_norm_ge_one B)
  have hMk : Real.exp (bounded_height_framework.negation_vector M) ^ (linear_in_derived_param N q t + count_times_N_times_f N q t) =
      Real.exp (((linear_in_derived_param N q t + count_times_N_times_f N q t : ℕ) : ℝ) * bounded_height_framework.negation_vector M) := (Real.exp_nat_mul _ _).symm
  unfold auxiliary_bound_expression_witt_vector_filtration_2
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (scaled_product_param N q d t + 1) * ((q_times_N N q t : ℝ) +
        1) * max_house_of_matrix_entries B *
        Real.exp (((linear_in_derived_param N q t + count_times_N_times_f N q t : ℕ) : ℝ) * bounded_height_framework.negation_vector M) * Real.exp (bounded_height_framework.negation_vector M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((scaled_product_param N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((log_bound_height_and_lattice_definitions N q : ℕ) : ℝ) * 1 + (N : ℝ) * linear_in_derived_param N q t) * Real.exp
            (Real.log (max_house_of_matrix_entries B)) *
        Real.exp (((linear_in_derived_param N q t + count_times_N_times_f N q t : ℕ) : ℝ) * bounded_height_framework.negation_vector M) * Real.exp (bounded_height_framework.negation_vector M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

def degree_bound_polynomial_witt_vector_filtration_2 (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + squared_base_times_linear_param N q t + linear_in_derived_param N q t + quadratic_form_height_and_lattice_definitions N q d t + cubic_expansion_param N q d t + scaled_product_param N q d t + count_times_N_times_f N q t +
    triple_product_param N q d t + composite_bound_function_witt_vector_filtration_2 N q d t + energy_coefficient N q d t u + recursive_sequence_bound_witt_vector_filtration_2 N q d t u (d + 1) + step_increment_witt_vector_filtration_2 N q d t u (d + 1) +
    composite_bound_expression_witt_vector_filtration_2 N q d t + q_times_N N q t + 10

theorem degree_bound_eighth_power (N q d t u : ℕ) : grand_bound_to_the_eight N q d t u = degree_bound_polynomial_witt_vector_filtration_2 N q d t u ^ 8 := rfl

theorem degree_bound_dominates_parameters_witt_vector_filtration_2 (N q d t u : ℕ) :
    N ≤ degree_bound_polynomial_witt_vector_filtration_2 N q d t u ∧ q ≤ degree_bound_polynomial_witt_vector_filtration_2 N q d t u ∧ d ≤ degree_bound_polynomial_witt_vector_filtration_2 N q d t u ∧ quadratic_form_height_and_lattice_definitions N q d t ≤
        degree_bound_polynomial_witt_vector_filtration_2 N q d t u ∧
      scaled_product_param N q d t ≤ degree_bound_polynomial_witt_vector_filtration_2 N q d t u ∧ composite_bound_expression_witt_vector_filtration_2 N q d t ≤ degree_bound_polynomial_witt_vector_filtration_2 N q d t u ∧ 10 ≤ degree_bound_polynomial_witt_vector_filtration_2 N q d t u := by
  unfold degree_bound_polynomial_witt_vector_filtration_2
  omega

theorem degree_bound_fourth_power_inequality (N q d t u : ℕ) : 20 * degree_bound_polynomial_witt_vector_filtration_2 N q d t u ^ 4 ≤ grand_bound_to_the_eight N q d t u := by
  rw [degree_bound_eighth_power]
  have h := (degree_bound_dominates_parameters_witt_vector_filtration_2 N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ degree_bound_polynomial_witt_vector_filtration_2 N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * degree_bound_polynomial_witt_vector_filtration_2 N q d t u ^ 4 ≤ degree_bound_polynomial_witt_vector_filtration_2 N q d t u ^ 4 * degree_bound_polynomial_witt_vector_filtration_2 N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = degree_bound_polynomial_witt_vector_filtration_2 N q d t u ^ 8 := by ring

end Field
end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2

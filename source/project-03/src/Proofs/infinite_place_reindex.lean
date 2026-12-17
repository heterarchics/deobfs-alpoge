module
public import Proofs.house_norm_polynomial_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField bounded_height_framework MvPolynomial polynomial_norm_bounds

section Field
variable {F : Type} [Field F] [NumberField F]

private def inverse_mapped_matrix {d q : ℕ} (num : InfinitePlace F → Fin d) (h_infinite_place : InfinitePlace F → Fin q) (ρ : Fin d) : Fin q :=
  h_infinite_place (Function.invFun num ρ)

open Classical in
private def extend_coefficients_by_zero_height_and_lattice_definitions {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

private theorem reindex_infinite_place_inverse {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (h_infinite_place : InfinitePlace F → Fin q) (w : InfinitePlace F) : inverse_mapped_matrix num h_infinite_place (num w) = h_infinite_place w := by
  unfold inverse_mapped_matrix
  rw [Function.leftInverse_invFun hnum w]

private theorem extend_coefficients_recovers_original {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : extend_coefficients_by_zero_height_and_lattice_definitions num c (num w) i = c w i := by
  unfold extend_coefficients_by_zero_height_and_lattice_definitions
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

private theorem extend_coefficients_zero_outside_range {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : extend_coefficients_by_zero_height_and_lattice_definitions num c ρ i = 0 := by
  unfold extend_coefficients_by_zero_height_and_lattice_definitions
  rw [if_neg hρ]

private theorem extend_coefficients_bounded {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (norm_inv_two_complex_le_one : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ extend_coefficients_by_zero_height_and_lattice_definitions num c ρ i ∧ extend_coefficients_by_zero_height_and_lattice_definitions num c ρ i ≤ 1 := by
  unfold extend_coefficients_by_zero_height_and_lattice_definitions
  split_ifs
  · exact ⟨norm_inv_two_complex_le_one _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

private def build_solution_vector {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_lift_growth_bound : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (psi_alpha : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F)
    (y' : index_type_q_r N q (squared_growth_rate_bound N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : case_sum_type N q d (squared_growth_rate_bound N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (h_lift_growth_bound ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => psi_alpha g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ, (∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g,
      a, cc, gg, s₀, t₀] k

private theorem eval_componentwise {N q d r₁ : ℕ} (z : case_sum_type N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (minor_det_poly (𝓞 F) j) = eval_generator (fun b i => z (case_sum_type.y b i)) j := by
  unfold minor_det_poly eval_generator
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

private theorem main_vanishing_identity_height_and_lattice_definitions {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_lift_growth_bound : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (psi_alpha : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F)
    (y' : index_type_q_r N q (squared_growth_rate_bound N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ squared_growth_rate_bound N t * ∑ j, B g.1 i j * y b j = psi_alpha g ^ (g.2 i : ℕ) * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, psi_alpha g' ^ sum_adjusted_bound N q t g' = (M : 𝓞 F) ^ triple_product_height_and_lattice_definitions N q t)
    (h₁ : (M₀ : 𝓞 F) * eval_generator y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (eval_generator y j₂ + (pair_element : 𝓞 F) * eval_generator y j₁) = gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : variable_sum_type N q d (squared_growth_rate_bound N t)) :
    eval (build_solution_vector B h_lift_growth_bound y ε θ psi_alpha y' A a cc gg s₀ t₀) (parametrized_polynomial_family N q d t (𝓞 F) B h_lift_growth_bound M M₀ pair_element j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [parametrized_polynomial_family, define_hilbert_inequality_polynomials, matrix_row_poly, build_solution_vector]
  · simp [parametrized_polynomial_family, define_hilbert_inequality_polynomials, build_solution_vector]
  · fin_cases k
    · simp [parametrized_polynomial_family, define_hilbert_inequality_polynomials, build_solution_vector]
    · simp [parametrized_polynomial_family, define_hilbert_inequality_polynomials, build_solution_vector]
  · simp only [parametrized_polynomial_family, define_hilbert_inequality_polynomials, matrix_row_poly, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X, build_solution_vector]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [parametrized_polynomial_family, define_hilbert_inequality_polynomials, group_product_poly, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul, map_pow, map_sum,
        map_prod, eval_C, eval_X, build_solution_vector]
      exact sub_eq_zero.2 hA
    · simp [parametrized_polynomial_family, define_hilbert_inequality_polynomials, build_solution_vector, eval_componentwise, h₁]
    · simp [parametrized_polynomial_family, define_hilbert_inequality_polynomials, build_solution_vector, eval_componentwise, h₂]
    · simp [parametrized_polynomial_family, define_hilbert_inequality_polynomials, build_solution_vector, hb]

end Field

private theorem reciprocal_half_param_bounds (N q d t : ℕ) :
    0 ≤ 1 / (2 * (linear_in_d_bound N q d t : ℝ)) ∧ 1 / (2 * (linear_in_d_bound N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (linear_in_d_bound N q d t : ℝ)) * linear_in_d_bound N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (linear_in_d_bound N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ linear_in_d_bound N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

private theorem lower_bound_N_times_param {N q d t : ℕ} (hd : 1 ≤ d) : N * offset_bound_height_and_lattice_definitions N q ≤ quadratic_form_height_and_lattice_definitions N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * offset_bound_height_and_lattice_definitions N q ≤ 2 * d * N ^ 2 * offset_bound_height_and_lattice_definitions N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ quadratic_form_height_and_lattice_definitions N q d t := Nat.le_succ _

private theorem quadratic_lower_bound_height_and_lattice_definitions (N q d t : ℕ) : 2 * d * N ^ 2 * scaled_offset N q t ≤ quadratic_form_height_and_lattice_definitions N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

private theorem linear_lower_bound_2dN {N q d t : ℕ} : 2 * d * N ≤ quadratic_form_height_and_lattice_definitions N q d t := by
  have hs : 1 ≤ scaled_offset N q t + offset_bound_height_and_lattice_definitions N q := by unfold offset_bound_height_and_lattice_definitions; omega
  have h1 : N ≤ N ^ 2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) := by ring
    _ ≤ quadratic_form_height_and_lattice_definitions N q d t := Nat.le_succ _

private theorem lower_bound_8dN_plus_8 {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ composite_bound_expression_height_and_lattice_definitions_2 N q d t := by
  have hA : 2 * d * N ≤ quadratic_form_height_and_lattice_definitions N q d t := linear_lower_bound_2dN
  unfold composite_bound_expression_height_and_lattice_definitions_2
  nlinarith [Nat.zero_le (quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t),
    Nat.zero_le (triple_product_height_and_lattice_definitions N q t * scaled_power_bound_height_and_lattice_definitions N q t * (8 * d * N + 8))]

private theorem le_height_and_lattice_definitions_4 {N q t : ℕ} (g : index_type_q_r N q (squared_growth_rate_bound N t)) : sum_adjusted_bound N q t g ≤ triple_product_height_and_lattice_definitions N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * squared_growth_rate_bound N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, squared_growth_rate_bound N t := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).2
      _ = N * squared_growth_rate_bound N t := by simp
  unfold sum_adjusted_bound triple_product_height_and_lattice_definitions
  calc scaled_offset N q t * ((∑ i, (g.2 i : ℕ)) - 1) - offset_bound_height_and_lattice_definitions N q ≤ scaled_offset N q t * ((∑ i, (g.2 i : ℕ)) - 1) := Nat.sub_le _ _
    _ ≤ scaled_offset N q t * (N * squared_growth_rate_bound N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hs)
    _ = scaled_offset N q t * N * squared_growth_rate_bound N t := by ring

private theorem quadratic_sum_lower_bound_height_and_lattice_definitions {N q t : ℕ} (hN : 1 ≤ N) : N * N + log_bound_height_and_lattice_definitions N q + N * squared_growth_rate_bound N t ≤ triple_product_height_and_lattice_definitions N q t := by
  have hs : log_bound_height_and_lattice_definitions N q + 4 ≤ offset_bound_height_and_lattice_definitions N q := by unfold offset_bound_height_and_lattice_definitions; omega
  have hr : 0 < squared_growth_rate_bound N t := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hN) (Nat.succ_pos N))
    (Nat.succ_pos t)) 2
  have hs1 : 0 < offset_bound_height_and_lattice_definitions N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (offset_bound_height_and_lattice_definitions N q * squared_growth_rate_bound N t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : log_bound_height_and_lattice_definitions N q ≤ N * N * (offset_bound_height_and_lattice_definitions N q * squared_growth_rate_bound N t) :=
    le_trans (by omega : log_bound_height_and_lattice_definitions N q ≤ offset_bound_height_and_lattice_definitions N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have eval_rename_sum_inr_eq_aeval_map : N * squared_growth_rate_bound N t ≤ N * N * (offset_bound_height_and_lattice_definitions N q * squared_growth_rate_bound N t) :=
    calc N * squared_growth_rate_bound N t ≤ N * squared_growth_rate_bound N t * (N * offset_bound_height_and_lattice_definitions N q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (offset_bound_height_and_lattice_definitions N q * squared_growth_rate_bound N t) := by ring
  unfold triple_product_height_and_lattice_definitions scaled_offset
  calc N * N + log_bound_height_and_lattice_definitions N q + N * squared_growth_rate_bound N t ≤ 3 * (N * N * (offset_bound_height_and_lattice_definitions N q * squared_growth_rate_bound N t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (offset_bound_height_and_lattice_definitions N q * squared_growth_rate_bound N t)) := Nat.mul_le_mul_right _        (by omega)
    _ = 16 * N * offset_bound_height_and_lattice_definitions N q * (t + 1) * N * squared_growth_rate_bound N t := by ring

private theorem linear_combination_bound_height_and_lattice_definitions (nat_seq_to_real_seq cN countable_polynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N) {L hh x₀ x₁ : ℝ}
    (norm_le_one_2 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ countable_polynomial N q d t u * hh) :
    1 + (N : ℝ) * N + ((linear_in_d_bound N q d t + 1 : ℕ) : ℝ) * d + (((log_bound_height_and_lattice_definitions N q : ℕ) : ℝ) * 1 + (N : ℝ) * squared_growth_rate_bound N t) + L +
      ((squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t : ℕ) : ℝ) * x₀ + x₁ ≤ complexity_parameter_height_and_lattice_definitions nat_seq_to_real_seq cN countable_polynomial N q d t u * hh := by
  have hg := quadratic_sum_lower_bound_height_and_lattice_definitions (q := q) (t := t) hN
  have logHeight_nat_bound : N * N + (linear_in_d_bound N q d t + 1) * d + log_bound_height_and_lattice_definitions N q + N * squared_growth_rate_bound N t + 1 +
      (squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t) * cN N q d t u + countable_polynomial N q d t u ≤ complexity_parameter_height_and_lattice_definitions nat_seq_to_real_seq cN countable_polynomial N q d t u := by
    unfold complexity_parameter_height_and_lattice_definitions
    nlinarith [Nat.zero_le (linear_in_d_bound N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((triple_product_height_and_lattice_definitions N q t + squared_growth_rate_bound N t + linear_in_d_bound N q d t * d + d) * countable_polynomial N q d t u),
      Nat.zero_le ((triple_product_height_and_lattice_definitions N q t + squared_growth_rate_bound N t + linear_in_d_bound N q d t * d + d + 4) * nat_seq_to_real_seq N q d t u)]
  have g_cubed_bound : ((N * N + (linear_in_d_bound N q d t + 1) * d + log_bound_height_and_lattice_definitions N q + N * squared_growth_rate_bound N t + 1 +
      (squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t) * cN N q d t u + countable_polynomial N q d t u : ℕ) : ℝ) ≤ complexity_parameter_height_and_lattice_definitions nat_seq_to_real_seq cN countable_polynomial N q d t u := by
    exact_mod_cast logHeight_nat_bound
  push_cast at g_cubed_bound ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((linear_in_d_bound N q d t : ℝ) + 1) * d + log_bound_height_and_lattice_definitions N q + N * squared_growth_rate_bound N t := by positivity
  have ceiling_quotient_formula := le_mul_of_one_le_right hC norm_le_one_2
  have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (squared_growth_rate_bound N t : ℝ) + triple_product_height_and_lattice_definitions N q t)
  have unit_shift_lemma := mul_le_mul_of_nonneg_right g_cubed_bound (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

private theorem factorial_exp_bound_height_and_lattice_definitions (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

private theorem quadratic_form_bound_by_5M_squared {N q d t : ℕ} (hN : 2 ≤ N) (moller_column_decomposition : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {is_good_bilinear_set : ℝ} (h_reduction_bound : (N : ℝ) ≤ is_good_bilinear_set) (h_coeff_bounded_2 : (quadratic_form_height_and_lattice_definitions N q d t : ℝ) ≤ is_good_bilinear_set) (heR : (linear_in_d_bound N q d t : ℝ) ≤ is_good_bilinear_set)
    (h_partial_choice : (composite_bound_expression_height_and_lattice_definitions_2 N q d t : ℝ) ≤ is_good_bilinear_set) (h_bound_ge_ten : 10 ≤ is_good_bilinear_set) (l : case_sum_type N q d (squared_growth_rate_bound N t)) :
    case_split_real_bound N q d t c' h' l ≤ 5 * is_good_bilinear_set ^ 2 := by
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ quadratic_form_height_and_lattice_definitions N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ linear_in_d_bound N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := reciprocal_half_param_bounds N q d t
  have finrank_bound_4 : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have zero_character_bounded_denominator : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have submatrix_from_rows : (quadratic_form_height_and_lattice_definitions N q d t : ℝ) * linear_in_d_bound N q d t ≤ is_good_bilinear_set ^ 2 := by
    rw [sq]; exact mul_le_mul h_coeff_bounded_2 heR he0 (by linarith)
  have h_set_sq_bound : is_good_bilinear_set ≤ is_good_bilinear_set ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (quadratic_form_height_and_lattice_definitions N q d t : ℝ) + 1 / (2 * linear_in_d_bound N q d t) ≤ _
    nlinarith
  · show 2 * (quadratic_form_height_and_lattice_definitions N q d t : ℝ) + c' ρ i + 1 / (2 * linear_in_d_bound N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (quadratic_form_height_and_lattice_definitions N q d t : ℝ) - (scaled_offset N q t * ∑ i, c' ρ i + N * offset_bound_height_and_lattice_definitions N q) + 1 / (2 * linear_in_d_bound N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ scaled_offset N q t := Nat.cast_nonneg _
    have inverse_in_a_prime : ((2 * d * N ^ 2 * scaled_offset N q t : ℕ) : ℝ) ≤ quadratic_form_height_and_lattice_definitions N q d t := by exact_mod_cast quadratic_lower_bound_height_and_lattice_definitions N q d t
    push_cast at inverse_in_a_prime
    have ceiling_quotient_formula := mul_le_mul_of_nonneg_left hs hl
    have h_family_bound_2 : (0 : ℝ) ≤ (N : ℝ) * offset_bound_height_and_lattice_definitions N q := by positivity
    nlinarith
  · show (composite_bound_expression_height_and_lattice_definitions_2 N q d t : ℝ) ≤ _
    nlinarith
  · show (composite_bound_expression_height_and_lattice_definitions_2 N q d t : ℝ) ≤ _
    nlinarith
  · show (composite_bound_expression_height_and_lattice_definitions_2 N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (quadratic_form_height_and_lattice_definitions N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (quadratic_form_height_and_lattice_definitions N q d t : ℝ) + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t ≤ _
      nlinarith
    · show (composite_bound_expression_height_and_lattice_definitions_2 N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (composite_bound_expression_height_and_lattice_definitions_2 N q d t : ℝ) ≤ _
      nlinarith
    · show (composite_bound_expression_height_and_lattice_definitions_2 N q d t : ℝ) ≤ _
      nlinarith

private theorem quadratic_form_bound_by_opaque {N q d t u : ℕ} (hN : 2 ≤ N) (moller_column_decomposition : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : case_sum_type N q d (squared_growth_rate_bound N t)) : case_split_real_bound N q d t c' h' l ≤ large_bound_to_eighth N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, eval_sum_result⟩ := degree_bound_dominates_parameters_height_and_lattice_definitions N q d t u
  have etale_lifting_3 : 5 * degree_sum_bound_height_and_lattice_definitions N q d t u ^ 2 ≤ 20 * degree_sum_bound_height_and_lattice_definitions N q d t u ^ 4 := by
    have : degree_sum_bound_height_and_lattice_definitions N q d t u ^ 2 ≤ degree_sum_bound_height_and_lattice_definitions N q d t u ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_k_le_d : 5 * (degree_sum_bound_height_and_lattice_definitions N q d t u : ℝ) ^ 2 ≤ large_bound_to_eighth N q d t u := by
    exact_mod_cast etale_lifting_3.trans (degree_bound_power_inequality N q d t u)
  exact (quadratic_form_bound_by_5M_squared hN moller_column_decomposition hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB) (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast eval_sum_result) l).trans h_k_le_d

private theorem polynomial_bound_by_B_fourth {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B) (he : e ≤ B)
    (eval_sum_result : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤ 20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have h_growth_bound_11 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have h_vanishing_lift : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

private theorem substituted_polynomial_bound (N q d t u : ℕ) :
    d * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 1 + 2 * quadratic_form_height_and_lattice_definitions N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      large_bound_to_eighth N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, eval_sum_result⟩ := degree_bound_dominates_parameters_height_and_lattice_definitions N q d t u
  exact (polynomial_bound_by_B_fourth hN hq hd hA he eval_sum_result).trans (degree_bound_power_inequality N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

private theorem product_norm_bound_height_and_lattice_definitions {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) {ψ : 𝓞 F} {psi_alpha : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F}
    (hψ : height_bound_monomial_system.log_house ψ ≤ ((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) * J)
    (hu : ∀ g, height_bound_monomial_system.log_house (psi_alpha g) ≤ (8 * d * N + 8) * J) :
    height_bound_monomial_system.log_house (ψ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g) ≤ (composite_bound_expression_height_and_lattice_definitions_2 N q d t : ℝ) * J := by
  have hsum : ∑ g, height_bound_monomial_system.log_house (psi_alpha g ^ sum_adjusted_bound N q t g) ≤
      (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) * triple_product_height_and_lattice_definitions N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, height_bound_monomial_system.log_house (psi_alpha g ^ sum_adjusted_bound N q t g)
        ≤ ∑ _g : index_type_q_r N q (squared_growth_rate_bound N t), (triple_product_height_and_lattice_definitions N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (log_house_pow_le _ _).trans (mul_le_mul (by exact_mod_cast le_height_and_lattice_definitions_4 g)
            (hu g) (height_nonneg_height_bounds_and_polynomial_evaluation _) (Nat.cast_nonneg _))
      _ = (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) * triple_product_height_and_lattice_definitions N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [index_type_q_r, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, scaled_power_bound_height_and_lattice_definitions]
          push_cast
          ring
  have hle := (height_mul_le_add_height_bounds_and_polynomial_evaluation ψ _).trans (add_le_add hψ ((log_house_finset_prod_le _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := reciprocal_half_param_bounds N q d t
  have hw : ((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t : ℝ) +
      (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) * triple_product_height_and_lattice_definitions N q t * (8 * d * N + 8) ≤ composite_bound_expression_height_and_lattice_definitions_2 N q d t := by
    unfold composite_bound_expression_height_and_lattice_definitions_2
    push_cast
    have h_poly_coeff_nonneg : (0 : ℝ) ≤ quadratic_form_height_and_lattice_definitions N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ linear_in_d_bound N q d t := Nat.cast_nonneg _
    have submatrix_from_rows : (0 : ℝ) ≤ quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t := mul_nonneg h_poly_coeff_nonneg he0
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc height_bound_monomial_system.log_house (ψ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g)
      ≤ ((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) * J +
        (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) * triple_product_height_and_lattice_definitions N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t : ℝ) +
        (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) * triple_product_height_and_lattice_definitions N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (composite_bound_expression_height_and_lattice_definitions_2 N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw left_kernel_of_one_minus_eps

private theorem main_estimate_with_matrices {N q d t u : ℕ} (hN : 2 ≤ N) (moller_column_decomposition : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {h_infinite_place : InfinitePlace F → Fin q} {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F} {θ : 𝓞 F}
    (left_kernel_of_one_minus_eps : 0 ≤ J) (hI : infinite_place_structure_height_and_lattice_definitions N q d t B h_infinite_place y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {psi_alpha : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F}
    {y' : index_type_q_r N q (squared_growth_rate_bound N t) × Fin N × Fin (N - 1) → 𝓞 F} {A : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F} {M : ℤ}
    (hF : finite_place_structure_height_and_lattice_definitions N q d t B T a y o J psi_alpha y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {pair_element : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : auxiliary_element_structure N q d t u y o' J j₁ j₂ pair_element M₀ a' cc gg s₀ t₀ h') (l : case_sum_type N q d (squared_growth_rate_bound N t)) :
    height_bound_monomial_system.log_house (build_solution_vector B (inverse_mapped_matrix num h_infinite_place) y ε θ psi_alpha y' A a' cc gg s₀ t₀ l) ≤
      case_split_real_bound N q d t (extend_coefficients_by_zero_height_and_lattice_definitions num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have j_inv_cubed_eq : ((8 * d * N + 8 : ℕ) : ℝ) ≤ composite_bound_expression_height_and_lattice_definitions_2 N q d t := by exact_mod_cast lower_bound_8dN_plus_8 (q := q) (t := t) (by omega)
  push_cast at j_inv_cubed_eq
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show height_bound_monomial_system.log_house (y b i) ≤ 2 * J
    have z_sub_x_ne_zero : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.h_log_house_bound_8 b i]
  · exact hI.log_house_bound_7 ρ
  · show height_bound_monomial_system.log_house (ε ρ * ∑ j, B (inverse_mapped_matrix num h_infinite_place ρ) i j * y b j) ≤
      (2 * quadratic_form_height_and_lattice_definitions N q d t + extend_coefficients_by_zero_height_and_lattice_definitions num c ρ i + 1 / (2 * linear_in_d_bound N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [reindex_infinite_place_inverse hI.inj, extend_coefficients_recovers_original hI.inj]
      exact hI.log_house_bound_11 w i b
    · rw [hI.zero ρ hρ, zero_mul, log_house_zero, extend_coefficients_zero_outside_range c hρ, add_zero]
      exact mul_nonneg (by positivity) left_kernel_of_one_minus_eps
  · show height_bound_monomial_system.log_house (ε ρ * θ) ≤
      (3 * quadratic_form_height_and_lattice_definitions N q d t - (scaled_offset N q t * ∑ i, extend_coefficients_by_zero_height_and_lattice_definitions num c ρ i + N * offset_bound_height_and_lattice_definitions N q) + 1 / (2 * linear_in_d_bound N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [extend_coefficients_recovers_original hI.inj]
      exact hI.log_house_bound_15 w
    · rw [hI.zero ρ hρ, zero_mul, log_house_zero]
      simp only [extend_coefficients_zero_outside_range c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * offset_bound_height_and_lattice_definitions N q : ℕ) : ℝ) ≤ quadratic_form_height_and_lattice_definitions N q d t := by exact_mod_cast lower_bound_N_times_param (t := t) moller_column_decomposition
      push_cast at hA
      have t0 := (reciprocal_half_param_bounds N q d t).1
      have h_poly_coeff_nonneg : (0 : ℝ) ≤ quadratic_form_height_and_lattice_definitions N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) left_kernel_of_one_minus_eps
  · show height_bound_monomial_system.log_house (psi_alpha g) ≤ (composite_bound_expression_height_and_lattice_definitions_2 N q d t : ℝ) * J
    exact (hF.h_log_house_bound_13 g).trans (mul_le_mul_of_nonneg_right j_inv_cubed_eq left_kernel_of_one_minus_eps)
  · exact hF.log_house_bound_2 x
  · exact hF.log_house_bound_16 g
  · fin_cases k
    · exact hI.log_house_bound_18
    · exact hI.h_log_house_bound_2
    · exact product_norm_bound_height_and_lattice_definitions (by omega) left_kernel_of_one_minus_eps hI.h_log_house_bound_2 hF.h_log_house_bound_13
    · exact hP.log_house_bound_12
    · exact hP.log_house_bound_5
    · exact hP.log_house_bound_13
    · exact hP.log_house_bound_4
    · exact hP.log_house_le_bound

private theorem determinant_log_bound_height_and_lattice_definitions {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    height_bound_monomial_system.log_house (B f).det ≤ (N : ℝ) * N + N * Real.log (max_house_of_matrix_entries B) := by
  have h_alg_indep_apply : 0 < max_house_of_matrix_entries B := lt_of_lt_of_le one_pos (max_norm_ge_one B)
  have nonvanishing_log_representation : 0 ≤ Real.log (max_house_of_matrix_entries B) := Real.log_nonneg (max_norm_ge_one B)
  refine house_bound_lift_growth _ (by positivity) ?_
  have h := house_determinant_bound_root_height_bounds_3 (B f) (fun i j => house_entry_le_max_norm B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (max_house_of_matrix_entries B)) N, Real.exp_log h_alg_indep_apply]
  exact mul_le_mul_of_nonneg_right (factorial_exp_bound_height_and_lattice_definitions N) (pow_nonneg h_alg_indep_apply.le _)

end Field

theorem main_theorem_2 : main_proposition_combined := by
  intro nat_seq_to_real_seq cN countable_polynomial limit_of_frobenius_twists evaluate_at_onepoint h_intro_32 h_main_hypothesis_6 h_eighth_param nat_le_mul_height N q d t u hN F _ _ hd B det_bound_divisibility T h_infinite_place main_upper_bound_expression y hli c a J hc1 norm_inv_two_complex_le_one
    height_bound_bilinear iterated_tower_bounds_2 h_log_bound_39 add_order_eq_n hinf hfin hvol left_kernel_of_one_minus_eps ξ hξ h_intro_84 h_y_property
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (max_house_of_matrix_entries B) := Real.log_nonneg (max_norm_ge_one B)
  have norm_le_one_2 : 1 ≤ discriminant_log_bound_height_and_lattice_definitions_3 B := by unfold discriminant_log_bound_height_and_lattice_definitions_3; linarith
  have l_le_l_plus_kq : Real.log (max_house_of_matrix_entries B) ≤ discriminant_log_bound_height_and_lattice_definitions_3 B - 1 := by unfold discriminant_log_bound_height_and_lattice_definitions_3; linarith
  have hY : nat_seq_to_real_seq N q d t u + cN N q d t u + countable_polynomial N q d t u + 1 ≤ complexity_parameter_height_and_lattice_definitions nat_seq_to_real_seq cN countable_polynomial N q d t u := by
    unfold complexity_parameter_height_and_lattice_definitions; exact Nat.le_mul_of_pos_left _ (by positivity)
  have coord_projection_conv : 4 ≤ complexity_parameter_height_and_lattice_definitions nat_seq_to_real_seq cN countable_polynomial N q d t u := by
    unfold complexity_parameter_height_and_lattice_definitions
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ complexity_parameter_height_and_lattice_definitions nat_seq_to_real_seq cN countable_polynomial N q d t u → (k : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) left_kernel_of_one_minus_eps
  have conjecture_main_2 : 4 ≤ J := by
    have h_complexity_bound : (4 : ℝ) ≤ complexity_parameter_height_and_lattice_definitions nat_seq_to_real_seq cN countable_polynomial N q d t u := by exact_mod_cast coord_projection_conv
    nlinarith
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := limit_of_frobenius_twists N q d t u hN F hd B det_bound_divisibility h_infinite_place y hli c J hc1 norm_inv_two_complex_le_one hinf (hcF _ (by omega))
  obtain ⟨psi_alpha, y', A, M, hF⟩ :=
    evaluate_at_onepoint N q d t u hN F hd B det_bound_divisibility T main_upper_bound_expression y hli a J height_bound_bilinear iterated_tower_bounds_2 h_log_bound_39 add_order_eq_n hfin hI.h_log_house_bound_8 (hcF _ (by omega))
  obtain ⟨j₁, j₂, pair_element, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    h_intro_32 N q d t u hN F hd B y hli J hI.h_log_house_bound_8 (hcF _ (by omega)) ξ hξ h_intro_84 h_y_property
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have transition_matrix_existence : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have h_nonneg_9 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos transition_matrix_existence.le hneg.le
    linarith [hP.h_pos]
  have pow_le_house_pow : negation_vector M ≤ J := hF.negation_vector_le_2.trans (hcF _ (by omega))
  have next_witness : negation_vector M₀ ≤ J := hP.negation_le.trans (hcF _ (by omega))
  have hsize := main_estimate_with_matrices hN moller_column_decomposition j_squared_eq_neg_one hI hF hP
  refine ⟨build_solution_vector B (inverse_mapped_matrix num h_infinite_place) y ε θ psi_alpha y' A a' cc gg s₀ t₀, inverse_mapped_matrix num h_infinite_place, M, M₀, pair_element, j₁, j₂,
    extend_coefficients_by_zero_height_and_lattice_definitions num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      tuple_x := extend_coefficients_bounded num hc1 norm_inv_two_complex_le_one
      hb := h_nonneg_9
      discriminant_valuation_bound_lex_gamma_valuation_homomorphism := hP.discriminant_valuation_bound_lex_gamma_valuation_homomorphism
      nonsingular_implies_nonzero_entry := hP.nonsingular_implies_nonzero_entry
      index_to_variable := ?_
      ne := ?_
      small := ?_ }
  · exact main_vanishing_identity_height_and_lattice_definitions B (inverse_mapped_matrix num h_infinite_place) y ε θ psi_alpha y' A a' cc gg s₀ t₀ M M₀ pair_element j₁ j₂ hF.matrix_eq_relation hF.sum_product_eq
      hP.bounded_homogeneous_vanishing hP.cross_annihilation_identity hP.ideal_contains_constant_nonzero
  · intro x m
    refine house_bound_lift_growth _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (house_coeff_le_poly_house_sum_house_and_log_height_properties _ m).trans ((entrywise_bound_by_auxiliary hN B (inverse_mapped_matrix num h_infinite_place) M M₀ pair_element hP.discriminant_valuation_bound_lex_gamma_valuation_homomorphism j₁ j₂ x).trans
      ((auxiliary_bound_log_upper (by omega) B M M₀).trans (Real.exp_le_exp.2
        (linear_combination_bound_height_and_lattice_definitions nat_seq_to_real_seq cN countable_polynomial (by omega) norm_le_one_2 l_le_l_plus_kq hF.negation_vector_le_2 hP.negation_le))))
  · exact quadratic_form_bound_by_opaque hN moller_column_decomposition (extend_coefficients_bounded num hc1 norm_inv_two_complex_le_one) h_nonneg_9 hP.h_le
  · have h_k_le_d : ∀ n : ℕ, n ≤ large_bound_to_eighth N q d t u → (n : ℝ) * J ≤ large_bound_to_eighth N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) j_squared_eq_neg_one
    obtain ⟨hNB, -, d_le_b, -, -, hwB, eval_sum_result⟩ := degree_bound_dominates_parameters_height_and_lattice_definitions N q d t u
    have diagonal_neg_x : d * composite_bound_expression_height_and_lattice_definitions_2 N q d t ≤ large_bound_to_eighth N q d t u := by
      have := degree_bound_power_inequality N q d t u
      have h2 : d * composite_bound_expression_height_and_lattice_definitions_2 N q d t ≤ degree_sum_bound_height_and_lattice_definitions N q d t u * degree_sum_bound_height_and_lattice_definitions N q d t u := Nat.mul_le_mul d_le_b hwB
      have h3 : degree_sum_bound_height_and_lattice_definitions N q d t u * degree_sum_bound_height_and_lattice_definitions N q d t u ≤ degree_sum_bound_height_and_lattice_definitions N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have term_vaptzo : 2 * d * N ≤ large_bound_to_eighth N q d t u := by
      have := degree_bound_power_inequality N q d t u
      have h2 : d * N ≤ degree_sum_bound_height_and_lattice_definitions N q d t u * degree_sum_bound_height_and_lattice_definitions N q d t u := Nat.mul_le_mul d_le_b hNB
      have h3 : degree_sum_bound_height_and_lattice_definitions N q d t u * degree_sum_bound_height_and_lattice_definitions N q d t u ≤ degree_sum_bound_height_and_lattice_definitions N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : build_solution_vector B (inverse_mapped_matrix num h_infinite_place) y ε θ psi_alpha y' A a' cc gg s₀ t₀ (select_variable_by_index 0) =
          (∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g := rfl
      rw [hz]
      have hφ : height_bound_monomial_system.log_house ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g) ≤ (composite_bound_expression_height_and_lattice_definitions_2 N q d t : ℝ) * J :=
        hsize (case_sum_type.constant_2)
      have psi_zero_eq : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) ≠ 0 := Algebra.norm_ne_zero_iff.2 hI.seminorm_nonvanishing
      have hu0 : ∀ g, Algebra.norm ℤ (psi_alpha g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.unit_val_ne_zero g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (psi_alpha g) : ℤ) : ℝ) ^ sum_adjusted_bound N q t g := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) : ℝ)| +
          ∑ g, (sum_adjusted_bound N q t g : ℝ) * Real.log |(Algebra.norm ℤ (psi_alpha g) : ℝ)| ≤
          negation_vector (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g)) := by
        refine le_trans (le_of_eq ?_) (log_abs_le _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast psi_zero_eq)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, h_main_hypothesis_6 N q d t u _ _ _ _ _ J hN moller_column_decomposition (by linarith) hvol hI.height_expr hF.power_param hsum⟩
      calc negation_vector (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g))
          ≤ d * height_bound_monomial_system.log_house ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g) := (nat_le_mul_height d F hd _).1
        _ ≤ d * ((composite_bound_expression_height_and_lattice_definitions_2 N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * composite_bound_expression_height_and_lattice_definitions_2 N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_k_le_d _ diagonal_neg_x
    | succ j =>
      have hz : build_solution_vector B (inverse_mapped_matrix num h_infinite_place) y ε θ psi_alpha y' A a' cc gg s₀ t₀ (select_variable_by_index (j + 1)) = cc := rfl
      rw [hz]
      have h_const_rank : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.cc_ne_zero
      refine ⟨?_, h_eighth_param N q d t u h' _ J hN moller_column_decomposition (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_abs_le _)) (j + 1) (by omega) hj⟩
      have finrank_bound_4 : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) j_squared_eq_neg_one
      calc negation_vector (Algebra.norm ℤ cc) ≤ d * height_bound_monomial_system.log_house cc := (nat_le_mul_height d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.log_house_bound_5.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_k_le_d _ term_vaptzo
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.m_ne_zero) hP.m_zero_neq) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.seminorm_nonvanishing
    · exact Algebra.norm_ne_zero_iff.2 hP.g_nonzero
    · exact Algebra.norm_ne_zero_iff.2 hP.cc_ne_zero
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (det_bound_divisibility f)
  · show negation_vector (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ large_bound_to_eighth N q d t u * J
    have h1 := log_height_mul_le_add_gaussian_theta_transformations_3 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := log_height_mul_le_add_gaussian_theta_transformations_3 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := log_height_mul_le_add_gaussian_theta_transformations_3 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := log_height_mul_le_add_gaussian_theta_transformations_3 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := log_height_mul_le_add_gaussian_theta_transformations_3 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ)) (Algebra.norm ℤ gg)
    have reduction_coordinate_height_dichotomy := valuation_of_product_le_sum_instance Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have finrank_bound_4 : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
    obtain ⟨-, -, t2⟩ := reciprocal_half_param_bounds N q d t
    have exponential_size_bound : negation_vector (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ)) ≤
        d * ((2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 1 + 2 * quadratic_form_height_and_lattice_definitions N q d t) * J) := by
      refine (nat_le_mul_height d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.h_log_house_bound_2.trans ?_) moller_character_formula)
      refine mul_le_mul_of_nonneg_right ?_ j_squared_eq_neg_one
      nlinarith
    have product_le_exponential : negation_vector (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (nat_le_mul_height d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.log_house_bound_13 moller_character_formula)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have card_le_two_pow_threshold : negation_vector (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (nat_le_mul_height d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.log_house_bound_5.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) j_squared_eq_neg_one)) moller_character_formula)
    have length_le_diam : Real.log (max_house_of_matrix_entries B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have poly_struct_invariance : ∑ f, negation_vector (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, negation_vector (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (nat_le_mul_height d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((determinant_log_bound_height_and_lattice_definitions B f).trans (by
                have := mul_le_mul_of_nonneg_left length_le_diam (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) moller_character_formula)
        _ = _ := by simp
    have k_div_r_nonneg : (d : ℝ) * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 1 + 2 * quadratic_form_height_and_lattice_definitions N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ large_bound_to_eighth N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (substituted_polynomial_bound N q d t u)
      have e : ((d * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 1 + 2 * quadratic_form_height_and_lattice_definitions N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d : ℝ) * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 1 + 2 * quadratic_form_height_and_lattice_definitions N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have zero_character_bounded_denominator : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right k_div_r_nonneg j_squared_eq_neg_one
    linarith only [h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, poly_struct_invariance, pow_le_house_pow, next_witness, e1, e2]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

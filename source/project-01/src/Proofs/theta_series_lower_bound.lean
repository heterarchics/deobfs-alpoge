module
public import Proofs.residue_integral_transform
public import Proofs.frame_norm_inequalities
public import Proofs.gaussian_theta_bounds_5
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private theorem inverse_factorial_bound (i : Fin g) :
    (1 : ℝ) / factorial_bound_gaussian_theta_transformations g ≤
      1 / (2 * (Fintype.card (Fin g)).factorial * Fintype.card (Fin g) * 2 ^ Fintype.card (Fin g)) := by
  have hg : 0 < g := i.pos
  have hn : g ≤ triangular_number_gaussian_theta_transformations g + 1 := by
    unfold triangular_number_gaussian_theta_transformations
    have : 2 * g ≤ g * (g + 1) := by nlinarith
    omega
  have hle : 2 * g.factorial * g * 2 ^ g ≤ factorial_bound_gaussian_theta_transformations g := by
    unfold factorial_bound_gaussian_theta_transformations
    gcongr
  rw [Fintype.card_fin]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hle

theorem theta_series_lower_bound (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → combined_approximation_property_gaussian_theta_transformations g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ →
        C * Real.exp (-K * trace_imaginary τ / M ^ 2) ≤ ‖determinant_of_column_matrix M τ‖ := by
  classical
  obtain ⟨K₀, hK₀, norm_lower_bound⟩ := norm_lower_bound_exponential g hc
  refine ⟨g * K₀, by positivity, fun M m_pos_x hA => ?_⟩
  have hM₁ := (hA g le_rfl).1
  have hδ : (0 : ℝ) ≤ 1 / factorial_bound_gaussian_theta_transformations g := by positivity
  have m_ge_one : 1 ≤ M := m_pos_x
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast m_ge_one
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast m_pos_x.ne'
  obtain ⟨v, ratio_le_sum_cross⟩ : ∃ v : Fin g → Fin g → ℤ, v = fun i => Pi.single i 1 := ⟨_, rfl⟩
  have hv1 : ∀ i j, |v i j| ≤ 1 := by
    intro i j
    simp only [ratio_le_sum_cross, Pi.single_apply]
    split_ifs <;> simp
  have hmw : ∀ i j, multiset_product_of_reals {j} (fun k => (v i k : ℝ) / M) =
      (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ := by
    intro i j
    rw [ratio_le_sum_cross]
    by_cases h : i = j
    · subst h
      simp [multiset_product_of_reals]
    · simp [multiset_product_of_reals, Matrix.one_apply_ne h, Pi.single_apply, Ne.symm h]
  choose l hl h_choice_6 using fun i : Fin g => existence_bounded_coefficient_decomposition_gaussian_theta_transformations m_pos_x (v i)
  refine ⟨1 / 2 * ((M : ℝ)⁻¹) ^ g, by positivity, fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin g → ℂ, θ = fun i => theta_function_kernel τ 0 fun k => (v i k : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin g) (Fin g) ℂ,
      P = Matrix.of fun i j => scaled_lattice_sum {j} M τ (fun k => (v i k : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin g) (Fin g) ℂ,
      B = Matrix.of fun i j => P i j / (θ i * (M : ℂ)⁻¹) := ⟨_, rfl⟩
  have h_siegel_exists : ∀ i, θ i ≠ 0 := fun i => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have moller_character_formula : (M : ℂ)⁻¹ ≠ 0 := inv_ne_zero combined_geometry_hyp
  have hBA : ∀ i j, ‖B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤ 1 / factorial_bound_gaussian_theta_transformations g := by
    intro i j
    have h := hM₁ τ hτ (v i) (hv1 i) {j} (by simp)
    rw [hmw] at h
    have he : B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j =
        (P i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ * θ i) / (θ i * (M : ℂ)⁻¹) := by
      rw [hB, Matrix.of_apply]
      field_simp [h_siegel_exists i, moller_character_formula]
    have h_delta_pow_le_bound : 1 / factorial_bound_gaussian_theta_transformations g / (M : ℝ) ^ 2 ≤ 1 / factorial_bound_gaussian_theta_transformations g * ‖(M : ℂ)⁻¹‖ := by
      rw [norm_inv, Complex.norm_natCast, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hδ (by positivity) (by nlinarith)
    have hpos : 0 < ‖θ i‖ * ‖(M : ℂ)⁻¹‖ := mul_pos (norm_pos_iff.mpr (h_siegel_exists i)) (norm_pos_iff.mpr moller_character_formula)
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ * θ i‖ ≤ 1 / factorial_bound_gaussian_theta_transformations g / (M : ℝ) ^ 2 * ‖θ i‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ 1 / factorial_bound_gaussian_theta_transformations g * ‖(M : ℂ)⁻¹‖ * ‖θ i‖ := mul_le_mul_of_nonneg_right h_delta_pow_le_bound (norm_nonneg _)
      _ = 1 / factorial_bound_gaussian_theta_transformations g * (‖θ i‖ * ‖(M : ℂ)⁻¹‖) := by ring
  have det_bound_divisibility : P.det = (∏ i, θ i) * ((∏ _j : Fin g, (M : ℂ)⁻¹) * B.det) := by
    have e1 : P = Matrix.of fun i j => θ i * (Matrix.of fun i j => (fun _ : Fin g => (M : ℂ)⁻¹) j * B i j) i j := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [h_siegel_exists i, moller_character_formula]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ _j : Fin g, ‖(M : ℂ)⁻¹‖ = ((M : ℝ)⁻¹) ^ g := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_inv, Complex.norm_natCast]
  have hE : Real.exp (-(g * K₀) * trace_imaginary τ / M ^ 2) ≤ ∏ i, ‖θ i‖ := by
    calc Real.exp (-(g * K₀) * trace_imaginary τ / M ^ 2)
        = ∏ _i : Fin g, Real.exp (-K₀ * trace_imaginary τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ i, ‖θ i‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
          rw [hθ]
          exact norm_lower_bound M τ hτ (v i) (hv1 i)
  have hPl : P = Matrix.of fun i j => ∑ c, l i c * rational_point_lattice_term {j} M τ 0 c := by
    ext i j
    rw [hP, Matrix.of_apply, Matrix.of_apply, h_choice_6 i {j} τ hτ.1 0]
  have homogeneous_poly_norm_bound_variety_ideal_tools : ‖P.det‖ ≤ ‖determinant_of_column_matrix M τ‖ := by
    rw [hPl]
    exact bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.determinant_norm_bound_via_stochastic_factorization l hl fun c j => rational_point_lattice_term {j} M τ 0 c
  have b_close_to_one : ∀ i j, ‖B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤
      1 / (2 * (Fintype.card (Fin g)).factorial * Fintype.card (Fin g) * 2 ^ Fintype.card (Fin g)) :=
    fun i j => (hBA i j).trans (inverse_factorial_bound i)
  have h_l1_norm_height := bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.determinant_perturbation_bound_explicit 1 B (fun i j => by
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]) (by simp) b_close_to_one
  rw [Matrix.det_one, norm_one] at h_l1_norm_height
  refine le_trans ?_ homogeneous_poly_norm_bound_variety_ideal_tools
  rw [det_bound_divisibility, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc 1 / 2 * ((M : ℝ)⁻¹) ^ g * Real.exp (-(g * K₀) * trace_imaginary τ / M ^ 2)
      = Real.exp (-(g * K₀) * trace_imaginary τ / M ^ 2) * (((M : ℝ)⁻¹) ^ g * (1 / 2)) := by ring
    _ ≤ (∏ i, ‖θ i‖) * (((M : ℝ)⁻¹) ^ g * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left h_l1_norm_height (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)


theorem theta_series_even_lower_bound (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → combined_approximation_property_gaussian_theta_transformations g c (M / 2) → 2 ∣ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ → ∀ s : derivation_rank_kernel_structure g M,
        ∃ a, same_parity_mod_two a s ∧ C * Real.exp (-K * trace_imaginary τ / M ^ 2) ≤ ‖theta_series_zero_linear_term M τ a‖ := by
  classical
  obtain ⟨K₀, hK₀, norm_lower_bound⟩ := norm_lower_bound_exponential g hc
  refine ⟨K₀, hK₀, fun M hM hA h2 => ⟨1 / 2, by norm_num, fun τ hτ s => ?_⟩⟩
  obtain ⟨N, rfl⟩ := h2
  have hR : norm_lower_bound_gaussian_theta_transformations g c N := by
    have h := (hA g le_rfl).2
    rwa [Nat.mul_div_cancel_left N two_pos] at h
  have h_pos_n : 0 < N := by omega
  have valuation_bound_submodule : (0 : ℝ) < N := by exact_mod_cast h_pos_n
  obtain ⟨v, ratio_le_sum_cross⟩ : ∃ v : Fin g → ℕ, v = fun j => (s.1 j : ℕ) % 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin g → ℕ, e = fun j => (s.2 j : ℕ) % 2 := ⟨_, rfl⟩
  have global_presentation_existence_conjecture_trivial : ∀ j, v j ≤ 1 := fun j => by rw [ratio_le_sum_cross]; exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  have e2_intertwining : ∀ j, e j ≤ 1 := fun j => by rw [he]; exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  let a : (Fin g → Fin N) → derivation_rank_kernel_structure g (2 * N) := fun b =>
    (fun j => ⟨v j, by have := global_presentation_existence_conjecture_trivial j; omega⟩, fun j => ⟨e j + 2 * b j, by have := e2_intertwining j; have := (b j).isLt; omega⟩)
  have embed_extended_into_augmented : ∀ b, same_parity_mod_two (a b) s := fun b j => by
    constructor
    · show v j % 2 = _
      rw [ratio_le_sum_cross]
      exact Nat.mod_mod _ _
    · show (e j + 2 * (b j : ℕ)) % 2 = _
      rw [he]
      dsimp only
      omega
  obtain ⟨u, hu⟩ : ∃ u : Fin g → ℝ, u = fun j => ((v j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin g → ℝ, r = fun j => ((e j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) := ⟨_, rfl⟩
  have h_is_unit_5 : ∀ j, |(N : ℝ) * u j| ≤ 1 := fun j => by
    have h1 : ((v j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast global_presentation_existence_conjecture_trivial j
    have h : (N : ℝ) * u j = (v j : ℝ) / 2 := by
      rw [hu]
      push_cast
      field_simp
    rw [h, abs_of_nonneg (by positivity)]
    linarith
  have hdom := hR τ hτ u r h_is_unit_5
  have log_height_bound_2 : Real.exp (-K₀ * trace_imaginary τ / ((2 * N : ℕ) : ℝ) ^ 2) ≤ ‖theta_function_kernel τ 0 u‖ := by
    have h := norm_lower_bound (2 * N) τ hτ (fun j => (v j : ℤ)) fun j => by
      have := global_presentation_existence_conjecture_trivial j
      rw [abs_le]
      constructor <;> omega
    have hu' : (fun j => (((v j : ℤ) : ℝ)) / ((2 * N : ℕ) : ℝ)) = u := by
      rw [hu]
      funext j
      simp
    rwa [hu'] at h
  have theta_shift_ne_zero : ∀ b : Fin g → Fin N, shifted_lattice_sum 0 τ u (fun j => (r j : ℂ) + ((b j : ℕ) : ℂ) / N) =
      theta_series_zero_linear_term (2 * N) τ (a b) := fun b => by
    rw [theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations, rational_point_lattice_term]
    congr 1
    funext j
    show (r j : ℂ) + ((b j : ℕ) : ℂ) / N = (0 : Fin g → ℂ) j + (((e j + 2 * (b j : ℕ) : ℕ)) : ℂ) / ((2 * N : ℕ) : ℂ)
    rw [hr, Pi.zero_apply, zero_add]
    push_cast
    field_simp
  have hnorm : ∀ b : Fin g → Fin N,
      ‖exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / N))‖ = 1 := fun b => by
    have h : -(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / N) =
        ((-(2 * Real.pi * ∑ j, u j * ((b j : ℕ) : ℝ) / N) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [h, norm_exp_ofReal_mul_I]
  have h_majorant_bound : ‖scaled_lattice_sum 0 N τ u fun j => (r j : ℂ)‖ ≤
      ((N : ℝ) ^ g)⁻¹ * ∑ b : Fin g → Fin N, ‖theta_series_zero_linear_term (2 * N) τ (a b)‖ := by
    rw [multiset_sum_exp_shift_identity 0 h_pos_n hτ.1, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (by positivity)
    rw [norm_mul, hnorm b, one_mul, theta_shift_ne_zero b]
  have hsum : ∑ _b : Fin g → Fin N, ‖scaled_lattice_sum 0 N τ u fun j => (r j : ℂ)‖ ≤
      ∑ b : Fin g → Fin N, ‖theta_series_zero_linear_term (2 * N) τ (a b)‖ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact (le_inv_mul_iff₀ (by positivity)).mp h_majorant_bound
  obtain ⟨b, -, hb⟩ := Finset.exists_le_of_sum_le ⟨fun _ => ⟨0, h_pos_n⟩, Finset.mem_univ _⟩ hsum
  refine ⟨a b, embed_extended_into_augmented b, ?_⟩
  calc 1 / 2 * Real.exp (-K₀ * trace_imaginary τ / ((2 * N : ℕ) : ℝ) ^ 2) ≤ 1 / 2 * ‖theta_function_kernel τ 0 u‖ :=
        mul_le_mul_of_nonneg_left log_height_bound_2 (by norm_num)
    _ ≤ ‖scaled_lattice_sum 0 N τ u fun j => (r j : ℂ)‖ := by linarith
    _ ≤ ‖theta_series_zero_linear_term (2 * N) τ (a b)‖ := hb


theorem theta_series_eventual_lower_bound (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ →
        C * Real.exp (-K * trace_imaginary τ / M ^ 2) ≤ ‖determinant_of_column_matrix M τ‖ := by
  obtain ⟨K, hK, h⟩ := theta_series_lower_bound g hc
  obtain ⟨M₀, h_continuous_bound⟩ := prop_eventually_holds g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    h M (le_trans (le_max_right _ _) hM) (h_continuous_bound M (le_trans (le_max_left _ _) hM))⟩

theorem theta_series_even_eventual_lower_bound (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → 2 ∣ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ → ∀ s : derivation_rank_kernel_structure g M,
        ∃ a, same_parity_mod_two a s ∧ C * Real.exp (-K * trace_imaginary τ / M ^ 2) ≤ ‖theta_series_zero_linear_term M τ a‖ := by
  obtain ⟨K, hK, h⟩ := theta_series_even_lower_bound g hc
  obtain ⟨M₀, h_continuous_bound⟩ := prop_eventually_holds g hc
  exact ⟨2 * M₀ + 2, K, hK, fun M hM h2 => h M (by omega) (h_continuous_bound _ (by omega)) h2⟩

end bounded_height_framework_2.gaussian_theta_transformations

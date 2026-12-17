module
public import Proofs.gaussian_theta_decomposition
public import Proofs.gaussian_sum_bounds
public import Proofs.gauss_sum_norm_inequality
public import Proofs.determinant_perturbation
public import Proofs.gaussian_theta_bounds_3
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private lemma pair_sum_evaluation (a b : Fin g) (u : Fin g → ℝ) :
    multiset_product_of_reals {a, b} u = (u a : ℂ) * u b := by
  simp only [multiset_product_of_reals, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]

theorem theta_lower_bound_all_m (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → combined_approximation_property_gaussian_theta_transformations g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ →
        C * Real.exp (-K * trace_imaginary τ / M ^ 2) ≤ ‖extended_frame_determinant M τ‖ := by
  classical
  obtain ⟨v, boolean_component_weight, hA⟩ := bounded_height_framework.ring_localization_derivation.exists_nonvanishing_pair_matrix_determinant g
  obtain ⟨A, ha_def_2⟩ : ∃ A : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℂ,
      A = Matrix.of fun s t => t.elim (1 : ℂ) fun p => (v s p.1.1 : ℂ) * v s p.1.2 := ⟨_, rfl⟩
  rw [← ha_def_2] at hA
  have hA1 : ∀ s t, ‖A s t‖ ≤ 1 := by
    intro s t
    have hv1 : ∀ j, ‖(v s j : ℂ)‖ ≤ 1 := fun j => by
      rw [Complex.norm_intCast]
      exact_mod_cast boolean_component_weight s j
    cases t with
    | none => simp [ha_def_2]
    | some p =>
      rw [ha_def_2, Matrix.of_apply, Option.elim_some, norm_mul]
      exact (mul_le_mul (hv1 _) (hv1 _) (norm_nonneg _) zero_le_one).trans (mul_one 1).le
  have h_det_ne_zero_3 : 1 ≤ ‖A.det‖ := by
    obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℤ,
        Z = Matrix.of fun s t => t.elim (1 : ℤ) fun p => v s p.1.1 * v s p.1.2 := ⟨_, rfl⟩
    have h_free_eval : A.det = (Z.det : ℂ) := by
      rw [Int.cast_det]
      congr 1
      ext s t
      cases t <;> simp [ha_def_2, one_point_weighted_sum_probabilistic_independence_bounds]
    have h_z_nonneg : Z.det ≠ 0 := fun h => hA (by rw [h_free_eval, h, Int.cast_zero])
    rw [h_free_eval, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs h_z_nonneg
  set δ : ℝ := 1 / factorial_bound_gaussian_theta_transformations g with h_det_eq_11
  have hδ : 0 < δ := by
    have := factorial_bound_at_least_two g
    positivity
  have h_aeval_ne_zero_8 : ∀ B : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℂ,
      (∀ i j, ‖B i j - A i j‖ ≤ δ) → ‖A.det‖ / 2 ≤ ‖B.det‖ := by
    intro B hB
    refine bounded_height_framework.ring_localization_derivation.determinant_perturbation_bound_explicit A B hA1 h_det_ne_zero_3 fun i j => ?_
    have h := hB i j
    rw [h_det_eq_11, factorial_bound_gaussian_theta_transformations, ← option_card_eq_succ_gaussian_theta_transformations] at h
    push_cast at h ⊢
    exact h
  obtain ⟨K₀, hK₀, norm_lower_bound⟩ := norm_lower_bound_exponential g hc
  refine ⟨Fintype.card (Option (upper_triangle_indices g)) * K₀, by positivity, fun M m_pos_x hG => ?_⟩
  have hM₁ := (hG g le_rfl).1
  have m_ge_one : 1 ≤ M := m_pos_x
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast m_ge_one
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast m_pos_x.ne'
  obtain ⟨w, hw⟩ : ∃ w : Option (upper_triangle_indices g) → Multiset (Fin g),
      w = fun t => t.elim 0 fun p => {p.1.1, p.1.2} := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Option (upper_triangle_indices g) → ℂ,
      d = fun t => t.elim 1 fun _ => ((M : ℂ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have moller_character_formula : ∀ t, d t ≠ 0 := by
    intro t
    cases t <;> simp [hd, combined_geometry_hyp]
  have hnd : ∀ t, ‖d t‖ = t.elim 1 fun _ => ((M : ℝ) ^ 2)⁻¹ := by
    intro t
    cases t <;> simp [hd]
  have hmw : ∀ s t, multiset_product_of_reals (w t) (fun j => (v s j : ℝ) / M) = A s t * d t := by
    intro s t
    cases t with
    | none => simp [hw, hd, ha_def_2, multiset_product_of_reals]
    | some p =>
      simp only [hw, hd, ha_def_2, Option.elim, pair_sum_evaluation, Matrix.of_apply]
      push_cast
      ring
  have hcard : ∀ t, (w t).card ≤ 2 := by
    intro t
    cases t <;> simp [hw]
  choose l hl h_choice_7 using fun s : Option (upper_triangle_indices g) =>
    bounded_height_framework.gaussian_theta_transformations.existence_bounded_coefficient_decomposition_gaussian_theta_transformations m_pos_x (v s)
  have h_num_ne_zero : 0 < ‖A.det‖ := norm_pos_iff.mpr hA
  refine ⟨‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (upper_triangle_indices g), by positivity,
    fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Option (upper_triangle_indices g) → ℂ,
      θ = fun s => gaussian_exponential_summand τ 0 fun j => (v s j : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℂ,
      P = Matrix.of fun s t => scaled_lattice_sum (w t) M τ (fun j => (v s j : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℂ,
      B = Matrix.of fun s t => P s t / (θ s * d t) := ⟨_, rfl⟩
  have h_siegel_exists : ∀ s, θ s ≠ 0 := fun s => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have hBA : ∀ s t, ‖B s t - A s t‖ ≤ δ := by
    intro s t
    have h := hM₁ τ hτ (v s) (boolean_component_weight s) (w t) (hcard t)
    rw [hmw] at h
    have he : B s t - A s t = (P s t - A s t * d t * θ s) / (θ s * d t) := by
      rw [hB, Matrix.of_apply]
      field_simp [h_siegel_exists s, moller_character_formula t]
    have h_delta_pow_le_bound : δ / (M : ℝ) ^ 2 ≤ δ * ‖d t‖ := by
      rw [hnd]
      cases t with
      | none =>
        simpa using div_le_self hδ.le (one_le_pow₀ hMr)
      | some p => simp [div_eq_mul_inv]
    have hpos : 0 < ‖θ s‖ * ‖d t‖ := mul_pos (norm_pos_iff.mpr (h_siegel_exists s)) (norm_pos_iff.mpr (moller_character_formula t))
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P s t - A s t * d t * θ s‖ ≤ δ / (M : ℝ) ^ 2 * ‖θ s‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ δ * ‖d t‖ * ‖θ s‖ := mul_le_mul_of_nonneg_right h_delta_pow_le_bound (norm_nonneg _)
      _ = δ * (‖θ s‖ * ‖d t‖) := by ring
  have differentiability_of_matrix_determinant : P.det = (∏ s, θ s) * ((∏ t, d t) * B.det) := by
    have e1 : P = Matrix.of fun s t => θ s * (Matrix.of fun s t => d t * B s t) s t := by
      ext s t
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [h_siegel_exists s, moller_character_formula t]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ t, ‖d t‖ = ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (upper_triangle_indices g) := by
    rw [Fintype.prod_option]
    simp [hnd]
  have hE : Real.exp (-(Fintype.card (Option (upper_triangle_indices g)) * K₀) * trace_imaginary τ / M ^ 2) ≤
      ∏ s, ‖θ s‖ := by
    calc Real.exp (-(Fintype.card (Option (upper_triangle_indices g)) * K₀) * trace_imaginary τ / M ^ 2)
        = ∏ _s : Option (upper_triangle_indices g), Real.exp (-K₀ * trace_imaginary τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ s, ‖θ s‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun s _ => by
          rw [hθ]
          exact norm_lower_bound M τ hτ (v s) (boolean_component_weight s)
  have hPl : P = Matrix.of fun s t => ∑ c, l s c *
      t.elim (theta_series_zero_linear_term M τ c) fun p => theta_derivative_in_modular_direction M τ c p := by
    ext s t
    rw [hP, Matrix.of_apply, Matrix.of_apply, h_choice_7 s (w t) τ hτ.1 0]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    cases t with
    | none =>
      rw [hw]
      exact (eq_zero_gaussian_theta_transformations M τ 0 c).symm
    | some p =>
      rw [hw]
      exact (eq_pair M hτ.1 c p).symm
  have bound_monotone_exponent : ‖P.det‖ ≤ ‖extended_frame_determinant M τ‖ := by
    rw [hPl]
    exact bounded_height_framework.ring_localization_derivation.determinant_norm_bound_via_stochastic_factorization l hl fun c t => t.elim (theta_series_zero_linear_term M τ c) fun p =>
      theta_derivative_in_modular_direction M τ c p
  refine le_trans ?_ bound_monotone_exponent
  rw [differentiability_of_matrix_determinant, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc ‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (upper_triangle_indices g) *
        Real.exp (-(Fintype.card (Option (upper_triangle_indices g)) * K₀) * trace_imaginary τ / M ^ 2)
      = Real.exp (-(Fintype.card (Option (upper_triangle_indices g)) * K₀) * trace_imaginary τ / M ^ 2) *
          (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (upper_triangle_indices g) * (‖A.det‖ / 2)) := by ring
    _ ≤ (∏ s, ‖θ s‖) * (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (upper_triangle_indices g) * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left (h_aeval_ne_zero_8 B hBA) (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem theta_lower_bound_large_m (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ →
        C * Real.exp (-K * trace_imaginary τ / M ^ 2) ≤ ‖extended_frame_determinant M τ‖ := by
  obtain ⟨K, hK, hKM⟩ := theta_lower_bound_all_m g hc
  obtain ⟨M₀, h_continuous_bound⟩ := prop_eventually_holds g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    hKM M (le_trans (le_max_right _ _) hM) (h_continuous_bound M (le_trans (le_max_left _ _) hM))⟩

end bounded_height_framework.gaussian_theta_transformations

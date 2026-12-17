module
public import Proofs.theta_function_bidegree_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma weighted_homogeneous_scaling_gaussian_theta_transformations_2 {L : Type} [CommSemiring L] (s : L →+* ℂ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) L) {d : ℕ}
    (hP : P.IsWeightedHomogeneous (left_weight g M) d) (κ : ℂ)
    (u v : derivation_rank_kernel_structure g M → ℂ) :
    eval₂ s (Sum.elim (κ • u) v) P = κ ^ d * eval₂ s (Sum.elim u v) P := by
  classical
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← hP (mem_support_iff.mp hn)]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fintype.sum_sum_type, left_weight]
  ring

private lemma transformed_polynomial_eval_identity {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (y : derivation_rank_kernel_structure g M → L)
    (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    twisted_polynomial_eval s τ σ ε (eval_sum_elim_substitution y P) z =
      eval₂ s (Sum.elim (s ∘ y) fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) P := by
  unfold twisted_polynomial_eval eval_sum_elim_substitution
  rw [aeval_def, ← coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · ext a; simp [MvPolynomial.algebraMap_eq]
  · ext (c | c) <;> simp

private lemma matrix_entry_differentiability (hAn : extended_ideal_properties)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (a : ℂ) (c : derivation_rank_kernel_structure g M)
    (z : Fin g → ℂ) : DifferentiableAt ℂ (fun w => a * theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) z :=
  ((hAn g M τ hτ c z (Set.mem_univ _)).differentiableAt).const_mul a

private lemma matrix_determinant_product_formula (hAn : extended_ideal_properties) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) (z : Fin g → ℂ) :
    (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * theta_series_with_shift_gaussian_theta_transformations_3 M τ w (σ (I s))) z (Pi.single k 1)).det =
      (∏ t, ε (I t)) * extended_jacobian_determinant M τ z (σ ∘ I) := by
  have h_matrix_def : (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * theta_series_with_shift_gaussian_theta_transformations_3 M τ w (σ (I s))) z (Pi.single k 1)) =
      Matrix.diagonal (fun s => ε (I s)) * Matrix.of fun s t : Option (Fin g) =>
        t.elim (theta_series_with_shift_gaussian_theta_transformations_3 M τ z ((σ ∘ I) s)) fun k =>
          fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w ((σ ∘ I) s)) z (Pi.single k 1) := by
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none => simp
    | some k =>
      simp only [Matrix.of_apply, Option.elim_some, Function.comp_apply]
      rw [fderiv_const_mul ((hAn g M τ hτ _ z (Set.mem_univ _)).differentiableAt)]
      simp
  rw [h_matrix_def, Matrix.det_mul, Matrix.det_diagonal]
  rfl

theorem final_reduction_chain_theorem : final_reduction_chain_gaussian_theta_transformations := by
  intro hR hWr hAn g M hM L _ y F _ _ ρ m I b A B d e s τ' σ ε κ hA hB hyb hκ h_rho_eval_nonzero h_39 hypothesis_name
    hcoeff hτ hε existence_of_differentiable_determinant_function hconst fiber_product_construction
  have h_morphism_result : ∀ z, twisted_theta_function M τ' σ ε z =
      Sum.elim (κ • (s ∘ y)) fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ' z (σ c) := by
    intro z
    unfold twisted_theta_function
    rw [← hconst]
  have complex_sign_to_zmod2 : ∀ P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) L,
      P.IsWeightedHomogeneous (left_weight g M) d → ∀ z,
      eval (twisted_theta_function M τ' σ ε z) (P.map s) =
        κ ^ d * twisted_polynomial_eval s τ' σ ε (eval_sum_elim_substitution y P) z := by
    intro P hP z
    rw [eval_map, h_morphism_result, weighted_homogeneous_scaling_gaussian_theta_transformations_2 s P hP, transformed_polynomial_eval_identity]
  have hb : ε b * theta_series_zero_linear_term M τ' (σ b) = κ * s (y b) := by
    simpa using congrFun hconst b
  have h_ratio_2 : ρ (eval_sum_elim_substitution y A * C (y b ^ 2)) =
      ρ (eval_sum_elim_substitution y A) * algebraMap L F (y b ^ 2) := by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have eval_nonzero_6 : ρ (eval_sum_elim_substitution y A * C (y b ^ 2)) ≠ 0 := by
    rw [h_ratio_2]
    exact mul_ne_zero h_rho_eval_nonzero ((map_ne_zero _).mpr (pow_ne_zero 2 hyb))
  obtain ⟨h_q_ne_bot, det_function_witness, -⟩ := hR g M L F ρ s τ' σ ε hτ hε existence_of_differentiable_determinant_function (eval_sum_elim_substitution y B)
    (eval_sum_elim_substitution y A * C (y b ^ 2)) eval_nonzero_6
  obtain ⟨h_det_existence, -, -⟩ := hR g M L F ρ s τ' σ ε hτ hε existence_of_differentiable_determinant_function (X (I none)) (X (I none)) h_39
  have fderiv_of_smooth_map_differentiable : ∀ᵐ z, ∀ j : Fin g,
      fderiv ℂ (twisted_rational_eval s τ' σ ε ρ (ρ (X (I (some j))) / ρ (X (I none)))) z =
        fderiv ℂ (fun w => twisted_polynomial_eval s τ' σ ε (X (I (some j))) w /
          twisted_polynomial_eval s τ' σ ε (X (I none)) w) z :=
    ae_all_iff.mpr fun j => (hR g M L F ρ s τ' σ ε hτ hε existence_of_differentiable_determinant_function _ _ h_39).2.2
  filter_upwards [h_q_ne_bot, det_function_witness, h_det_existence, fderiv_of_smooth_map_differentiable] with z hQz hasFDeriv_re_of_hasDerivAt h_extra_hyp_6 det_nonzero
  have h_log_height_coeff : ((m.coeff : intermediate_field_from_ratio hM ρ) : F) =
      ρ (eval_sum_elim_substitution y B) / ρ (eval_sum_elim_substitution y A * C (y b ^ 2)) := by
    rw [hcoeff, h_ratio_2]
  rw [twisted_polynomial_eval, eval₂_X] at h_extra_hyp_6
  have hW := hWr g (fun t w => ε (I t) * theta_series_with_shift_gaussian_theta_transformations_3 M τ' w (σ (I t))) z
    (fun t => matrix_entry_differentiability hAn hτ _ _ z) h_extra_hyp_6
  rw [matrix_determinant_product_formula hAn hτ σ ε I z] at hW
  have hD : (Matrix.of fun j k : Fin g =>
      fderiv ℂ (twisted_rational_eval s τ' σ ε ρ ((m.coord j : intermediate_field_from_ratio hM ρ) : F)) z
        (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g => fderiv ℂ (fun w =>
        ε (I (some j)) * theta_series_with_shift_gaussian_theta_transformations_3 M τ' w (σ (I (some j))) /
          (ε (I none) * theta_series_with_shift_gaussian_theta_transformations_3 M τ' w (σ (I none)))) z (Pi.single k 1)).det := by
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [hypothesis_name j, det_nonzero j]
    simp [twisted_polynomial_eval]
  have h_q_exists_7 : twisted_polynomial_eval s τ' σ ε (eval_sum_elim_substitution y A * C (y b ^ 2)) z =
      twisted_polynomial_eval s τ' σ ε (eval_sum_elim_substitution y A) z * s (y b) ^ 2 := by
    simp [twisted_polynomial_eval, eval₂_mul]
  have hI := fiber_product_construction z
  rw [complex_sign_to_zmod2 B hB.1 z, complex_sign_to_zmod2 A hA.1 z, hb] at hI
  unfold twisted_jacobian_determinant_eval
  rw [h_log_height_coeff, hasFDeriv_re_of_hasDerivAt, hD, h_q_exists_7]
  rw [h_q_exists_7] at hQz
  rw [div_mul_eq_mul_div, div_eq_iff hQz]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hκ) (pow_ne_zero (g + 1) h_extra_hyp_6))
  linear_combination (κ ^ d * twisted_polynomial_eval s τ' σ ε (eval_sum_elim_substitution y B) z) * hW + hI

end bounded_height_framework_2.gaussian_theta_transformations

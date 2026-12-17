module

public import Proofs.deformation_gaussian_theta

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g : ℕ}

private theorem parametric_set_in_zero_locus (g M : ℕ) :
    parametric_solution_set g M ⊆ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem homogeneous_eval_at_specialization (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ) :
    deformation_map_gaussian_theta_transformations M τ (0, z₀, 1, 1) = theta_function_gaussian_theta_transformations_2 M τ z₀ := by
  have h0 : tau_deformation_by_basis τ 0 = τ := by simp [tau_deformation_by_basis]
  simp only [deformation_map_gaussian_theta_transformations, sum_elim_linear_map_gaussian_theta_transformations_3, h0, one_smul]
  rfl

private theorem eval_rename_mul_variable {M : ℕ} (T : Finset (derivation_rank_kernel_structure g M)) (c : derivation_rank_kernel_structure g M)
    (x : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ) :
    eval x (rename Sum.inl (product_of_variables_gaussian_theta_transformations T) * X (Sum.inr c)) =
      eval (fun c' => x (Sum.inl c')) (product_of_variables_gaussian_theta_transformations T) * x (Sum.inr c) := by
  rw [eval_mul, eval_rename, eval_X]
  rfl

theorem main_chain_of_implications_gaussian_theta_transformations : chain_of_implications_main_gaussian_theta_transformations := by
  intro h_decay_bound h_applied_lemma theta_deriv_indep h_intro_23 h_tau_7 g
  obtain ⟨M₁, hM₁, hI⟩ := theta_deriv_indep g
  obtain ⟨M₂, hM₂, hC⟩ := h_intro_23 g
  refine ⟨4 * M₁ * M₂, by positivity, fun M hM hdvd τ z₀ hτ hz₀ => ?_⟩
  have h4 : 4 ∣ M := ((dvd_mul_right 4 M₁).mul_right M₂).trans hdvd
  have h1 : M₁ ∣ M := ((dvd_mul_left M₁ 4).mul_right M₂).trans hdvd
  have h2 : M₂ ∣ M := (dvd_mul_left M₂ (4 * M₁)).trans hdvd
  obtain ⟨T, hT, hχ⟩ := h_decay_bound g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  have hp : theta_function_gaussian_theta_transformations_2 M τ z₀ ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M) := by
    refine parametric_set_in_zero_locus g M ⟨τ, hτ, z₀, 1, 1, ?_⟩
    simp only [one_smul]
    rfl
  have eval_nonzero_4 : eval (theta_function_gaussian_theta_transformations_2 M τ z₀) (rename Sum.inl (product_of_variables_gaussian_theta_transformations T) * X (Sum.inr c)) ≠ 0 := by
    rw [eval_rename_mul_variable]
    exact mul_ne_zero hχ hc
  obtain ⟨ε, hε, hS, hsmooth, hinj⟩ := hI M hM h1 τ z₀ hτ
  have hV : IsOpen (Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hw₀ : ((0, z₀, 1, 1) : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) ∈
      Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)) :=
    ⟨Metric.mem_ball_self hε, trivial⟩
  have hmaps : ∀ w ∈ Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)),
      deformation_map_gaussian_theta_transformations M τ w ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M) := fun w hw =>
    parametric_set_in_zero_locus g M
      ⟨tau_deformation_by_basis τ w.1, hS w.1 (mem_ball_zero_iff.1 hw.1), w.2.1, w.2.2.1, w.2.2.2, rfl⟩
  obtain ⟨d, 𝒢, h𝒢, hD⟩ := h_tau_7 _ (vanishing_ideal_gaussian_theta_transformations_2 g M) (h_applied_lemma g M hM)
    (rename Sum.inl (product_of_variables_gaussian_theta_transformations T) * X (Sum.inr c)) (theta_function_gaussian_theta_transformations_2 M τ z₀) hp eval_nonzero_4 _
    (deformation_map_gaussian_theta_transformations M τ) _ _ hV hw₀ hsmooth hinj (homogeneous_eval_at_specialization M τ z₀) hmaps
    (hC M hM h2 τ z₀ hτ ⟨c, hc⟩)
  refine ⟨d, 𝒢, rename Sum.inl (product_of_variables_gaussian_theta_transformations T) * X (Sum.inr c), h𝒢, fun x hx hxh => ?_, hD⟩
  rw [eval_rename_mul_variable] at hxh
  exact ⟨hx, ⟨T, hT, left_ne_zero_of_mul hxh⟩, ⟨c, right_ne_zero_of_mul hxh⟩⟩

end bounded_height_framework_2.gaussian_theta_transformations

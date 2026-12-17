module

public import Proofs.character_variety_prime_ideal

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

private theorem imaginary_unit_matrix_property_gaussian_theta_transformations_2 (g : ℕ) : symmetric_positive_definite_complex_matrix (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(Matrix.isSymm_one).smul I, ?_⟩
  have h : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem power_of_property_matrix_in_set {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) : combined_theta_on_sum_type M τ ∈ character_variety_points g M := by
  refine ⟨τ, hτ, 1, ?_⟩
  funext y
  cases y <;> simp [combined_theta_on_sum_type]

private theorem eval_rename_inl_commutes {g M : ℕ} (T : Finset (derivation_rank_kernel_structure g M))
    (x : derivation_rank_kernel_structure g M ⊕ Frame g M → ℂ) :
    eval x (rename Sum.inl (product_of_variables_gaussian_theta_transformations T)) = eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) := by
  rw [eval_rename]
  rfl

theorem hypothesis_chain_c_main_result : hypothesis_chain_c_gaussian_theta_transformations := by
  intro gaussian_theta_hyp h_decay_bound g
  obtain ⟨M₀, h_continuous_bound, hM⟩ := gaussian_theta_hyp g
  refine ⟨4 * M₀, by omega, fun M m_pos_x hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 M₀) hdvd
  have h_extra_hyp : M₀ ∣ M := dvd_trans (dvd_mul_left M₀ 4) hdvd
  obtain ⟨T, hT, type_nonempty⟩ := h_decay_bound g M m_pos_x h4 _ (imaginary_unit_matrix_property_gaussian_theta_transformations_2 g)
  refine ⟨rename Sum.inl (product_of_variables_gaussian_theta_transformations T), ⟨_, imaginary_unit_matrix_property_gaussian_theta_transformations_2 g, ?_⟩, fun x hx hxh => ?_⟩
  · rw [eval_rename_inl_commutes]
    exact type_nonempty
  · have hz : x ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_3 g M) := by
      intro p hp
      change eval x p = 0
      exact hx p fun τ hτ => hp _ (power_of_property_matrix_in_set (M := M) hτ)
    rw [eval_rename_inl_commutes] at hxh
    obtain ⟨τ, hτ, s, hs⟩ := hM M m_pos_x h_extra_hyp x hz ⟨T, hT, hxh⟩
    exact ⟨τ, hτ, s, hs⟩

end bounded_height_framework_2.gaussian_theta_transformations

module
public import Proofs.period_matrix_continuity

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g : ℕ}

private def diagonal_factor (p : upper_triangle_indices g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def weighted_matrix_entry_gaussian_theta_transformations (p : upper_triangle_indices g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  diagonal_factor p * X p.1.1 p.1.2

private lemma sum_symm_basis_decomposition {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : upper_triangle_indices g, weighted_matrix_entry_gaussian_theta_transformations p X • symmetric_single_entry_matrix p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : upper_triangle_indices g)]
  · simp only [Matrix.smul_apply, symmetric_single_entry_matrix, Matrix.add_apply, Matrix.single_apply,
      weighted_matrix_entry_gaussian_theta_transformations, diagonal_factor, smul_eq_mul]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp; ring
    · simp [min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hX.apply a b]
  · rintro ⟨⟨j, k⟩, hjk⟩ _ kernel_nonzero
    simp only [Matrix.smul_apply, symmetric_single_entry_matrix, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    have h1 : ¬ (j = a ∧ k = b) := by
      rintro ⟨rfl, rfl⟩; exact kernel_nonzero (Subtype.ext (by simp [min_eq_left hjk, max_eq_right hjk]))
    have h2 : ¬ (k = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩; exact kernel_nonzero (Subtype.ext (by simp [min_eq_right hjk, max_eq_left hjk]))
    simp [h1, h2]
  · simp

private lemma norm_of_map_le_one (p : upper_triangle_indices g) : ‖diagonal_factor p‖ ≤ 1 := by
  unfold diagonal_factor
  split_ifs <;> norm_num

private lemma norm_bound_from_entrywise {X : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i j, ‖X i j‖ < ε) : ‖fun p : upper_triangle_indices g => weighted_matrix_entry_gaussian_theta_transformations p X‖ < ε := by
  rw [pi_norm_lt_iff hε]
  intro p
  unfold weighted_matrix_entry_gaussian_theta_transformations
  rw [norm_mul]
  calc ‖diagonal_factor p‖ * ‖X p.1.1 p.1.2‖ ≤ 1 * ‖X p.1.1 p.1.2‖ := by
        gcongr
        exact norm_of_map_le_one p
    _ < ε := by rw [one_mul]; exact h _ _

private lemma reconstruction_from_difference_gaussian_theta_transformations_3 {τ τ'' : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (h_in_image : τ''.IsSymm) : tau_deformation_by_basis τ (fun p => weighted_matrix_entry_gaussian_theta_transformations p (τ'' - τ)) = τ'' := by
  unfold tau_deformation_by_basis
  rw [sum_symm_basis_decomposition (h_in_image.sub hτ)]
  abel

theorem period_continuity_implication_result : period_continuity_implication := by
  intro gaussian_theta_hyp h_decay_bound h_intro_var_27 g
  obtain ⟨M₁, hM₁, h_bound_124⟩ := gaussian_theta_hyp g
  obtain ⟨M₂, hM₂, h_last_13⟩ := h_intro_var_27 g
  refine ⟨4 * M₁ * M₂, Nat.mul_pos (Nat.mul_pos (by norm_num) hM₁) hM₂,
    fun M hM hdvd τ z₀ hτ hz₀ U hU => ?_⟩
  have h1 : M₁ ∣ M := dvd_trans ⟨4 * M₂, by ring⟩ hdvd
  have h2 : M₂ ∣ M := dvd_trans (Dvd.intro_left _ rfl) hdvd
  have h4 : 4 ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨T, hT, type_nonempty⟩ := h_decay_bound g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨O₂, h_open_embedding, embed_extended_into_augmented⟩ := h_last_13 M hM h2 τ z₀ hτ ⟨c, hc⟩ ε hε
  let O₁ : Set (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ) :=
    {x | eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0} ∩ {x | x (Sum.inr c) ≠ 0}
  have h_gaussian_2 : IsOpen O₁ := by
    refine IsOpen.inter (isOpen_ne_fun ?_ continuous_const)
      (isOpen_ne_fun (continuous_apply _) continuous_const)
    exact (MvPolynomial.continuous_eval (product_of_variables_gaussian_theta_transformations T)).comp
      (continuous_pi fun c => continuous_apply _)
  have hp₀ : theta_function_gaussian_theta_transformations_2 M τ z₀ ∈ O₁ := ⟨type_nonempty, hc⟩
  refine ⟨O₁ ∩ O₂, Filter.inter_mem (h_gaussian_2.mem_nhds hp₀) h_open_embedding, ?_⟩
  rintro x ⟨h_is_integral_27, membership_cond, h_third_component⟩
  obtain ⟨τ', hτ', z, s, r, rfl⟩ := h_bound_124 M hM h1 x h_is_integral_27 ⟨T, hT, membership_cond.1⟩ ⟨c, membership_cond.2⟩
  obtain ⟨τ'', z', s', r', h_in_image, heq, h_epsilon, h_embed_bound, h_second_component_5, hrε⟩ := embed_extended_into_augmented τ' z s r hτ' h_third_component
  refine ⟨(fun p => weighted_matrix_entry_gaussian_theta_transformations p (τ'' - τ), z', s', r'), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq,
      max_lt_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero]
    refine ⟨norm_bound_from_entrywise hε fun i j => ?_, (pi_norm_lt_iff hε).2 fun j => ?_, h_second_component_5, hrε⟩
    · simpa only [Matrix.sub_apply] using h_epsilon i j
    · simpa only [Pi.sub_apply] using h_embed_bound j
  · show sum_elim_linear_map_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ _) z' s' r' = _
    rw [reconstruction_from_difference_gaussian_theta_transformations_3 hτ.1 h_in_image.1]
    exact heq

end bounded_height_framework_2.gaussian_theta_transformations

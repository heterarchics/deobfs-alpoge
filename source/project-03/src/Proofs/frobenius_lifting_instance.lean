module
public import Proofs.frobenius_lifting_2

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open geometric_setup_linear_recurrence_and_polynomial_bounds

theorem main_result_instance_2_descent_data_frobenius_lifting : nonvanishing_linear_dual_implication := by
  intro hΨ h_det_formula p _ g n n' r ι B S R K J L σ A _ _ _ _ _ _ _ _ _ _ 𝒟 μ ε δ₀ δ chosen_elem ϖ y t e β
    ⟨ω, hω⟩ h₀ hs hε he hdiff
  obtain ⟨Ψ, h_flatness, h_bound_90⟩ := hΨ p g n n' ι B S R K 𝒟
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin g → (L → A) →ₗ[A] A, ∀ b x, Λ b x = ∑ l, x l * e (Ψ b (ω l)) :=
    ⟨fun b =>
      { toFun := fun x => ∑ l, x l * e (Ψ b (ω l))
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }, fun _ _ => rfl⟩
  have complex_sign_to_zmod2 : ∀ b η, Λ b (μ.eval_variable_type y η) = e (Ψ b η) := by
    intro b η
    conv_rhs => rw [hω η, map_sum, map_sum]
    simp [hΛ, dual_basis_data_structure_descent_data_morphisms_pole_submodules.eval_variable_type, Algebra.smul_def, he]
  have hu : ∀ a b, Λ b (μ.eval_variable_type y (chosen_elem a) + ∑ s, t s • μ.eval_variable_type y (ϖ s a)) =
      if a = b then y ε else 0 := by
    intro a b
    simp [map_sum, complex_sign_to_zmod2, h_bound_90 _ _ _ h₀, h_bound_90 _ _ _ (hs _), he, apply_ite y]
  have hd : ∀ b j, Λ b (μ.eval_variable_type y (𝒟.derivation_map_descent_data_morphisms_pole_submodules (μ.func (β j)))) = 0 := by
    intro b j
    rw [complex_sign_to_zmod2, h_flatness, map_zero]
  have hli : LinearIndependent A (Sum.elim
      (fun a => μ.eval_variable_type y (chosen_elem a) + ∑ s, t s • μ.eval_variable_type y (ϖ s a))
      fun j => μ.eval_variable_type y (𝒟.derivation_map_descent_data_morphisms_pole_submodules (μ.func (β j)))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hl : ∀ a, c (.inl a) = 0 := fun b => by
      have h := congrArg (Λ b) hc
      rw [Fintype.sum_sum_type, map_add, map_sum, map_sum] at h
      simp only [Sum.elim_inl, Sum.elim_inr, map_smul, hu, hd, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero,
        map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hε
    have hr := Fintype.linearIndependent_iff.mp hdiff (fun j => c (.inr j))
      (by simpa [Fintype.sum_sum_type, hl] using hc)
    rintro (a | j)
    exacts [hl a, hr j]
  obtain ⟨γ, hγ⟩ := h_det_formula A (Fin g ⊕ Fin r) L _ hli
  exact ⟨γ, by rwa [dual_basis_data_structure_descent_data_morphisms_pole_submodules.polynomial_eval_compat]⟩

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

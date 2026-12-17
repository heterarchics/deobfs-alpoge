module
public import Proofs.galois_descent_chain

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

private lemma scalar_multiple_proportionality_gaussian_theta_transformations {L E W : Type} [Field L] [Field E] [Algebra L E]
    [AddCommGroup W] [Module E W] {ω ω' omega_singleton : W} {a a' : L} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : ω = algebraMap L E a • omega_singleton) (h' : ω' = algebraMap L E a' • omega_singleton) :
    ∃ b : L, b ≠ 0 ∧ ω = algebraMap L E b • ω' := by
  refine ⟨a / a', div_ne_zero ha ha', ?_⟩
  rw [h, h', smul_smul, ← map_mul, div_mul_cancel₀ a ha']

private lemma determinant_nonvanishing_gaussian_theta_transformations {g M : ℕ} {L : Type} [Field L] {i : L →+* ℂ}
    {y : derivation_rank_kernel_structure g M → L} {τ : Matrix (Fin g) (Fin g) ℂ} {infinite_place_coefficient_data : ℂ} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (h_second_component_14 : theta_series_zero_linear_term M τ = infinite_place_coefficient_data • (i ∘ y))
    (ideal_restriction_norm_bound : b₀ ≤ (⨆ c, ‖theta_series_zero_linear_term M τ c‖) ^ 4 * (τ.map Complex.im).det) : infinite_place_coefficient_data ≠ 0 := by
  rintro rfl
  rw [h_second_component_14] at ideal_restriction_norm_bound
  simp only [zero_smul, Pi.zero_apply, norm_zero, Real.iSup_const_zero] at ideal_restriction_norm_bound
  norm_num at ideal_restriction_norm_bound
  linarith

theorem conjunction_of_proportionality_prerequisites_holds : conjunction_of_proportionality_prerequisites := by
  intro transcendence_main hNF h_mem_t_4 hTS hTR g
  obtain ⟨M₁, hM₁, h_nf_result⟩ := hNF g
  obtain ⟨M₂, hM₂, h_m2_exists⟩ := h_mem_t_4 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM log_height_division_bound τ hτ L _ _ i y log_height_div hζ h_ih_result_6 F _ _ ρ hcone m m' hm hm'
  obtain ⟨N₁, δ, b₀, -, hb₀, -, ideal_restriction_norm_bound, hconst, -, hsep⟩ :=
    h_m2_exists M hM (dvd_trans (dvd_mul_left M₂ M₁) log_height_division_bound)
  obtain ⟨m₀, hm₀⟩ := h_nf_result M hM (dvd_trans (dvd_mul_right M₁ M₂) log_height_division_bound) τ hτ L i y log_height_div hζ F ρ
    hcone
  obtain ⟨infinite_place_coefficient_data, h_second_component_14⟩ := log_height_div
  have hε : twisting_factor (g := g) M 1 = fun _ => 1 := funext ((hTS g M hM 1).2.2)
  have existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L i τ M (Equiv.refl _) (fun _ => 1) := by
    rw [hTR]; exact hcone
  have h_diff_determinant := hm₀ i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
    (fun c => ((hTS g M hM 1).2.1 c).symm) τ infinite_place_coefficient_data hτ (by rw [hε]; exact existence_of_differentiable_determinant_function)
    (by funext c; simp only [hε, Equiv.refl_apply, one_mul]; exact congrFun h_second_component_14 c)
  rw [hε] at h_diff_determinant
  have h_nonzero_3 : infinite_place_coefficient_data ≠ 0 := determinant_nonvanishing_gaussian_theta_transformations hb₀ h_second_component_14 (ideal_restriction_norm_bound τ hτ)
  have hc₀ : infinite_place_coefficient_data ^ 2 * (2 * Real.pi * Complex.I) ^ g ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ h_nonzero_3) (pow_ne_zero _ ?_)
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hnorm : ∀ c : derivation_rank_kernel_structure g M, ‖(fun _ => (1 : ℂ)) c‖ = 1 := fun _ => norm_one
  have h_separation_bound := hsep τ hτ L i y ⟨infinite_place_coefficient_data, h_second_component_14⟩ F ρ hcone i τ (Equiv.refl _) (fun _ => 1) hτ hnorm existence_of_differentiable_determinant_function
  have hconst' := hconst τ hτ L i y ⟨infinite_place_coefficient_data, h_second_component_14⟩ hζ h_ih_result_6 F ρ hcone i τ (Equiv.refl _) (fun _ => 1)
    hτ hnorm existence_of_differentiable_determinant_function
  obtain ⟨a, ha, integrality_from_condition⟩ :=
    transcendence_main g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m m₀ _ hτ hnorm existence_of_differentiable_determinant_function h_separation_bound hconst' hc₀
      h_diff_determinant hm
  obtain ⟨a', ha', h_m_leq⟩ :=
    transcendence_main g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m' m₀ _ hτ hnorm existence_of_differentiable_determinant_function h_separation_bound hconst' hc₀
      h_diff_determinant hm'
  exact scalar_multiple_proportionality_gaussian_theta_transformations ha ha' integrality_from_condition h_m_leq

end bounded_height_framework_2.gaussian_theta_transformations

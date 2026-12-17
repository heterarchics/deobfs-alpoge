module
public import Proofs.theta_series_analyticity_4

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma symmetric_part_imag_is_hermitian (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((τ + τᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

private lemma neighborhood_perturbation_in_positive_definite_set {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ positive_definite_imaginary_set g) (D : Matrix (Fin g) (Fin g) ℂ) :
    ∀ᶠ t : ℂ in 𝓝 0, τ + t • D ∈ positive_definite_imaginary_set g := by
  set A : ℂ → Matrix (Fin g) (Fin g) ℝ := fun t => ((τ + t • D) + (τ + t • D)ᵀ).map Complex.im
    with hA
  have h_chart_def : Continuous A := by
    refine Continuous.matrix_map ?_ Complex.continuous_im
    fun_prop
  have hQ : Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ (A p.1 *ᵥ p.2) :=
    continuous_snd.dotProduct ((h_chart_def.comp continuous_fst).matrix_mulVec continuous_snd)
  have hpos : ∀ x ∈ Metric.sphere (0 : Fin g → ℝ) 1,
      ∀ᶠ p : ℂ × (Fin g → ℝ) in 𝓝 ((0 : ℂ), x), 0 < p.2 ⬝ᵥ (A p.1 *ᵥ p.2) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have h0 : 0 < x ⬝ᵥ (A 0 *ᵥ x) := by
      have := (show ((τ + τᵀ).map Complex.im).PosDef from hτ).dotProduct_mulVec_pos hx0
      simpa [hA] using this
    exact (isOpen_lt continuous_const hQ).mem_nhds h0
  have cubic_diophantine_bound_for_helper_fn := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun t x => 0 < x ⬝ᵥ (A t *ᵥ x)) hpos
  filter_upwards [cubic_diophantine_bound_for_helper_fn] with t ht
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (symmetric_part_imag_is_hermitian _)
    fun x hx => ?_
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy := ht (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hy
  have hinv : 0 < ‖x‖⁻¹ := inv_pos.mpr hn
  show 0 < star x ⬝ᵥ (A t *ᵥ x)
  rw [star_trivial]
  exact (mul_pos_iff_of_pos_left hinv).mp ((mul_pos_iff_of_pos_left hinv).mp hy)

theorem implication_chain_bcd_to_e_gaussian_theta_transformations_2 : implication_chain_bcd_to_e_gaussian_theta_transformations_3 := by
  intro field_ext_intro derivation_bound h_adjoin_norm_bound g M
  refine ⟨fun c => ?_, fun f => ?_⟩
  · have hconst : (fun τ => theta_series_zero_linear_term M τ c) = fun τ => generalized_theta_series_gaussian_theta_transformations M 1 τ c :=
      funext fun τ => (derivation_bound g M τ c).1
    rw [hconst]
    exact ⟨(field_ext_intro g M 1 c).1, (field_ext_intro g M 1 c).2.1⟩
  · let F : Option (upper_triangle_indices g) × Option (upper_triangle_indices g) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
      fun st τ => st.2.elim (generalized_theta_series_gaussian_theta_transformations M 1 τ (f st.1))
        fun p => generalized_theta_series_gaussian_theta_transformations M (X p.1.1 * X p.1.2) τ (f st.1)
    have diff_continuous : ∀ st, complex_differentiability_on_positive_definite (F st) ∧ ContinuousOn (F st) (positive_definite_imaginary_set g) := by
      rintro ⟨s, _ | p⟩
      · exact ⟨(field_ext_intro g M 1 (f s)).1, (field_ext_intro g M 1 (f s)).2.1⟩
      · exact ⟨(field_ext_intro g M _ (f s)).1, (field_ext_intro g M _ (f s)).2.1⟩
    obtain ⟨hH, hC⟩ := h_adjoin_norm_bound g _ F diff_continuous (mvPolynomialX _ _ ℂ).det
    have heq : ∀ τ ∈ positive_definite_imaginary_set g,
        extended_frame_determinant M τ f = aeval (fun st => F st τ) (mvPolynomialX _ _ ℂ).det := by
      intro τ hτ
      rw [AlgHom.map_det, extended_frame_determinant]
      congr 1
      ext s (_ | p)
      · simp [F, mvPolynomialX, (derivation_bound g M τ (f s)).1]
      · simp [F, mvPolynomialX, (derivation_bound g M τ (f s)).2 hτ p]
    refine ⟨fun τ hτ D => ?_, hC.congr heq⟩
    refine (hH τ hτ D).congr_of_eventuallyEq ?_
    filter_upwards [neighborhood_perturbation_in_positive_definite_set hτ D] with t ht using heq _ ht

end bounded_height_framework_2.gaussian_theta_transformations

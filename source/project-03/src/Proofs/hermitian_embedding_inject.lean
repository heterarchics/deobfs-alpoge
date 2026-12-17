import Proofs.computable_function_closure
import Proofs.additive_spec_hom
import Proofs.gaussian_class_analytic

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ kz_exponential_property.tree_truncation_data B (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))} {σ : RingAut ℂ}
section polynomial_data_structure
variable {W : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {T : W →ₗ[ℚ] W}

def adjusted_vector_theta_function_analytic_lattice (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) {κ : Type} [Fintype κ] (e f : κ → W) (w : W) : W :=
  w - (∑ i, β w (f i) • e i - ∑ i, β w (e i) • f i)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {e f : κ → W} {s : Matrix κ κ ℤ}
end polynomial_data_structure

theorem hermitian_det_nonzero {E : Matrix (Fin g) (Fin g) ℂ} (h : H.PosDef) {c : ℝ} (hc : 0 < c)
    (d_dx2 : ∀ i j, ((Nᴴ * H * N) i j).im = 0) (partial_diag_product : ∀ i j, ((Eᴴ * H * E) i j).im = 0)
    (eval_shifted : ∀ i j, ((Nᴴ * H * E) i j).im = if i = j then c else 0) :
    N.det ≠ 0 ∧ symmetric_positive_definite_imaginary (N⁻¹ * E) := by
  have real : ∀ {A : Matrix (Fin g) (Fin g) ℂ}, (∀ i j, (A i j).im = 0) → A.map star = A :=
    fun hA => Matrix.ext fun i j => Complex.conj_eq_iff_im.2 (hA i j)
  have tau_power_action : ∀ (A : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      star (A *ᵥ z) = A.map star *ᵥ star z := fun A z => by
    ext i; simp [mulVec, dotProduct]
  have mm : ∀ A B : Matrix (Fin g) (Fin g) ℂ, (A * B).map star = A.map star * B.map star :=
    fun A B => by ext i j; simp [mul_apply]
  have norm_ratio_bound_special : ∀ A : Matrix (Fin g) (Fin g) ℂ, Aᴴ = (A.map star)ᵀ := fun A => rfl
  have c0 : (2 * Complex.I * c : ℂ) ≠ 0 := by simp [hc.ne']
  have matrix_fderiv : Nᴴ * H * E - (Nᴴ * H * E).map star = (2 * Complex.I * c : ℂ) • 1 := by
    ext i j
    have := eval_shifted i j
    rw [Matrix.sub_apply, map_apply, Complex.star_def, Complex.sub_conj, this, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
    ring
  have inj : ∀ z, N *ᵥ z = 0 → z = 0 := fun z hz => by
    have h1 : (Nᴴ * H * N) *ᵥ star z = 0 := by
      rw [← real d_dx2, ← tau_power_action, ← mulVec_mulVec, hz, mulVec_zero, star_zero]
    have h2 : N *ᵥ star z = 0 := by
      by_contra hn
      have := h.dotProduct_mulVec_pos hn
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h1] at this
      simp at this
    have h3 : ∀ y, N *ᵥ y = 0 → (Nᴴ * H * E)ᴴ *ᵥ y = 0 := fun y hy => by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mulVec_mulVec,
        ← mulVec_mulVec, hy, mulVec_zero, mulVec_zero]
    have h4 := congrArg star (h3 _ h2)
    rw [tau_power_action, star_star, star_zero] at h4
    have h5 : (Nᴴ * H * E)ᴴ.map star = (Nᴴ * H * E)ᵀ := Matrix.ext fun _ _ => star_star _
    have reduction_coordinate_height_dichotomy := congrArg (fun A => Aᵀ *ᵥ z) matrix_fderiv
    simp only [transpose_sub, sub_mulVec] at reduction_coordinate_height_dichotomy
    rw [← h5, h4, ← norm_ratio_bound_special, h3 z hz, transpose_smul, transpose_one, smul_mulVec, one_mulVec,
      sub_zero] at reduction_coordinate_height_dichotomy
    exact (smul_eq_zero.1 reduction_coordinate_height_dichotomy.symm).resolve_left c0
  have inj' : Function.Injective N.mulVec :=
    (injective_iff_map_eq_zero N.mulVecLin).2 inj
  have d0 : N.det ≠ 0 := fun h0 => by
    obtain ⟨v, v0, boolean_component_weight⟩ := exists_mulVec_eq_zero_iff.2 h0
    exact v0 (inj v boolean_component_weight)
  have hG := h.conjTranspose_mul_mul_same inj'
  obtain ⟨Ω, rfl⟩ : ∃ Ω, E = N * Ω := ⟨N⁻¹ * E, by rw [mul_nonsing_inv_cancel_left _ _ d0.isUnit]⟩
  rw [nonsing_inv_mul_cancel_left _ _ d0.isUnit]
  refine ⟨d0, ?_⟩
  have e1 : Nᴴ * H * (N * Ω) = Nᴴ * H * N * Ω := by simp only [Matrix.mul_assoc]
  have e2 : (N * Ω)ᴴ * H * (N * Ω) = Ωᴴ * (Nᴴ * H * N * Ω) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e1] at matrix_fderiv
  rw [e2] at partial_diag_product
  have full_step_window_sub := real d_dx2
  generalize Nᴴ * H * N = G at *
  have log2_color_count : Gᵀ = G := by rw [← full_step_window_sub, ← norm_ratio_bound_special, hG.1.eq, full_step_window_sub]
  rw [mm, full_step_window_sub] at matrix_fderiv
  have ceiling_quotient_formula : G * Ω.map star = G * Ω - (2 * Complex.I * c : ℂ) • 1 := by rw [← matrix_fderiv]; abel
  have degree_formula_local_embedding_approximation : Ωᴴ * G = Ωᵀ * G - (2 * Complex.I * c : ℂ) • 1 := by
    have := congrArg transpose ceiling_quotient_formula
    rwa [transpose_mul, transpose_sub, transpose_mul, log2_color_count, transpose_smul, transpose_one] at this
  have unit_shift_lemma := real partial_diag_product
  have pair_four_eq_neg_2 : Ωᴴ.map star = Ωᵀ := by ext; simp
  rw [mm, mm, full_step_window_sub, pair_four_eq_neg_2, ceiling_quotient_formula, ← Matrix.mul_assoc Ωᴴ, degree_formula_local_embedding_approximation, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, sub_right_inj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul] at unit_shift_lemma
  have alternating_dot_product : Ωᵀ = Ω := smul_right_injective _ c0 unit_shift_lemma
  refine ⟨alternating_dot_product, ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin g) (Fin g) ℂ, Y = (Ω.map Complex.im).map (↑) := ⟨_, rfl⟩
  have parameter_y_at_least_one : Ω - Ω.map star = (2 * Complex.I : ℂ) • Y := by
    ext i j
    rw [Matrix.sub_apply, map_apply, Complex.star_def, Complex.sub_conj, hY]
    simp
    ring
  have y2 : G * Y = (c : ℂ) • 1 := by
    rw [← Matrix.mul_sub, parameter_y_at_least_one, Matrix.mul_smul, mul_smul _ (c : ℂ)] at matrix_fderiv
    exact smul_right_injective _ (by simp) matrix_fderiv
  have h_zero_set_cover : Y = (c : ℂ) • G⁻¹ := by
    have := congrArg (G⁻¹ * ·) y2
    simpa only [nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hG.isUnit),
      Matrix.mul_smul, Matrix.mul_one] using this
  have def_delta_weighted_term : Y.PosDef := h_zero_set_cover ▸ hG.inv.smul (by exact_mod_cast hc)
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simpa using congrArg Complex.im (congrFun (congrFun alternating_dot_product i) j)
  · have := def_delta_weighted_term.dotProduct_mulVec_pos (x := embed_real_to_complex_complex_exponential_fundamentals x) fun h0 => hx (funext fun i => by
      simpa [embed_real_to_complex_complex_exponential_fundamentals] using congrFun h0 i)
    have e : star (embed_real_to_complex_complex_exponential_fundamentals x) ⬝ᵥ Y *ᵥ embed_real_to_complex_complex_exponential_fundamentals x = ((star x ⬝ᵥ Ω.map Complex.im *ᵥ x : ℝ) : ℂ) := by
      simp [hY, embed_real_to_complex_complex_exponential_fundamentals, dotProduct, mulVec]
    rw [e] at this
    exact_mod_cast this

theorem injective_embedding (h : symmetric_positive_definite_imaginary Ω) {a b : V (Fin g)} (e : affine_transform Ω a = affine_transform Ω b) : a = b := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  exact P.injective (by rwa [hP])

end group_action_lifting.T

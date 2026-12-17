import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.matrix_polynomial_tools.pseudo_inverse_gram_schmidt

variable {N M k : ℕ}

def pseudo_inverse_matrix (F : Fin k → complex_vector_main_multivariable_approximation N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i a => F a i) * ((Matrix.of fun i a => F a i)ᴴ * Matrix.of (fun i a => F a i))⁻¹ *
    (Matrix.of fun i a => F a i)ᴴ

private def sup_map_matrix (F : Fin k → complex_vector_main_multivariable_approximation N) : Matrix (Fin N) (Fin k) ℂ := Matrix.of fun i a => F a i

private lemma pseudo_inverse_via_matrix_of_vectors (F : Fin k → complex_vector_main_multivariable_approximation N) :
    pseudo_inverse_matrix F = sup_map_matrix F * ((sup_map_matrix F)ᴴ * sup_map_matrix F)⁻¹ * (sup_map_matrix F)ᴴ := rfl

private lemma matrix_vector_mul_as_linear_combination (F : Fin k → complex_vector_main_multivariable_approximation N) (c : Fin k → ℂ) : sup_map_matrix F *ᵥ c = ∑ a, c a • F a := by
  ext i
  simp [sup_map_matrix, mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma matrix_vector_in_span (F : Fin k → complex_vector_main_multivariable_approximation N) (c : Fin k → ℂ) :
    sup_map_matrix F *ᵥ c ∈ Submodule.span ℂ (Set.range F) := by
  rw [matrix_vector_mul_as_linear_combination]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private lemma gram_determinant_nonzero_pseudo_inverse_gram_schmidt {F : Fin k → complex_vector_main_multivariable_approximation N} (hF : LinearIndependent ℂ F) :
    ((sup_map_matrix F)ᴴ * sup_map_matrix F).det ≠ 0 := by
  intro h
  obtain ⟨v, boolean_component_weight, cons_le_sum_pairs⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h1 : star (sup_map_matrix F *ᵥ v) ⬝ᵥ (sup_map_matrix F *ᵥ v) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, cons_le_sum_pairs, dotProduct_zero]
  have h2 : sup_map_matrix F *ᵥ v = 0 := dotProduct_star_self_eq_zero.mp h1
  rw [matrix_vector_mul_as_linear_combination] at h2
  exact boolean_component_weight (funext (Fintype.linearIndependent_iff.mp hF v h2))

theorem pseudo_inverse_projects_into_span (F : Fin k → complex_vector_main_multivariable_approximation N) (V : complex_vector_main_multivariable_approximation N) :
    pseudo_inverse_matrix F *ᵥ V ∈ Submodule.span ℂ (Set.range F) := by
  rw [pseudo_inverse_via_matrix_of_vectors, ← mulVec_mulVec, ← mulVec_mulVec]
  exact matrix_vector_in_span _ _

theorem pseudo_inverse_fixes_span {F : Fin k → complex_vector_main_multivariable_approximation N} (hF : LinearIndependent ℂ F) {W : complex_vector_main_multivariable_approximation N}
    (hW : W ∈ Submodule.span ℂ (Set.range F)) : pseudo_inverse_matrix F *ᵥ W = W := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hW
  rw [← matrix_vector_mul_as_linear_combination, mulVec_mulVec, pseudo_inverse_via_matrix_of_vectors,
    show sup_map_matrix F * ((sup_map_matrix F)ᴴ * sup_map_matrix F)⁻¹ * (sup_map_matrix F)ᴴ * sup_map_matrix F =
      sup_map_matrix F * (((sup_map_matrix F)ᴴ * sup_map_matrix F)⁻¹ * ((sup_map_matrix F)ᴴ * sup_map_matrix F)) by simp only [Matrix.mul_assoc],
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (gram_determinant_nonzero_pseudo_inverse_gram_schmidt hF)), Matrix.mul_one]

private lemma gram_schmidt_of_spanned_eq_gram_schmidt {F F' : Fin k → complex_vector_main_multivariable_approximation N} (hF' : LinearIndependent ℂ F')
    (h : ∀ a, F a ∈ Submodule.span ℂ (Set.range F')) : pseudo_inverse_matrix F' * sup_map_matrix F = sup_map_matrix F := by
  ext i a
  have := congrFun (pseudo_inverse_fixes_span hF' (h a)) i
  simpa [sup_map_matrix, mul_apply, mulVec, dotProduct] using this

private lemma gram_schmidt_is_hermitian (F : Fin k → complex_vector_main_multivariable_approximation N) : (pseudo_inverse_matrix F)ᴴ = pseudo_inverse_matrix F := by
  simp [pseudo_inverse_via_matrix_of_vectors, conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc]

private lemma gram_schmidt_of_subspan_eq_gram_schmidt {F F' : Fin k → complex_vector_main_multivariable_approximation N} (hF' : LinearIndependent ℂ F')
    (h : Submodule.span ℂ (Set.range F) ≤ Submodule.span ℂ (Set.range F')) :
    pseudo_inverse_matrix F' * pseudo_inverse_matrix F = pseudo_inverse_matrix F := by
  rw [pseudo_inverse_via_matrix_of_vectors F, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    gram_schmidt_of_spanned_eq_gram_schmidt hF' fun a => h (Submodule.subset_span ⟨a, rfl⟩)]

theorem gram_schmidt_eq_of_same_span {F F' : Fin k → complex_vector_main_multivariable_approximation N} (hF : LinearIndependent ℂ F) (hF' : LinearIndependent ℂ F')
    (h : Submodule.span ℂ (Set.range F) = Submodule.span ℂ (Set.range F')) : pseudo_inverse_matrix F = pseudo_inverse_matrix F' := by
  calc pseudo_inverse_matrix F = (pseudo_inverse_matrix F' * pseudo_inverse_matrix F)ᴴ := by
        rw [gram_schmidt_of_subspan_eq_gram_schmidt hF' h.le, gram_schmidt_is_hermitian]
    _ = pseudo_inverse_matrix F * pseudo_inverse_matrix F' := by
        rw [conjTranspose_mul, gram_schmidt_is_hermitian, gram_schmidt_is_hermitian]
    _ = pseudo_inverse_matrix F' := gram_schmidt_of_subspan_eq_gram_schmidt hF h.ge

theorem gram_schmidt_continuous {X : Type} [TopologicalSpace X] {F : X → Fin k → complex_vector_main_multivariable_approximation N} {x : X}
    (hc : ContinuousAt F x) (hF : LinearIndependent ℂ (F x)) : ContinuousAt (fun x => pseudo_inverse_matrix (F x)) x := by
  have hcols : Continuous fun F : Fin k → complex_vector_main_multivariable_approximation N => sup_map_matrix F :=
    continuous_matrix fun i a => (continuous_apply i).comp (continuous_apply a)
  have hG : Continuous fun F : Fin k → complex_vector_main_multivariable_approximation N => (sup_map_matrix F)ᴴ * sup_map_matrix F :=
    hcols.matrix_conjTranspose.matrix_mul hcols
  have hinv : ContinuousAt (fun F : Fin k → complex_vector_main_multivariable_approximation N => ((sup_map_matrix F)ᴴ * sup_map_matrix F)⁻¹) (F x) := by
    refine (continuousAt_matrix_inv _ ?_).comp hG.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (gram_determinant_nonzero_pseudo_inverse_gram_schmidt hF)
  have hΦ : Continuous fun p : Matrix (Fin N) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ => p.1 * p.2 * p.1ᴴ :=
    (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_conjTranspose
  have h_lift_preserves_pair : ContinuousAt (fun F : Fin k → complex_vector_main_multivariable_approximation N => (sup_map_matrix F, ((sup_map_matrix F)ᴴ * sup_map_matrix F)⁻¹)) (F x) :=
    hcols.continuousAt.prodMk hinv
  have hP : ContinuousAt (fun F : Fin k → complex_vector_main_multivariable_approximation N => pseudo_inverse_matrix F) (F x) :=
    ContinuousAt.comp (g := fun p : Matrix (Fin N) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ => p.1 * p.2 * p.1ᴴ)
      (f := fun F : Fin k → complex_vector_main_multivariable_approximation N => (sup_map_matrix F, ((sup_map_matrix F)ᴴ * sup_map_matrix F)⁻¹)) hΦ.continuousAt h_lift_preserves_pair
  exact ContinuousAt.comp (g := fun F : Fin k → complex_vector_main_multivariable_approximation N => pseudo_inverse_matrix F) hP hc

def rank_one_correction_matrix (y : complex_vector_main_multivariable_approximation M) : Matrix (Fin M) (Fin M) ℂ :=
  ((squared_norm_sum_main_multivariable_approximation y : ℂ))⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) - ((squared_norm_sum_main_multivariable_approximation y : ℂ) ^ 2)⁻¹ • vecMulVec y (star y)

private lemma star_dot_self_eq_quadratic_form (w : complex_vector_main_multivariable_approximation M) : star w ⬝ᵥ w = (squared_norm_sum_main_multivariable_approximation w : ℂ) := by
  simp [dotProduct, squared_norm_sum_main_multivariable_approximation, Complex.conj_mul']

theorem rank_one_correction_quadratic_form_identity (y w : complex_vector_main_multivariable_approximation M) : star w ⬝ᵥ rank_one_correction_matrix y *ᵥ w = (normalized_schur_complement y w : ℂ) := by
  have h1 : star w ⬝ᵥ y = star (star y ⬝ᵥ w) := star_dotProduct w y
  simp only [rank_one_correction_matrix, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, star_dot_self_eq_quadratic_form, h1]
  rw [Complex.star_def, Complex.mul_conj', normalized_schur_complement]
  by_cases hy : squared_norm_sum_main_multivariable_approximation y = 0
  · simp [hy]
  · push_cast
    field_simp

theorem rank_one_correction_is_pos_semi_def (hG : weight_bound_properties) {y : complex_vector_main_multivariable_approximation M} (hy : y ≠ 0) : (rank_one_correction_matrix y).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [IsHermitian, rank_one_correction_matrix, conjTranspose_sub, conjTranspose_smul]
  · rw [rank_one_correction_quadratic_form_identity]
    exact_mod_cast (((hG M 0).2 y hy).2 x).2.1

private lemma norm_sq_nonzero {y : complex_vector_main_multivariable_approximation M} (hy : y ≠ 0) : squared_norm_sum_main_multivariable_approximation y ≠ 0 := by
  intro h
  apply hy
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h i (Finset.mem_univ i)
  simpa using this

theorem rank_one_correction_continuous {y : complex_vector_main_multivariable_approximation M} (hy : y ≠ 0) : ContinuousAt rank_one_correction_matrix y := by
  have hc : Continuous fun y : complex_vector_main_multivariable_approximation M => (squared_norm_sum_main_multivariable_approximation y : ℂ) := by
    unfold squared_norm_sum_main_multivariable_approximation
    fun_prop
  have kernel_nonzero : (squared_norm_sum_main_multivariable_approximation y : ℂ) ≠ 0 := by exact_mod_cast norm_sq_nonzero hy
  change ContinuousAt (fun y : complex_vector_main_multivariable_approximation M => ((squared_norm_sum_main_multivariable_approximation y : ℂ))⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) -
    ((squared_norm_sum_main_multivariable_approximation y : ℂ) ^ 2)⁻¹ • vecMulVec y (star y)) y
  exact ((hc.continuousAt.inv₀ kernel_nonzero).smul continuousAt_const).sub
    (((hc.continuousAt.pow 2).inv₀ (pow_ne_zero 2 kernel_nonzero)).smul
      (continuous_id.matrix_vecMulVec continuous_star).continuousAt)

theorem matrix_eq_of_quadratic_forms_eq {A B : Matrix (Fin M) (Fin M) ℂ}
    (h : ∀ V, star V ⬝ᵥ A *ᵥ V = star V ⬝ᵥ B *ᵥ V) : A = B := by
  rw [← sub_eq_zero]
  set D := A - B
  have hq : ∀ V, star V ⬝ᵥ D *ᵥ V = 0 := fun V => by simp [D, sub_mulVec, dotProduct_sub, h V]
  have hb : ∀ u v : complex_vector_main_multivariable_approximation M, star u ⬝ᵥ D *ᵥ v = 0 := by
    intro u v
    have e1 := hq (u + v)
    have e2 := hq (u + I • v)
    simp only [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hq u, hq v, smul_eq_mul, Complex.star_def, Complex.conj_I, mul_zero, add_zero,
      zero_add] at e1 e2
    linear_combination (e1 - I * e2) / 2 +
      (star u ⬝ᵥ D *ᵥ v - star v ⬝ᵥ D *ᵥ u) / 2 * Complex.I_sq
  ext i j
  have := hb (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec_single, single_dotProduct] using this

theorem conjugate_transpose_pullback_quadratic_form (A : Matrix (Fin M) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ)
    (V : complex_vector_main_multivariable_approximation N) : star V ⬝ᵥ (Aᴴ * Q * A) *ᵥ V = star (A *ᵥ V) ⬝ᵥ Q *ᵥ (A *ᵥ V) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.matrix_polynomial_tools.pseudo_inverse_gram_schmidt

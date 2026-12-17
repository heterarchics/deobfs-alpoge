import Proofs.local_section_smoothness

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.local_biholomorphism_and_approximability
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {f : Fin n → X → ℂ} {h : X → ℂ}

theorem det_continuous {A : X → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, U.polynomial_growth_holomorphic fun x => A x i j) :
    U.polynomial_growth_holomorphic fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact regular_finset_sum fun s _ => bounded_product_v2 (regular_constant_function _) (regular_finset_prod fun i _ => hA _ _)

theorem det_eq_matrix_det_of_continuous_linear_map (A : complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation n) : A.det = (Matrix.of fun i j => A (Pi.single j 1) i).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1

private theorem has_fderiv_at_div {u v : complex_vector_main_multivariable_approximation n → ℂ} {ξ : complex_vector_main_multivariable_approximation n} (hu : DifferentiableAt ℂ u ξ)
    (fatou_component : DifferentiableAt ℂ v ξ) (h₀ : v ξ ≠ 0) : HasFDerivAt (fun ζ => u ζ / v ζ)
      ((v ξ)⁻¹ ^ 2 • (v ξ • fderiv ℂ u ξ - u ξ • fderiv ℂ v ξ)) ξ := by
  have h := hu.hasFDerivAt.mul ((hasDerivAt_inv h₀).comp_hasFDerivAt ξ fatou_component.hasFDerivAt)
  simp only [div_eq_mul_inv]
  refine HasFDerivAt.congr_fderiv h (ContinuousLinearMap.ext fun w => ?_)
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, Function.comp_apply]
  field_simp
  ring

theorem fderiv_det_quotient_local_bound (pa : local_derivative_factorization) (hU : U.valid_branch_chart) (hf : ∀ i, U.polynomial_growth_holomorphic (f i)) (hh : U.polynomial_growth_holomorphic h) :
    ∃ K, U.polynomial_growth_holomorphic K ∧ ∀ O σ, U.local_section O σ → ∀ ξ ∈ O, h (σ ξ) ≠ 0 →
      (fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ).det = K (σ ξ) * (h (σ ξ))⁻¹ ^ (2 * n) := by
  choose D hD hD' using fun i => pa n X U (f i) hU (hf i)
  obtain ⟨E, hE, h_k_exists_2⟩ := pa n X U h hU hh
  refine ⟨fun x => (Matrix.of fun i j => h x * D i j x - f i x * E j x).det,
    det_continuous fun i j => regular_sub (bounded_product_v2 hh (hD i j)) (bounded_product_v2 (hf i) (hE j)),
    fun O σ hσ ξ hξ h₀ => ?_⟩
  have hO := hσ.1.mem_nhds hξ
  have hd := hasFDerivAt_pi.2 fun i => has_fderiv_at_div (((hf i).1 O σ hσ).differentiableAt hO)
    ((hh.1 O σ hσ).differentiableAt hO) h₀
  have e : (Matrix.of fun i j => fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ (Pi.single j 1) i) =
      (h (σ ξ))⁻¹ ^ 2 • Matrix.of fun i j => h (σ ξ) * D i j (σ ξ) - f i (σ ξ) * E j (σ ξ) := by
    ext i j
    rw [show fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ = _ from hd.fderiv]
    simp [hD' i O σ hσ ξ hξ j, h_k_exists_2 O σ hσ ξ hξ j]
  rw [det_eq_matrix_det_of_continuous_linear_map, e, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm]

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.local_biholomorphism_and_approximability

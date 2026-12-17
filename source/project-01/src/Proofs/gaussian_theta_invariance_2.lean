import Proofs.lattice_congruence_analytic
import Proofs.theta_two_modular
import Proofs.gaussian_sum_theta
import Proofs.gaussian_theta_transitivity

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.theta_function_gaussian_sum_identities

open Complex Matrix ring_automorphism_lifting.K matrix_quadratic_forms_2

variable {g : ℕ} {ι : Type} [Fintype ι]

theorem theta_structure_translation_invariance {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
    (h : theta_structure_matrix_quadratic_forms f Λ) (w₀ : Fin g → ℂ) : theta_structure_matrix_quadratic_forms (fun w => f (w + w₀)) Λ where
  differentiable := h.differentiable.comp (differentiable_id.add_const w₀)
  ne_zero z := h.ne_zero (z + w₀)
  fderiv_condition z t c e := by
    rw [fderiv_comp_add_right] at e
    exact h.fderiv_condition (z + w₀) t c e
  fibre z w := by
    rw [h.fibre (z + w₀) (w + w₀), add_sub_add_right_eq_sub]
  compact := by
    obtain ⟨K, hK, hc⟩ := h.compact
    refine ⟨(fun x => x - w₀) '' K, hK.image (continuous_id.sub continuous_const), fun z => ?_⟩
    obtain ⟨w, hw, hm⟩ := hc (z + w₀)
    refine ⟨w - w₀, ⟨w, hw, rfl⟩, ?_⟩
    rwa [show z - (w - w₀) = z + w₀ - w by abel]

private def key_scalar_expression (c : derivation_rank_kernel_structure g 2) : ℂ :=
  ex (-(first_component_normalized 2 c ⬝ᵥ second_component_normalized 2 c))

private theorem gaussian_exponent_nonzero (c : derivation_rank_kernel_structure g 2) : key_scalar_expression c ≠ 0 :=
  complex_exp_ne_zero_complex_exponential_fundamentals _

private theorem gaussian_matrix_identity {Ω : Matrix (Fin g) (Fin g) ℂ} (sym_implies : Ω.IsSymm) (w : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g 2) :
    discrete_gaussian_lattice 2 Ω w c = key_scalar_expression c * theta_function_gaussian_theta_transformations_3 2 Ω ((2 : ℂ) • w) c := by
  rw [gaussian_sum_symmetry_identity sym_implies w c]
  simp [key_scalar_expression, theta_function_gaussian_theta_transformations_3]

private theorem gaussian_proportionality_equivalence {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} (sym_implies : Ω.IsSymm)
    (h_is_symm_3 : Ω'.IsSymm) (w w' : Fin g → ℂ) (a : ℂ) :
    discrete_gaussian_lattice 2 Ω w = a • discrete_gaussian_lattice 2 Ω' w' ↔
      theta_function_gaussian_theta_transformations_3 2 Ω ((2 : ℂ) • w) = a • theta_function_gaussian_theta_transformations_3 2 Ω' ((2 : ℂ) • w') := by
  constructor <;> intro e <;> funext c <;> have e' := congrFun e c <;>
    simp only [Pi.smul_apply, smul_eq_mul, gaussian_matrix_identity sym_implies, gaussian_matrix_identity h_is_symm_3] at e' ⊢
  · exact mul_left_cancel₀ (gaussian_exponent_nonzero c) (by rw [e']; ring)
  · rw [e']; ring

theorem theta_equivalence_is_affine : theta_equiv_is_affine := by
  intro g τ τ' hτ hτ' h_tau_eq
  have h : symmetric_positive_definite_imaginary τ := hτ
  have h' : symmetric_positive_definite_imaginary τ' := hτ'
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  have k : ∀ w, ∃ w', ∃ a : ℂ, discrete_gaussian_lattice 2 τ w = a • discrete_gaussian_lattice 2 τ' w' := by
    intro w
    obtain ⟨z', κ, hκ, e⟩ := h_tau_eq ((2 : ℂ) • w)
    refine ⟨(2 : ℂ)⁻¹ • z', κ⁻¹, (gaussian_proportionality_equivalence h.1 h'.1 _ _ _).2 ?_⟩
    rw [smul_inv_smul₀ two, e, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  obtain ⟨w₀, a₀, e₀⟩ := k 0
  have emb' := theta_structure_translation_invariance (theta_two_modular_property h') w₀
  have k' : ∀ w, ∃ w', ∃ a : ℂ, discrete_gaussian_lattice 2 τ w = a • (fun v => discrete_gaussian_lattice 2 τ' (v + w₀)) w' := by
    intro w
    obtain ⟨w', a, e⟩ := k w
    exact ⟨w' - w₀, a, by simpa using e⟩
  obtain ⟨T, -, hT⟩ := (theta_two_modular_property h).lattice_linear_equiv emb' k' ⟨a₀, by simpa using e₀⟩
  refine ⟨LinearMap.toMatrix' T.toLinearMap, (2 : ℂ) • w₀, fun z => ?_⟩
  obtain ⟨a, e⟩ := hT ((2 : ℂ)⁻¹ • z)
  have e2 := (gaussian_proportionality_equivalence h.1 h'.1 _ _ a).1 e
  rw [smul_inv_smul₀ two, smul_add, ← map_smul, smul_inv_smul₀ two] at e2
  have ha : a ≠ 0 := by
    rintro rfl
    exact (theta_two_modular_property h).ne_zero _ (by rw [e, zero_smul])
  refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
  rw [LinearMap.toMatrix'_mulVec, e2, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rfl

end bounded_height_framework_2.gaussian_theta_transformations.theta_function_gaussian_sum_identities

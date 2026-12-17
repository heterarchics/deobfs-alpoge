import Mathlib
import Proofs.bounded_homogeneous_matrix_bounds
import Proofs.hermitian_matrix_properties
import Proofs.slice_lie_algebra
import Proofs.anticommuting_matrix_identities
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix

private lemma differentiable_at_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) (x : E) (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma differentiable_at_matrix_det {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) :
    DifferentiableAt ℂ (fun w => (F w).det) x := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact (differentiableAt_const _).mul
    (differentiable_at_finset_prod _ (fun i w => F w (σ i) i) x fun i _ => hF _ _)

private lemma differentiable_at_matrix_adjugate_entry {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine differentiable_at_matrix_det (fun w => (F w).updateRow j (Pi.single i 1)) x fun a b => ?_
  by_cases h : a = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne h]
    exact hF a b

private lemma differentiable_at_matrix_inverse_entry {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (differentiability_of_matrix_determinant : (F x).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((differentiable_at_matrix_det F x hF).inv differentiability_of_matrix_determinant).mul (differentiable_at_matrix_adjugate_entry F x hF i j)

theorem main_result_10 : coeff_map_ideal_image := by
  intro g 𝔩 τ₀ hN
  have h₀ : τ₀ ∈ symm_implies g := hN.1
  obtain ⟨co_intertwining, h_intertwining_2, h_intertwining_4, hconv, ⟨O, hO, hdisc⟩, h_bound_108, -⟩ := cayley_transform_continuity_main g τ₀ h₀
  obtain ⟨-, -, -, h7⟩ := slice_lie_algebra_structure_instance g τ₀ h₀
  obtain ⟨group_action_jet_smoothness, -, hrank, -⟩ := h7 𝔩 hN
  let b : Module.Basis (Fin (product_height 𝔩 τ₀)) ℂ (slice 𝔩 τ₀) := Module.finBasisOfFinrankEq ℂ _ hrank
  let E : (Fin (product_height 𝔩 τ₀) → ℂ) →ₗ[ℂ] triplet_structure g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let E' : (Fin (product_height 𝔩 τ₀) → ℂ) →L[ℂ] (Fin g → Fin g → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ E)
  have h_k_exists_3 : ∀ w, E' w = E w := fun w => rfl
  have h_eval_in_a_2 : ∀ w, E w ∈ slice 𝔩 τ₀ := fun w => (b.equivFun.symm w).2
  have h_injective_24 : Function.Injective E := Subtype.val_injective.comp b.equivFun.symm.injective
  have continuous_e : Continuous E := E'.continuous
  have h_is_symm_5 : ∀ w, (E w).IsSymm := fun w => ((group_action_jet_smoothness _).1 (h_eval_in_a_2 w)).1
  have disc_formula : ∀ w (i j : Fin g), DifferentiableAt ℂ (fun w => E w i j) w := fun w i j =>
    differentiableAt_pi.1 (differentiableAt_pi.1 E'.differentiableAt i) j
  have hD : E ⁻¹' p_adic_norm_bound τ₀ = E ⁻¹' O := by
    ext w
    simp [hdisc, h_is_symm_5 w]
  have d_def_2 : IsOpen (E ⁻¹' p_adic_norm_bound τ₀) := hD ▸ continuous_e.isOpen_preimage _ hO
  have hD0 : (0 : Fin (product_height 𝔩 τ₀) → ℂ) ∈ E ⁻¹' p_adic_norm_bound τ₀ := by
    show E 0 ∈ p_adic_norm_bound τ₀
    rw [map_zero, ← h_intertwining_4]
    exact (co_intertwining τ₀ h₀).1
  have hdiff : ∀ w ∈ E ⁻¹' p_adic_norm_bound τ₀,
      DifferentiableAt ℂ (fun w (i j : Fin g) => inverse_cayley_shift τ₀ (E w) i j) w := by
    intro w hw
    rw [differentiableAt_pi]
    intro i
    rw [differentiableAt_pi]
    intro j
    simp only [inverse_cayley_shift, Matrix.add_apply]
    exact (differentiableAt_const _).add (differentiable_at_matrix_inverse_entry
      (fun w => (τ₀ - conjugate_tau τ₀)⁻¹ + E w) w (fun a c => (differentiableAt_const _).add (disc_formula w a c))
      (h_intertwining_2 (E w) hw).2.2 i j)
  have h_det_ne_zero_10 : (τ₀ - conjugate_tau τ₀).det ≠ 0 := by
    intro h
    have := (h_intertwining_2 (E 0) hD0).2.2
    rw [map_zero, add_zero, Matrix.det_nonsing_inv, h, Ring.inverse_zero] at this
    exact this rfl
  refine ⟨E ⁻¹' p_adic_norm_bound τ₀, fun w => inverse_cayley_shift τ₀ (E w),
    ⟨d_def_2, hconv.linear_preimage (E.restrictScalars ℝ), hD0, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show inverse_cayley_shift τ₀ (E 0) = τ₀
    rw [map_zero, ← h_intertwining_4]
    exact (co_intertwining τ₀ h₀).2
  · exact fun w hw => (hdiff w hw).differentiableWithinAt
  · ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hu := h_intertwining_2 (E w) hw
      exact (slice_membership_via_cayley_transform g 𝔩 τ₀ hN _ hu.1).2 (by rw [hu.2.1]; exact h_eval_in_a_2 w)
    · intro hτ
      have h_tendsto_12 : τ ∈ symm_implies g := hτ.1
      have slice_membership := (slice_membership_via_cayley_transform g 𝔩 τ₀ hN τ h_tendsto_12).1 hτ
      have hE : E (b.equivFun ⟨co τ₀ τ, slice_membership⟩) = co τ₀ τ := by simp [E]
      refine ⟨b.equivFun ⟨co τ₀ τ, slice_membership⟩, ?_, ?_⟩
      · show E _ ∈ p_adic_norm_bound τ₀
        rw [hE]
        exact (co_intertwining τ h_tendsto_12).1
      · show inverse_cayley_shift τ₀ (E _) = τ
        rw [hE]
        exact (co_intertwining τ h_tendsto_12).2
  · obtain ⟨F, hF⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h_injective_24)
    refine ⟨fun τ => F (co τ₀ τ), (LinearMap.continuous_of_finiteDimensional F).comp_continuousOn h_bound_108,
      fun w hw => ?_⟩
    show F (co τ₀ (inverse_cayley_shift τ₀ (E w))) = w
    rw [(h_intertwining_2 (E w) hw).2.1]
    exact LinearMap.congr_fun hF w
  · let ψ : (Fin g → Fin g → ℂ) → (Fin g → Fin g → ℂ) := fun X i j =>
      ((Matrix.of X - conjugate_tau τ₀)⁻¹ - (τ₀ - conjugate_tau τ₀)⁻¹) i j
    have phi_zero : (fun (i j : Fin g) => inverse_cayley_shift τ₀ (E 0) i j) = τ₀ := by
      rw [map_zero, ← h_intertwining_4, (co_intertwining τ₀ h₀).2]
    have h_diff_on_ball : DifferentiableAt ℂ ψ (fun (i j : Fin g) => inverse_cayley_shift τ₀ (E 0) i j) := by
      rw [differentiableAt_pi]
      intro i
      rw [differentiableAt_pi]
      intro j
      simp only [ψ, Matrix.sub_apply]
      refine DifferentiableAt.sub ?_ (differentiableAt_const _)
      refine differentiable_at_matrix_inverse_entry (fun X => Matrix.of X - conjugate_tau τ₀) _ (fun a c => ?_) ?_ i j
      · simp only [Matrix.sub_apply, Matrix.of_apply]
        exact DifferentiableAt.sub (by fun_prop) (differentiableAt_const _)
      · rw [phi_zero]
        exact h_det_ne_zero_10
    have hcomp : ψ ∘ (fun w (i j : Fin g) => inverse_cayley_shift τ₀ (E w) i j) =ᶠ[nhds 0] E' := by
      filter_upwards [d_def_2.mem_nhds hD0] with w hw
      show (co τ₀ (inverse_cayley_shift τ₀ (E w)) : Fin g → Fin g → ℂ) = E w
      rw [(h_intertwining_2 (E w) hw).2.1]
    have key : (fderiv ℂ ψ (fun (i j : Fin g) => inverse_cayley_shift τ₀ (E 0) i j)).comp
        (fderiv ℂ (fun w (i j : Fin g) => inverse_cayley_shift τ₀ (E w) i j) 0) = E' := by
      rw [← fderiv_comp 0 h_diff_on_ball (hdiff 0 hD0), hcomp.fderiv_eq, E'.fderiv]
    intro v v' h
    have := congrArg (fderiv ℂ ψ (fun (i j : Fin g) => inverse_cayley_shift τ₀ (E 0) i j)) h
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, key] at this
    exact h_injective_24 this

end matrix_quadratic_form_bounds

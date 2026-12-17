module
public import Proofs.gaussian_theta_kernel_transfer

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

private theorem ideal_membership_iff_vanishing_gaussian_theta_transformations_6 {g : ℕ} {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    P ∈ extended_vanishing_ideal L i τ M ↔ ∀ z, eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P = 0 := by
  unfold extended_vanishing_ideal
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := by
    ext a; rfl
  rw [hc] at h
  simp only [coe_eval₂Hom, Pi.zero_apply]
  exact iff_of_eq (congrArg (fun x => x = 0) h)

private theorem eval_aeval_composition_identity {g M : ℕ} (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ)
    (v : derivation_rank_kernel_structure g M → ℂ) :
    eval v (aeval (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P) =
      eval (fun c' => (ε (σ.symm c'))⁻¹ * v (σ.symm c')) P := by
  rw [aeval_def, algebraMap_eq]
  show eval v (eval₂ C _ P) = _
  rw [show eval v (eval₂ C (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P) =
      eval₂ ((eval v).comp C) ((eval v) ∘ fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P from
    MvPolynomial.eval₂_comp_left _ _ _ _]
  have hc : (eval v).comp C = RingHom.id ℂ := by ext a; simp
  rw [hc]
  congr 1
  funext c'
  simp

theorem main_implication_kernel_span_transfer : main_implication_gaussian_theta_transformations_3 := by
  intro g M L _ i s φ τ τ' σ ε hε h_phi h_ih_result_5 hiff hclosed F _ _ ρ hcone p hp existence_of_differentiable_determinant_function
  set p' : derivation_rank_kernel_structure g M → ℂ := fun c' => p (σ.symm c') / ε (σ.symm c') with h_p_def_3
  have hp' : p' ≠ 0 := by
    intro h0
    apply hp
    funext c
    have := congrFun h0 (σ c)
    simp only [h_p_def_3, Equiv.symm_apply_apply, Pi.zero_apply, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (hε c)
  have phi_comp_i_eq_s : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext h_phi
  have valuation_bound : ∀ P ∈ extended_vanishing_ideal ℂ (RingHom.id ℂ) τ' M, eval p' P = 0 := by
    intro P hP
    rw [ideal_membership_iff_vanishing_gaussian_theta_transformations_6] at hP
    set P₁ := aeval (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P with hP₁
    have twisted_eval_zero : ∀ z, eval (twisted_eval_gaussian_theta_transformations M τ' σ ε z) P₁ = 0 := by
      intro z
      rw [hP₁, eval_aeval_composition_identity]
      have boolean_component_weight : (fun c' => (ε (σ.symm c'))⁻¹ * twisted_eval_gaussian_theta_transformations M τ' σ ε z (σ.symm c')) =
          fun c' => theta_series_with_shift_gaussian_theta_transformations_3 M τ' z c' := by
        funext c'
        simp only [twisted_eval_gaussian_theta_transformations, Equiv.apply_symm_apply]
        rw [← mul_assoc, inv_mul_cancel₀ (hε _), one_mul]
      rw [boolean_component_weight]
      exact hP z
    have h_eval_eq_2 : eval p P₁ = eval p' P := by
      rw [hP₁, eval_aeval_composition_identity]
      have boolean_component_weight : (fun c' => (ε (σ.symm c'))⁻¹ * p (σ.symm c')) = p' := by
        funext c'
        simp only [h_p_def_3, div_eq_mul_inv, mul_comm]
      rw [boolean_component_weight]
    set P₂ := P₁.map (φ.symm : ℂ →+* ℂ) with hP₂
    have map_poly_eq_2 : P₂.map (φ : ℂ →+* ℂ) = P₁ := by
      rw [hP₂, MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
        ext x; simp
      rw [this, map_id]
    have p2_in_vanishing_ideal : P₂ ∈ extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M := by
      rw [ideal_membership_iff_vanishing_gaussian_theta_transformations_6]
      have := (hiff P₂).mpr (by rw [map_poly_eq_2]; exact twisted_eval_zero)
      intro z
      exact this z
    rw [← h_ih_result_5] at p2_in_vanishing_ideal
    have h_p1_in_map : P₁ ∈ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ))
        (Ideal.map (MvPolynomial.map i) (extended_vanishing_ideal L i τ M)) := by
      rw [← map_poly_eq_2]
      exact Ideal.mem_map_of_mem _ p2_in_vanishing_ideal
    have hle : Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ))
        (Ideal.map (MvPolynomial.map i) (extended_vanishing_ideal L i τ M)) ≤
          RingHom.ker (eval p) := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro Q hQ
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      rw [MvPolynomial.map_map, phi_comp_i_eq_s, eval_map]
      exact existence_of_differentiable_determinant_function Q (hcone ▸ hQ)
    have := hle h_p1_in_map
    rw [RingHom.mem_ker, h_eval_eq_2] at this
    exact this
  obtain ⟨z, κ, hκ, hz⟩ := hclosed p' hp' valuation_bound
  refine ⟨z, κ, hκ, ?_⟩
  funext c
  have h := hz (σ c)
  simp only [h_p_def_3, Equiv.symm_apply_apply] at h
  rw [div_eq_iff (hε c)] at h
  simp only [Pi.smul_apply, smul_eq_mul, twisted_eval_gaussian_theta_transformations]
  rw [h]
  ring

end bounded_height_framework.gaussian_theta_transformations

import Proofs.scaled_lattice_theta_pairing

namespace bounded_height_framework.gaussian_theta_transformations.Dual

theorem dual_statement_holds : dual_product_admissibility_alias := by
  intro _ g M hM τ hE hτ g' M' τ' J _ T hM' h_k_exists_2 hτ' hT σ z w hzw
  have t := theta_analytic_properties.tor hM hE hτ
  have t' := theta_analytic_properties.tor hM' h_k_exists_2 hτ'
  have hcomp : (σ : ℂ →+* ℂ).comp (algebraMap dual_algebraic_closure_Q ℂ) = algebraMap dual_algebraic_closure_Q ℂ := RingHom.ext fun a => σ.commutes a
  obtain ⟨p, d, hhom, kernel_nonzero, hp⟩ := t.f_is_additive t' (LinearMap.toContinuousLinearMap T)
    (fun z hz => (theta_analytic_properties.scaled_lattice_membership_dual_split_lattice _).2 (hT z fun j => (theta_analytic_properties.scaled_lattice_membership_dual_split_lattice _).1 (hz j))) w
  choose κ hκ using hzw
  have infinite_place_coefficient_data : ∀ j, κ j ≠ 0 := fun j h0 => t.ne (z j) (funext fun i => by
    have e := congrFun (hκ j) i
    rw [h0, zero_smul] at e
    exact (map_eq_zero_iff σ σ.injective).1 e)
  obtain ⟨s, s₀, hs⟩ := vanishing_ideal_cone_geometry.polynomial_evaluation_scaling.weighted_homogeneous_eval_scaling_exists (ι := fun _ : J => derivation_rank_kernel_structure g M) (algebraMap dual_algebraic_closure_Q ℂ) infinite_place_coefficient_data d
  beta_reduce at kernel_nonzero hp
  obtain ⟨char_zero_extension, hcz⟩ := hp z
  obtain ⟨option_indexed_sequence, h_aeval_eq_submodule⟩ := hp w
  have key : ∀ k, σ (MvPolynomial.eval₂ (algebraMap dual_algebraic_closure_Q ℂ) (fun s => theta_series_with_shift_gaussian_theta_transformations_3 M τ (z s.1) s.2) (p k)) =
      s * MvPolynomial.eval₂ (algebraMap dual_algebraic_closure_Q ℂ) (fun s => theta_series_with_shift_gaussian_theta_transformations_3 M τ (w s.1) s.2) (p k) := fun k => by
    have e := MvPolynomial.eval₂_comp_left (σ : ℂ →+* ℂ) (algebraMap dual_algebraic_closure_Q ℂ)
      (fun s : (Σ _ : J, derivation_rank_kernel_structure g M) => theta_series_with_shift_gaussian_theta_transformations_3 M τ (z s.1) s.2) (p k)
    rw [hcomp] at e
    refine e.trans ((congrArg (fun x => MvPolynomial.eval₂ (algebraMap dual_algebraic_closure_Q ℂ) x (p k)) (funext fun s => ?_)).trans
      (hs _ _ (hhom k)))
    exact congrFun (hκ s.1) s.2
  have sigma_char_ext_ne_zero : σ char_zero_extension ≠ 0 := by
    intro h0
    rw [map_eq_zero_iff σ σ.injective] at h0
    apply kernel_nonzero
    funext k
    have e := key k
    rw [congrFun hcz k, h0, zero_smul, Pi.zero_apply, map_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left s₀
  refine ⟨(σ char_zero_extension)⁻¹ * (s * option_indexed_sequence), funext fun k => ?_⟩
  have e := key k
  rw [congrFun hcz k, congrFun h_aeval_eq_submodule k] at e
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, LinearMap.coe_toContinuousLinearMap'] at e
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination e

end bounded_height_framework.gaussian_theta_transformations.Dual

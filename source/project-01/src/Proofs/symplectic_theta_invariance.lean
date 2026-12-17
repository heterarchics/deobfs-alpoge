module

public import Proofs.theta_transformation_psd

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

private theorem weighted_homogeneous_scaling_gaussian_theta_transformations_3 {ι : Type*} (w : ι → ℕ) {G : MvPolynomial ι ℂ} {k : ℕ}
    (hG : G.IsWeightedHomogeneous w k) (h : ℂ) (x : ι → ℂ) :
    aeval (fun i => h ^ w i * x i) G = h ^ k * aeval x G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = k := hG (mem_support_iff.mp hd)
  rw [← hw, Finsupp.weight_apply]
  unfold Finsupp.prod Finsupp.sum
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    smul_eq_mul]
  simp only [mul_comm (w _)]
  ring

theorem alternative_path_implies_symplectic_invariance_gaussian_theta_transformations_2 : alternative_path_implies_symplectic_invariance_gaussian_theta_transformations_3 := by
  intro left_kernel_of_one_minus_eps g M hM omega1_relation γ hγ σ ζ hζ
  obtain ⟨term_muwijx, h_kernel_prop, h_left_kernel_7, -, hτ⟩ := left_kernel_of_one_minus_eps g M hM omega1_relation γ hγ
  refine ⟨σ.trans term_muwijx, fun c => ζ c * h_kernel_prop (σ c),
    fun c => by rw [mul_pow, hζ, h_left_kernel_7, one_mul], fun τ h_tendsto_11 => ?_⟩
  obtain ⟨h, hh, hθ, hW⟩ := hτ τ h_tendsto_11
  refine ⟨h, hh, fun k G hG => ?_⟩
  have complex_sign_to_zmod2 : theta_transformed σ ζ (fractional_linear_transformation γ τ) = fun i => h ^ multiplicity_on_sum_type g M i *
      theta_transformed (σ.trans term_muwijx) (fun c => ζ c * h_kernel_prop (σ c)) τ i := by
    funext i
    rcases i with c | f
    · simp only [theta_transformed, multiplicity_on_sum_type, Sum.elim_inl, hθ, Equiv.trans_apply, pow_one]
      ring
    · simp only [theta_transformed, multiplicity_on_sum_type, Sum.elim_inr, hW, Equiv.trans_apply,
        Finset.prod_mul_distrib]
      ring
  rw [complex_sign_to_zmod2, weighted_homogeneous_scaling_gaussian_theta_transformations_3 _ hG]

end bounded_height_framework_2.gaussian_theta_transformations

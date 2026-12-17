import Proofs.theta_abelian_heights
import Proofs.hermitian_bilinear_decomposition
import Proofs.c_function_cocycle_identities
import Proofs.teichmuller_polarization
set_option autoImplicit false

open group_action_lifting.T ring_automorphism_lifting.K Matrix
theorem theta_abelian_variety_heights.P.property_holds : theta_abelian_variety_heights.hermitian_form_existence := by
  intro g h Λ W N s hl
  obtain ⟨H, hH, k⟩ := theta_abelian_variety_heights.P.hermitian_form_exponential_identities.nonvanishing_on_sphere_implies_nonzero s.1 s.2
  replace k (a b) : (subfield_bounded_by_D_w H (affine_transform W a) (affine_transform W b)).im = 16 * sym a b := k a.1 a.2 b.1 b.2
  obtain ⟨f, d, e⟩ := c_function_identities.c_prime_is_valid s hH k
  obtain ⟨Λ', -, t⟩ := exists_perfect_closure_with_property s
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  have p (z w) : subfield_bounded_by_D_w (Nᴴ * H * N) z w = subfield_bounded_by_D_w H (N *ᵥ z) (N *ᵥ w) := theta_abelian_variety_heights.P.hermitian_form_exponential_identities.pull H N z w
  have v (a) : Complex.exp (Real.pi / 2 * f (affine_transform W a)) • discrete_gaussian_lattice 4 W (affine_transform W a) = Complex.exp (Real.pi / 2 * subfield_bounded_by_D_w H (affine_transform W a) (affine_transform W a)) • to_int_finsupp 4 W a := by
    rw [e, theta_abelian_variety_heights.P.hermitian_form_exponential_identities.exp_split_pi_i_16, s.gaussian_power_formula, smul_smul, ex]
  have fourier_transform_of_N : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z := (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  refine ⟨Nᴴ * H * N, fun z => Complex.exp (Real.pi / 2 * f (N *ᵥ z)) • discrete_gaussian_lattice 4 W (N *ᵥ z), ⟨isHermitian_conjTranspose_mul_mul N hH,
    (((d.comp fourier_transform_of_N).const_mul _).cexp).smul (t.diff.comp fourier_transform_of_N), fun l m => ⟨1, norm_one, fun z => ?_⟩⟩, fun z w b b' u u' => by rw [p, ← u, ← u', k],
    fun z b u => ⟨Complex.exp (Real.pi / 2 * subfield_bounded_by_D_w H (affine_transform W b) (affine_transform W b)), Complex.exp_ne_zero _, by beta_reduce; rw [← u]; exact v b⟩⟩
  obtain ⟨b, m, u⟩ := hl l m
  obtain ⟨l', rfl⟩ := c_function_identities.mem_implies_exists_l m
  obtain ⟨a, u'⟩ := P.surjective (N *ᵥ z)
  rw [hP] at u'
  beta_reduce
  rw [p, p, mulVec_add, ← u, ← u', v a, ← omega_form_additive, v, s.gaussian_even_power_shift (by decide), omega_form_additive, c_function_identities.bilinear_c_function_identities, c_function_identities.hermitian_symmetry_c_function_identities hH (affine_transform W a) (affine_transform W (lattice_span l')), smul_smul, smul_smul, ex,
    theta_abelian_variety_heights.P.hermitian_form_exponential_identities.e2 _ _ _ (k _ _)]

import Proofs.lattice_dual_pairing
import Proofs.proper_smooth_model
import Proofs.quadratic_form_lattice_matrix

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {h : ℕ} (W : Matrix (Fin h) (Fin h) ℂ)

noncomputable def theta_function_scaled (κ : ℂ) (k : ℕ) (z : phase_space_pair (Fin h)) (l : (Fin h →
    ℤ) × (Fin h → ℤ)) : ℂ :=
  κ * gauss_kernel_twist 1 (scaled_lattice_vector_matrix_quadratic_forms_3 k l) (gauss_sum_shifted W) z

structure complex_integral_structure (v : phase_space_pair (Fin h) →ₗ[ℝ] phase_space_pair (Fin h)) : Prop where
  complex : ∃ M : Matrix _ _ ℂ, ∀ a, shifted_momentum W (v a) = M *ᵥ shifted_momentum W a
  integral : ∀ l, ∃ m, v (cast_integer_to_real_pair l) = cast_integer_to_real_pair m

structure modular_form_data (R : Subring ℂ) (r t : ℕ) (B : phase_space_pair (Fin h) → phase_space_pair (Fin h) →
    ℝ) (F : phase_space_pair (Fin h) → ℂ) : Prop where
  gaussians_is_gaussian : ∃ (v : phase_space_pair (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ), Differentiable ℂ f ∧
    (∀ a, F a = complex_exponential_factor (v a ⬝ᵥ shifted_momentum W a) * f (shifted_momentum W a)) ∧ ∀ a b,
      v a ⬝ᵥ shifted_momentum W b = v b ⬝ᵥ shifted_momentum W a + B a b
  period : ∀ l x, complex_exponential_factor (B (r ^ 2 • cast_integer_to_real_pair l) x) * F (x + r ^ 2 • cast_integer_to_real_pair l) =
    ((-1) ^ (l.1 ⬝ᵥ l.2)) ^ t * F x
  value : ∀ (i : ℕ) l, F (scaled_lattice_vector_matrix_quadratic_forms_3 (r ^ i) l) ∈ R

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g h k j n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ}
    {R : Subring ℂ}
  {x z : phase_space_pair (Fin h)} {B B' : phase_space_pair (Fin h) → phase_space_pair (Fin h) →
    ℝ} {F G : phase_space_pair (Fin h) → ℂ} {v w : phase_space_pair (Fin h) →ₗ[ℝ] phase_space_pair (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : abelian_scheme_data g k Γ} {N Q' : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair
    (Fin h)} {Q : phase_space_pair (Fin h) →ₗ[ℝ] phase_space_pair (Fin g)}
  {q : ℕ}

private theorem pairing_is_integer_on_ker (φ : phase_space_pair (Fin h) →ₗ[ℝ] ℝ) :
    ∃ x, ∀ c, symplectic_form_gaussian_sum_identities x c = φ c := by
  refine ⟨(fun i => φ (0, Pi.single i 1), fun i => -φ (Pi.single i 1, 0)), fun c => ?_⟩
  have e : c = ∑ i, c.2 i • ((0, Pi.single i 1) : phase_space_pair (Fin h)) + ∑ i, c.1 i • (Pi.single i 1,
    0) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul]
  simp [symplectic_form_gaussian_sum_identities, dotProduct, mul_comm]

private theorem exists_complex_structure_map (hW : valid_kahler_potential W) :
    ∃ J : phase_space_pair (Fin h) → phase_space_pair (Fin h),
    (∀ a, shifted_momentum W (J a) = Complex.I • shifted_momentum W a) ∧
      (∀ a b, symplectic_form_gaussian_sum_identities (J a) b = symplectic_form_gaussian_sum_identities (J b) a) ∧
      ∀ a, symplectic_form_gaussian_sum_identities (J a) a = 0 → a = 0 := by
  obtain ⟨P, hP⟩ := hW.hermitian_positive_definite_diagonalization
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : phase_space_pair (Fin h) → phase_space_pair (Fin h), ∀ a,
    shifted_momentum W (J a) = Complex.I • shifted_momentum W a :=
    ⟨fun a => P.symm (Complex.I • P a), fun a => by rw [← hP, P.apply_symm_apply]⟩
  have im : ∀ a, (fun i => (shifted_momentum W a i).im) = W.map Complex.im *ᵥ a.1 := fun a => by
    rw [← imag_part_omega_map]
    funext i
    simp [shifted_momentum, embed_real_to_complex_gaussian_sum_identities]
  have re : ∀ a, (fun i => (shifted_momentum W a i).re) = W.map Complex.im *ᵥ (J a).1 := fun a => by
    rw [← im, left_kernel_of_one_minus_eps]
    funext i
    simp
  have LT_no_boundary_negative_pair : ∀ a, J (J a) = -a := fun a => P.injective (by
    rw [map_neg, hP, left_kernel_of_one_minus_eps, left_kernel_of_one_minus_eps, smul_smul, Complex.I_mul_I, neg_one_smul])
  have form : ∀ a b, symplectic_form_gaussian_sum_identities a b = a.1 ⬝ᵥ W.map Complex.im *ᵥ
    (J b).1 - b.1 ⬝ᵥ W.map Complex.im *ᵥ (J a).1 := by
    intro a b
    have e := congrArg Complex.re (symmetric_bilinear_form_swap hW.1 (embed_real_to_complex_gaussian_sum_identities a.1)
      (embed_real_to_complex_gaussian_sum_identities b.1))
    rw [← re, ← re]
    simp only [shifted_momentum, embed_real_to_complex_gaussian_sum_identities, dotProduct, Complex.re_sum, Complex.re_ofReal_mul,
      Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, mul_add, Finset.sum_add_distrib, symplectic_form_gaussian_sum_identities] at e ⊢
    rw [e, Finset.sum_congr rfl fun i _ => mul_comm (a.2 i) (b.1 i)]
    ring
  have swap : ∀ x y : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ y = y ⬝ᵥ W.map Complex.im *ᵥ x :=
    fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hW.1.map _).eq, dotProduct_comm]
  have value : ∀ a b, symplectic_form_gaussian_sum_identities (J a) b =
      (J a).1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 + b.1 ⬝ᵥ W.map Complex.im *ᵥ a.1 := fun a b => by
    rw [form, LT_no_boundary_negative_pair, Prod.fst_neg, mulVec_neg, dotProduct_neg, sub_neg_eq_add]
  refine ⟨J, left_kernel_of_one_minus_eps, fun a b => by rw [value, value, swap, swap b.1], fun a e => ?_⟩
  rw [value, add_eq_zero_iff_of_nonneg (by
    simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg (J a).1)
    (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg a.1)] at e
  have zero : ∀ x : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ x = 0 → x = 0 := fun x k => by
    by_contra ne
    exact (hW.2.dotProduct_mulVec_pos ne).ne' (by simpa using k)
  refine P.map_eq_zero_iff.1 (funext fun i => Complex.ext ?_ ?_)
  · simpa [hP, zero _ e.1] using congrFun (re a) i
  · simpa [hP, zero _ e.2] using congrFun (im a) i

private theorem commutes_with_complex_structure (hW : valid_kahler_potential W) {J : phase_space_pair (Fin g) →
    phase_space_pair (Fin g)} {J' : phase_space_pair (Fin h) → phase_space_pair (Fin h)}
    (left_kernel_of_one_minus_eps : ∀ a, shifted_momentum Ω (J a) = Complex.I • shifted_momentum Ω a) (hJ' : ∀ a,
      shifted_momentum W (J' a) = Complex.I • shifted_momentum W a)
    (hN : ∃ M : Matrix _ _ ℂ, ∀ a, shifted_momentum W (N a) = M *ᵥ shifted_momentum Ω a)
      (a : phase_space_pair (Fin g)) : N (J a) = J' (N a) := by
  obtain ⟨P, hP⟩ := hW.hermitian_positive_definite_diagonalization
  obtain ⟨M, hM⟩ := hN
  exact P.injective (by rw [hP, hM, left_kernel_of_one_minus_eps, hJ', hM, mulVec_smul])

theorem bilinear_form_injective (e : ∀ a, symplectic_form_gaussian_sum_identities x a = symplectic_form_gaussian_sum_identities z a) : x = z := by
  ext i
  · simpa [symplectic_form_gaussian_sum_identities, dotProduct, Pi.single_apply] using e (0, Pi.single i 1)
  · simpa [symplectic_form_gaussian_sum_identities, dotProduct, Pi.single_apply] using e (Pi.single i 1, 0)

theorem zero_map_is_complex_integral : complex_integral_structure W 0 := by
  refine ⟨⟨0, fun a => ?_⟩, fun _ => ⟨0, embedding_of_zero_is_zero.symm⟩⟩
  funext i
  simp [shifted_momentum, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct]

theorem complex_integral_structure.comp (boolean_component_weight : complex_integral_structure W v) (hw : complex_integral_structure W w) :
    complex_integral_structure W (v ∘ₗ w) := by
  obtain ⟨M, hM⟩ := boolean_component_weight.complex
  obtain ⟨M', hM'⟩ := hw.complex
  refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
  obtain ⟨m, e⟩ := hw.integral l
  rw [LinearMap.comp_apply, e]
  exact boolean_component_weight.integral m

theorem complex_integral_structure.exists_adjoint_wrt_form (boolean_component_weight : complex_integral_structure W v) (hW : valid_kahler_potential W) :
    ∃ w, complex_integral_structure W w ∧ ∀ a c, symplectic_form_gaussian_sum_identities (w a) c = symplectic_form_gaussian_sum_identities a (v c) := by
  choose u hu using fun a : phase_space_pair (Fin h) => pairing_is_integer_on_ker
    { toFun c := symplectic_form_gaussian_sum_identities a (v c)
      map_add' c d := by rw [map_add, bilinear_add_right_gaussian_sum_identities]
      map_smul' t c := by rw [map_smul, bilinear_smul_right]; rfl }
  replace hu : ∀ a c, symplectic_form_gaussian_sum_identities (u a) c = symplectic_form_gaussian_sum_identities a (v c) := hu
  let w : phase_space_pair (Fin h) →ₗ[ℝ] phase_space_pair (Fin h) :=
    { toFun := u
      map_add' a b := bilinear_form_injective fun c => by
        rw [bilinear_add_left_gaussian_sum_identities, hu, hu, hu, bilinear_add_left_gaussian_sum_identities]
      map_smul' t a := bilinear_form_injective fun c => by
        rw [bilinear_smul_left, hu, hu, bilinear_smul_left]; rfl }
  refine ⟨w, ⟨?_, fun l => integral_pairing_implies_lattice_membership_matrix_quadratic_forms_3 fun m => ?_⟩, hu⟩
  · obtain ⟨J, left_kernel_of_one_minus_eps, symm, -⟩ := exists_complex_structure_map hW
    obtain ⟨P, hP⟩ := hW.hermitian_positive_definite_diagonalization
    have comm : ∀ a, w (J a) = J (w a) := fun a => bilinear_form_injective fun c => by
      change symplectic_form_gaussian_sum_identities (u _) _ = symplectic_form_gaussian_sum_identities (J (u a)) c
      rw [hu, symm, ← commutes_with_complex_structure hW left_kernel_of_one_minus_eps left_kernel_of_one_minus_eps boolean_component_weight.complex, bilinear_antisymmetric, ← hu,
        ← bilinear_antisymmetric, symm]
    have unit : ∀ y, P (w (P.symm (Complex.I • y))) = Complex.I • P (w (P.symm y)) := fun y => by
      have : P.symm (Complex.I • y) = J (P.symm y) := P.injective (by
        rw [P.apply_symm_apply, hP, left_kernel_of_one_minus_eps, ← hP, P.apply_symm_apply])
      rw [this, comm, hP, left_kernel_of_one_minus_eps]
    let T : (Fin h → ℂ) →ₗ[ℂ] (Fin h → ℂ) :=
      { toFun y := P (w (P.symm y))
        map_add' y y' := by simp only [map_add]
        map_smul' t y := by
          have e : ∀ y : Fin h → ℂ, t • y = t.re • y + t.im • Complex.I • y := fun y => by
            rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
          simp only [RingHom.id_apply, e, map_add, map_smul, unit] }
    refine ⟨LinearMap.toMatrix' T, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [T]
  · obtain ⟨m', e⟩ := boolean_component_weight.integral m
    exact ⟨_, by rw [bilinear_antisymmetric]; change -symplectic_form_gaussian_sum_identities (u _) _ = _; rw [hu, e,
      ← bilinear_antisymmetric,  bilinear_on_lattice_components]⟩

theorem abelian_scheme_data.polarization_data_matrix_quadratic_forms.exists_adjoint_wrt_form (r : X.polarization_data_matrix_quadratic_forms W N Q' Q q n) :
    complex_integral_structure W (N ∘ₗ Q) ∧
    ∃ w, complex_integral_structure W w ∧ (∀ a c, symplectic_form_gaussian_sum_identities (w a) c = symplectic_form_gaussian_sum_identities a (N (Q c))) ∧
      ∃ m : ℕ, m ≠ 0 ∧ ∀ a, N (Q (w (N a))) = m • N a := by
  have centralizer_submodule_lie_lattice_entry_bounds : complex_integral_structure W (N ∘ₗ Q) := by
    obtain ⟨M, hM⟩ := r.bounded_degree_polynomial_representation_height_integrality_etale_results.1.1
    obtain ⟨M', hM'⟩ := r.bounded_degree_polynomial_representation_height_integrality_etale_results.2.2.1
    refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
    obtain ⟨m, hm, e⟩ := r.surjective_cover l
    rw [LinearMap.comp_apply, e]
    exact r.valuation_submodule_valuation_counting_bounds_2 m hm
  obtain ⟨w, hw, adj⟩ := centralizer_submodule_lie_lattice_entry_bounds.exists_adjoint_wrt_form r.symmetric_implies
  have e : ∀ a, w (N a) = Q' a := fun a => bilinear_form_injective fun c => by
    rw [adj, LinearMap.comp_apply, r.pullback, r.adjoint]
  refine ⟨centralizer_submodule_lie_lattice_entry_bounds, w, hw, adj, ?_⟩
  obtain rfl | n₀ := eq_or_ne n 0
  · obtain ⟨J, left_kernel_of_one_minus_eps, -⟩ := exists_complex_structure_map X.symmetric_implies
    obtain ⟨J', hJ', -, pos⟩ := exists_complex_structure_map r.symmetric_implies
    have zero : ∀ a, Q' a = 0 := fun a => pos _ (by
      rw [← commutes_with_complex_structure r.symmetric_implies left_kernel_of_one_minus_eps hJ' r.bounded_degree_polynomial_representation_height_integrality_etale_results.2.1.1, r.adjoint, r.square]
      simp [symplectic_form_gaussian_sum_identities])
    refine ⟨1, one_ne_zero, fun a => ?_⟩
    obtain rfl : a = 0 := bilinear_form_injective fun c => by
      have := r.adjoint a (N c)
      rw [zero, r.retract] at this
      simpa [symplectic_form_gaussian_sum_identities, r.ne_zero] using this.symm
    simp
  · exact ⟨n, n₀, fun a => by rw [e, r.square, map_nsmul]⟩

end matrix_quadratic_forms

end

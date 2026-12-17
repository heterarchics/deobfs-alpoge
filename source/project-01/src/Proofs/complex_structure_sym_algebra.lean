import Proofs.modular_form_lattice_map
import Proofs.symplectic_integer_pairing

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions vanishing_ideal_cone_geometry Matrix

variable {g h k j n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
  {x z : V (Fin h)} {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)} {Q : V (Fin h) →ₗ[ℝ] V (Fin g)}
  {q : ℕ}

private theorem sym_integer_valued (φ : V (Fin h) →ₗ[ℝ] ℝ) : ∃ x, ∀ c, sym x c = φ c := by
  refine ⟨(fun i => φ (0, Pi.single i 1), fun i => -φ (Pi.single i 1, 0)), fun c => ?_⟩
  have e : c = ∑ i, c.2 i • ((0, Pi.single i 1) : V (Fin h)) + ∑ i, c.1 i • (Pi.single i 1, 0) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul]
  simp [sym, dotProduct, mul_comm]

private theorem exists_complex_structure_J_matrix_quadratic_forms (hW : symmetric_positive_definite_imaginary W) : ∃ J : V (Fin h) → V (Fin h),
    (∀ a, affine_transform W (J a) = Complex.I • affine_transform W a) ∧ (∀ a b, sym (J a) b = sym (J b) a) ∧
      ∀ a, sym (J a) a = 0 → a = 0 := by
  obtain ⟨P, hP⟩ := hW.lift_equiv_from_images
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : V (Fin h) → V (Fin h), ∀ a, affine_transform W (J a) = Complex.I • affine_transform W a :=
    ⟨fun a => P.symm (Complex.I • P a), fun a => by rw [← hP, P.apply_symm_apply]⟩
  have im : ∀ a, (fun i => (affine_transform W a i).im) = W.map Complex.im *ᵥ a.1 := fun a => by
    rw [← matrix_imaginary_part_map]
    funext i
    simp [affine_transform, cast_to_complex]
  have re : ∀ a, (fun i => (affine_transform W a i).re) = W.map Complex.im *ᵥ (J a).1 := fun a => by
    rw [← im, left_kernel_of_one_minus_eps]
    funext i
    simp
  have LT_no_boundary_negative_pair : ∀ a, J (J a) = -a := fun a => P.injective (by
    rw [map_neg, hP, left_kernel_of_one_minus_eps, left_kernel_of_one_minus_eps, smul_smul, Complex.I_mul_I, neg_one_smul])
  have form : ∀ a b, sym a b = a.1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 - b.1 ⬝ᵥ W.map Complex.im *ᵥ (J a).1 := by
    intro a b
    have e := congrArg Complex.re (symmetric_matrix_dot_product_comm_complex_exponential_fundamentals hW.1 (cast_to_complex a.1) (cast_to_complex b.1))
    rw [← re, ← re]
    simp only [affine_transform, cast_to_complex, dotProduct, Complex.re_sum, Complex.re_ofReal_mul, Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, mul_add, Finset.sum_add_distrib, sym] at e ⊢
    rw [e, Finset.sum_congr rfl fun i _ => mul_comm (a.2 i) (b.1 i)]
    ring
  have swap : ∀ x y : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ y = y ⬝ᵥ W.map Complex.im *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hW.1.map _).eq, dotProduct_comm]
  have value : ∀ a b, sym (J a) b =
      (J a).1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 + b.1 ⬝ᵥ W.map Complex.im *ᵥ a.1 := fun a b => by
    rw [form, LT_no_boundary_negative_pair, Prod.fst_neg, mulVec_neg, dotProduct_neg, sub_neg_eq_add]
  refine ⟨J, left_kernel_of_one_minus_eps, fun a b => by rw [value, value, swap, swap b.1], fun a e => ?_⟩
  rw [value, add_eq_zero_iff_of_nonneg (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg (J a).1)
    (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg a.1)] at e
  have zero : ∀ x : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ x = 0 → x = 0 := fun x k => by
    by_contra ne
    exact (hW.2.dotProduct_mulVec_pos ne).ne' (by simpa using k)
  refine P.map_eq_zero_iff.1 (funext fun i => Complex.ext ?_ ?_)
  · simpa [hP, zero _ e.1] using congrFun (re a) i
  · simpa [hP, zero _ e.2] using congrFun (im a) i

private theorem J_compatibility_under_map (hW : symmetric_positive_definite_imaginary W) {J : V (Fin g) → V (Fin g)} {J' : V (Fin h) → V (Fin h)}
    (left_kernel_of_one_minus_eps : ∀ a, affine_transform Ω (J a) = Complex.I • affine_transform Ω a) (hJ' : ∀ a, affine_transform W (J' a) = Complex.I • affine_transform W a)
    (hN : ∃ M : Matrix _ _ ℂ, ∀ a, affine_transform W (N a) = M *ᵥ affine_transform Ω a) (a : V (Fin g)) : N (J a) = J' (N a) := by
  obtain ⟨P, hP⟩ := hW.lift_equiv_from_images
  obtain ⟨M, hM⟩ := hN
  exact P.injective (by rw [hP, hM, left_kernel_of_one_minus_eps, hJ', hM, mulVec_smul])

theorem sym_injective_matrix_quadratic_forms (e : ∀ a, sym x a = sym z a) : x = z := by
  ext i
  · simpa [sym, dotProduct, Pi.single_apply] using e (0, Pi.single i 1)
  · simpa [sym, dotProduct, Pi.single_apply] using e (Pi.single i 1, 0)

theorem zero_matrix_quadratic_forms : complex_integral_linear_map W 0 := by
  refine ⟨⟨0, fun a => ?_⟩, fun _ => ⟨0, zero_eq_zero_theta_exponential_symmetry.symm⟩⟩
  funext i
  simp [affine_transform, cast_to_complex, mulVec, dotProduct]

theorem complex_integral_linear_map.comp (ratio_le_sum_cross : complex_integral_linear_map W v) (hw : complex_integral_linear_map W w) : complex_integral_linear_map W (v ∘ₗ w) := by
  obtain ⟨M, hM⟩ := ratio_le_sum_cross.complex
  obtain ⟨M', hM'⟩ := hw.complex
  refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
  obtain ⟨m, e⟩ := hw.integral l
  rw [LinearMap.comp_apply, e]
  exact ratio_le_sum_cross.integral m

theorem complex_integral_linear_map.adjoint_exists (ratio_le_sum_cross : complex_integral_linear_map W v) (hW : symmetric_positive_definite_imaginary W) :
    ∃ w, complex_integral_linear_map W w ∧ ∀ a c, sym (w a) c = sym a (v c) := by
  choose u hu using fun a : V (Fin h) => sym_integer_valued
    { toFun c := sym a (v c)
      map_add' c d := by rw [map_add, sym_add_right_theta_exponential_symmetry]
      map_smul' t c := by rw [map_smul, sym_smul_right_theta_exponential_symmetry]; rfl }
  replace hu : ∀ a c, sym (u a) c = sym a (v c) := hu
  let w : V (Fin h) →ₗ[ℝ] V (Fin h) :=
    { toFun := u
      map_add' a b := sym_injective_matrix_quadratic_forms fun c => by rw [sym_add_left_theta_exponential_symmetry, hu, hu, hu, sym_add_left_theta_exponential_symmetry]
      map_smul' t a := sym_injective_matrix_quadratic_forms fun c => by rw [sym_smul_left_theta_exponential_symmetry, hu, hu, sym_smul_left_theta_exponential_symmetry]; rfl }
  refine ⟨w, ⟨?_, fun l => symplectic_integral_implies_lattice_element fun m => ?_⟩, hu⟩
  · obtain ⟨J, left_kernel_of_one_minus_eps, symm, -⟩ := exists_complex_structure_J_matrix_quadratic_forms hW
    obtain ⟨P, hP⟩ := hW.lift_equiv_from_images
    have comm : ∀ a, w (J a) = J (w a) := fun a => sym_injective_matrix_quadratic_forms fun c => by
      change sym (u _) _ = sym (J (u a)) c
      rw [hu, symm, ← J_compatibility_under_map hW left_kernel_of_one_minus_eps left_kernel_of_one_minus_eps ratio_le_sum_cross.complex, sym_antisymmetric_theta_exponential_symmetry, ← hu, ← sym_antisymmetric_theta_exponential_symmetry, symm]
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
  · obtain ⟨m', e⟩ := ratio_le_sum_cross.integral m
    exact ⟨_, by rw [sym_antisymmetric_theta_exponential_symmetry]; change -sym (u _) _ = _; rw [hu, e, ← sym_antisymmetric_theta_exponential_symmetry, sym_of_embed_pair_formula]⟩

theorem shimura_data_matrix_quadratic_forms.isogeny_data_structure_matrix_quadratic_forms.adjoint_exists (r : X.isogeny_data_structure_matrix_quadratic_forms W N Q' Q q n) : complex_integral_linear_map W (N ∘ₗ Q) ∧
    ∃ w, complex_integral_linear_map W w ∧ (∀ a c, sym (w a) c = sym a (N (Q c))) ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ a, N (Q (w (N a))) = m • N a := by
  have endomorphism_subring : complex_integral_linear_map W (N ∘ₗ Q) := by
    obtain ⟨M, hM⟩ := r.bounded_degree_polynomial_representation_height_integrality_etal.1.1
    obtain ⟨M', hM'⟩ := r.bounded_degree_polynomial_representation_height_integrality_etal.2.2.1
    refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
    obtain ⟨m, hm, e⟩ := r.mvpoly_eq_sum_monomials_from_support l
    rw [LinearMap.comp_apply, e]
    exact r.carlson_lucks_image_in_E m hm
  obtain ⟨w, hw, adj⟩ := endomorphism_subring.adjoint_exists r.symm_implies
  have e : ∀ a, w (N a) = Q' a := fun a => sym_injective_matrix_quadratic_forms fun c => by
    rw [adj, LinearMap.comp_apply, r.pullback, r.adjoint]
  refine ⟨endomorphism_subring, w, hw, adj, ?_⟩
  obtain rfl | n₀ := eq_or_ne n 0
  · obtain ⟨J, left_kernel_of_one_minus_eps, -⟩ := exists_complex_structure_J_matrix_quadratic_forms X.symm_implies
    obtain ⟨J', hJ', -, pos⟩ := exists_complex_structure_J_matrix_quadratic_forms r.symm_implies
    have zero : ∀ a, Q' a = 0 := fun a => pos _ (by
      rw [← J_compatibility_under_map r.symm_implies left_kernel_of_one_minus_eps hJ' r.bounded_degree_polynomial_representation_height_integrality_etal.2.1.1, r.adjoint, r.square]
      simp [sym])
    refine ⟨1, one_ne_zero, fun a => ?_⟩
    obtain rfl : a = 0 := sym_injective_matrix_quadratic_forms fun c => by
      have := r.adjoint a (N c)
      rw [zero, r.retract] at this
      simpa [sym, r.ne_zero] using this.symm
    simp
  · exact ⟨n, n₀, fun a => by rw [e, r.square, map_nsmul]⟩

end matrix_quadratic_forms_2

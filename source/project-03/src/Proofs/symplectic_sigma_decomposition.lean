import Proofs.integral_lattice_valuation
import Proofs.computable_function_closure
import Proofs.additive_spec_hom
import Proofs.gaussian_class_analytic
import Proofs.periodic_function_fourier

namespace sigma_decomposition_and_lattice

open galois_stabilizer_arithmetic vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField M] {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic}
  {Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ integer_lattice_vanishing_ideal_cone_geometry n)} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (pair_of_rational_vectors n)} {R : Finset (pair_of_rational_vectors n)} {F : V n → ℂ}
section
open Complex

theorem exists_complex_structure_J_sigma_decomposition_and_lattice (h : symmetric_positive_definite_imaginary Ω) : ∃ J : V n → V n, (∀ a, affine_transform Ω (J a) = Complex.I • affine_transform Ω a) ∧
    (∀ a b, sym (J a) (J b) = sym a b ∧ sym (J a) b = sym (J b) a) ∧
      ∀ a ≠ 0, 0 < sym (J a) a := by
  obtain ⟨E, hE⟩ := h.lift_equiv_from_images
  choose J left_kernel_of_one_minus_eps using fun a => E.surjective (Complex.I • affine_transform Ω a)
  rw [hE] at left_kernel_of_one_minus_eps
  have d := sym_antisymmetry_identity h.1
  have im : ∀ a b : V n, (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [dot_product_imaginary_part, ← matrix_imaginary_part_map]
    simp [affine_transform, embed_real_to_complex_complex_exponential_fundamentals]
  refine ⟨J, left_kernel_of_one_minus_eps, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [left_kernel_of_one_minus_eps, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (sym (J a) (J b) : ℂ) = sym a b + Complex.I * (sym (J a) b - sym (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (embed_real_to_complex_complex_exponential_fundamentals b.1 ⬝ᵥ affine_transform Ω a - embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg Complex.im this).symm⟩
  · have e₁ := congrArg Complex.re (d (J a) a)
    have e₂ := im (J a) (J a)
    simp only [left_kernel_of_one_minus_eps, dotProduct_smul, smul_eq_mul, add_re, I_mul_re, I_mul_im, ofReal_re, im] at e₁ e₂
    have p := fun x => h.2.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at p
    refine (add_nonneg (p a.1) (p (J a).1)).lt_of_ne' (fun q => ha ?_) |>.trans_eq (by linarith)
    have z : ∀ x : n → ℝ, x ⬝ᵥ Ω.map Complex.im *ᵥ x = 0 → x = 0 := fun x e => by_contra fun n =>
      (h.2.dotProduct_mulVec_pos n).ne' e
    have a1 := z a.1 (by linarith [p a.1, p (J a).1])
    have a2 := z (J a).1 (by linarith [p a.1, p (J a).1])
    refine Prod.ext a1 (funext fun i => ?_)
    have := (congrArg (fun v => (v i).im) (left_kernel_of_one_minus_eps a)).symm
    simpa [affine_transform, a1, a2, embed_real_to_complex_complex_exponential_fundamentals, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def matrix_from_T_first_slot (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => affine_transform Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def matrix_from_T_second_slot (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => affine_transform Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem symplectic_preserving_implies_bijective {T : V n →ₗ[ℝ] V n} (hs : ∀ a b, sym (T a) (T b) = sym a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem symplectic_map_matrix_factorization (h : symmetric_positive_definite_imaginary Ω) {T₀ : V n →ₗ[ℝ] V n} (k : ∀ a b, sym (T₀ a) (T₀ b) = sym a b) :
    (matrix_from_T_second_slot Ω T₀).det ≠ 0 ∧ symmetric_positive_definite_imaginary ((matrix_from_T_second_slot Ω T₀)⁻¹ * matrix_from_T_first_slot Ω T₀) ∧
      ∀ a, affine_transform Ω (T₀ a) = matrix_from_T_second_slot Ω T₀ *ᵥ affine_transform ((matrix_from_T_second_slot Ω T₀)⁻¹ * matrix_from_T_first_slot Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : V n ≃ₗ[ℝ] V n, T₀ = T := ⟨.ofBijective T₀ (symplectic_preserving_implies_bijective k), rfl⟩
  replace k : ∀ a b, sym (T a) (T b) = sym a b := k
  obtain ⟨J, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication⟩ := exists_complex_structure_J_sigma_decomposition_and_lattice h
  obtain ⟨E, hE⟩ := h.lift_equiv_from_images
  let φ := T.trans E.toLinearEquiv
  have alg_equiv_of_bijective : ∀ a, φ a = affine_transform Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [alg_equiv_of_bijective, alg_equiv_of_bijective, T.apply_symm_apply, aeval_ring_hom_transcendence_composite_result]
  have k' : ∀ a b, sym (T.symm a) b = sym a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have degree_formula_local_embedding_approximation : ∀ a b, sym (K a) (K b) = sym a b ∧ sym (K a) b = sym (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (j_cusp_form_discriminant_decay _ _).1, k], by rw [k', k', (j_cusp_form_discriminant_decay _ _).2]⟩
  have unit_shift_lemma : ∀ a ≠ 0, 0 < sym (K a) a := fun a ha => k' _ _ ▸ h_main_implication _ (by simpa using ha)
  have e : ∀ a : V n, φ a = matrix_from_T_first_slot Ω T.toLinearMap *ᵥ embed_real_to_complex_complex_exponential_fundamentals a.1 + matrix_from_T_second_slot Ω T.toLinearMap *ᵥ embed_real_to_complex_complex_exponential_fundamentals a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [alg_equiv_of_bijective]
      ext i
      simp [matrix_from_T_first_slot, matrix_from_T_second_slot, mulVec, dotProduct, embed_real_to_complex_complex_exponential_fundamentals, mul_comm]
  generalize matrix_from_T_first_slot Ω T.toLinearMap = A, matrix_from_T_second_slot Ω T.toLinearMap = N at e ⊢
  have c0 : embed_real_to_complex_complex_exponential_fundamentals (0 : n → ℝ) = 0 := periodic_function_fourier.zero_periodic_function_fourier
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = embed_real_to_complex_complex_exponential_fundamentals (fun i => (v i).re) + Complex.I • embed_real_to_complex_complex_exponential_fundamentals fun i => (v i).im := by
        ext i
        simp [embed_real_to_complex_complex_exponential_fundamentals, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have residual_vector : ((0, y) : V n) = 0 := by_contra fun m => (unit_shift_lemma _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [sym])
      obtain rfl : y = 0 := congrArg Prod.snd residual_vector
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ affine_transform (N⁻¹ * A) a = φ a := fun a => by
    rw [affine_transform, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [affine_transform, embed_real_to_complex_complex_exponential_fundamentals, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := degree_formula_local_embedding_approximation (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [sym, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (alg_equiv_of_bijective a).symm.trans (p a).symm⟩
  have := unit_shift_lemma (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [sym] using this

end

omit [Fintype n] [DecidableEq n] in
theorem additive_sigma_decomposition_and_lattice (a b : pair_of_rational_vectors n) : replace_form (a + b) = replace_form a + replace_form b := by ext <;> simp [replace_form]

omit [DecidableEq n] in
theorem sym_eq_inner_product (a b : pair_of_rational_vectors n) : sym (replace_form a) (replace_form b) = alternating_dot_product a b := by simp [sym, alternating_dot_product, replace_form, dotProduct]

theorem embedding_dense_range_sigma_decomposition_and_lattice : DenseRange (replace_form : pair_of_rational_vectors n → V n) :=
  rational_points_dense_complex_exponential_fundamentals.mono fun _ => integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation

theorem linear_iso_extends_to_continuous {T : pair_of_rational_vectors n ≃ₗ[ℚ] pair_of_rational_vectors n} (h : ∀ a b, alternating_dot_product (T a) (T b) = alternating_dot_product a b) :
    ∃ T' : V n →L[ℝ] V n, (∀ a, T' (replace_form a) = replace_form (T a)) ∧ ∀ a b, sym (T' a) (T' b) = sym a b := by
  let r : pair_of_rational_vectors n →ₗ[ℚ] V n := (AddMonoidHom.mk' replace_form additive_sigma_decomposition_and_lattice).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => replace_form (T (b' i)))
  have e : ∀ a, T' (replace_form a) = replace_form (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : replace_form (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [replace_form, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (replace_form (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => embedding_dense_range_sigma_decomposition_and_lattice.induction_on₂ (p := fun x y => sym (T' x) (T' y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, sym_eq_inner_product, sym_eq_inner_product, h]

end sigma_decomposition_and_lattice

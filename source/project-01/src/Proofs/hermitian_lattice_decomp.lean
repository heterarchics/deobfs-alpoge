import Proofs.alternating_decomposition
import Proofs.character_torsion_finiteness
import Proofs.theta_function_lattice_4
import Proofs.c_function_cocycle_identities

namespace matrix_quadratic_forms_2.height_approximation_main.hermitian_kernel_lattice_decomposition

open ring_automorphism_lifting.K Matrix
open scoped ComplexOrder

private theorem imaginary_part_matrix_bilinear {g : ℕ} {κ : Type} [Fintype κ] (H : Matrix (Fin g) (Fin g) ℂ)
    (P : Matrix (Fin g) κ ℂ) (x y : κ → ℝ) :
    (group_action_lifting.T.subfield_bounded_by_D_w H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).im =
      y ⬝ᵥ (Pᴴ * H * P).map Complex.im *ᵥ x := by
  have hs : star (fun i => (y i : ℂ)) = fun i => (y i : ℂ) := funext fun i => by simp
  rw [group_action_lifting.T.subfield_bounded_by_D_w, star_mulVec, hs, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp [dotProduct, mulVec, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

theorem existence_positive_definite_lattice_decomposition {g : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} (hΛ : group_action_lifting.T.lattice_relation_data Λ) {H : Matrix (Fin g) (Fin g) ℂ}
    (pos : H.PosDef) (int : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (group_action_lifting.T.subfield_bounded_by_D_w H l l').im = n) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (k : ℕ), symmetric_positive_definite_imaginary Ω ∧ N.det ≠ 0 ∧ k ≠ 0 ∧
      (∀ a, N *ᵥ affine_transform Ω a ∈ Λ → ∃ l, a = lattice_span l) ∧ (∀ l, N *ᵥ affine_transform Ω (k • lattice_span l) ∈ Λ) ∧
      ∀ a b, (group_action_lifting.T.subfield_bounded_by_D_w H (N *ᵥ affine_transform Ω a) (N *ᵥ affine_transform Ω b)).im = sym a b := by
  have := hΛ.1
  obtain ⟨P, j, hj, mem⟩ := discrete_lattice_basis_representation Λ hΛ.2
  have basis (a : frobenius_energy_measure g) : P *ᵥ (fun i => ((Pi.single a (1 : ℝ) : frobenius_energy_measure g → ℝ) i : ℂ)) ∈ Λ :=
    (mem _).2 ⟨Pi.single a 1, congrArg _ (funext fun i => by by_cases h : i = a <;> simp [h])⟩
  choose D hD using fun a b => int _ (basis a) _ (basis b)
  let E : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ := of D
  have hE (x y : frobenius_energy_measure g → ℝ) :
      x ⬝ᵥ E.map ((↑) : ℤ → ℝ) *ᵥ y = (group_action_lifting.T.subfield_bounded_by_D_w H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).im := by
    have e : E.map ((↑) : ℤ → ℝ) = ((Pᴴ * H * P).map Complex.im)ᵀ := by
      ext a b
      have := hD a b
      rw [imaginary_part_matrix_bilinear] at this
      simpa [E, mulVec_single_one, transpose_apply] using this.symm
    rw [imaginary_part_matrix_bilinear, e, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have alt : Eᵀ = -E := by
    ext a b
    have := hD b a
    rw [group_action_lifting.T.c_function_identities.hermitian_symmetry_c_function_identities pos.1, Complex.conj_im, hD a b] at this
    simp only [transpose_apply, neg_apply, E, of_apply]
    exact_mod_cast this.symm
  have j_eq_x (x : frobenius_energy_measure g → ℝ) :
      (P *ᵥ fun i => ((j *ᵥ x) i : ℂ)) = Complex.I • (P *ᵥ fun i => (x i : ℂ)) := by
    rw [← smul_mulVec, ← hj.1, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  have h_j_le_e (x y : frobenius_energy_measure g → ℝ) : x ⬝ᵥ (jᵀ * E.map ((↑) : ℤ → ℝ)) *ᵥ y =
      (group_action_lifting.T.subfield_bounded_by_D_w H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).re := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hE, j_eq_x]
    simp [group_action_lifting.T.subfield_bounded_by_D_w, mulVec_smul, dotProduct_smul]
  have hasFDeriv_re_of_hasDerivAt (z y : Fin g → ℂ) : (group_action_lifting.T.subfield_bounded_by_D_w H y z).re = (group_action_lifting.T.subfield_bounded_by_D_w H z y).re := by
    rw [group_action_lifting.T.c_function_identities.hermitian_symmetry_c_function_identities pos.1, Complex.conj_re]
  have one_minus_ad_positive_definite : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef := by
    refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x x0 => ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext a b
      have := h_j_le_e (Pi.single b 1) (Pi.single a 1)
      rw [hasFDeriv_re_of_hasDerivAt, ← h_j_le_e] at this
      simpa [mulVec_single_one, transpose_apply] using this
    · rw [star_trivial, h_j_le_e]
      have z : (P *ᵥ fun i => (x i : ℂ)) ≠ 0 := fun h => x0 (hj.2.1 (h.trans ((mulVec_zero P).symm.trans (congrArg _ (funext fun i => by simp)))))
      exact (Complex.pos_iff.1 ((posDef_iff_dotProduct_mulVec.1 pos).2 z)).1
  obtain ⟨Ω, N, C, sym_implies, hN, hP, hC⟩ := full_factorization_with_polarization hj alt one_minus_ad_positive_definite
  have det := one_minus_ad_positive_definite.det_pos.ne'
  have cast (X : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have f_z : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨Q, hper⟩ := sym_implies.lift_equiv_from_images
  let T : (frobenius_energy_measure g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ affine_transform Ω (T x) = P *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, affine_transform]
    congr 3 <;> exact funext fun i => by simp [T, cast_to_complex, mulVec, dotProduct]
  have h_det_bound (m : frobenius_energy_measure g → ℤ) : T (fun i => m i) = lattice_span ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, lattice_span, mulVec, dotProduct]
  have coord_injective_zmod : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let φ : V (Fin g) →+ (Fin g → ℂ) := N.mulVecLin.toAddMonoidHom.comp Q.toLinearEquiv.toAddMonoidHom
  have hφ (a) : φ a = N *ᵥ affine_transform Ω a := by rw [← hper]; rfl
  have almost_everywhere_in_lam (m : frobenius_energy_measure g → ℤ) : N *ᵥ affine_transform Ω (T fun i => m i) ∈ Λ := by
    rw [hT]
    exact (mem _).2 ⟨m, by simp⟩
  have hsym (x y) : sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J, fromBlocks_mulVec]
    simp [T, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have mvpoly_eq_sum_monomials_from_support : Function.Surjective T := (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp
    (mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 f_z)).isUnit))
  refine ⟨Ω, N, C.det.natAbs, sym_implies, hN, Int.natAbs_ne_zero.2 f_z, fun a ha => ?_, fun l => ?_, fun a b => ?_⟩
  · obtain ⟨m, hm⟩ := (mem _).1 ha
    refine ⟨_, (Q.injective ?_).trans (h_det_bound m)⟩
    rw [hper]
    exact coord_injective_zmod (by rw [hm, hT]; simp)
  · have h := almost_everywhere_in_lam (C.adjugate *ᵥ Sum.elim l.1 l.2)
    rw [h_det_bound, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      show lattice_span _ = C.det • lattice_span l by ext <;> simp [lattice_span], ← hφ, map_zsmul] at h
    rw [← hφ, map_nsmul]
    rcases Int.natAbs_eq C.det with e | e
    · rwa [e, natCast_zsmul] at h
    · rwa [e, neg_smul, natCast_zsmul, neg_mem_iff] at h
  · obtain ⟨x, rfl⟩ := mvpoly_eq_sum_monomials_from_support a
    obtain ⟨y, rfl⟩ := mvpoly_eq_sum_monomials_from_support b
    rw [hT, hT, hsym, hE]

end matrix_quadratic_forms_2.height_approximation_main.hermitian_kernel_lattice_decomposition

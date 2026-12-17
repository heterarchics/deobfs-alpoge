import Proofs.isogeny_correspondence_curves
import Proofs.alternating_decomposition

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g q : ℕ} (F : abelian_variety_multiplicative_structure A e g)

private theorem star_analytic_gauge_data.real_matrix_cancellation_via_complex {P : Matrix (Fin g) (frobenius_energy_measure g) ℂ} {j B C : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ} (h : star_analytic_gauge_data P j)
    (e : P * B.map ((↑) : ℝ → ℂ) = P * C.map ((↑) : ℝ → ℂ)) : B = C := by
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => B u v) (a₂ := fun u => C u v) (funext fun i => congrFun₂ e i v)) u

private theorem real_matrix_mul_map_to_complex_matrix_quadratic_forms_2 (B C : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ) :
    (B * C).map ((↑) : ℝ → ℂ) = B.map ((↑) : ℝ → ℂ) * C.map ((↑) : ℝ → ℂ) := Matrix.map_mul (f := Complex.ofRealHom)

private theorem int_matrix_mul_map_to_real_matrix_quadratic_forms_2 (B C : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) :
    (B * C).map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem int_to_complex_via_real (C : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) :
    (C.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = C.map ((↑) : ℤ → ℂ) := by
  ext
  simp

private theorem homogeneous_poly_map_ring_hom (C : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) : (Cᵀ * -J (Fin g) ℤ * C).map ((↑) : ℤ → ℝ) =
    (C.map ((↑) : ℤ → ℝ))ᵀ * (-J (Fin g) ℤ).map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := by
  rw [int_matrix_mul_map_to_real_matrix_quadratic_forms_2, int_matrix_mul_map_to_real_matrix_quadratic_forms_2, transpose_map]

private theorem integer_matrix_mulVec_injective {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ}
    (hP : N * (extend_omega Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y h => F.period_complex.2.1 (by
  have cast (x : frobenius_energy_measure g → ℝ) : (C.map ((↑) : ℤ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      fun i => ((C.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := funext fun i => by simp [mulVec, dotProduct]
  simp only [← hP, ← mulVec_mulVec, cast, h])

private theorem existence_of_T_for_congruence {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ}
    (hP : N * (extend_omega Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    ∃ T, F.periodicity_data Ω N T (Cᵀ * -J (Fin g) ℤ * C) := by
  let T : (frobenius_energy_measure g → ℝ) ≃ₗ[ℝ] V (Fin g) := (LinearEquiv.ofInjectiveEndo (C.map ((↑) : ℤ → ℝ)).mulVecLin
    (integer_matrix_mulVec_injective F hP)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  have hT (x) : T x = ((C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inl, (C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inr) := rfl
  refine ⟨T, fun x => ?_, fun m => ⟨((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr), ?_⟩, fun x y => ?_⟩
  · rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, affine_transform]
    congr 3 <;> exact funext fun i => by simp [hT, cast_to_complex, mulVec, dotProduct]
  · ext <;> simp [hT, lattice_span, mulVec, dotProduct]
  · rw [homogeneous_poly_map_ring_hom, Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [hT, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem as_vector_evaluation (Ω : Matrix (Fin g) (Fin g) ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    affine_transform Ω (lattice_span l) = extend_omega Ω *ᵥ fun i => ((Sum.elim l.1 l.2 i : ℤ) : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, affine_transform]
  congr 2

theorem abelian_variety_multiplicative_structure.existence_of_lattice_decomposition {Γ} (X : abelian_variety_data g q (valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) Γ) {N : Matrix (Fin g) (Fin g) ℂ}
    (hN : N.det ≠ 0) (map : ∀ a, X.map a = F.exp (N *ᵥ affine_transform X.Ω a)) :
    ∃ T E, F.periodicity_data X.Ω N T E ∧ polarization_condition_matrix_quadratic_forms_2 F.complex E (q * q).factorial := by
  obtain ⟨P, hper⟩ := X.symm_implies.lift_equiv_from_images
  obtain ⟨j, hj, principal_ideal_from_integral_independent⟩ := polarized_implies_complex_structure_exists X.symm_implies
  have first (u : frobenius_energy_measure g) : ∃ c : frobenius_energy_measure g → ℤ, N *ᵥ (extend_omega X.Ω *ᵥ fun i => (c i : ℂ)) = F.period.col u := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ F.period.col u)
    have e : N *ᵥ affine_transform X.Ω a = F.period.col u := by
      rw [← hper, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]
    obtain ⟨l, rfl⟩ := X.integral a (by
      rw [map, e]
      exact (F.kernel _).2 ⟨Pi.single u 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    exact ⟨_, as_vector_evaluation X.Ω l ▸ e⟩
  have second (u : frobenius_energy_measure g) : ∃ d : frobenius_energy_measure g → ℤ,
      (F.period *ᵥ fun i => (d i : ℂ)) = (q • (N * extend_omega X.Ω)).col u := by
    have := X.exponent ((Pi.single u 1 : frobenius_energy_measure g → ℤ) ∘ Sum.inl, (Pi.single u 1 : frobenius_energy_measure g → ℤ) ∘ Sum.inr)
    rw [map_nsmul, map, ← map_nsmul, as_vector_evaluation, Sum.elim_comp_inl_inr] at this
    refine ((F.kernel _).1 this).imp fun d hd => hd.symm.trans ?_
    rw [mulVec_mulVec]
    generalize N * extend_omega X.Ω = B
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  choose c hc using first
  choose d hd using second
  obtain ⟨C, hC⟩ : ∃ C : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, N * (extend_omega X.Ω * C.map ((↑) : ℤ → ℂ)) = F.period :=
    ⟨(of c)ᵀ, Matrix.ext fun i u => congrFun (hc u) i⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, F.period * D.map ((↑) : ℤ → ℂ) = q • (N * extend_omega X.Ω) :=
    ⟨(of d)ᵀ, Matrix.ext fun i u => congrFun (hd u) i⟩
  have cancel {B B' : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ} (h : N * (extend_omega X.Ω * B.map ((↑) : ℝ → ℂ)) =
      N * (extend_omega X.Ω * B'.map ((↑) : ℝ → ℂ))) : B = B' := hj.real_matrix_cancellation_via_complex (by
    simpa only [nonsing_inv_mul_cancel_left _ _ hN.isUnit] using congrArg (N⁻¹ * ·) h)
  have scalar : ((q • 1 : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = q • 1 := by
    ext u v
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have complex_valued_graded : C * D = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (cancel (by
    dsimp only
    rw [scalar, int_matrix_mul_map_to_real_matrix_quadratic_forms_2, real_matrix_mul_map_to_complex_matrix_quadratic_forms_2, int_to_complex_via_real, int_to_complex_via_real, ← Matrix.mul_assoc (extend_omega _),
      ← Matrix.mul_assoc, hC, hD, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]))
  have complex_invariance : D * C = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (F.period_complex.real_matrix_cancellation_via_complex (by
    dsimp only
    rw [scalar, int_matrix_mul_map_to_real_matrix_quadratic_forms_2, real_matrix_mul_map_to_complex_matrix_quadratic_forms_2, int_to_complex_via_real, int_to_complex_via_real, ← Matrix.mul_assoc, hD, Matrix.smul_mul,
      Matrix.mul_assoc, hC, Matrix.mul_smul, Matrix.mul_one]))
  have comm : C.map ((↑) : ℤ → ℝ) * F.complex = j * C.map ((↑) : ℤ → ℝ) := cancel (by
    rw [real_matrix_mul_map_to_complex_matrix_quadratic_forms_2, real_matrix_mul_map_to_complex_matrix_quadratic_forms_2, int_to_complex_via_real, ← Matrix.mul_assoc (extend_omega _), ← Matrix.mul_assoc, hC,
      F.period_complex.1, ← Matrix.mul_assoc (extend_omega _), hj.1, Matrix.smul_mul, Matrix.mul_smul, hC])
  obtain ⟨T, hT⟩ := existence_of_T_for_congruence F hC
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.mul_pos (Nat.pos_of_ne_zero X.ne_zero) (Nat.pos_of_ne_zero X.ne_zero)) le_rfl
  refine ⟨T, _, hT, ?_, ?_, m • (D * J (Fin g) ℤ * Dᵀ), ?_⟩
  · rw [transpose_mul, transpose_mul, principal_ideal_from_integral_independent.alternating, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, mul_assoc]
  · have := principal_ideal_from_integral_independent.positive.conjTranspose_mul_mul_same (integer_matrix_mulVec_injective F hC)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← comm, transpose_mul, mul_assoc,
      mul_assoc, ← mul_assoc (C.map _)ᵀ, ← homogeneous_poly_map_ring_hom] at this
  · rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ Dᵀ, ← transpose_mul, complex_valued_graded, transpose_smul, transpose_one,
      mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc D, mul_neg, J_squared, neg_neg, mul_one, complex_invariance,
      smul_smul, smul_smul, hm, mul_assoc, mul_comm]

theorem abelian_variety_multiplicative_structure.existence_of_omega_N_T_for_alt_matrix {E : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ} (alt : Eᵀ = -E)
    (pos : (F.complexᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) : ∃ Ω N T, symmetric_positive_definite_imaginary Ω ∧ N.det ≠ 0 ∧ F.periodicity_data Ω N T E := by
  obtain ⟨Ω, N, C, sym_implies, hN, hP, rfl⟩ := full_factorization_with_polarization F.period_complex alt pos
  obtain ⟨T, hT⟩ := existence_of_T_for_congruence F hP
  exact ⟨Ω, N, T, sym_implies, hN, hT⟩

end matrix_quadratic_forms_2

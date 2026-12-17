import Proofs.number_field_height_norm

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open Polynomial entropy_decomposition_determinant bounded_height_framework bounded_height_framework.D

section
variable {K : Type} [Field K]

def linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m j : K) : analytic_growth_bounds K →ₐ[K] analytic_growth_bounds K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

def inverse_linear_substitution (m j : K) : analytic_growth_bounds K →ₐ[K] analytic_growth_bounds K :=
  MvPolynomial.aeval
    ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
      MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

@[simp] theorem linear_substitution_maps_x0 (m j : K) :
    linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials]

@[simp] theorem linear_substitution_maps_x1 (m j : K) :
    linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials]

@[simp] theorem substitution_fixes_constants (m j c : K) :
    linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials]

def linear_substitution_equiv {m : K} (hm : m ≠ 0) (j : K) : analytic_growth_bounds K ≃ₐ[K] analytic_growth_bounds K :=
  AlgEquiv.ofAlgHom (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j) (inverse_linear_substitution m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : analytic_growth_bounds K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [inverse_linear_substitution, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, substitution_fixes_constants,
          linear_substitution_maps_x0, linear_substitution_maps_x1]
        linear_combination (MvPolynomial.X 0 : analytic_growth_bounds K) * h
      · simp only [inverse_linear_substitution, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, substitution_fixes_constants,
          linear_substitution_maps_x1]
        linear_combination (MvPolynomial.X 1 : analytic_growth_bounds K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : analytic_growth_bounds K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, linear_substitution_maps_x0,
          AlgHom.coe_id, id_eq]
        simp only [inverse_linear_substitution, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : analytic_growth_bounds K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, linear_substitution_maps_x1,
          AlgHom.coe_id, id_eq]
        simp only [inverse_linear_substitution, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : analytic_growth_bounds K) * h)

private theorem equiv_coerces_to_hom {m : K} (hm : m ≠ 0) (j : K) (p : analytic_growth_bounds K) :
    linear_substitution_equiv hm j p = linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j p := rfl

private theorem substitution_maps_X_to_homogeneous (m j : K) (i : Fin 2) :
    (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : analytic_growth_bounds K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, linear_substitution_maps_x0, linear_substitution_maps_x1]
  · exact ((hX 0).sub ((hX 1).C_mul j)).C_mul m
  · exact (hX 1).C_mul m

private theorem substitution_preserves_homogeneity_root_height_bound_homogenization (m j : K) {p : analytic_growth_bounds K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j p).IsHomogeneous n := by
  have h := hp.aeval _ fun i => by simpa [linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials] using substitution_maps_X_to_homogeneous m j i
  rwa [one_mul] at h

private theorem substitution_does_not_increase_degree (m j : K) (p : analytic_growth_bounds K) :
    (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← p.sum_homogeneousComponent, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (substitution_preserves_homogeneity_root_height_bound_homogenization m j
    (MvPolynomial.homogeneousComponent_isHomogeneous i p)).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem substitution_commutes_with_field_map {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : analytic_growth_bounds K →+* analytic_growth_bounds K) =
      (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (φ m) (φ j) : analytic_growth_bounds L →+* analytic_growth_bounds L).comp (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

private theorem substitution_partial_derivatives (m j : K) (p : analytic_growth_bounds K) :
    MvPolynomial.pderiv 0 (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j p) =
        MvPolynomial.C m * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.pderiv 0 p) ∧
      MvPolynomial.pderiv 1 (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j p) =
        MvPolynomial.C m * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.pderiv 1 p) -
          MvPolynomial.C (m * j) * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    fin_cases i <;>
    · simp [Derivation.leibniz, ih.1, ih.2]
      constructor <;> ring

private theorem substitution_commutes_with_discriminant (G : (analytic_growth_bounds K)[X]) (α β m j : K) (lam : analytic_growth_bounds K) :
    linear_combination_derivatives_root_height_bounds_3 (G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : analytic_growth_bounds K →+* analytic_growth_bounds K)) (m * (α + j * β)) (m * β)
                                                         (MvPolynomial.C (m ^ 2) * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j lam) =
      C (MvPolynomial.C (m ^ 2)) * (linear_combination_derivatives_root_height_bounds_3 G α β lam).map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : analytic_growth_bounds K →+* analytic_growth_bounds K) := by
  ext1 n
  simp only [linear_combination_derivatives_root_height_bounds_3, coeff_add, coeff_C_mul, partial_deriv_coeff, coeff_map, coeff_derivative, RingHom.coe_coe,
    (substitution_partial_derivatives m j _).1, (substitution_partial_derivatives m j _).2]
  simp only [map_mul, map_add, map_pow, substitution_fixes_constants, map_natCast, map_one]
  ring

private theorem norm_invariant_under_unit_scaling {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u)
    (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

theorem eval_of_substitution (m j : K) (x z : K) (p : analytic_growth_bounds K) :
    MvPolynomial.eval ![x, z] (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j p) =
      MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem substitution_commutes_with_resultant {G : (analytic_growth_bounds K)[X]} (hG : G.Monic) (m j : K) :
    project_x (G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : analytic_growth_bounds K →+* analytic_growth_bounds K))
              (derivative (G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : analytic_growth_bounds K →+* analytic_growth_bounds K))) =
      linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (project_x G (derivative G)) := by
  rw [derivative_map, project_x, project_x]
  exact (multivariate_polynomial_homogeneous.norm_commutes_with_ring_hom_multivariate_polynomial_homogeneous (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : analytic_growth_bounds K →+* analytic_growth_bounds K) hG (derivative G)).symm

theorem substitution_preserves {a N : ℕ} {G : (analytic_growth_bounds K)[X]} {α β : K} {lam : analytic_growth_bounds K}
    (hD : matrix_step_function_data_structure a N G α β lam) {m : K} (hm : m ≠ 0) (j : K) :
    matrix_step_function_data_structure a N (G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : analytic_growth_bounds K →+* analytic_growth_bounds K)) (m * (α + j * β)) (m * β)
      (MvPolynomial.C (m ^ 2) * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact substitution_preserves_homogeneity_root_height_bound_homogenization m j (hD.form.hom i hi)⟩
  is_homogeneous_2 := (substitution_preserves_homogeneity_root_height_bound_homogenization m j hD.is_homogeneous_2).C_mul _
  irreducible_of_monic_mod_maximal := by
    let ι := algebraMap K (AlgebraicClosure K)
    rw [Polynomial.map_map, substitution_commutes_with_field_map, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv
      (linear_substitution_equiv ((map_ne_zero ι).2 hm) (ι j)).toRingEquiv).toMulEquiv).2 hD.irreducible_of_monic_mod_maximal
  R := by
    intro h h1 h2
    let e := linear_substitution_equiv hm j
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : analytic_growth_bounds K) := (pow_ne_zero 2 hm).isUnit.map _
    rw [substitution_commutes_with_resultant hD.form.monic] at h1
    rw [substitution_commutes_with_discriminant, project_x, norm_invariant_under_unit_scaling hu,
      ← multivariate_polynomial_homogeneous.norm_commutes_with_ring_hom_multivariate_polynomial_homogeneous (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : analytic_growth_bounds K →+* analytic_growth_bounds K) hD.form.monic] at h2
    have ceiling_quotient_formula : e.symm h ∣ project_x G (derivative G) := by
      have := map_dvd e.symm h1
      rwa [← equiv_coerces_to_hom hm j, AlgEquiv.symm_apply_apply] at this
    have degree_formula_local_embedding_approximation : e.symm h ∣ project_x G (linear_combination_derivatives_root_height_bounds_3 G α β lam) := by
      have := map_dvd e.symm h2
      rwa [RingHom.coe_coe, ← equiv_coerces_to_hom hm j, AlgEquiv.symm_apply_apply] at this
    have total_coeff_degree : h.totalDegree ≤ (e.symm h).totalDegree := by
      simpa [e, ← equiv_coerces_to_hom hm j] using substitution_does_not_increase_degree m j (e.symm h)
    have := hD.R _ ceiling_quotient_formula degree_formula_local_embedding_approximation
    omega

theorem eval_substitution_scaling {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) (m j s t : K)
    (j_plus_one_le_t : 1 + j * t ≠ 0) :
    (G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : analytic_growth_bounds K →+* analytic_growth_bounds K)).eval₂ (MvPolynomial.eval ![1, t / (1 + j * t)])
        ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : analytic_growth_bounds K →+* analytic_growth_bounds K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, eval_of_substitution]
    congr 2
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
  rw [eval₂_map, hf, eval_scaling_homogeneous hG]

end

end multivariate_polynomial_homogeneous.heights_valuations_kahler

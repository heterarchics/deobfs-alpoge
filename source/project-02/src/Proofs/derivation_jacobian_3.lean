module
public import Proofs.formal_power_series_valuation
public import Proofs.fast_growing_dependence_bounds
@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open MvPolynomial

private theorem derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations {ι R F A : Type} [Fintype ι] [CommRing R] [Field F]
    [CommRing A] [Algebra R F] [Algebra F A] [Algebra R A] [IsScalarTower R F A]
    (D : Derivation F A A) (w : ι → A) (P : MvPolynomial ι R) :
    D (aeval w P) = ∑ i, aeval w (pderiv i P) * D (w i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply R F A]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, Pi.single_apply,
      map_add, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, apply_ite (aeval w),
      map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

private theorem matrix_det_in_subalgebra {m F A : Type} [Fintype m] [DecidableEq m] [Field F]
    [CommRing A] [Algebra F A] (S : Subalgebra F A) (M : Matrix m m A) (h : ∀ i j, M i j ∈ S) :
    M.det ∈ S := by
  have hM : M = (Matrix.of fun i j => (⟨M i j, h i j⟩ : S)).map S.val := by
    ext i j
    rfl
  rw [hM, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  exact Subtype.prop _

private theorem jacobian_determinant_nonzero_extension_existence_and_growth_bounds {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro det_bound_divisibility
  obtain ⟨v, frame_derivative_formula, h_eval_property⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det_bound_divisibility
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun h_eval_property ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply frame_derivative_formula
  funext j
  simpa [V, j.2] using congrFun hV j.1

private theorem constant_coeff_aeval_compatibility {ι T F : Type} [Field F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (P : MvPolynomial ι ℤ) : MvPowerSeries.constantCoeff (aeval w P) = aeval x P := by
  rw [map_aeval, aeval_def]
  simp only [hw0]
  congr 1

theorem formally_rational_at_point.bounded_pderiv {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
    {poly_ring : ι → MvPolynomial ι ℤ} {x : ι → F} (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x)
    {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) {f : MvPowerSeries T F} (hf : formally_rational_at_point x w f)
    (t : T) : formally_rational_at_point x w (MvPowerSeries.pderiv t f) := by
  classical
  set D := MvPowerSeries.pderiv (R := F) t with hD
  have coefficients_realizable_as_mvpolynomials : ∀ P : MvPolynomial ι F, aeval w P ∈ convergent_power_series_subalgebra x w := fun P =>
    mem_convergent_power_series_subalgebra.2 ⟨P, 1, by simp, by simp⟩
  have h_aeval_mem_2 : ∀ P : MvPolynomial ι ℤ, aeval w P ∈ convergent_power_series_subalgebra x w := fun P => by
    rw [← aeval_map_algebraMap F]
    exact coefficients_realizable_as_mvpolynomials _
  have h_generic : ∀ l ∈ T, D (w l) ∈ convergent_power_series_subalgebra x w := by
    intro l hl
    have h := h_w_mem_t ⟨l, hl⟩
    simp only at h
    rw [h, map_add, Derivation.map_algebraMap, zero_add, hD, MvPowerSeries.pderiv_X,
      Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  let J : Matrix {l // l ∉ T} {l // l ∉ T} (MvPowerSeries T F) :=
    Matrix.of fun j i => aeval w (MvPolynomial.pderiv (i : ι) (poly_ring j))
  let u : {l // l ∉ T} → MvPowerSeries T F := fun i => D (w i)
  let b : {l // l ∉ T} → MvPowerSeries T F :=
    fun j => -∑ l : {l // l ∈ T}, aeval w (MvPolynomial.pderiv (l : ι) (poly_ring j)) * D (w l)
  have h_support_ne_univ : J.mulVec u = b := by
    funext j
    have h0 := derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations D w (poly_ring j)
    rw [hw j j.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, J, u, b]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; convert h0.symm)
  have h_scalar_det_zero : MvPowerSeries.constantCoeff J.det ≠ 0 := by
    rw [RingHom.map_det]
    convert jacobian_determinant_nonzero_extension_existence_and_growth_bounds hx using 2
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, J]
    exact constant_coeff_aeval_compatibility hw0 _
  have h_mem_iff_alg : ∀ j i, J j i ∈ convergent_power_series_subalgebra x w := fun j i => h_aeval_mem_2 _
  have det_bound_divisibility : J.det ∈ convergent_power_series_subalgebra x w := matrix_det_in_subalgebra _ J h_mem_iff_alg
  have hadj : ∀ i j, J.adjugate i j ∈ convergent_power_series_subalgebra x w := by
    intro i j
    rw [Matrix.adjugate_apply]
    refine matrix_det_in_subalgebra _ _ fun k l => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact h_mem_iff_alg k l
  have hb : ∀ j, b j ∈ convergent_power_series_subalgebra x w := fun j =>
    neg_mem (Subalgebra.sum_mem _ fun l _ => mul_mem (h_aeval_mem_2 _) (h_generic l l.2))
  have not_indep_x : ∀ i : {l // l ∉ T}, D (w i) ∈ convergent_power_series_subalgebra x w := by
    intro i
    have key : J.det • u = J.adjugate.mulVec b := by
      rw [← h_support_ne_univ, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hi := congrFun key i
    simp only [Pi.smul_apply, smul_eq_mul, u] at hi
    have : D (w i) = (J.det)⁻¹ * (J.adjugate.mulVec b) i := by
      rw [← hi, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ h_scalar_det_zero, one_mul]
    rw [this]
    refine mul_mem (mem_convergent_power_series_subalgebra.2 ((mem_convergent_power_series_subalgebra.1 det_bound_divisibility).one_inv_x hw0 h_scalar_det_zero)) ?_
    exact Subalgebra.sum_mem _ fun j _ => mul_mem (hadj i j) (hb j)
  have cubic_diophantine_bound_for_helper_fn : ∀ l, D (w l) ∈ convergent_power_series_subalgebra x w := by
    intro l
    by_cases hl : l ∈ T
    · exact h_generic l hl
    · exact not_indep_x ⟨l, hl⟩
  have aeval_in_subalgebra : ∀ P : MvPolynomial ι F, D (aeval w P) ∈ convergent_power_series_subalgebra x w := fun P => by
    rw [derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations D w P]
    exact Subalgebra.sum_mem _ fun l _ => mul_mem (coefficients_realizable_as_mvpolynomials _) (cubic_diophantine_bound_for_helper_fn l)
  obtain ⟨G, H, hH, h_mem_subalg⟩ := hf
  have h_continuous_on : MvPowerSeries.constantCoeff (aeval w H) ≠ 0 := by
    have h :=
      constant_coeff_mul_aeval hw0 (f := aeval w H) (G := H) (H := 1) (by simp)
    rw [map_one, mul_one] at h
    rw [h]
    exact hH
  have hDf : D f = (D (aeval w G) - f * D (aeval w H)) * (aeval w H)⁻¹ := by
    have h := congrArg D h_mem_subalg
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
    rw [← h, add_sub_cancel_left, mul_comm (aeval w H), mul_assoc,
      MvPowerSeries.mul_inv_cancel _ h_continuous_on, mul_one]
  rw [← mem_convergent_power_series_subalgebra, hDf]
  refine mul_mem (sub_mem (aeval_in_subalgebra G) (mul_mem ⟨G, H, hH, h_mem_subalg⟩ (aeval_in_subalgebra H))) ?_
  exact mem_convergent_power_series_subalgebra.2 ((mem_convergent_power_series_subalgebra.1 (coefficients_realizable_as_mvpolynomials H)).one_inv_x hw0 h_continuous_on)

end valuation_height_bounds_3.derivations_and_power_series_independence

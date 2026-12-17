import Mathlib
import Proofs.analytic_growth_lattice

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private lemma posdef_hermitian_kernel_vector {n : Type} [Fintype n] {H z : Matrix n n ℝ}
    (hH : H.PosDef) (hz : zᵀ * H = H * z) (v : n → ℝ) (h : z *ᵥ (z *ᵥ v) = 0) :
    z *ᵥ v = 0 := by
  by_contra kernel_nonzero
  have hpos := hH.dotProduct_mulVec_pos kernel_nonzero
  have house_zero_eq_zero_house_function_and_theta_polynomials : star (z *ᵥ v) ⬝ᵥ H *ᵥ (z *ᵥ v) = 0 := by
    rw [star_trivial, mulVec_mulVec, ← hz, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, h, zero_dotProduct]
  linarith

private lemma posdef_hermitian_kernel_matrix {n : Type} [Fintype n] [DecidableEq n]
    {H z : Matrix n n ℝ} (hH : H.PosDef) (hz : zᵀ * H = H * z) (M : Matrix n n ℝ)
    (h : z * (z * M) = 0) : z * M = 0 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  apply posdef_hermitian_kernel_vector hH hz
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, h, Matrix.zero_mulVec]

private lemma posdef_hermitian_nilpotent_power {n : Type} [Fintype n] [DecidableEq n]
    {H z : Matrix n n ℝ} (hH : H.PosDef) (hz : zᵀ * H = H * z) (k : ℕ) (M : Matrix n n ℝ)
    (h : z ^ (k + 1) * M = 0) : z * M = 0 := by
  induction k generalizing M with
  | zero => simpa using h
  | succ k ih =>
    apply posdef_hermitian_kernel_matrix hH hz
    apply ih
    rw [← mul_assoc, ← pow_succ]
    exact h

theorem main_result_10 : coeff_map_ideal_image := by
  intro g J L left_kernel_of_one_minus_eps exists_integer_valued_element_sharing_kernel homogeneous_submodule h_dom z hz
  obtain ⟨z_not_in_lattice, h_z_pow_eq⟩ := Submodule.mem_inf.mp hz
  have hanti : z * J + J * z = 0 := by simpa [pp] using h_z_pow_eq
  have hzJ : z * J = -(J * z) := eq_neg_of_add_eq_zero_left hanti
  obtain ⟨h_period_domain_exists, -, hH⟩ := left_kernel_of_one_minus_eps
  have homogeneous_component_id : zᵀ * (-(Matrix.J (Fin g) ℝ * J)) = (-(Matrix.J (Fin g) ℝ * J)) * z := by
    have z_symplectic : zᵀ * Matrix.J (Fin g) ℝ = -(Matrix.J (Fin g) ℝ * z) :=
      eq_neg_of_add_eq_zero_left (exists_integer_valued_element_sharing_kernel z z_not_in_lattice)
    calc zᵀ * (-(Matrix.J (Fin g) ℝ * J)) = -((zᵀ * Matrix.J (Fin g) ℝ) * J) := by
          rw [mul_neg, mul_assoc]
      _ = Matrix.J (Fin g) ℝ * (z * J) := by rw [z_symplectic, neg_mul, neg_neg, mul_assoc]
      _ = (-(Matrix.J (Fin g) ℝ * J)) * z := by rw [hzJ, mul_neg, neg_mul, mul_assoc]
  have h_pow_in_l : ∀ m : ℕ, J * z ^ (m + 1) ∈ L := by
    intro m
    induction m with
    | zero =>
      have half_r_s_eq : J * z ^ (0 + 1) = (1 / 2 : ℝ) • (J * z - z * J) := by
        rw [hzJ, zero_add, pow_one]
        module
      rw [half_r_s_eq]
      exact L.smul_mem _ (h_dom z z_not_in_lattice)
    | succ m ih =>
      have hright : (J * z ^ (m + 1)) * z = J * z ^ (m + 1 + 1) := by
        rw [mul_assoc, ← pow_succ]
      have hleft : z * (J * z ^ (m + 1)) = -(J * z ^ (m + 1 + 1)) := by
        rw [← mul_assoc, hzJ, neg_mul, mul_assoc, ← pow_succ']
      have half_r_s_eq : J * z ^ (m + 1 + 1) =
          (1 / 2 : ℝ) • ((J * z ^ (m + 1)) * z - z * (J * z ^ (m + 1))) := by
        rw [hright, hleft]
        module
      rw [half_r_s_eq]
      exact L.smul_mem _ (homogeneous_submodule _ ih z z_not_in_lattice)
  have commute_sq : Commute J (z * z) := by
    show J * (z * z) = z * z * J
    rw [mul_assoc z z J, hzJ, mul_neg, ← mul_assoc z J z, hzJ, neg_mul, neg_neg, mul_assoc]
  have hodd : ∀ n : ℕ, z * (z * z) ^ (n + 1) ∈ commutator_span (L : Set (matrix_over g ℝ)) := by
    intro n
    set W := (z * z) ^ (n + 1) with hW
    have h_weighted_bound_3 : Commute J W := commute_sq.pow_right _
    have h_final_7 : Commute z W := ((Commute.refl z).mul_right (Commute.refl z)).pow_right _
    have det_bound : J * W ∈ L := by
      have exp_nilpotent_intertiner : W = z ^ (2 * n + 1 + 1) := by
        rw [hW, ← sq, ← pow_mul]
        congr 1
      rw [exp_nilpotent_intertiner]
      exact h_pow_in_l _
    have jz_in_l : J * z ∈ L := by simpa using h_pow_in_l 0
    have first_map_eq : (J * W) * (J * z) = -(z * W) := by
      calc (J * W) * (J * z) = J * (W * J) * z := by simp only [mul_assoc]
        _ = (J * J) * (W * z) := by rw [← h_weighted_bound_3.eq]; simp only [mul_assoc]
        _ = -(z * W) := by rw [h_period_domain_exists, neg_one_mul, ← h_final_7.eq]
    have h_second_in_k0 : (J * z) * (J * W) = z * W := by
      calc (J * z) * (J * W) = J * (z * J) * W := by simp only [mul_assoc]
        _ = -((J * J) * (z * W)) := by rw [hzJ]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = z * W := by rw [h_period_domain_exists, neg_one_mul, neg_neg]
    have h_z_w_eq : z * W = (-1 / 2 : ℝ) • ((J * W) * (J * z) - (J * z) * (J * W)) := by
      rw [first_map_eq, h_second_in_k0]
      module
    rw [h_z_w_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J * W, det_bound, J * z, jz_in_l, rfl⟩)
  have coefficients_realizable_as_mvpolynomials : ∀ s : Polynomial ℝ,
      z * ((z * z) * Polynomial.aeval (z * z) s) ∈ commutator_span (L : Set (matrix_over g ℝ)) := by
    intro s
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← pow_succ']
    exact Submodule.smul_mem _ _ (hodd i)
  have hint : IsIntegral ℝ (z * z) := IsIntegral.of_finite ℝ (z * z)
  obtain ⟨q, hpq, hq⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (minpoly.ne_zero hint) 0
  have zero_character_bounded_denominator : q.coeff 0 ≠ 0 := by
    rw [Polynomial.C_0, sub_zero, Polynomial.X_dvd_iff] at hq
    exact hq
  have exists_orthogonal_nilpotent_element : (z * z) ^ Polynomial.rootMultiplicity 0 (minpoly ℝ (z * z)) *
      Polynomial.aeval (z * z) q = 0 := by
    have := minpoly.aeval ℝ (z * z)
    rw [hpq] at this
    simpa using this
  set Q := Polynomial.aeval (z * z) q with q_zero_eq
  have h_eventually_eq_2 : z * Q = 0 := by
    apply posdef_hermitian_nilpotent_power hH homogeneous_component_id (2 * Polynomial.rootMultiplicity 0 (minpoly ℝ (z * z)))
    rw [pow_succ', pow_mul, sq, mul_assoc, exists_orthogonal_nilpotent_element, mul_zero]
  have hQ : Q = (z * z) * Polynomial.aeval (z * z) (Polynomial.divX q) +
      algebraMap ℝ (matrix_over g ℝ) (q.coeff 0) := by
    rw [q_zero_eq]
    nth_rewrite 1 [← Polynomial.X_mul_divX_add q]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  have hsum : z * ((z * z) * Polynomial.aeval (z * z) (Polynomial.divX q)) =
      -(q.coeff 0 • z) := by
    rw [hQ, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at h_eventually_eq_2
    exact eq_neg_of_add_eq_zero_left h_eventually_eq_2
  have hzeq : z = (-(q.coeff 0)⁻¹) • (z * ((z * z) *
      Polynomial.aeval (z * z) (Polynomial.divX q))) := by
    rw [hsum, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ zero_character_bounded_denominator, one_smul]
  rw [hzeq]
  exact Submodule.smul_mem _ _ (coefficients_realizable_as_mvpolynomials _)

end matrix_quadratic_form_bounds.good_uniformization_hypotheses

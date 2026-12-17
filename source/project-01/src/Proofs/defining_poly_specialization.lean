import Proofs.root_height_specialization
import Proofs.adjoin_root_matrix_norm

namespace bounded_height_framework_2.D
open Polynomial

private theorem defining_polynomial_is_monic : defining_polynomial_root_height_bounds_3.Monic := monic_X_pow_sub_C _ two_ne_zero

private theorem poly_nat_degree_eq_two : defining_polynomial_root_height_bounds_3.natDegree = 2 := natDegree_X_pow_sub_C

private theorem coeff_eq_partial_derivative_root_height_bounds_3 {K : Type} [Field K] (i : Fin 2) (G : (tangent_space_structure K)[X]) (n : ℕ) :
    (adjugate_times_eval i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  unfold adjugate_times_eval
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem poly_coeff_explicit (n : ℕ) : defining_polynomial_root_height_bounds_3.coeff n =
    if n = 2 then 1 else if n = 0 then -(MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6) else 0 := by
  simp only [defining_polynomial_root_height_bounds_3, coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> first | omega | simp_all

private theorem partial_deriv_eval : weighted_derivative_combination defining_polynomial_root_height_bounds_3 1 0 0 = C (-(6 * MvPolynomial.X 0 ^ 5) : tangent_space_structure ℚ) := by
  ext n : 1
  simp only [weighted_derivative_combination, map_one, one_mul, map_zero, zero_mul, add_zero, coeff_eq_partial_derivative_root_height_bounds_3, coeff_C, poly_coeff_explicit]
  split_ifs <;> subst_vars <;> simp_all [Derivation.leibniz_pow]

private theorem norm_sq_of_constant (c : tangent_space_structure ℚ) : project_x defining_polynomial_root_height_bounds_3 (C c) = c ^ 2 := by
  unfold project_x
  rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
    Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis' defining_polynomial_is_monic).basis, Fintype.card_fin,
    AdjoinRoot.powerBasis'_dim, poly_nat_degree_eq_two]

private theorem eval_norm_deriv_eq_four :
    MvPolynomial.eval ![0, 1] (project_x defining_polynomial_root_height_bounds_3 (derivative defining_polynomial_root_height_bounds_3)) = 4 := by
  unfold project_x
  rw [norm_commutes_with_ring_hom_root_height_bounds_3 (MvPolynomial.eval ![(0 : ℚ), 1]) defining_polynomial_is_monic]
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : defining_polynomial_root_height_bounds_3.map (MvPolynomial.eval ![(0 : ℚ), 1]) = X ^ 2 - C (-1 : ℚ) := by
    simp [defining_polynomial_root_height_bounds_3]
  have derivative_eval_eq : (derivative defining_polynomial_root_height_bounds_3).map (MvPolynomial.eval ![(0 : ℚ), 1]) = C 2 * X := by
    rw [← derivative_map, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
    simp
    rw [one_add_one_eq_two]
    exact (map_ofNat C 2).symm
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, derivative_eval_eq]
  have hP : (X ^ 2 - C (-1 : ℚ)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hP0 : (X ^ 2 - C (-1 : ℚ)) ≠ 0 := hP.ne_zero
  have hdim : (AdjoinRoot.powerBasis hP0).dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have bounded_integral_power_and_root : Algebra.norm ℚ (AdjoinRoot.root (X ^ 2 - C (-1 : ℚ))) = 1 := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis hP0)
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hP0, hP.leadingCoeff, inv_one, map_one, mul_one, hdim] at h
    rw [h]
    simp
  have hfin : Module.finrank ℚ (AdjoinRoot (X ^ 2 - C (-1 : ℚ))) = 2 := by
    rw [(AdjoinRoot.powerBasis hP0).finrank, hdim]
  rw [map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
    bounded_integral_power_and_root, hfin]
  norm_num

theorem specialization_condition_holds : specialization_condition_root_height_bounds_3 := by
  refine ⟨by norm_num, le_rfl, ⟨defining_polynomial_is_monic, poly_nat_degree_eq_two, ?_⟩, MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
  · intro i hi
    rw [poly_coeff_explicit]
    interval_cases i
    · rw [ite_eq_right (by norm_num), ite_eq_left rfl]
      exact ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 6).sub (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 6)).neg
    · rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      exact MvPolynomial.isHomogeneous_zero (Fin 2) ℚ _
    · rw [ite_eq_left rfl]
      exact MvPolynomial.isHomogeneous_one (Fin 2) ℚ
  ·
    set algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure ℚ
    have hG : defining_polynomial_root_height_bounds_3.map (MvPolynomial.map (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic)) =
        X ^ 2 - C ((MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic)) := by
      simp [defining_polynomial_root_height_bounds_3]
    rw [hG]
    have h_nat_degree_bound_3 : (X ^ 2 - C ((MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic))).Monic :=
      monic_X_pow_sub_C _ two_ne_zero
    by_contra hn
    obtain ⟨c₁, c₂, h0, h1⟩ := (h_nat_degree_bound_3.not_irreducible_iff_exists_add_mul_eq_coeff natDegree_X_pow_sub_C).1 hn
    simp only [coeff_sub, coeff_X_pow, coeff_C] at h0 h1
    norm_num at h0 h1
    have hc : c₂ = -c₁ := by linear_combination -h1
    subst hc
    have hsq : (MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) = c₁ * c₁ := by
      linear_combination -h0
    let ψ : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic[X] := (MvPolynomial.aeval (![X, 1] : Fin 2 → algebraic_closure_Q_galois_stabilizer_arithmetic[X])).toRingHom
    have hψ := congrArg ψ hsq
    simp only [map_sub, map_pow, map_mul] at hψ
    have h_log_height_nonneg_4 : ψ (MvPolynomial.X 0) = X := by simp [ψ]
    have hX1 : ψ (MvPolynomial.X 1) = 1 := by simp [ψ]
    rw [h_log_height_nonneg_4, hX1, one_pow] at hψ
    have approximation_bound_transfer : Squarefree (X ^ 6 - C (1 : algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
      (separable_X_pow_sub_C (1 : algebraic_closure_Q_galois_stabilizer_arithmetic) (by norm_num) one_ne_zero).squarefree
    have hu : IsUnit (ψ c₁) := approximation_bound_transfer _ ⟨1, by rw [map_one, ← hψ, mul_one]⟩
    have total_coeff_degree := natDegree_eq_zero_of_isUnit (hψ ▸ hu.mul hu : IsUnit (X ^ 6 - (1 : algebraic_closure_Q_galois_stabilizer_arithmetic[X])))
    rw [← map_one C, natDegree_X_pow_sub_C] at total_coeff_degree
    exact absurd total_coeff_degree (by norm_num)
  ·
    intro h hΔ hΦ
    rw [partial_deriv_eval, norm_sq_of_constant] at hΦ
    have diagonalize_cover_result : h ∣ MvPolynomial.X 0 ^ 10 := by
      have h_radical_pos : (-(6 * MvPolynomial.X 0 ^ 5) : tangent_space_structure ℚ) ^ 2 = MvPolynomial.C (36 : ℚ) * MvPolynomial.X 0 ^ 10 := by
        rw [map_ofNat]; ring
      rw [h_radical_pos] at hΦ
      have is_unit_36 : IsUnit (MvPolynomial.C (36 : ℚ) : tangent_space_structure ℚ) :=
        IsUnit.of_mul_eq_one (MvPolynomial.C (1 / 36 : ℚ)) (by rw [← map_mul]; norm_num)
      exact (is_unit_36.dvd_mul_left).1 hΦ
    obtain ⟨i, hi, u, hu⟩ := (dvd_prime_pow MvPolynomial.X_prime 10).1 diagonalize_cover_result
    have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
      rintro rfl
      have := zero_dvd_iff.1 diagonalize_cover_result
      exact pow_ne_zero 10 (MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)) this
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have total_coeff_degree : h.totalDegree + (u : tangent_space_structure ℚ).totalDegree = 0 := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain height_bound_with_discriminant_height_and_lattice_definitions u.ne_zero, hu, pow_zero,
          MvPolynomial.totalDegree_one]
      omega
    · exfalso
      have hX : (MvPolynomial.X 0 : tangent_space_structure ℚ) ∣ project_x defining_polynomial_root_height_bounds_3 (derivative defining_polynomial_root_height_bounds_3) := by
        refine dvd_trans ?_ hΔ
        refine ⟨MvPolynomial.X 0 ^ (i - 1) * ((u⁻¹ : (tangent_space_structure ℚ)ˣ) : tangent_space_structure ℚ), ?_⟩
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos, ← hu, mul_assoc, Units.mul_inv, mul_one]
      have := map_dvd (MvPolynomial.eval ![(0 : ℚ), 1]) hX
      rw [eval_norm_deriv_eq_four] at this
      simp at this

end bounded_height_framework_2.D

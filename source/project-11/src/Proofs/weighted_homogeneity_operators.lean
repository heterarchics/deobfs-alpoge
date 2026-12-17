import Proofs.weighted_homogeneous_poly
import Proofs.root_height_homogenization_2

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

variable {K : Type} [Field K]

theorem partial_derivative_formula (p : ℕ) (u : mv_poly_fin3_fin2_root_height_bound_homogenization K) :
    pderiv_difference_derivation p K u = MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) u -
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ (p - 1) * MvPolynomial.pderiv ((1 : Fin 3),
        (1 : Fin 2)) u := by
  simp [pderiv_difference_derivation]

private theorem operator_preserves_weighted_homogeneity_root_height_bound_homogenization {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {u : mv_poly_fin3_fin2_root_height_bound_homogenization K}
    {n : ℤ} (hu : u.IsWeightedHomogeneous (fun v => (combined_weight a p v : ℤ)) n) :
    (pderiv_difference_derivation p K u).IsWeightedHomogeneous (fun v => (combined_weight a p v : ℤ)) (n - a) := by
  have e0 : (combined_weight a p ((1 : Fin 3), (0 : Fin 2)) : ℤ) = a := by
    simp [combined_weight, weight_vector_a_root_height_bound_homogenization]
  have e1 : (combined_weight a p ((1 : Fin 3), (1 : Fin 2)) : ℤ) = p * a := by
    simp [combined_weight, weight_vector_a_root_height_bound_homogenization]
  have h0 := partial_derivative_shifts_weighted_degree hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := ((MvPolynomial.isWeightedHomogeneous_X K _ ((1 : Fin 3), (0 : Fin 2))).pow
    (p - 1)).mul (partial_derivative_shifts_weighted_degree hu ((1 : Fin 3), (1 : Fin 2)))
  rw [e0] at h0 h1
  rw [e1] at h1
  rw [partial_derivative_formula]
  refine weighted_homogeneous_sub_multivariate_polynomial_homogeneous h0 ?_
  convert h1 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

private theorem iterated_operator_weighted_degree {p : ℕ} (hp : 1 ≤ p) (a : ℕ)
    {g u : mv_poly_fin3_fin2_root_height_bound_homogenization K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (combined_weight a p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (combined_weight a p v : ℤ)) e) (j : ℕ) :
    (recurrence_sequence (pderiv_difference_derivation p K) g u (j + 1)).IsWeightedHomogeneous
      (fun v => (combined_weight a p v : ℤ)) (e + j * eg - (j + 1) * a) := by
  induction j with
  | zero => simpa [recurrence_sequence] using operator_preserves_weighted_homogeneity_root_height_bound_homogenization hp a hu
  | succ j ih =>
    have h1 := hg.mul (operator_preserves_weighted_homogeneity_root_height_bound_homogenization hp a ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C _ ((2 * j + 1 : ℕ) : K)).mul
      ((operator_preserves_weighted_homogeneity_root_height_bound_homogenization hp a hg).mul ih)
    rw [map_natCast] at h2
    refine weighted_homogeneous_sub_multivariate_polynomial_homogeneous ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem composite_operator_weighted_degree {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {g kronecker_delta_index u : mv_poly_fin3_fin2_root_height_bound_homogenization K}
    {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (combined_weight a p v : ℤ)) eg)
    (hw : kronecker_delta_index.IsWeightedHomogeneous (fun v => (combined_weight a p v : ℤ)) (eg + a))
    (hu : u.IsWeightedHomogeneous (fun v => (combined_weight a p v : ℤ)) e) :
    (taylor_like_expansion p (pderiv_difference_derivation p K) g kronecker_delta_index u).IsWeightedHomogeneous (fun v => (combined_weight a p v : ℤ))
      (e + 2 * p * eg) := by
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ (weighted_homogeneous_finset_sum_multivariate_polynomial_homogeneous _ _ ?_)
  · convert (hg.pow (2 * p)).mul hu using 1
    ring
  · intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by grind⟩
    have hk : 2 * (k + 1) ≤ 2 * p + 1 := by grind
    have h := ((((weighted_homogeneous_neg_multivariate_polynomial_homogeneous hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C _ (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (iterated_operator_weighted_degree hp a hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    simp only [nsmul_eq_mul, Nat.cast_sub hk]
    push_cast
    ring

end multivariate_polynomial_homogeneous.heights_valuations_kahler

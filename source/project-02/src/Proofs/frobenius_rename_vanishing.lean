import Proofs.witt_poly_evaluation_2

noncomputable section
namespace bounded_height_framework.D
open MvPolynomial

section Rename
variable {K : Type} [CommRing K] {σ τ : Type}

theorem derivation_rename_vanishing (D : Derivation K (MvPolynomial τ K) (MvPolynomial τ K)) (f : σ → τ)
    (h : ∀ i, D (X (f i)) = 0) (φ : MvPolynomial σ K) : D (rename f φ) = 0 := by
  induction φ using MvPolynomial.induction_on
  · rename_i c
    rw [rename_C]
    exact MvPolynomial.derivation_C D c
  · rename_i hφ hψ
    rw [map_add, map_add, hφ, hψ, add_zero]
  · rename_i φ i hφ
    rw [map_mul, rename_X, Derivation.leibniz, hφ, h, smul_zero, smul_zero, add_zero]

theorem finsupp_weight_map_domain_root_height_bounds_3_3 (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ) (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  refine Finsupp.induction_linear d ?_ ?_ ?_
  · simp
  · intro d e hd he
    rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

theorem rename_preserves_weighted_homogeneity.rename_preserves_weighted_homogeneity_root_height_bounds_3_3 {w : σ → ℕ} {w' : τ → ℕ} (f : σ → τ) (hw : ∀ i, w' (f i) = w i)
    {φ : MvPolynomial σ K} {m : ℕ} (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [finsupp_weight_map_domain_root_height_bounds_3_3 w w' f hw, hφ (mem_support_iff.1 hd)]

end Rename

section complex_p_adic_instances
variable (p : ℕ) (K : Type) [Field K]

theorem frobenius_vanishes_on_X_j0 (j : Fin 3) (hj : j ≠ 1) : defining_derivation p K (X (j, 0)) = 0 := by
  classical
  simp [defining_derivation, pderiv_X, hj]

theorem frobenius_vanishes_on_renamed_polynomial (Δ : MvPolynomial (Fin 2) K) :
    defining_derivation p K (rename_to_fin3_fin2_root_height_bounds_3 K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  have : rename_to_fin3_fin2_root_height_bounds_3 K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [rename_to_fin3_fin2_root_height_bounds_3, rename_rename]
    rfl
  rw [this]
  refine derivation_rename_vanishing _ _ (fun i => ?_) Δ
  fin_cases i
  · exact frobenius_vanishes_on_X_j0 p K 0 (by decide)
  · exact frobenius_vanishes_on_X_j0 p K 2 (by decide)

theorem frobenius_vanishes_on_X00_power (k : ℕ) : defining_derivation p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := by
  rw [Derivation.leibniz_pow, frobenius_vanishes_on_X_j0 p K 0 (by decide), smul_zero, smul_zero]

theorem renamed_polynomial_weighted_homogeneous (a : ℕ) {Δ : MvPolynomial (Fin 2) K} {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (rename_to_fin3_fin2_root_height_bounds_3 K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) δ := by
  have : rename_to_fin3_fin2_root_height_bounds_3 K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [rename_to_fin3_fin2_root_height_bounds_3, rename_rename]
    rfl
  rw [this]
  refine rename_preserves_weighted_homogeneity.rename_preserves_weighted_homogeneity_root_height_bounds_3_3 _ (fun i => ?_) hΔ
  fin_cases i <;> simp [extended_weight_root_height_bounds_3, weight_vector_root_height_bounds_3_3]

end complex_p_adic_instances

section Arithmetic

theorem prime_bound_by (p N : ℕ) (hN : 1 ≤ N) : p ≤ 4 * N * ceiling_quotient_formula p N := by
  unfold ceiling_quotient_formula
  have hpos : 0 < 4 * N := by omega
  have h1 := Nat.div_add_mod (p + 4 * N - 1) (4 * N)
  have h2 := Nat.mod_lt (p + 4 * N - 1) hpos
  generalize 4 * N * ((p + 4 * N - 1) / (4 * N)) = s at h1 ⊢
  generalize (p + 4 * N - 1) % (4 * N) = r at h1 h2
  omega

theorem product_bound_with (p a N : ℕ) (ha : 1 ≤ a) (hN : 1 ≤ N) :
    p * (bound_intermediate a N + 1) ≤ (arithmetic_expression_p_a_N p a N + ceiling_quotient_formula p N) * spectral_decomposition_core a N := by
  have hk := prime_bound_by p N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize ceiling_quotient_formula p (M + 1) = k at hk ⊢
  simp only [bound_intermediate, arithmetic_expression_p_a_N, spectral_decomposition_core, Nat.add_sub_cancel]
  have h2 : p * (2 * a * M + 1) ≤ k * (8 * a * (M + 1) ^ 2) := by
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (4 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = k * (8 * a * (M + 1) ^ 2) := by ring
  nlinarith [h2]

theorem exact_identity (p a N : ℕ) (hN : 1 ≤ N) :
    spectral_decomposition_core a N * arithmetic_expression_p_a_N p a N + 2 * p * (a * (N - 1)) = p * bound_intermediate a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [bound_intermediate, arithmetic_expression_p_a_N, Nat.add_sub_cancel]
  ring

end Arithmetic

theorem weighted_homogeneous_nat_vs_int_cast {R σ : Type} [CommRing R] (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

theorem power_of_weighted_homogeneous {R σ : Type} [CommRing R] {w : σ → ℕ} {φ : MvPolynomial σ R} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) (n : ℕ) : (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  simpa [smul_eq_mul] using hφ.pow n

theorem ideal_membership_decomposition_holds : ideal_membership_decomposition_root_height_bounds_3 := by
  intro p _ K _ _ a N δ kronecker_delta_index period_matrix_col0 Q Δ eval_sum_result_2 h_extra_hyp_3 hd_one_one ha hN hg hw1 h_approx_bound_14 hw0 h_special_eigenvector_2 hQ hΔ hmem
  obtain ⟨h_linear_map_2, bound_add_diophantine_approximation_bounds_7, hdiff, h_ideal_vanishes⟩ := eval_sum_result_2 p K (complex_p_adic_instances K) (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index period_matrix_col0 hg rfl hw1
  have sup_tangent_det_pos : (proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ spectral_decomposition_core a N)).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (p * bound_intermediate a N) := by
    have h_weighted_hom : kronecker_delta_index.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (a * (N - 1) + a) := by
      have e : a * (N - 1) + a = a * N := by
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
      rw [e]
      exact hw0
    have h_u_mem := (weighted_homogeneous_nat_vs_int_cast (extended_weight_root_height_bounds_3 a p) _ _).2 h_approx_bound_14
    have weight_cast_bound := (weighted_homogeneous_nat_vs_int_cast (extended_weight_root_height_bounds_3 a p) _ _).2 h_weighted_hom
    rw [Nat.cast_add] at weight_cast_bound
    have h_weighted_eq := (weighted_homogeneous_nat_vs_int_cast (extended_weight_root_height_bounds_3 a p) _ _).2 (power_of_weighted_homogeneous hQ (spectral_decomposition_core a N))
    have h := h_extra_hyp_3 p K a _ _ _ kronecker_delta_index _ h_u_mem weight_cast_bound h_weighted_eq
    have e : ((spectral_decomposition_core a N * arithmetic_expression_p_a_N p a N : ℕ) : ℤ) + 2 * p * ((a * (N - 1) : ℕ) : ℤ) = ((p * bound_intermediate a N : ℕ) : ℤ) := by
      rw [← exact_identity p a N hN]
      push_cast
      ring
    rw [e] at h
    exact (weighted_homogeneous_nat_vs_int_cast (extended_weight_root_height_bounds_3 a p) _ _).1 h
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ kronecker_delta_index = 0 →
      eval ξ (proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ spectral_decomposition_core a N)) =
        eval ξ (defining_derivation p K kronecker_delta_index) ^ (2 * p) * eval ξ Q ^ spectral_decomposition_core a N := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ spectral_decomposition_core a N))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, alpha_vanishes⟩ := Ideal.mem_span_insert.1 hmem
  have h_decomp_bound_2 : (rename_to_fin3_fin2_root_height_bounds_3 K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ spectral_decomposition_core a N -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (arithmetic_expression_p_a_N p a N + ceiling_quotient_formula p N)) ^ spectral_decomposition_core a N ∈ Ideal.span {kronecker_delta_index, period_matrix_col0} := by
    rw [← Ideal.Quotient.eq, alpha_vanishes]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', h_mem_span_7⟩ := Ideal.mem_span_pair.1 h_decomp_bound_2
  have hc : defining_derivation p K (rename_to_fin3_fin2_root_height_bounds_3 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * spectral_decomposition_core a N)) = 0 := by
    rw [Derivation.leibniz_pow, frobenius_vanishes_on_renamed_polynomial, smul_zero, smul_zero]
  have v_le_bound_expr : rename_to_fin3_fin2_root_height_bounds_3 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * spectral_decomposition_core a N) * proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ spectral_decomposition_core a N) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((arithmetic_expression_p_a_N p a N + ceiling_quotient_formula p N) * spectral_decomposition_core a N) * proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (α ^ spectral_decomposition_core a N) +
        (proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (kronecker_delta_index * E) + proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (period_matrix_col0 * E')) := by
    rw [← h_linear_map_2 _ _ hc]
    have e : rename_to_fin3_fin2_root_height_bounds_3 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * spectral_decomposition_core a N) * Q ^ spectral_decomposition_core a N =
        X ((0 : Fin 3), (0 : Fin 2)) ^ ((arithmetic_expression_p_a_N p a N + ceiling_quotient_formula p N) * spectral_decomposition_core a N) * α ^ spectral_decomposition_core a N + (kronecker_delta_index * E + period_matrix_col0 * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -h_mem_span_7
    rw [e, bound_add_diophantine_approximation_bounds_7, bound_add_diophantine_approximation_bounds_7, h_linear_map_2 _ _ (frobenius_vanishes_on_X00_power p K _)]
  have hle := product_bound_with p a N ha hN
  have h_mem_iff_mul_eq_zero : rename_to_fin3_fin2_root_height_bounds_3 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * spectral_decomposition_core a N) * proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ spectral_decomposition_core a N) ∈
      Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (bound_intermediate a N + 1)), kronecker_delta_index ^ p, period_matrix_col0]) := by
    have hsub : Ideal.span {kronecker_delta_index ^ p, period_matrix_col0} ≤
        Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (bound_intermediate a N + 1)), kronecker_delta_index ^ p, period_matrix_col0]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [v_le_bound_expr]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (h_ideal_vanishes E).1) (hsub (h_ideal_vanishes E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have h_subspace_bound : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (bound_intermediate a N + 1)), kronecker_delta_index ^ p, period_matrix_col0] i).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p)
      (![p * (bound_intermediate a N + 1), p * (a * N), p * (a * N)] i) := by
    intro i
    fin_cases i
    · have h := power_of_weighted_homogeneous (isWeightedHomogeneous_X K (extended_weight_root_height_bounds_3 a p) ((0 : Fin 3), (0 : Fin 2)))
        (p * (bound_intermediate a N + 1))
      simpa [extended_weight_root_height_bounds_3, weight_vector_root_height_bounds_3_3] using h
    · exact power_of_weighted_homogeneous hw0 p
    · exact h_special_eigenvector_2
  have hPe : (rename_to_fin3_fin2_root_height_bounds_3 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * spectral_decomposition_core a N) * proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ spectral_decomposition_core a N)).IsWeightedHomogeneous
      (extended_weight_root_height_bounds_3 a p) (p * (spectral_decomposition_core a N * δ + bound_intermediate a N)) := by
    have h := (power_of_weighted_homogeneous (renamed_polynomial_weighted_homogeneous p K a hΔ) (p * spectral_decomposition_core a N)).mul sup_tangent_det_pos
    have e : p * (spectral_decomposition_core a N * δ + bound_intermediate a N) = p * spectral_decomposition_core a N * δ + p * bound_intermediate a N := by ring
    rw [e]
    exact h
  obtain ⟨c, hc, h_aeval_eq_submodule⟩ := hd_one_one K (extended_weight_root_height_bounds_3 a p) _ _ _ _ h_subspace_bound hPe h_mem_iff_mul_eq_zero
  refine ⟨proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ spectral_decomposition_core a N), c 0, c 1, c 2, sup_tangent_det_pos, homogeneous_form_eval_diophantine_approximation_main_2, ?_, (h_aeval_eq_submodule 0).1, (h_aeval_eq_submodule 1).1,
    (h_aeval_eq_submodule 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end bounded_height_framework.D

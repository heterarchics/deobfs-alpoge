import Proofs.weighted_poly_irreducibility_2
import Proofs.iterated_derivation_properties
import Proofs.weighted_homogeneity_preservation
import Proofs.frobenius_rename_vanishing
import Proofs.weighted_homogeneous_decomp

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open MvPolynomial D

namespace derivation_weighted_homogeneity
variable {K : Type} [Field K]

theorem derivative_preserves_weighted_homogeneity_derivation_weighted_homogeneity {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {u : complex_p_adic_instances K} {n : ℤ}
    (hu : u.IsWeightedHomogeneous (fun v => (tag_of ω p v : ℤ)) n) :
    (defining_derivation p K u).IsWeightedHomogeneous (fun v => (tag_of ω p v : ℤ)) (n - ω 1) := by
  have e0 : ((tag_of ω p ((1 : Fin 3), (0 : Fin 2)) : ℕ) : ℤ) = ω 1 := by simp [tag_of]
  have e1 : ((tag_of ω p ((1 : Fin 3), (1 : Fin 2)) : ℕ) : ℤ) = p * ω 1 := by simp [tag_of]
  have h0 := weighted_homogeneous_partial_derivative hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := weighted_homogeneous_partial_derivative hu ((1 : Fin 3), (1 : Fin 2))
  have hX := MvPolynomial.isWeightedHomogeneous_X K (fun v => (tag_of ω p v : ℤ)) ((1 : Fin 3), (0 : Fin 2))
  have h2 := (hX.pow (p - 1)).mul h1
  rw [e0] at h0 h2
  rw [e1] at h2
  rw [differential_operator_explicit_formula]
  refine weighted_homogeneous_sub_root_height_bounds_3 h0 ?_
  convert h2 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

theorem iterated_derivative_weighted_homogeneity {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {g u : complex_p_adic_instances K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (tag_of ω p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (tag_of ω p v : ℤ)) e) (j : ℕ) :
    (recursive_sequence_root_height_bounds_3 (defining_derivation p K) g u (j + 1)).IsWeightedHomogeneous (fun v => (tag_of ω p v : ℤ))
      (e + (j : ℤ) * eg - ((j : ℤ) + 1) * (ω 1 : ℤ)) := by
  induction j with
  | zero =>
    have h := derivative_preserves_weighted_homogeneity_derivation_weighted_homogeneity (K := K) hp ω hu
    show (defining_derivation p K u).IsWeightedHomogeneous _ _
    convert h using 1
    push_cast
    ring
  | succ j ih =>
    have hng := derivative_preserves_weighted_homogeneity_derivation_weighted_homogeneity hp ω hg
    have h1 := hg.mul (derivative_preserves_weighted_homogeneity_derivation_weighted_homogeneity hp ω ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C (fun v => (tag_of ω p v : ℤ)) ((2 * j + 1 : ℕ) : K)).mul (hng.mul ih)
    rw [map_natCast] at h2
    show (g * defining_derivation p K (recursive_sequence_root_height_bounds_3 (defining_derivation p K) g u (j + 1)) -
      ((2 * j + 1 : ℕ) : complex_p_adic_instances K) * (defining_derivation p K g * recursive_sequence_root_height_bounds_3 (defining_derivation p K) g u (j + 1))).IsWeightedHomogeneous _ _
    refine weighted_homogeneous_sub_root_height_bounds_3 ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem projection_weighted_homogeneity {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {g kronecker_delta_index u : complex_p_adic_instances K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (tag_of ω p v : ℤ)) eg)
    (hw : kronecker_delta_index.IsWeightedHomogeneous (fun v => (tag_of ω p v : ℤ)) (eg + ω 1))
    (hu : u.IsWeightedHomogeneous (fun v => (tag_of ω p v : ℤ)) e) :
    (proj p (defining_derivation p K) g kronecker_delta_index u).IsWeightedHomogeneous (fun v => (tag_of ω p v : ℤ)) (e + 2 * p * eg) := by
  unfold proj
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
  · convert (hg.pow (2 * p)).mul hu using 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  · refine weighted_homogeneous_finset_sum_root_height_bounds_3 _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h := ((((weighted_homogeneous_neg_root_height_bounds_3 hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C (fun v => (tag_of ω p v : ℤ)) (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (iterated_derivative_weighted_homogeneity hp ω hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega : 2 * (k + 1) ≤ 2 * p + 1)]
    push_cast
    ring

end derivation_weighted_homogeneity

theorem namespace_irreducibility_height_bounds : derivation_weighted_homogeneity := by
  intro p _ K _ _ ω eg D κ δ T e kronecker_delta_index period_matrix_col0 Q schmidt_subspace_conditions hω hg hw1 h_approx_bound_10 hw0 h_special_eigenvector hQ hΔ hmem hle
  obtain ⟨h_linear_map_3, bound_add_diophantine_approximation_bounds_7, hdiff, h_ideal_vanishes⟩ := projection_map_properties p K (complex_p_adic_instances K) (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index period_matrix_col0 hg rfl hw1
  have hX : ∀ k : ℕ, defining_derivation p K (X ((2 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    rw [Derivation.leibniz_pow, frobenius_vanishes_on_X_j0 p K 2 (by decide), smul_zero, smul_zero]
  have sup_tangent_det_pos : (proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ T)).IsWeightedHomogeneous (tag_of ω p) (T * D + 2 * p * eg) := by
    have h_u_mem := (weighted_homogeneous_nat_vs_int_cast (tag_of ω p) _ _).2 h_approx_bound_10
    have weight_cast_bound := (weighted_homogeneous_nat_vs_int_cast (tag_of ω p) _ _).2 hw0
    rw [Nat.cast_add] at weight_cast_bound
    have h_weighted_eq := (weighted_homogeneous_nat_vs_int_cast (tag_of ω p) _ _).2 (power_of_weighted_homogeneous hQ T)
    have h := derivation_weighted_homogeneity.projection_weighted_homogeneity (Fact.out : p.Prime).one_lt.le ω h_u_mem weight_cast_bound h_weighted_eq
    refine (weighted_homogeneous_nat_vs_int_cast (tag_of ω p) _ _).1 ?_
    convert h using 1
    push_cast
    ring
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ kronecker_delta_index = 0 →
      eval ξ (proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ T)) =
        eval ξ (defining_derivation p K kronecker_delta_index) ^ (2 * p) * eval ξ Q ^ T := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ T))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, alpha_vanishes⟩ := Ideal.mem_span_insert.1 hmem
  have h_decomp_bound : (schmidt_subspace_conditions ^ p * Q) ^ T -
      (α * X ((2 : Fin 3), (0 : Fin 2)) ^ (D + κ)) ^ T ∈ Ideal.span {kronecker_delta_index, period_matrix_col0} := by
    rw [← Ideal.Quotient.eq, alpha_vanishes]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', h_mem_span_2⟩ := Ideal.mem_span_pair.1 h_decomp_bound
  have hc : defining_derivation p K (schmidt_subspace_conditions ^ (p * T)) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, Nat.cast_mul, CharP.cast_eq_zero (complex_p_adic_instances K) p, zero_mul, zero_mul]
  have v_le_bound_expr : schmidt_subspace_conditions ^ (p * T) * proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ T) =
      X ((2 : Fin 3), (0 : Fin 2)) ^ ((D + κ) * T) * proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (α ^ T) +
        (proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (kronecker_delta_index * E) + proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (period_matrix_col0 * E')) := by
    rw [← h_linear_map_3 _ _ hc]
    have e' : schmidt_subspace_conditions ^ (p * T) * Q ^ T =
        X ((2 : Fin 3), (0 : Fin 2)) ^ ((D + κ) * T) * α ^ T + (kronecker_delta_index * E + period_matrix_col0 * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -h_mem_span_2
    rw [e', bound_add_diophantine_approximation_bounds_7, bound_add_diophantine_approximation_bounds_7, h_linear_map_3 _ _ (hX _)]
  rw [mul_comm] at hle
  have h_mem_iff_mul_eq_zero : schmidt_subspace_conditions ^ (p * T) * proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ T) ∈
      Ideal.span (Set.range ![X ((2 : Fin 3), (0 : Fin 2)) ^ e, kronecker_delta_index ^ p, period_matrix_col0]) := by
    have hsub : Ideal.span {kronecker_delta_index ^ p, period_matrix_col0} ≤
        Ideal.span (Set.range ![X ((2 : Fin 3), (0 : Fin 2)) ^ e, kronecker_delta_index ^ p, period_matrix_col0]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [v_le_bound_expr]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (h_ideal_vanishes E).1) (hsub (h_ideal_vanishes E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have h_subspace_bound : ∀ i, (![X ((2 : Fin 3), (0 : Fin 2)) ^ e, kronecker_delta_index ^ p, period_matrix_col0] i).IsWeightedHomogeneous (tag_of ω p)
      (![e, p * (eg + ω 1), p * (eg + ω 1)] i) := by
    intro i
    fin_cases i
    · have h := power_of_weighted_homogeneous (isWeightedHomogeneous_X K (tag_of ω p) ((2 : Fin 3), (0 : Fin 2)))
        e
      simpa [tag_of, hω] using h
    · exact power_of_weighted_homogeneous hw0 p
    · exact h_special_eigenvector
  have hPe := (power_of_weighted_homogeneous hΔ (p * T)).mul sup_tangent_det_pos
  obtain ⟨c, hc, h_aeval_eq_submodule⟩ := homogeneous_ideal_membership_decomposition_holds K (tag_of ω p) _ _ _ _ h_subspace_bound hPe h_mem_iff_mul_eq_zero
  refine ⟨proj p (defining_derivation p K) (defining_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ T), c 0, c 1, c 2, sup_tangent_det_pos, homogeneous_form_eval_diophantine_approximation_main_2, ?_, (h_aeval_eq_submodule 0).1, (h_aeval_eq_submodule 1).1,
    (h_aeval_eq_submodule 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end bounded_height_framework.irreducibility_height_bounds

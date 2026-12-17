module

public import Proofs.sub_shift_iterate_bound
public import Proofs.matrix_shift_submodule
public import Proofs.pi_map_submodule_rank
public import Proofs.submodule_relation_props
public import Proofs.trunc_matrix_factorization

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds matrix_step_filtration_foundations submodule_filtration_coefficient_maps

open Polynomial in
def product_polynomial_from_edges {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (s : Fin k → ℕ) : ℚ[X] :=
  ∏ v, (C (E.g v 0 0) * X + C (E.g v 0 1)) ^ s v

theorem sub_shift_identity {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_from_edges E s) e (e + ∑ v, s v)) (sub_infimum E s (n + 1) (e + ∑ v, s v)) =
      sub_infimum E s n e := by
  classical
  have hinf : ∀ X : Fin k → A.M.Sub (Fin (e + ∑ v, s v)),
      matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_from_edges E s) e (e + ∑ v, s v)) (⨅ v, X v) =
        ⨅ v, matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_from_edges E s) e (e + ∑ v, s v)) (X v) := by
    intro X
    ext x
    show base_tag_true A.M.W _ x ∈ (⨅ v, X v).1 ↔ x ∈ (⨅ v, matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 _ (X v)).1
    rw [cocycle_rotation_degree_bounds.mem_iinf_iff, cocycle_rotation_degree_bounds.mem_iinf_iff]
    rfl
  unfold sub_infimum
  rw [hinf]
  congr 1
  funext v
  have extended_node_to_base : ∀ (a : ℤ) (e' : ℕ),
      sub_step E v a e' = slope_at_prime (E.g v) (fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ))) e' := fun _ _ => rfl
  rw [extended_node_to_base, extended_node_to_base]
  have hmono : ∀ a : ℤ, Monotone fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ)) := by
    intro a i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have H_product_rule : product_polynomial_from_edges E s =
      matrix_row_to_poly (E.g v) 0 ^ s v * ∏ w ∈ Finset.univ.erase v, matrix_row_to_poly (E.g w) 0 ^ s w :=
    (Finset.mul_prod_erase _ (fun w => matrix_row_to_poly (E.g w) 0 ^ s w) (Finset.mem_univ v)).symm
  have hsum : ∑ w, s w = s v + ∑ w ∈ Finset.univ.erase v, s w :=
    (Finset.add_sum_erase _ s (Finset.mem_univ v)).symm
  have hp : (∏ w ∈ Finset.univ.erase v, matrix_row_to_poly (E.g w) 0 ^ s w).natDegree + e ≤
      e + ∑ w ∈ Finset.univ.erase v, s w := by
    have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase v) (fun w => matrix_row_to_poly (E.g w) 0 ^ s w)
    have h2 : ∑ w ∈ Finset.univ.erase v, (matrix_row_to_poly (E.g w) 0 ^ s w).natDegree ≤
        ∑ w ∈ Finset.univ.erase v, s w :=
      Finset.sum_le_sum fun w _ => charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound _ 0 _
    omega
  have hoff : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 := by
    intro w hw
    exact sub_ne_zero.mpr (E.reduced_matrix_construction (Ne.symm (Finset.ne_of_mem_erase hw)))
  rw [H_product_rule, ← cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product _ hp (e + ∑ w, s w), ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
    matrix_shift_submodule_m_step (E.det v) (s v) _ (e + ∑ w ∈ Finset.univ.erase v, s w) (e + ∑ w, s w)
      (by omega),
    matrix_shift_submodule_product_invariance (E.det v) (fun i j hij => hmono _ (Nat.add_le_add_right hij (s v))) E.g s
      (Finset.univ.erase v) hoff e _ rfl]
  congr 1
  funext j
  congr 1
  push_cast
  ring

theorem valuation_degree_subadditivity {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    finite_strict_complete_distance.is_pow_of_succ (sub_infimum E s (n + 1) (e + ∑ v, s v)) ≤
      finite_strict_complete_distance.is_pow_of_succ (sub_infimum E s n e) + ∑ v, ∑ i ∈ Finset.range (s v),
        finite_strict_complete_distance.is_pow_of_succ ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i)) := by
  classical
  have H := pairwise_distinct_eigenvalue_matrix_construction (M := A.M) E.g E.det E.reduced_matrix_construction s e
  dsimp only at H
  obtain ⟨-, left_kernel_of_one_minus_eps⟩ := H
  have hq : (∏ v, matrix_row_to_poly (E.g v) 0 ^ s v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (charpoly_coeff_vector_truncation.polynomial_power_nonzero (E.det v))
  have total_coeff_degree : (∏ v, matrix_row_to_poly (E.g v) 0 ^ s v).natDegree ≤ ∑ v, s v :=
    (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun v _ => charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound _ 0 _)
  have ht := companion_matrix_kernel_trivial (M := A.M) hq e (∑ v, s v) total_coeff_degree
  have hlg := cocycle_rotation_degree_bounds.rank_decomposition_via_kernel_image ht left_kernel_of_one_minus_eps (sub_infimum E s (n + 1) (e + ∑ v, s v))
  have hc : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (∏ v, matrix_row_to_poly (E.g v) 0 ^ s v) e (e + ∑ v, s v))
      (sub_infimum E s (n + 1) (e + ∑ v, s v)) = sub_infimum E s n e := sub_shift_identity E s n e
  rw [hlg, hc, add_comm]
  gcongr
  set U : Fin k → ℕ → A.M.Sub Unit :=
    fun v j => (E.z v).step ((((n + 1) * (s v : ℤ) : ℤ) : ℝ) - (j : ℝ)) with hU
  have hmono : ∀ v, Monotone (U v) := by
    intro v i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hle : matroid_structure_entropy_decomposition_determinant_4.Sub.map (fun i j => trunc_times_inverse (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
      (sub_infimum E s (n + 1) (e + ∑ v, s v)) ≤
      cocycle_rotation_degree_bounds.indexed_comap_iInf (fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w)))
        (fun v => bool_injection (U v) (s v)) := by
    apply cocycle_rotation_degree_bounds.map_lift_le_of_submatrix_bound
    intro v
    have hsub : (Matrix.submatrix (fun i j => trunc_times_inverse (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
        (fun i : Fin (s v) => (⟨v, i⟩ : Σ w, Fin (s w))) id) = trunc_times_inverse (E.g v) (s v) (e + ∑ v, s v) := by
      ext i j; rfl
    rw [hsub]
    have hF : IsUnit (matrix_from_poly_coeffs (E.g v) (e + ∑ v, s v)).det := (matrix_map_det_nonzero (E.det v) _).isUnit
    have h_sum_eq_5 : trunc_times_inverse (E.g v) (s v) (e + ∑ v, s v) * matrix_from_poly_coeffs (E.g v) (e + ∑ v, s v) =
        trunc ℚ (s v) (e + ∑ v, s v) := by
      unfold trunc_times_inverse
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hF, Matrix.mul_one]
    calc matroid_structure_entropy_decomposition_determinant_4.Sub.map (trunc_times_inverse (E.g v) (s v) (e + ∑ v, s v)) (sub_infimum E s (n + 1) (e + ∑ v, s v))
        ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.map (trunc_times_inverse (E.g v) (s v) (e + ∑ v, s v))
            (sub_step E v ((n + 1) * s v) (e + ∑ v, s v)) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (iInf_le _ v)
      _ = matroid_structure_entropy_decomposition_determinant_4.Sub.map (trunc ℚ (s v) (e + ∑ v, s v)) (bool_injection (U v) (e + ∑ v, s v)) := by
          show matroid_structure_entropy_decomposition_determinant_4.Sub.map _ (matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_from_poly_coeffs (E.g v) _) (bool_injection (U v) _)) = _
          rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, h_sum_eq_5]
      _ ≤ bool_injection (U v) (s v) := truncation_map_le (hmono v) _ _
  refine (finite_strict_complete_distance.rank_monotone_in_naturals hle).trans (le_of_eq ?_)
  rw [cocycle_rotation_degree_bounds.rank_lift_eq_sum (f := fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w))) Function.bijective_id]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold bool_injection
  rw [matrix_step_filtration_foundations.card_pi_unit_eq_sum, Fin.sum_univ_eq_sum_range (fun i => finite_strict_complete_distance.is_pow_of_succ (U v i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hU]
  congr 2
  push_cast
  ring

theorem valuation_degree_upper_bound {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : bounded_antitone_word E s W) (hk : 1 ≤ k) (n : ℤ) :
    finite_strict_complete_distance.is_pow_of_succ (sub_infimum E s n (2 * ∑ v, s v + 1)) ≤ (2 * ∑ v, s v + 1) * finite_strict_complete_distance.is_pow_of_succ (W (n - 3)) := by
  classical
  have reduce_polynomial_identity_to_S : ∀ (v : Fin k) (m : ℤ) (i : ℕ), i < s v →
      finite_strict_complete_distance.is_pow_of_succ ((E.z v).step ((m : ℝ) * s v - i)) ≤ finite_strict_complete_distance.is_pow_of_succ (W (m - 2)) := by
    intro v m i hi
    apply finite_strict_complete_distance.rank_monotone_in_naturals
    have h1 : (E.z v).step ((m : ℝ) * s v - i) ≤ (E.z v).step (((m - 1 : ℤ) : ℝ) * s v) := by
      apply (E.z v).anti
      have : (i : ℝ) ≤ s v := by exact_mod_cast hi.le
      push_cast
      nlinarith
    have h2 := hW.ge v (m - 1)
    rw [show m - 1 - 1 = m - 2 by ring] at h2
    exact h1.trans h2
  have hsum : ∀ m : ℤ, n - 1 ≤ m →
      ∑ v, ∑ i ∈ Finset.range (s v), finite_strict_complete_distance.is_pow_of_succ ((E.z v).step ((m : ℝ) * s v - i)) ≤
        (∑ v, (s v : ℝ)) * finite_strict_complete_distance.is_pow_of_succ (W (n - 3)) := by
    intro m hm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ i ∈ Finset.range (s v), finite_strict_complete_distance.is_pow_of_succ ((E.z v).step ((m : ℝ) * s v - i))
        ≤ ∑ i ∈ Finset.range (s v), finite_strict_complete_distance.is_pow_of_succ (W (n - 3)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine (reduce_polynomial_identity_to_S v m i (Finset.mem_range.mp hi)).trans (finite_strict_complete_distance.rank_monotone_in_naturals (hW.anti (by omega)))
      _ = (s v : ℝ) * finite_strict_complete_distance.is_pow_of_succ (W (n - 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbot : finite_strict_complete_distance.is_pow_of_succ (sub_infimum E s (n - 2) 1) ≤ finite_strict_complete_distance.is_pow_of_succ (W (n - 3)) := by
    let v0 : Fin k := ⟨0, hk⟩
    have hle : sub_infimum E s (n - 2) 1 ≤ sub_step E v0 ((n - 2) * s v0) 1 := iInf_le _ v0
    refine (finite_strict_complete_distance.rank_monotone_in_naturals hle).trans ?_
    unfold sub_step
    rw [cocycle_rotation_degree_bounds.rank_map_of_ker_trivial (cocycle_rotation_degree_bounds.ker_invertible_matrix_trivial (matrix_map_det_nonzero (E.det v0) 1)), matrix_step_filtration_foundations.card_pi_unit_eq_sum,
      Fin.sum_univ_one]
    apply finite_strict_complete_distance.rank_monotone_in_naturals
    have h2 := hW.ge v0 (n - 2)
    rw [show n - 2 - 1 = n - 3 by ring] at h2
    convert h2 using 2
    push_cast
    simp
  have h1 := valuation_degree_subadditivity E s (n - 1) (∑ v, s v + 1)
  have h2 := valuation_degree_subadditivity E s (n - 2) 1
  rw [show n - 1 + 1 = n by ring] at h1
  rw [show n - 2 + 1 = n - 1 by ring, show 1 + ∑ v, s v = ∑ v, s v + 1 by ring] at h2
  rw [show 2 * ∑ v, s v + 1 = ∑ v, s v + 1 + ∑ v, s v by ring]
  have h3 := hsum n (by omega)
  have h4 := hsum (n - 1) le_rfl
  push_cast at h1 h2 h3 h4 ⊢
  nlinarith

end additive_combinatorics_sieve

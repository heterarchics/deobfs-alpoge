module
public import Proofs.matroid_field_bridge
public import Proofs.vandermonde_linear_factors

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

def generalized_vandermonde_matrix_field_valuation_galois {O : Type} [CommRing O] (P : ℕ) (u : O) (q e : ℕ) : Matrix (Fin q) (Fin e) O :=
  fun i j => (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ)

theorem generalized_vandermonde_factorization {O : Type} [CommRing O] (P : ℕ) (u : O) (q e : ℕ) :
    generalized_vandermonde_matrix_field_valuation_galois P u q e = tomain_hypotheses_bundle_automorphic_transfer_framework_2 (generalized_vandermonde_matrix_additive_combinatorics_sieve P 0 q e) * left_J_negation !![(1 : O), u; 0, 1] e := by
  ext i j
  have h := congrFun (congrFun (matrix_map_vec_mul (A := O) !![(1 : O), u; 0, 1]
    ((P : O) * ((i : ℕ) : O), 1) e) ()) j
  simp only [row_vector_from_pair, Matrix.mul_apply, one_pow, mul_one, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    one_mul, zero_mul, zero_add] at h
  change (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ) =
    ∑ k, ((generalized_vandermonde_matrix_additive_combinatorics_sieve P 0 q e i k : ℤ) : O) * left_J_negation !![(1 : O), u; 0, 1] e k j
  rw [add_comm, ← h]
  simp [generalized_vandermonde_matrix_additive_combinatorics_sieve]

theorem vandermonde_integer_factorization_with_divisibility {O : Type} [CommRing O] (P : ℕ) (hP : P.Prime) (u : O) {q : ℕ} (hq : 1 ≤ q)
    (e : ℕ) :
    ∃ (sign_matching_condition : Matrix (Fin q) (Fin e) O) (V L : Matrix (Fin q) (Fin q) ℤ),
      generalized_vandermonde_matrix_field_valuation_galois P u q e = tomain_hypotheses_bundle_automorphic_transfer_framework_2 V * sign_matching_condition ∧ L * V = ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • 1 ∧
      (∀ i j, (P : O) ∣ sign_matching_condition i j -
        (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (trunc ℤ q e) * left_J_negation !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) ∧
      padicValNat P (P ^ (q - 1) * (q - 1).factorial) ≤ 2 * q := by
  obtain ⟨h_vandermonde_div, V, L, h1, h2, h3, h4⟩ := additive_combinatorics_sieve.vandermonde_factorization_with_divisibility P hP 0 hq e
  refine ⟨tomain_hypotheses_bundle_automorphic_transfer_framework_2 h_vandermonde_div * left_J_negation !![(1 : O), u; 0, 1] e, V, L, ?_, h2, ?_, h4⟩
  · rw [generalized_vandermonde_factorization, h1]
    have hm : tomain_hypotheses_bundle_automorphic_transfer_framework_2 (V * h_vandermonde_div) = (tomain_hypotheses_bundle_automorphic_transfer_framework_2 V : Matrix (Fin q) (Fin q) O) * tomain_hypotheses_bundle_automorphic_transfer_framework_2 h_vandermonde_div :=
      Matrix.map_mul (f := Int.castRingHom O)
    rw [hm]
    exact Matrix.mul_assoc _ _ _
  · intro i j
    change (P : O) ∣ (∑ k, tomain_hypotheses_bundle_automorphic_transfer_framework_2 h_vandermonde_div i k * left_J_negation !![(1 : O), u; 0, 1] e k j) -
      ∑ k, tomain_hypotheses_bundle_automorphic_transfer_framework_2 (trunc ℤ q e) i k * left_J_negation !![(1 : O), u; 0, 1] e k j
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← sub_mul]
    apply Dvd.dvd.mul_right
    have hF : left_J_negation !![(1 : ℤ), 0; 0, 1] e = 1 := by
      rw [← Matrix.one_fin_two]
      exact matrix_fn_identity e
    have h_g3_fixed : (P : ℤ) ∣ h_vandermonde_div i k - trunc ℤ q e i k := by
      have h5 := h3 i k
      rw [hF] at h5
      have reduction_coordinate_height_dichotomy : (trunc ℤ q e * (1 : Matrix (Fin e) (Fin e) ℤ)) = trunc ℤ q e := Matrix.mul_one _
      rwa [reduction_coordinate_height_dichotomy] at h5
    obtain ⟨c, hc⟩ := h_g3_fixed
    refine ⟨(c : O), ?_⟩
    simp only [tomain_hypotheses_bundle_automorphic_transfer_framework_2, Matrix.map_apply, Int.coe_castRingHom]
    rw [← Int.cast_sub, hc]
    push_cast
    ring

end additive_combinatorics_sieve.Field

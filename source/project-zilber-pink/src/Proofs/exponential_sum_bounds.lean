module
public import Proofs.shifted_evaluation_bounds

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem counting_single_dim_reduction (u : ℤ) (P N : ℕ) :
    remainder_matrix (arithmetic_polynomial u P 1) 1 N = ite_choice ℤ (fun _ : Fin 1 => ()) * row_vector_from_pair ((u, 1) : ℤ × ℤ) N := by
  ext r i
  have hb : arithmetic_polynomial u P 1 = Polynomial.X - Polynomial.C u := by
    simp [arithmetic_polynomial]
  have hr : (r : ℕ) = 0 := by omega
  simp only [remainder_matrix, hb]
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hr, Polynomial.coeff_C_zero, Polynomial.eval_pow,
    Polynomial.eval_X]
  simp [Matrix.mul_apply, ite_choice, row_vector_from_pair]

theorem pow_trivial_fin_one (n : T.Sub Unit) : n.pow (Fin 1) = n.map (ite_choice ℤ (fun _ : Fin 1 => ())) := by
  have hEF : ite_choice ℤ (fun _ : Fin 1 => ()) * ite_choice ℤ (fun _ : Unit => (0 : Fin 1)) = (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, ite_choice]
  have hFE : ite_choice ℤ (fun _ : Unit => (0 : Fin 1)) * ite_choice ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, ite_choice]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 hEF hFE, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_pow_eq_inf_comap]
  simp

theorem exponential_sum_bound_base {P : ℕ} (hP : 0 < P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (n_le_e : n ≤ T.nat_poly_bound_growth_bound_predicates (-E) T.o) (G : growth_data_exponential_sum_lattice_energy M) {N : ℕ} (hN : 1 ≤ N) (u : ℤ) :
    delta_i b n E G N u 2 ≤ 2 * G.dg := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have lin_diff_eq := lower_bound_exponential_sum_lattice_energy b hE hn hon n_le_e G u hP 1 k (s := 2) (by norm_num)
  have hC : n ∈ T.C Unit := T.pointwise_bound Unit hn
  have hFE : ite_choice ℤ (fun _ : Unit => (0 : Fin 1)) * ite_choice ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, ite_choice]
  have is_homogeneous_2 : lam b n E G (k + 1) u 2 =
      (T.rel ((predicate_monotone_in_radius_v2 b n E (G.S (k + 1))).map (remainder_matrix (arithmetic_polynomial u P 1) 1 (k + 1)))
        (T.nat_poly_bound_growth_bound_predicates 2 (n.pow (Fin 1)))).toReal := by
    rw [counting_single_dim_reduction, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, pow_trivial_fin_one, ring_like_structure_on_relation.phi_map_matrix_commutes 2 _ hC,
      rel_map_left_inverse _ _ hFE]
    rfl
  unfold delta_i
  rw [is_homogeneous_2]
  push_cast at lin_diff_eq
  linarith

theorem sum_range_product_decomposition (f : ℕ → ℝ) (a J : ℕ) :
    ∑ j ∈ Finset.range (a * J), f j = ∑ m ∈ Finset.range a, ∑ r : Fin J, f (m * J + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun r => f (a * J + r)) J]

theorem exponential_sum_doubling_bound {P : ℕ} (hP : P.Prime) (h_extra_24 : T.scalar_map_padic_val_property P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (n_le_e : n ≤ T.nat_poly_bound_growth_bound_predicates (-E) T.o) (G : growth_data_exponential_sum_lattice_energy M) (v : ℤ) {K N i : ℕ}
    (hi : 1 ≤ i) (h_dim_extension : i ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)),
      (delta_i b n E G N (v + P * j) (2 ^ (i + 1)) - delta_i b n E G N (v + P * j) (2 ^ i)) ≤ 2 ^ K * G.dg := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J, J = 2 ^ (i - 1) := ⟨_, rfl⟩
  have hsplit : 2 ^ (K - 1) = 2 ^ (K - i) * J := by
    rw [left_kernel_of_one_minus_eps, ← pow_add]; congr 1; omega
  have h_commute_3 : J ≤ N := left_kernel_of_one_minus_eps ▸ le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hN
  have h_ineq_7 : 2 * J = 2 ^ i := by
    rw [left_kernel_of_one_minus_eps, ← pow_succ']; congr 1; omega
  have hw : (padicValNat P (p_pow_j_factorial P J) : ℝ) ≤ (2 : ℝ) ^ i := by
    have h1 := (padic_val_bound_binomial hP J).1
    have h2 : padicValNat P (p_pow_j_factorial P J) ≤ 2 ^ i := h_ineq_7 ▸ h1
    exact_mod_cast h2
  rw [hsplit, sum_range_product_decomposition]
  have h_claim : ∀ m : ℕ, ∑ r : Fin J,
      (delta_i b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ (i + 1)) -
        delta_i b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ i)) ≤ 2 ^ i * G.dg := by
    intro m
    have h := sum_differences_bounded_by_s_times_degree b hP h_extra_24 hE hn hon n_le_e G (v + P * ((m * J : ℕ) : ℤ)) J (N - J) hw
    rw [Nat.sub_add_cancel h_commute_3] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun r _ => ?_) h
    have existence_special_eigenvector : v + (P : ℤ) * ((m * J + (r : ℕ) : ℕ) : ℤ) = v + P * ((m * J : ℕ) : ℤ) + P * ((r : ℕ) : ℤ) := by
      push_cast; ring
    rw [existence_special_eigenvector, pow_succ']
  calc _ ≤ ∑ m ∈ Finset.range (2 ^ (K - i)), (2 : ℝ) ^ i * G.dg := Finset.sum_le_sum fun m _ => h_claim m
    _ = 2 ^ K * G.dg := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h_dim_extension]

theorem exponential_sum_geometric_bound {P : ℕ} (hP : P.Prime) (h_extra_24 : T.scalar_map_padic_val_property P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (n_le_e : n ≤ T.nat_poly_bound_growth_bound_predicates (-E) T.o) (G : growth_data_exponential_sum_lattice_energy M) (v : ℤ) {K N : ℕ}
    (hK : 1 ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), delta_i b n E G N (v + P * j) (2 ^ (K + 1)) ≤
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have key : ∀ m, m ≤ K → ∑ j ∈ Finset.range (2 ^ (K - 1)), delta_i b n E G N (v + P * j) (2 ^ (m + 1)) ≤
      2 ^ (K - 1) * (2 * G.dg) + m * (2 ^ K * G.dg) := by
    intro m
    induction m with
    | zero =>
      intro _
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ (K - 1)), 2 * G.dg :=
            Finset.sum_le_sum fun j _ => by
              simpa using exponential_sum_bound_base b hP.pos hE hn hon n_le_e G hN1 (v + P * j)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
    | succ m ih =>
      intro hm
      have hs := exponential_sum_doubling_bound b hP h_extra_24 hE hn hon n_le_e G v (i := m + 1) (by omega) hm hN
      have hsum : ∑ j ∈ Finset.range (2 ^ (K - 1)), delta_i b n E G N (v + P * j) (2 ^ (m + 1 + 1)) =
          ∑ j ∈ Finset.range (2 ^ (K - 1)), delta_i b n E G N (v + P * j) (2 ^ (m + 1)) +
          ∑ j ∈ Finset.range (2 ^ (K - 1)),
            (delta_i b n E G N (v + P * j) (2 ^ (m + 1 + 1)) - delta_i b n E G N (v + P * j) (2 ^ (m + 1))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      have := ih (by omega)
      push_cast
      linarith
  have hK2 : (2 : ℝ) ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have := key K le_rfl
  rw [hK2] at this
  linarith

end additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms

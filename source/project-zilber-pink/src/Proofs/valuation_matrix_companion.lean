module

public import Proofs.matroid_field_bridge
public import Proofs.padic_matrix_height_bounds
public import Proofs.matrix_image_galois_connection
public import Proofs.rel_map_sup_adjunction
public import Proofs.matrix_entry_divisibility
public import Proofs.valuation_multiplicative_props
public import Proofs.submodule_map_properties

@[expose] public section

noncomputable section
open Polynomial
namespace additive_combinatorics_sieve.Field.field_bridge_data
open entropy_decomposition_determinant
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem valuation_of_power_field_valuation_submodule {a : O} (ha : a ≠ 0) : ∀ k : ℕ, B.val (a ^ k) = k * B.val a
  | 0 => by
    have h := B.val_map_mul (a := 1) (b := 1) one_ne_zero one_ne_zero
    simp only [mul_one] at h
    simp only [pow_zero, zero_mul]
    omega
  | k + 1 => by
    rw [pow_succ, B.val_map_mul (pow_ne_zero k ha) ha, valuation_of_power_field_valuation_submodule ha k]
    ring

theorem zero_matrix_valuation_is_bot (S : B.T.Sub ι) : B.graph_is_open (0 : Matrix κ ι O) S = ⊥ := by
  show B.iso κ _ = ⊥
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot, map_bot]

open Classical in
def single_entry_matrix_field_valuation_submodule {R : Type} [CommRing R] {J : Type} (j : J) : Matrix Unit J R :=
  fun _ i => if i = j then 1 else 0

omit [CharZero 𝔽] [IsDomain O] in
theorem single_entry_matrix_to_field_preserved {n : ℕ} (j : Fin n) : toF (𝔽 := 𝔽) (single_entry_matrix_field_valuation_submodule (R := O) j) = single_entry_matrix_field_valuation_submodule j := by
  ext k i
  simp only [toF, Matrix.map_apply, single_entry_matrix_field_valuation_submodule]
  split_ifs <;> simp

omit [CharZero 𝔽] [IsDomain O] in
theorem companion_matrix_to_field_preserved (n : ℕ) : toF (𝔽 := 𝔽) (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X : O[X]) n n) = matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X : 𝔽[X]) n n := by
  ext r i
  simp only [toF, Matrix.map_apply, matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_succ', Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem frobenius_pull_formula (a : O) (n : ℕ) : matrix_step_filtration_foundations.row_vector_from_pair (a, 1) n =
    ∑ j : Fin n, a ^ (j : ℕ) • (single_entry_matrix_field_valuation_submodule j : Matrix Unit (Fin n) O) := by
  ext k i
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · simp [single_entry_matrix_field_valuation_submodule, matrix_step_filtration_foundations.row_vector_from_pair]
  · intro b _ hb
    simp [single_entry_matrix_field_valuation_submodule, Ne.symm hb]
  · simp

theorem valuation_bound_via_submodule_cover {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} {N : B.T.Sub Unit}
    (hN : ∀ i : ℕ, B.T.nat_poly_bound_growth_bound_predicates ((i * B.val a : ℕ) : ℝ) (B.conjugate_tau (U i)) ≤ N) {Y : B.T.Sub (Fin n)}
    (hY : ∀ j : Fin n, B.graph_is_open (single_entry_matrix_field_valuation_submodule j) Y ≤ B.conjugate_tau (U j)) : B.graph_is_open (matrix_step_filtration_foundations.row_vector_from_pair (a, 1) n) Y ≤ N := by
  classical
  rw [frobenius_pull_formula]
  refine Finset.sum_induction _ (fun t => B.graph_is_open t Y ≤ N) ?_ ?_ ?_
  · intro t t' h h'
    exact (B.matrix_sum_image_subadditive t t' Y).trans (sup_le h h')
  · rw [zero_matrix_valuation_is_bot]
    exact bot_le
  · intro j _
    have hmul : B.graph_is_open (a ^ (j : ℕ) • (single_entry_matrix_field_valuation_submodule j : Matrix Unit (Fin n) O)) Y =
        B.graph_is_open (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.graph_is_open (single_entry_matrix_field_valuation_submodule j) Y) := by
      rw [B.op_inverse_composition, Matrix.smul_mul, Matrix.one_mul]
    rw [hmul]
    calc _ ≤ B.graph_is_open (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.conjugate_tau (U j)) :=
          (B.matrix_image_preimage_galois _).monotone_l (hY j)
      _ = B.T.nat_poly_bound_growth_bound_predicates (B.val (a ^ (j : ℕ)) : ℝ) (B.conjugate_tau (U j)) :=
          B.scalar _ (pow_ne_zero _ ha) _ (B.approx_dual_basis _).1.1
      _ ≤ N := by
          rw [B.valuation_of_power_field_valuation_submodule ha]
          exact hN j

omit [IsDomain O] in
theorem divisibility_of_matrix_expression (a : O) (n : ℕ) (k : Unit) (i : Fin n) :
    a ^ n ∣ (matrix_step_filtration_foundations.row_vector_from_pair (a, 1) n * (a • (1 : Matrix (Fin n) (Fin n) O) - matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X : O[X]) n n)) k i -
      (0 : Matrix Unit (Fin n) O) k i := by
  have hs : (matrix_step_filtration_foundations.row_vector_from_pair (a, 1) n * matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X : O[X]) n n) k i =
      ∑ r : Fin n, if (r : ℕ) = i + 1 then a ^ (r : ℕ) else 0 := by
    simp only [Matrix.mul_apply, matrix_step_filtration_foundations.row_vector_from_pair, matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_succ', Polynomial.coeff_X_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [Matrix.mul_sub, Matrix.sub_apply, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply]
  simp only [matrix_step_filtration_foundations.row_vector_from_pair, one_pow, mul_one, smul_eq_mul, Matrix.zero_apply, sub_zero]
  by_cases h : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, h⟩ : Fin n)
      (fun b _ hb => by
        split_ifs with h'
        · exact absurd (Fin.ext h') hb
        · rfl) (fun h' => absurd (Finset.mem_univ _) h')]
    simp only [ite_true, pow_succ]
    rw [mul_comm, sub_self]
    exact dvd_zero _
  · rw [Finset.sum_eq_zero fun r _ => by
      split_ifs with h'
      · omega
      · rfl]
    have hn : a ^ n = a * a ^ (i : ℕ) := (congrArg (fun m => a ^ m) (by omega : n = (i : ℕ) + 1)).trans (pow_succ' a _)
    rw [sub_zero, hn]

theorem valuation_shifted_intersection_bound {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.nat_poly_bound_growth_bound_predicates ((i * B.val a : ℕ) : ℝ) (B.conjugate_tau (U i)) ≤ N)
    {H : M.Sub (Fin n)} (h_approx_cond_3 : H.map (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X : 𝔽[X]) n n) ≤ H) (i : ℕ) :
    B.T.nat_poly_bound_growth_bound_predicates (B.val a : ℝ) (B.conjugate_tau (H ⊓ matrix_step_filtration_foundations.singletons_iInf fun j : Fin n => U (j + (i + 1)))) ≤
      B.conjugate_tau (H ⊓ matrix_step_filtration_foundations.singletons_iInf fun j : Fin n => U (j + i)) ⊔ B.distance_bound_for_approximants_probabilistic_independence_bounds (matrix_step_filtration_foundations.row_vector_from_pair (a, 1) n) N := by
  classical
  have hS := (B.approx_dual_basis (H ⊓ matrix_step_filtration_foundations.singletons_iInf fun j : Fin n => U (j + (i + 1)))).1
  have eval2_homogeneous_scaling_compatible_embedding_lifting : B.graph_is_open (a • (1 : Matrix (Fin n) (Fin n) O)) (B.conjugate_tau (H ⊓ matrix_step_filtration_foundations.singletons_iInf fun j : Fin n => U (j + (i + 1))))
      = B.T.nat_poly_bound_growth_bound_predicates (B.val a : ℝ) (B.conjugate_tau (H ⊓ matrix_step_filtration_foundations.singletons_iInf fun j : Fin n => U (j + (i + 1)))) := B.scalar a ha _ hS.1
  rw [← eval2_homogeneous_scaling_compatible_embedding_lifting]
  have hsplit : a • (1 : Matrix (Fin n) (Fin n) O) = matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X : O[X]) n n +
      (a • (1 : Matrix (Fin n) (Fin n) O) - matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X : O[X]) n n) := by abel
  rw [hsplit]
  refine (B.matrix_sum_image_subadditive _ _ _).trans (sup_le_sup ?_ ?_)
  · refine le_trans (B.op_commutes_with _ _) (B.conjugate_tau.monotone ?_)
    rw [companion_matrix_to_field_preserved]
    refine le_inf ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_left).trans h_approx_cond_3) ?_
    exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right).trans (padic_matrix_height_bounds.shifted_sum_submodule_inequality U n i)
  · refine (B.matrix_image_preimage_galois (matrix_step_filtration_foundations.row_vector_from_pair (a, 1) n)).le_u ?_
    rw [B.op_inverse_composition]
    refine (B.matrix_entry_divisibility_bound (pow_ne_zero n ha) (divisibility_of_matrix_expression a n) hS.1 hS.2.1).trans ?_
    rw [zero_matrix_valuation_is_bot, bot_sup_eq, B.valuation_of_power_field_valuation_submodule ha, ← B.matrix_sub_top_eq_pow, ← top]
    exact hN n

theorem shift_invariant_height_bound {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (mono : Monotone U) (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.nat_poly_bound_growth_bound_predicates ((i * B.val a : ℕ) : ℝ) (B.conjugate_tau (U i)) ≤ N)
    {H : M.Sub (Fin n)} (h_approx_cond_3 : H.map (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X : 𝔽[X]) n n) ≤ H) :
    B.T.rel (B.graph_is_open (matrix_step_filtration_foundations.row_vector_from_pair (a, 1) n) (B.conjugate_tau H)) N +
      ENNReal.ofReal (B.val a * finite_strict_complete_distance.theta_log_map (H ⊓ matrix_step_filtration_foundations.singletons_iInf fun j : Fin n => U j)) ≤
      ENNReal.ofReal (B.val a * finite_strict_complete_distance.theta_log_map H) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : ℕ → M.Sub (Fin n), ∀ i, F i = H ⊓ matrix_step_filtration_foundations.singletons_iInf fun j : Fin n => U (j + i) :=
    ⟨_, fun _ => rfl⟩
  have pure : ∀ i, B.T.is_admissible_sub (B.conjugate_tau (F i)) := fun i => (B.approx_dual_basis _).1
  have mono' : ∀ i, B.conjugate_tau (F i) ≤ B.conjugate_tau (F (i + 1)) := fun i => by
    rw [hF, hF]
    exact B.conjugate_tau.monotone (inf_le_inf_left _ (matrix_step_filtration_foundations.pi_map_mono fun j => mono (by omega)))
  have h₀ : B.conjugate_tau (F 0) ≤ B.distance_bound_for_approximants_probabilistic_independence_bounds (matrix_step_filtration_foundations.row_vector_from_pair (a, 1) n) N := by
    refine (B.matrix_image_preimage_galois _).le_u (B.valuation_bound_via_submodule_cover ha hN fun j => (B.matrix_image_preimage_galois _).l_le ?_)
    have hle : F 0 ≤ ⊤ ⊓ (U j).preimage_2 (toF (single_entry_matrix_field_valuation_submodule (R := O) j)) := by
      rw [single_entry_matrix_to_field_preserved, top_inf_eq, hF]
      refine inf_le_right.trans ?_
      simp only [matrix_step_filtration_foundations.singletons_iInf, add_zero]
      exact iInf_le (fun j' : Fin n => (U j').preimage_2 (single_entry_matrix_field_valuation_submodule (R := 𝔽) j')) j
    exact (B.conjugate_tau.monotone hle).trans ((B.image_intersection _ _ _).le.trans inf_le_right)
  have step : ∀ i, B.T.nat_poly_bound_growth_bound_predicates (B.val a : ℝ) (B.conjugate_tau (F (i + 1))) ≤ B.conjugate_tau (F i) ⊔ B.distance_bound_for_approximants_probabilistic_independence_bounds (matrix_step_filtration_foundations.row_vector_from_pair (a, 1) n) N :=
    fun i => by
      rw [hF, hF]
      exact B.valuation_shifted_intersection_bound ha top hN h_approx_cond_3 i
  have hc := padic_matrix_height_bounds.rel_chain_lower_bound pure mono' h₀ (Nat.cast_nonneg _) step n
  have hFn : F n = H := by
    rw [hF]
    have hU : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_le_iff.mp (by rw [← top]; exact mono (by omega))
    rw [hU, matrix_step_filtration_foundations.pi_map_top, inf_top_eq]
  have hF0 : F 0 = H ⊓ matrix_step_filtration_foundations.singletons_iInf fun j : Fin n => U j := by simp [hF]
  rw [hFn, hF0, (B.approx_dual_basis _).2, (B.approx_dual_basis _).2] at hc
  have e : B.T.rel (B.graph_is_open (matrix_step_filtration_foundations.row_vector_from_pair (a, 1) n) (B.conjugate_tau H)) N =
      B.T.rel (B.conjugate_tau H) (B.distance_bound_for_approximants_probabilistic_independence_bounds (matrix_step_filtration_foundations.row_vector_from_pair (a, 1) n) N) := by
    rw [← B.rel_map_sup_adjunction]
    exact (distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties _ _ _).symm
  rw [e]
  exact hc

end additive_combinatorics_sieve.Field.field_bridge_data

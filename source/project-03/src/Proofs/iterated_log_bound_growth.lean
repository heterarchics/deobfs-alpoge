module
public import Proofs.frame_matrix_factorization
public import Proofs.lagrange_coefficient_bounds
public import Proofs.height_linear_recurrence
import all Proofs.height_linear_recurrence

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain diophantine_approximation_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem iterated_bound_growth_linear_recurrence_and_polynomial_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b m n D B : ℕ} (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b)
    (hB : B ≤ G^[i] b) (h_n_le_d : n * D ≤ B) : auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B ≤ G^[i + 25] b := by
  unfold auxiliary_bound_product_linear_recurrence_and_polynomial_bounds
  have hn1 : n + 1 ≤ G^[i + 1] b := hG.iterate_succ_strict_growth hn
  have h2 : n.factorial ^ (n + 1) ≤ G^[i + 2] b := hG.two_pow_q_le_C (hG.factorial_le_iterate_succ_iterate_growth_coefficient hn) hn1
  have hc : ⌈lagrange_coeff_norm_sum B⌉₊ + 1 ≤ G^[i + 11] b := hG.iterate_succ_strict_growth (hG.ceil_lam_upper_bound (iterate_bound_growth_linear_recurrence_and_polynomial_bounds hG hB))
  have h3 : (m + 1) * (⌈lagrange_coeff_norm_sum B⌉₊ + 1) * (n + 1) ≤ G^[i + 13] b :=
    hG.dual_scalar_mul_le (hG.dual_scalar_mul_le (hG.up (hG.iterate_succ_strict_growth hm) (by omega)) hc) (hG.up hn1 (by omega))
  have hsq : n ^ 2 ≤ G^[i + 1] b := by rw [sq]; exact hG.dual_scalar_mul_le hn hn
  have h4 : n ^ 2 * 2 ^ n * (n * D + 1) + 1 ≤ G^[i + 4] b :=
    hG.iterate_succ_strict_growth (hG.dual_scalar_mul_le (hG.dual_scalar_mul_le hsq (hG.two_pow_le_next_iterate hn)) (hG.up (hG.iterate_succ_strict_growth (h_n_le_d.trans hB)) (by omega)))
  have h5 : (n ^ 2 * 2 ^ n * (n * D + 1) + 1) ^ (n + 1) ≤ G^[i + 5] b := hG.two_pow_q_le_C h4 (hG.up hn1 (by omega))
  exact hG.up (hG.dual_scalar_mul_le (hG.up h2 (by omega)) (hG.dual_scalar_mul_le h3 (hG.up h5 (by omega)))) (by omega)

theorem frame_indexing_data.existence_of_log_bound_with_submodule_condition {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {Φ : Type} [Finite Φ] {J : ℝ} {S : frame_indexing_data F K Φ} {E : Submodule F K}
    {k m n D B : ℕ} {u : Fin m → K} (hΦ : Nat.card Φ ≤ G^[i] b) (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b)
    (hB : B ≤ G^[i] b) (hd : finrank ℚ F ≤ G^[i] b) (h_n_le_d : n * D ≤ B) (hE : S.bounded_degree_condition_schneider_lakserman_estimate E k n D)
    (hu : LinearIndependent F u) (h_deformation : Submodule.span F (Set.range u) = E)
    (pred_trace : ∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ j, (make_size_from_height_scaled F J).size
      (((S.frame c).trace_polynomial (∏ a, (S.frame c).triv k (u a) ^ γ a)).coeff j) ≤ G^[i] b) :
    ∃ M : ℕ, Real.log M ≤ (G^[i + 40] b : ℕ) * max 1 J ∧ good_basis_structure_linear_recurrence_and_polynomial_bounds E (S.closure_system_sublattice E k) (S.norm B k) M u := by
  classical
  have := Fintype.ofFinite Φ
  have h_b_le_e : ∀ a, u a ∈ E := fun a => h_deformation ▸ Submodule.subset_span (Set.mem_range_self a)
  have hex : ∀ c, ∃ (γ : Fin m → Fin m → ℕ) (I : Fin m → ℕ) (P : Matrix (Fin m) (Fin m) F),
      (∀ r, ∑ a, γ r a < n) ∧ (∀ a r, (make_size_from_height_scaled F J).size (P a r) ≤ G^[i + 5] b) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, P a r * (S.frame c).frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k u (γ r) (I r) (∑ e, x e • u e) :=
    fun c => Frame.frame_size_bound_with_matrix_factorization hG hm (hE.degree_le c) hu (fun a => hE.isBounded c _ (h_b_le_e a)) (pred_trace c)
  choose γ I P hγ hP hx using hex
  have house_pow_le_pow_house : ∀ c a (j : ℕ), (∏ a', (S.frame c).triv k (u a') ^ (Pi.single a j : Fin m → ℕ) a') =
      (S.frame c).triv k (u a) ^ j := fun c a j => by
    rw [Fintype.prod_eq_single a fun a' h => by simp [h]]; simp
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ c a j i, j < n → n * D < i →
      ((S.frame c).trace_polynomial ((S.frame c).triv k (u a) ^ (j + 1))).coeff i = 0 := fun c a j i hj hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt ((((hE.isBounded c _ (h_b_le_e a)).pow (j + 1)).poly_degree_bound_Frame).trans_lt
      ((Nat.mul_le_mul_right D hj).trans_lt hi))
  have h_destruct_2 : Nat.card (Φ × Fin m × Fin n × Fin (n * D + 1)) ≤ G^[i + 4] b :=
    hG.prod_card_le_iterated_growth (hG.up hΦ (by omega)) (hG.prod_card_le_iterated_growth (hG.up (hG.fin_card_le_iterated_growth hm) (by omega))
      (hG.prod_card_le_iterated_growth (hG.up (hG.fin_card_le_iterated_growth hn) (by omega)) (hG.fin_card_le_iterated_growth (hG.iterate_succ_strict_growth (h_n_le_d.trans hB)))))
  have card_sum_bound_4 : Nat.card (Φ × Fin m × Fin m) ≤ G^[i + 5] b :=
    hG.up (hG.prod_card_le_iterated_growth (hG.up hΦ (by omega)) (hG.prod_card_le_iterated_growth (hG.fin_card_le_iterated_growth hm) (hG.fin_card_le_iterated_growth hm))) (by omega)
  obtain ⟨N₁, hN₁, last_component_5, hval₁, log_bound_5⟩ := denominator_bound_for_finite_family (i := i + 4) hG
    (fun q : Φ × Fin m × Fin n × Fin (n * D + 1) =>
      ((S.frame q.1).trace_polynomial ((S.frame q.1).triv k (u q.2.1) ^ ((q.2.2.1 : ℕ) + 1))).coeff q.2.2.2)
    (hG.up hd (by omega)) h_destruct_2 fun q => by
    have := pred_trace q.1 (Pi.single q.2.1 ((q.2.2.1 : ℕ) + 1))
      (by rw [Fintype.sum_eq_single q.2.1 fun a h => by simp [h]]; simp) q.2.2.2
    rw [house_pow_le_pow_house] at this
    exact hG.up this (by omega)
  obtain ⟨N₂, hN₂, h_clear_denom, hval₂, log_bound_result_3⟩ := denominator_bound_for_finite_family (i := i + 5) hG
    (fun q : Φ × Fin m × Fin m => P q.1 q.2.1 q.2.2) (hG.up hd (by omega)) card_sum_bound_4 fun q => hP q.1 q.2.1 q.2.2
  refine ⟨auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B * N₁ ^ (n + 1) * N₂, ?_, main_height_estimate_linear_recurrence_and_polynomial_bounds h_n_le_d hE hu h_deformation hγ hx hN₁ hN₂
    (fun l c a j i hj => ?_) (fun v c a j i hj => ?_) (fun l c a r => hval₂ l (c, a, r)) fun v c a r => log_bound_result_3 v (c, a, r)⟩
  · have hT : G^[i + 25] b + (n + 1) * G^[i + 4 + 5] b + G^[i + 5 + 5] b ≤ G^[i + 40] b :=
      hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl (hG.up (hG.dual_scalar_mul_le (hG.up (hG.iterate_succ_strict_growth hn) (by omega)) le_rfl) (by omega)))
        (hG.up le_rfl (by omega))) (by omega)
    have hT' : ((G^[i + 25] b : ℕ) : ℝ) + (n + 1) * (G^[i + 4 + 5] b : ℕ) + (G^[i + 5 + 5] b : ℕ) ≤
        (G^[i + 40] b : ℕ) := by exact_mod_cast hT
    have hL : (1 : ℝ) ≤ max 1 J := le_max_left _ _
    have hn₁ : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
    have hn₂ : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
    have hs : (0 : ℝ) < auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B := by
      exact_mod_cast (show 0 < auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B by unfold auxiliary_bound_product_linear_recurrence_and_polynomial_bounds; positivity)
    have approximation_bound_transfer : Real.log (auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B) ≤ (G^[i + 25] b : ℕ) * max 1 J :=
      ((Real.log_le_self hs.le).trans (by exact_mod_cast iterated_bound_growth_linear_recurrence_and_polynomial_bounds hG hm hn hB h_n_le_d)).trans
        (le_mul_of_one_le_right (by positivity) hL)
    have h1 := mul_le_mul_of_nonneg_left last_component_5 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    push_cast
    rw [Real.log_mul (by positivity) hn₂.ne', Real.log_mul hs.ne' (by positivity), Real.log_pow]
    push_cast
    calc _ ≤ (G^[i + 25] b : ℕ) * max 1 J + (n + 1) * ((G^[i + 4 + 5] b : ℕ) * max 1 J) +
          (G^[i + 5 + 5] b : ℕ) * max 1 J := add_le_add (add_le_add approximation_bound_transfer h1) h_clear_denom
      _ = (((G^[i + 25] b : ℕ) : ℝ) + (n + 1) * (G^[i + 4 + 5] b : ℕ) + (G^[i + 5 + 5] b : ℕ)) * max 1 J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hT' (by linarith)
  · by_cases hi : i ≤ n * D
    · exact hval₁ l (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [house_zero_eq_zero_house_function_and_theta_polynomials c a j i hj (by omega), mul_zero, map_zero]; exact zero_le
  · by_cases hi : i ≤ n * D
    · exact log_bound_5 v (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [house_zero_eq_zero_house_function_and_theta_polynomials c a j i hj (by omega), map_zero]; positivity

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

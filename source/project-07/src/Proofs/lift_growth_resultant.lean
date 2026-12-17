module
public import Proofs.integral_point_height_bounds
import Proofs.fast_growing_iterate_bounds
import Proofs.adic_frobenius_twist

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler

private lemma extended_nested_G_bound {G G' : ℕ → ℕ} (hGG' : Lift G G') (m : ℕ) (hm : 2 ≤ m) :
    4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m) ≤ G' (m + 1) := by
  obtain ⟨-, -, -, hmono, h_growth_3, -⟩ := growth_hierarchy_axioms_holds G hGG'.1
  set n := m + 1
  have h0 : n ≤ G^[0] n := le_rfl
  have h1 : n ≤ G^[1] n := hmono 0 1 n n (by omega) le_rfl
  have h2 : n ≤ G^[2] n := hmono 0 2 n n (by omega) le_rfl
  have witness_exists_4 : n + n ≤ G^[1] n := (h_growth_3 0 n n n h0 h0).1
  have cover_refinement : 2 ^ n ≤ G^[1] n := (h_growth_3 0 n n n h0 h0).2.2.2.1
  have h_abs_bound_3 : 2 ^ n * n ≤ G^[2] n := (h_growth_3 1 n _ _ cover_refinement h1).2.1
  have h3a : 2 ^ n * n * n ≤ G^[3] n := (h_growth_3 2 n _ _ h_abs_bound_3 h2).2.1
  have h2f : (n + n).factorial ≤ G^[2] n := (h_growth_3 1 n _ _ witness_exists_4 witness_exists_4).2.2.2.2.1
  have inv_k_sq_cancel : 2 ^ n * n * n * (n + n).factorial ≤ G^[4] n :=
    (h_growth_3 3 n _ _ h3a (h2f.trans (hmono 2 3 n n (by omega) le_rfl))).2.1
  have h2p : n ^ (n + n) ≤ G^[2] n := (h_growth_3 1 n _ _ h1 witness_exists_4).2.2.1
  have leading_monomial_dom : 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) ≤ G^[5] n :=
    (h_growth_3 4 n _ _ inv_k_sq_cancel (h2p.trans (hmono 2 4 n n (by omega) le_rfl))).2.1
  have cayley_cont_result : 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) + (n + n) ≤ G^[6] n :=
    (h_growth_3 5 n _ _ leading_monomial_dom (witness_exists_4.trans (hmono 1 5 n n (by omega) le_rfl))).1
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf : (m + m).factorial ≤ (n + n).factorial := Nat.factorial_le (by omega)
  have hp : (m + 1) ^ (m + m) ≤ n ^ (n + n) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m)
      ≤ 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) + (n + n) := by
        gcongr <;> omega
    _ ≤ G^[6] n := cayley_cont_result
    _ ≤ G^[99] n := hmono 6 99 n n (by omega) le_rfl
    _ ≤ G' n := hGG'.2 n

theorem lift_resultant_bound_transfer_integral_point_heights_3 : lift_resultant_bound_transfer_integral_point_heights_2 := by
  intro G G' hGG' n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  intro φ H hsq hH
  exact coprime_pair_height_bound m (by omega) _ (extended_nested_G_bound hGG' m (by omega)) φ H hsq hH

end valuation_height_bounds_4.Integral

import Proofs.implication_prop_chain
import Proofs.fast_growing_iterate_bounds

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.diophantine_approximation_main_5
open bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller

namespace polynomial_growth_bounds

theorem iterate_bound_16_g_plus_4_pow4 {G : ℕ → ℕ} (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : 16 * (g + 4) ^ 4 ≤ G^[6] g := by
  have hb : g + 4 ≤ G^[4] g := hG.sum_le_iterate_G_succ 4 g
  have hp : (g + 4) ^ 4 ≤ G^[5] g := hG.two_pow_q_leq_C hb (by omega)
  have hc : 16 ≤ G^[5] g := hG.up (i := 2) ((by norm_num : 16 ≤ 1000).trans (hG.thousand_le_double_iterate g)) (by norm_num)
  exact hG.matrix_mul_span_mem hc hp

theorem growing_fn_iterate_99_bound (N k a a' κ E g : ℕ) (h : N + k + a + a' + κ + E ≤ g) :
    (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (E + 1) * (N + 1) * (κ + 1) * (a' + 1) ≤ (g + 4) * (g + 4) * (g + 4) * (g + 4) := by
    gcongr <;> omega
  have h2 : g + 4 ≤ (g + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 4) * (g + 4) * (g + 4) * (g + 4) = (g + 4) ^ 4 := by ring
  omega

theorem eta_l_combined_bound (N k a a' κ E Γ g : ℕ) (h : N + k + a + a' + κ + E + Γ ≤ g) :
    16 * (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ (g + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (g + 4) ^ 3 ≤ (g + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

end polynomial_growth_bounds

open polynomial_growth_bounds in
theorem conjecture_implies_nullstellensatz_implies_lift_preserves_property_c : polynomial_growth_bounds := by
  intro h iterated_exp_properties_hold G G' hL N n k a a' κ E hn
  refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k,
    hL.le ((growing_fn_iterate_99_bound N k a a' κ E _ (by omega)).trans (iterate_bound_16_g_plus_4_pow4 hL.1 _)) (by norm_num),
    fun Γ k' hk' => h iterated_exp_properties_hold N n k a a' κ E hn Γ k' ?_⟩
  exact (eta_l_combined_bound N k a a' κ E Γ _ (by omega)).trans
    ((hL.le (iterate_bound_16_g_plus_4_pow4 hL.1 _) (by norm_num)).trans hk')

end bounded_height_framework.diophantine_approximation_bounds.diophantine_approximation_main_5

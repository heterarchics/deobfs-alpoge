import Proofs.implication_prop_chain
import Proofs.fast_growing_iterate_bounds

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.diophantine_approximation_main_6
open bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller

namespace logarithmic_height_inequality_sieve_bilinear_intersection_axioms

theorem power_inequality_1000_81 (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g : ℕ) (C : ℝ)
    (hcard : Fintype.card ζ + Fintype.card φ + A ≤ g) (hC : C ≤ g) :
    height_bound_coefficient_diophantine_approximation_main_5 ζ φ A C ≤ 100 * (g + 2) ^ 4 := by
  unfold height_bound_coefficient_diophantine_approximation_main_5
  rw [Nat.ceil_le]
  have hs : ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ≤ (g : ℝ) + 2 := by
    have : Fintype.card ζ + Fintype.card φ + 2 ≤ g + 2 := by omega
    exact_mod_cast this
  have hA : (A : ℝ) + 2 ≤ (g : ℝ) + 2 := by
    have : A ≤ g := by omega
    exact_mod_cast Nat.add_le_add_right this 2
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hm : max C 0 + 1 ≤ (g : ℝ) + 2 := by
    have : max C 0 ≤ g := max_le hC hg
    linarith
  have hs₀ : (0 : ℝ) ≤ ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm₀ : (0 : ℝ) ≤ max C 0 + 1 := by have := le_max_right C 0; linarith
  calc 100 * ((A : ℝ) + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)
      ≤ 100 * ((g : ℝ) + 2) * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) := by gcongr
    _ = ((100 * (g + 2) ^ 4 : ℕ) : ℝ) := by push_cast; ring

theorem iterate_lower_bound_cardinality_iterate_bounds {G : ℕ → ℕ} (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : 100 * (g + 2) ^ 4 ≤ G^[4] g := by
  have h₂ : 1000 ≤ G^[2] g := hG.thousand_le_double_iterate g
  have hb : g + 2 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.g_lower_bound_linear g) (by norm_num)
  have hp : (g + 2) ^ 4 ≤ G^[3] g := hG.two_pow_q_le_C hb (by omega)
  have hc : 100 ≤ G^[3] g := hG.up (i := 2) (by omega) (by norm_num)
  exact hG.entropy_subadditive hc hp

end logarithmic_height_inequality_sieve_bilinear_intersection_axioms

open logarithmic_height_inequality_sieve_bilinear_intersection_axioms in
theorem logarithmic_height_inequality_diophantine_approximation_main_5 : logarithmic_height_inequality_sieve_bilinear_intersection_axioms := by
  intro h den dom cond_exp_invariant_under_equivalence G G' hL ζ φ _ _ A g C hcard hC
  refine ⟨height_bound_coefficient_diophantine_approximation_main_5 ζ φ A C, ?_, h den dom cond_exp_invariant_under_equivalence ζ φ A C⟩
  exact hL.le ((power_inequality_1000_81 ζ φ A g C hcard hC).trans (iterate_lower_bound_cardinality_iterate_bounds hL.1 g)) (by norm_num)

end bounded_height_framework.diophantine_approximation_bounds.diophantine_approximation_main_6

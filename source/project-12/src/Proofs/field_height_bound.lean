import Proofs.normalized_height_bound
import Proofs.ackermann_growth_bounds
import Proofs.diophantine_height_bounds_4

namespace bounded_height_framework.valuation_dichotomy_main.Field
open valuation_height_bounds_4 bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main NumberField Height Module

def field_height_bound_conjecture : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), good_four_tuple s →
  (valuation_derivation_core.eighth_power_decomposition fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * four_point_valuation_sum s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

variable {G : ℕ → ℕ} {A : ℕ → ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b)
  (hA : ∀ d n, A d n ≤ ack 4 (9 + 2 ^ (d + 14) * (n + 2)))
include hG hA

theorem bound_lemma_5_19 {x y d : ℕ} (hx : 84 ≤ x) (hy : y ≤ x) (hd : d ≤ x) : Le 5 19 x
    (bound x ((y + 3) ^ 3) d G (fun m => G m * (2 * m + 3)) (compose_DCA_with_A_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound A)) := by
  have hn : Le 5 2 x ((y + 3) ^ 3) := by piecewise_reflection_function
  generalize (y + 3) ^ 3 = n at hn
  have h1 : Le 5 6 x (quadratic_growth_bound_diophantine_approximation_framework_3 n) := by unfold quadratic_growth_bound_diophantine_approximation_framework_3; piecewise_reflection_function
  have h2 : Le 5 4 x (polynomial_seventh_power_bound n) := by unfold polynomial_seventh_power_bound; piecewise_reflection_function
  have h3 : Le 5 6 x (G (polynomial_seventh_power_bound n ^ 4)) := .le_domination (hG _) le_rfl (by piecewise_reflection_function)
  have h4 : Le 5 7 x (param_b_n_k_exp n + 1) := by unfold param_b_n_k_exp; piecewise_reflection_function
  have h5 : Le 5 7 x (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n) := by piecewise_reflection_function
  have reduction_coordinate_height_dichotomy : Le 5 4 x (6 * n ^ 2) := by piecewise_reflection_function
  have h7 : Le 5 7 x (g_of_n_fourth_power_product G n) := by unfold g_of_n_fourth_power_product; piecewise_reflection_function
  have z_sub_x_ne_zero : Le 5 8 x (d * g_of_n_fourth_power_product G n) := by piecewise_reflection_function
  have h_sub_ne_zero : Le 5 9 x (G (d * g_of_n_fourth_power_product G n)) := .le_domination (hG _) le_rfl z_sub_x_ne_zero
  have h0 : Le 5 14 x ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * g_of_n_fourth_power_product G n + 1)).sup fun p =>
      compose_DCA_with_A_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound A p.1 (param_b_n_k_exp n) p.2 (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n)) := ⟨Finset.sup_le fun ⟨e, m⟩ h => by
    have he : Le 5 4 x e := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).1)).trans reduction_coordinate_height_dichotomy.le⟩
    have hm : Le 5 8 x m := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).2)).trans z_sub_x_ne_zero.le⟩
    have hz : Le 5 7 x ((ack (5 + 7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := le_iterated_growth (Le.le_base (m := 5) (j := 7) (show 4 ≤ x by omega)).le e 0 _ _ _
      ⟨(he.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5 + 7))^[7] x = z at hz a b
    have a : Le 5 9 x (def_a_iterate_max_bound e (param_b_n_k_exp n) (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n)) := .le_domination (a.le.trans (ack_iterate_bound_diophantine_approximation_framework_3 _ _ _)) (by omega) (by piecewise_reflection_function)
    have b : Le 5 9 x (def_b_iterate_max_with_increment_bound e (param_b_n_k_exp n) (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n)) := .le_domination (b.le.trans (ack_iterate_bound_diophantine_approximation_framework_3 _ _ _)) (by omega) (by piecewise_reflection_function)
    have c : Le 5 13 x (A m (def_a_iterate_max_bound e (param_b_n_k_exp n) (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n))) := .le_domination (hA _ _) (by omega) (by piecewise_reflection_function)
    exact (c.add (b.mono (by omega))).le⟩
  unfold bound
  beta_reduce
  piecewise_reflection_function

theorem ackermann_implies_height_bound {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : e 3 = ack 12 8) (hC : ∀ d, C 3 d = ack 12 (d + 8))
    (h : bounded_model_framework e C G (fun m => G m * (2 * m + 3)) (compose_DCA_with_A_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound A)) : field_height_bound_conjecture := by
  intro F _ _ s p
  refine (h F s p).imp_right fun a => a.trans ?_
  have hx : 84 ≤ e 3 := (le_trans (by norm_num) (ack_m7_dominates_sum_product_power (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans_eq he.symm
  have up : ∀ d x, x = ack 12 (d + 8) → (ack (5 + 7))^[19] x ≤ ack 13 (d + 28) := fun d x c =>
    c ▸ (Function.iterate_succ_apply (ack 12) 19 _).ge.trans (ack_iterate_bound_diophantine_approximation_framework_3 12 20 _)
  have y : e 3 ≤ C 3 (finrank ℚ F) := he.trans_le ((ack_mono_right 12 (Nat.le_add_left _ _)).trans_eq (hC _).symm)
  have k := (equal_sums_powers_main.bound_lemma_5_19 hG (K := fun _ => 0) (fun _ => Nat.zero_le _) hx).2.le.trans (up 0 _ he)
  have b := (bound_lemma_5_19 hG hA (hx.trans y) y (d := finrank ℚ F)
    (((Nat.le_add_right _ 8).trans (lt_ack_right 12 _).le).trans_eq (hC _).symm)).le.trans (up _ _ (hC _))
  have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.le_add_right _ 2).trans k))
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by positivity))

end bounded_height_framework.valuation_dichotomy_main.Field

module
public import Proofs.teichmuller_lift_construction
public import Proofs.witt_vector_verschiebung_frobenius

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization

namespace witt_vector_root_bound

theorem witt_vector_teichmuller_root_bound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S) (N c n : ℕ)
    (hN : g.natDegree ≤ N) (hg : ∀ k, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (g.coeff k)) (bounded_integral_power_and_root : g.eval θ = 0)
    (hu : u * ((derivative g).eval θ).coeff 0 = 1) (hθ : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p (θ.coeff 0)))
    (hu' : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p u)) : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (absolute_value_bound_for_integral_element N c n) θ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_fourth_2, -, int, obtain_mul_i, mulI, -⟩ := witt_vector_ideal_instance p K n η S x
  have h_poly_combination_mono : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x a z → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr) (h j hj)
  have h_poly_comb_prop_2 : ∀ a : ℕ, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have poly_comb_height_val : ∀ {a : ℕ} {z : WittVector p S}, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x a z → ∀ m : ℕ,
      witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have jacobian_compat : ∀ {a : ℝ} {y : S}, y ∈ witt_filter_submodule p K n x a → ∀ m : ℕ, y ^ m ∈ witt_filter_submodule p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_fourth_2 _ _ _ _ ih hy
  have h_poly_comb_heights_5 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x C (f k)) →
      witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x C) (fun a b ha hb => (obtain_mul_i C a b ha hb).1) (h_poly_comb_prop_2 C) hf
  have witt_filter_member : ∀ j < n, u ^ p ^ j ∈ witt_filter_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := jacobian_compat h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ witt_filter_submodule p K n x (absolute_value_bound_for_integral_element N c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show absolute_value_bound_for_integral_element N c 0 = c from rfl]
      exact h1
    | succ i =>
      have ideal_restriction_norm_bound : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (absolute_value_bound_for_integral_element N c i) (trunc_lt θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [trunc_lt, WittVector.coeff_mk, hli, ite_true]
          exact mono (by gcongr; exact_mod_cast recursive_bound_sequence_monotone N c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [trunc_lt, WittVector.coeff_mk, hli, ite_false]
          exact Submodule.zero_mem _
      have complex_sign_to_zmod2 : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (c + N * absolute_value_bound_for_integral_element N c i : ℕ) (g.eval (trunc_lt θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
        refine h_poly_comb_heights_5 _ _ _ fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_poly_combination_mono (by gcongr) (mulI _ _ _ _ (hg k) (poly_comb_height_val ideal_restriction_norm_bound k))
      have h_k_g_snd := eval_coeff_j_formula (j := i + 1) g θ (by omega)
      rw [bounded_integral_power_and_root] at h_k_g_snd
      simp only [WittVector.zero_coeff] at h_k_g_snd
      have hunit : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have hcomp : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (trunc_lt θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * h_k_g_snd.symm - θ.coeff (i + 1) * hunit
      rw [hcomp]
      refine Submodule.neg_mem _ ?_
      have H_product_rule := h_fourth_2 _ _ _ _ (witt_filter_member (i + 1) hj) (complex_sign_to_zmod2 (i + 1) hj)
      refine mono ?_ H_product_rule
      have hb : c + (c + N * absolute_value_bound_for_integral_element N c i) ≤ absolute_value_bound_for_integral_element N c (i + 1) := by
        show _ ≤ 2 * c + (N + 1) * absolute_value_bound_for_integral_element N c i
        nlinarith [Nat.zero_le (absolute_value_bound_for_integral_element N c i)]
      calc _ = ((c + (c + N * absolute_value_bound_for_integral_element N c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr
  intro j hj
  exact mono (by gcongr; exact_mod_cast recursive_bound_sequence_monotone N c hj.le) (main j hj)

theorem bound_function_growth_inequality (N c j : ℕ) : absolute_value_bound_for_integral_element N c j + c ≤ 2 * (N + c + 3) ^ (j + 1) := by
  induction j with
  | zero => show c + c ≤ 2 * (N + c + 3) ^ (0 + 1); rw [zero_add, pow_one]; omega
  | succ j ih =>
    show 2 * c + (N + 1) * absolute_value_bound_for_integral_element N c j + c ≤ 2 * (N + c + 3) ^ (j + 1 + 1)
    rw [pow_succ]
    nlinarith [Nat.zero_le (absolute_value_bound_for_integral_element N c j)]

theorem bound_function_dominated_by_G {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (N c n : ℕ) : absolute_value_bound_for_integral_element N c n ≤ G (N + c + n + 1) := by
  have h1 := bound_function_growth_inequality N c n
  have hbase : N + c + 3 ≤ N + c + n + 1 + 2 := by omega
  have h2 : (N + c + 3) ^ (n + 1) ≤ (N + c + n + 1 + 2) ^ (n + 1) := Nat.pow_le_pow_left hbase _
  have h3 : 2 * (N + c + n + 1 + 2) ^ (n + 1) ≤ (N + c + n + 1 + 2) ^ (N + c + n + 1 + 2) := by
    calc 2 * (N + c + n + 1 + 2) ^ (n + 1) ≤ (N + c + n + 1 + 2) * (N + c + n + 1 + 2) ^ (n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (N + c + n + 1 + 2) ^ (n + 2) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 := hG.2 (N + c + n + 1)
  omega

theorem G_exceeds_identity {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega) ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem iterate_monotone_in_argument {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    exact (G_exceeds_identity hG _).le

theorem G_le_f_omega {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : G (b + 1) ≤ iterated_99_composition G b := by
  have hk : ∀ k, b + k ≤ G^[k] b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; have := G_exceeds_identity hG (G^[k] b); omega
  have h2 : G (b + 1) ≤ G^[2] b := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 (G_exceeds_identity hG b)
  exact h2.trans (iterate_monotone_in_argument hG b (by have := hk 99; omega))

end witt_vector_root_bound

open witt_vector_root_bound in
theorem main_result_41 : witt_vector_root_bound := by
  intro G G' left_kernel_of_one_minus_eps N c n
  refine ⟨absolute_value_bound_for_integral_element N c n, ?_, ?_⟩
  · calc absolute_value_bound_for_integral_element N c n ≤ G (N + c + n + 1) := bound_function_dominated_by_G left_kernel_of_one_minus_eps.1 N c n
      _ ≤ iterated_99_composition G (N + c + n) := G_le_f_omega left_kernel_of_one_minus_eps.1 _
      _ ≤ G' (N + c + n) := by simpa using left_kernel_of_one_minus_eps.2 (N + c + n)
  · intro p _ K _ _ η S _ _ x g θ u hN hg bounded_integral_power_and_root hu hθ hu'
    exact witt_vector_teichmuller_root_bound p K η S x g θ u N c n hN hg bounded_integral_power_and_root hu hθ hu'

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data

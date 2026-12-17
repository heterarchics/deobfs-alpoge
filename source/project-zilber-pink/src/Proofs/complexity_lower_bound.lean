module

public import Proofs.exponential_density_approximation
import Proofs.xor_balance_connectivity
import Proofs.edge_weighted_cut_inequality
import Proofs.perm_swap_oracle_bound

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace approximation_lower_bounds
open circuit_complexity_encoding

private theorem exp_neg_linear_bound {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, ← one_div, one_div_le_one_div (by positivity) (by positivity),
    show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) * 1 by push_cast; ring, Real.exp_nat_mul]
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
  {en : P → Bool → V}

open sign_decomposition_obstruction in
private theorem communication_complexity_lower_bound
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (left_kernel_of_one_minus_eps : J ≤ 2 ^ n)
    (h : approximation_condition_entropy_decomposition_determinant (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J
      (nat_poly_bound_growth_bound_predicates n (edge_point π (Fin (2 ^ β)))) (nat_poly_bound_growth_bound_predicates n (indicator_balanced en (Fin (2 ^ l))))) :
    auxiliary_data_structure_algebraic_number_theory_minkowski (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
      (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (tensor_sign_decomposition_2 en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, hh, Z, hA⟩ := h
  haveI : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  let e : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : ∀ _ : V, Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) :=
    fun _ w i => (e w.1 i, e w.2 i)
  choose t ht ht' using fun j => exists_witnessing_sign_type (en := en) (A j) r
  have key : ∀ x, nat_poly_bound_growth_bound_predicates n (edge_point π (Fin (2 ^ β))) (fun v => r v (x v)) = edge_point π _ x :=
    fun x => perm_swap_equiv_compatibility π e x
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ x j, |t j x| ≤ 2 ^ (l * n * Fintype.card P) := fun x j => by
    simpa [Fintype.card_fun, ← pow_mul] using (ht j).abs_le_implies_bounded_complexity x
  have cone_satisfaction : ∀ j, tensor_sign_decomposition_2 en (fun _ => l * n) (t j) := fun j =>
    constant_map_equiv_fin_pow.2 ((ht j).cardinality_invariance (by simp only [Fintype.card_fin, Fintype.card_fun]; ring))
  rw [show (C + C' + (l * Fintype.card P + 3)) * n
    = (C + (l * Fintype.card P + 3)) * n + C' * n by ring]
  refine auxiliary_data_structure_algebraic_number_theory_minkowski.pushforward_weight_existence (good_function_structure_probabilistic_independence_bounds := tensor_sign_decomposition_2 en fun _ => l * n) (fun t s ht => ?_)
    (pointwise_to_predicate_approximation (b := l * n * Fintype.card P + n)
      (constant_map_equiv_fin_pow.2 zero_function_has_sign_decomposition) (by positivity) t
      cone_satisfaction
      hh (fun x => Z fun v => r v (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) left_kernel_of_one_minus_eps
      fun x => ?_)
  · simpa [add_one_mul] using sign_decomposition_obstruction.sum_shifted_level hc le_rfl t s ht
  · split_ifs <;> simp [one_le_pow₀]
  · calc ∑ j, |t j x| ≤ ∑ _j : Fin J, (2 : ℤ) ^ (l * n * Fintype.card P) :=
          sum_le_sum fun j _ => homogeneous_poly_eval_bound_galois_valuation_analytic_structure x j
      _ ≤ 2 ^ n * 2 ^ (l * n * Fintype.card P) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast left_kernel_of_one_minus_eps) (by positivity)
      _ = _ := by ring
  · have hx := hA fun v => r v (x v)
    rw [key] at hx
    simp only [ht', edge_point] at hx
    split_ifs at hx ⊢ <;> simpa using hx

open sign_decomposition_obstruction in
private theorem communication_complexity_asymptotic_bound
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l : ℕ}
    (h : sign_type_approximation_property specific_growth_class_instance (edge_point π (Fin (2 ^ β))) (indicator_balanced en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      auxiliary_data_structure_algebraic_number_theory_minkowski (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
        (tensor_sign_decomposition_2 en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n)
        (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, H⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have quadratic_form_real_part_nonnegativity : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hK : (1 : ℝ) ≤ 2 * ((C : ℝ) + C') := by
    have : (1 : ℝ) ≤ C := by exact_mod_cast hC
    have : (0 : ℝ) ≤ C' := by positivity
    linarith
  have bilinear_form_neg_left : f (2 * ((C : ℝ) + C')) ≤ n := by
    have h1 := Nat.le_ceil c
    have h2 : (((8 * ⌈c⌉₊ + 1) * (C + C') ^ 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (0 : ℝ) ≤ ((C : ℝ) + C') ^ 3 := by positivity
    push_cast at h2
    nlinarith [hf _ hK, mul_le_mul_of_nonneg_right h1 h3]
  obtain ⟨J, left_kernel_of_one_minus_eps, A, hh, Z, hA⟩ := H _ hK n bilinear_form_neg_left (1 / 2 ^ (C' * n))
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at left_kernel_of_one_minus_eps
  refine communication_complexity_lower_bound hc π hC' quadratic_form_real_part_nonnegativity (by exact_mod_cast left_kernel_of_one_minus_eps) ⟨A, hh, Z, fun x => (hA x).trans ?_⟩
  calc _ = Real.exp (-(2 * (((C + C') * n : ℕ) : ℝ))) := by congr 1; push_cast; ring
    _ ≤ _ := exp_neg_linear_bound (by positivity)
    _ = _ := by rw [show (C + C') * n + 1 = C' * n + C * n + 1 by ring]

end

theorem negation_implies_main_result_approximation_lower_bounds_2 (h : ¬ is_ptolemaic_quadruple specific_growth_class_instance) : spanning_set_decomposition_conjecture := by
  refine ⟨5, fun ν k₀ => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * ν + k₀ + 1 := ⟨_, rfl⟩
  obtain ⟨g, h_deformation, hg⟩ := sign_decomposition_obstruction.existence_balanced_generators a
  have hD : 0 < 4 ^ a := by positivity
  haveI : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → zmod_two) × Fin (4 ^ a) → Bool → Fin (a * a) → zmod_two :=
    fun p c => cond c (p.1 + g p.2) p.1
  choose n₀ hn₀ using fun π => communication_complexity_asymptotic_bound (en := en)
    (fun S hS => sign_decomposition_obstruction.connectivity_from_balance hD hg S fun u p => hS (u, p)) π
    (sign_decomposition_obstruction.oracle_separation_bound h en (fun S _ => hg S) π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, h_deformation, le_rfl, univ.sup n₀,
    4 * Fintype.card ((Fin (a * a) → zmod_two) × Fin (4 ^ a)) + 3, fun C C' n hC hC' hn π =>
      hn₀ π C C' n hC hC' ((Nat.mul_le_mul_right _ (le_sup (mem_univ π))).trans hn)⟩
  rw [← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end approximation_lower_bounds

end entropy_decomposition_determinant

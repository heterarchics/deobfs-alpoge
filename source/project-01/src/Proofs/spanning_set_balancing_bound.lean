module

public import Proofs.non_covering_dyadic_decomposition
import Proofs.shift_symmetric_bound
import Proofs.cut_distance_dominance
import Proofs.permutation_obstruction_bound

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace approximation_lower_bounds
open decomposition_data_ball_containment_transcendence

theorem existence_spanning_shift_family (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → zmod_two, Submodule.span zmod_two (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → zmod_two) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → zmod_two) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} :=
  sign_decomposition_obstruction.existence_spanning_shift_family a

theorem sum_preserves_encoding_property {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
    {augmented_label : V → Type} (en : P → Bool → V)
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) {l w J : ℕ} (left_kernel_of_one_minus_eps : J ≤ 2 ^ w)
    (t : Fin J → (∀ v, augmented_label v) → ℤ) (s : Finset (Fin J)) (ht : ∀ j, tensor_sign_decomposition_2 en (fun _ => l) (t j)) :
    tensor_sign_decomposition_2 en (fun _ => l + w) (∑ j ∈ s, t j) :=
  sign_decomposition_obstruction.sum_preserves_encoding_property hc left_kernel_of_one_minus_eps t s ht

private theorem exp_neg_2m_le_half_pow {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ one_le_two (by omega)
    _ ≤ Real.exp 1 ^ (2 * m) := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = Real.exp (2 * m) := by rw [← Real.exp_nat_mul]; simp

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P] {en : P → Bool → V}

open sign_decomposition_obstruction in
private theorem permutation_consistency_bound
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V)
    {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (left_kernel_of_one_minus_eps : J ≤ 2 ^ n)
    (h : approximation_property_entropy_decomposition_determinant_2 (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J (power_sum_product_bound n (edge_point π (Fin (2 ^ β))))
      (power_sum_product_bound n (indicator_balanced en (Fin (2 ^ l))))) :
    auxiliary_data_structure_algebraic_number_theory_minkowski (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (tensor_sign_decomposition_2 en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, e, Z, h⟩ := h
  let w : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) := fun x i => (w x.1 i, w x.2 i)
  choose t ht hA using fun j => sign_type_realization (A j) fun _ => r
  have cone_satisfaction_2 : ∀ j, tensor_sign_decomposition_2 en (fun _ => l * n) (t j) := fun j =>
    sign_decomposition_equiv_fin.2 ((ht j).sign_decomposition_cardinality_invariant (by simp [pow_mul]))
  have : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : tensor_sign_decomposition_2 (augmented_label := fun _ => Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) en (fun _ => l * n) 0 :=
    sign_decomposition_equiv_fin.2 zero_function_has_sign_decomposition
  rw [show (C + C' + (l * Fintype.card P + 3)) * n = (C + (l * Fintype.card P + 3)) * n + C' * n by ring, add_one_mul]
  refine auxiliary_data_structure_algebraic_number_theory_minkowski.pushforward_weight_existence (J := 2 ^ n) (fun t s ht => sum_preserves_encoding_property en hc le_rfl t s ht) ?_
  refine approximation_predicate_from_expansion (b := l * n * Fintype.card P + n) house_zero_eq_zero_house_function_and_theta_polynomials (by positivity) t cone_satisfaction_2 e
    (fun x => Z fun v => r (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) left_kernel_of_one_minus_eps fun x => ?_
  · exact le_trans (by split_ifs <;> simp) (one_le_pow₀ one_le_two)
  · refine (sum_le_card_nsmul _ _ _ fun j _ => (sign_decomposition_equiv_fin.1 (cone_satisfaction_2 j)).bounded_by_card_product x).trans ?_
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, pow_add, mul_comm]
    gcongr
    exact_mod_cast left_kernel_of_one_minus_eps
  · have := h fun v => r (x v)
    simp only [hA, r, perm_equiv_coordinate_compatibility] at this
    simpa [edge_point, apply_ite] using this

open sign_decomposition_obstruction in
private theorem permutation_consistency_eventual_bound
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V) {β l : ℕ}
    (h : subexponential_approximation specific_growth_class_instance (edge_point π (Fin (2 ^ β))) (indicator_balanced en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      auxiliary_data_structure_algebraic_number_theory_minkowski (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0) (tensor_sign_decomposition_2 en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n)
        ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, h⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have quadratic_form_real_part_nonnegativity : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hs : (1 : ℝ) ≤ ((2 * (C + C') : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (C + C'))
  have h_f_bound : f (2 * (C + C') : ℕ) ≤ n := by
    refine (hf _ hs).trans ((mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)).trans ?_)
    exact_mod_cast le_trans (by nlinarith [Nat.zero_le ((C + C') ^ 3)]) hn
  obtain ⟨J, left_kernel_of_one_minus_eps, A, e, Z, hA⟩ := h _ hs n h_f_bound (1 / 2 ^ (C' * n))
  refine permutation_consistency_bound hc π hC' quadratic_form_real_part_nonnegativity (J := J) ?_ ⟨A, e, Z, fun x => (hA x).trans ?_⟩
  · rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at left_kernel_of_one_minus_eps
    exact_mod_cast left_kernel_of_one_minus_eps
  · refine le_trans (le_of_eq ?_) (exp_neg_2m_le_half_pow (m := C' * n + C * n) (by positivity))
    push_cast
    ring_nf

end

theorem negation_implies_target (h : ¬ has_four_point_property specific_growth_class_instance) : spanning_set_decomposition_conjecture := by
  refine ⟨5, fun ν k₀ => ?_⟩
  set a := 2 * ν + k₀ + 1 with ha
  obtain ⟨g, h_deformation, exp_nilpotent_intertiner⟩ := existence_spanning_shift_family a
  have hD : 0 < 4 ^ a := by positivity
  have : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → zmod_two) × Fin (4 ^ a) → Bool → Fin (a * a) → zmod_two := fun p c => cond c (p.1 + g p.2) p.1
  have hc : ∀ S : (Fin (a * a) → zmod_two) → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v :=
    fun S hS => sign_decomposition_obstruction.shift_invariance_implies_trivial hD exp_nilpotent_intertiner S fun u p => hS (u, p)
  choose n₀ hn₀ using fun π => permutation_consistency_eventual_bound hc π (sign_decomposition_obstruction.obstruction_lower_bound h en exp_nilpotent_intertiner π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, h_deformation, le_rfl, univ.sup n₀, _,
    fun C C' n hC hC' hn π => hn₀ π C C' n hC hC' (le_trans ?_ hn)⟩
  · rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · exact Nat.mul_le_mul_right _ (le_sup (mem_univ π))

end approximation_lower_bounds

end entropy_decomposition_determinant

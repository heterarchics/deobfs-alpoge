import Proofs.k_data_frame_bundle
import Proofs.transcendence_basis_transfer_3

set_option autoImplicit false
open IntermediateField Set derivation_approximation_framework

namespace ideal_saturation_main_theorems.K

theorem k_data_bundle_implies_valuation_property : k_data_bundle_structure → algebraic_element_valuation_property := by
  rintro o k E _ _ _ _ n q z D y μ G_composition open_ball l x al ⟨M, M0, g, g_at_base, hg⟩ n' x'
  obtain ⟨d, d0, e, hd⟩ := o.tag_of k E _ _ x (Sum.elim x' y) fun i => al.isAlgebraic _
  have epsilon_choice_satisfies_compatible := o.differential_ideal_condition_holds_algebraic_independence_transfer_4 k E G_composition.fg _ z D G_composition μ
  have power_sum_product_bound : ∀ j, type_g D μ (M * (j + 1)) (fun O => (ht x O)⁻¹ ^ (j + 1)) (g ^ (j + 1)) := fun j => by
    induction j with
    | zero => simpa using hg
    | succ j ih => simpa only [pow_succ, mul_add_one] using ((epsilon_choice_satisfies_compatible _ _).2.2 _ ih).1 _ _ _ hg
  have key : ∀ O : ValuationSubring E, reduction_valuation_roth.Over k O → ∀ a b : E, O.valuation a ≤ ht (Sum.elim x' y) O →
      O.valuation b ≤ ht (Sum.elim x' y) O → O.valuation (d * a * (d * b)) * (ht x O)⁻¹ ^ (e + e + 1) ≤ 1 := by
    intro O fiber_over_set a b ha hb
    rw [inv_pow, mul_inv_le_iff₀ (pow_pos (height_pos_derivation_approximation_framework _ _) _), one_mul, map_mul, map_mul, map_mul, pow_succ, pow_add]
    exact (mul_le_mul' ((mul_le_mul' le_rfl ha).trans (hd O fiber_over_set)) ((mul_le_mul' le_rfl hb).trans (hd O fiber_over_set))).trans
      (le_mul_of_one_le_right' (height_one_le_derivation_approximation_framework _ _))
  refine ⟨M * (e + e + 1), by positivity, d * d * g ^ (e + e + 1), by positivity, fun a ha => ?_⟩
  have la : ∀ O : ValuationSubring E, O.valuation a ≤ ht (Sum.elim x' y) O := fun O => by
    rcases ha with rfl | ⟨i, rfl⟩
    exacts [(map_one _).trans_le (height_one_le_derivation_approximation_framework _ _), valuation_le_height (Sum.elim x' y) O (.inl i)]
  have A : type_g D μ (M * (e + e + 1)) (fun _ => 1) (d * d * g ^ (e + e + 1) * a) := fun O height_data_distance π un => by
    convert (power_sum_product_bound (e + e) O height_data_distance π un).smul (key O height_data_distance.2 a 1 (la O) ((map_one _).trans_le (height_one_le_derivation_approximation_framework _ _))) using 1
    ring
  refine ⟨A, fun O height_data_distance π un => ?_⟩
  have c1 : M * (e + e + 1) ⌈/⌉ (M * (e + e + 1)) = 1 := by
    simpa using smul_ceilDiv (show 0 < M * (e + e + 1) by positivity) (1 : ℕ)
  have p1 : ∀ j : ℕ, O.valuation (π ^ j) ≤ 1 := fun j => (map_pow _ _ _).trans_le (pow_le_one' un.2.1.le j)
  by_cases h : ∀ i, y i ∈ O
  · have := A O height_data_distance π un
    rw [open_ball.2.1 O h, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at this
    rw [mul_comm _ (π ^ _)]
    exact this.smul ((mul_one _).trans_le (p1 _))
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have v1 : 1 < O.valuation (y i) := not_le.1 fun h => hi ((O.valuation_le_one_iff _).1 h)
    have lb : O.valuation π⁻¹ ≤ ht (Sum.elim x' y) O := by
      have := un.2.2 (y i)⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ v1)
      rw [map_inv₀] at this ⊢
      exact (inv_le_of_inv_le₀ (zero_lt_one.trans v1) this).trans (valuation_le_height (Sum.elim x' y) O (.inr i))
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.sub_le (M * (e + e + 1)) (M * (e + e + 1) ⌈/⌉ μ O))
    convert ((power_sum_product_bound (e + e) O height_data_distance π un).smul (key O height_data_distance.2 a π⁻¹ (la O) lb)).smul ((mul_one _).trans_le (p1 j)) using 1
    have := un.1
    rw [c1, pow_sub₀ _ this (Nat.succ_le_of_lt (by positivity)), congrArg (π ^ ·) hj]
    ring

end ideal_saturation_main_theorems.K

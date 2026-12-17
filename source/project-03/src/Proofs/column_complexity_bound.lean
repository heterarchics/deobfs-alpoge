module

public import Proofs.selector_cardinality_bound

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.galois_l_function
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {J coproduct_type Kg : Type} [Fintype J] [Fintype coproduct_type] [Fintype Kg]

def sum_type_reassoc {L : Type} (c : J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) (y : J × L → F) (p : J × ((Bool ⊕ coproduct_type) ⊕ Kg ⊕ L)) : F :=
  p.2.elim (fun k => c (p.1, .inl k)) (Sum.elim (fun g => c (p.1, .inr g)) fun t => y (p.1, t))

lemma iterate_preserves {σ : ℕ} (left_kernel_of_one_minus_eps : card J ≤ 2 ^ σ) (η : ℕ) : ∃ col : (J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) → J × Fin η → F,
    transcendental_extension_class_valuation_derivation_degree (η * (10 ^ 8 * card J * (card coproduct_type + card Kg + η + σ + 1) ^ 3)) col ∧ ∀ c, mf_truncation (fun j k => c (j, .inl k)) →
      (∀ i j, compatible_pair_circuit_complexity_encoding (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
      ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
        2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
          ∀ t, col c (j, t) = m t} <
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η := by
  induction η with
  | zero => exact ⟨0, measurable_congr_circuit_complexity_encoding constant_one_is_low_complexity fun x => by simp [funext_iff], fun c _ => ⟨by simp, by simp⟩⟩
  | succ η ih =>
    obtain ⟨col, multivariate_eval, hcol⟩ := ih
    obtain ⟨bit, unit_modulation_witness, h_unit_modulation⟩ := quantize_step (coproduct_type := coproduct_type) (Kg := Kg ⊕ Fin η) left_kernel_of_one_minus_eps
    refine ⟨fun c p => Fin.cons (α := fun _ => F) (bit (sum_type_reassoc c (col c)) p.1) (fun t => col c (p.1, t)) p.2, ?_,
      fun c hc => ?_⟩
    · refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_and (measurable_precompose multivariate_eval (Sum.map id fun p => (p.1, p.2.succ))) (measurable_precompose unit_modulation_witness (Sum.elim
        (fun p => p.2.elim (fun k => .inl (p.1, .inl k)) (Sum.elim (fun g => .inl (p.1, .inr g))
          fun t => .inr (p.1, t.succ))) fun j => .inr (j, 0)))) ?_) fun x => prop_to_field_indicator_iff ?_
      · rw [add_mul η 1, one_mul, Fintype.card_sum, Fintype.card_fin]
        exact Nat.add_le_add (by gcongr; omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
      have e : (fun p : J × ((Bool ⊕ coproduct_type) ⊕ Kg ⊕ Fin η) => x (p.2.elim (fun k => .inl (p.1, .inl k))
          (Sum.elim (fun g => .inl (p.1, .inr g)) fun t => .inr (p.1, t.succ)))) =
          sum_type_reassoc (fun i => x (.inl i)) fun p => x (.inr (p.1, p.2.succ)) := by
        ext ⟨j, k | g | t⟩ <;> rfl
      simp only [Sum.map_inl, Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, e]
      refine Iff.trans ?_ (and_congr_right fun h => by rw [h])
      simp only [funext_iff, Prod.forall, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, forall_and, and_comm]
    obtain ⟨c1, c2⟩ := hcol c hc
    obtain ⟨exponential_size_bound, product_le_exponential⟩ := h_unit_modulation (sum_type_reassoc c (col c)) hc
    refine ⟨fun i j h => Fin.forall_fin_succ.2 ⟨exponential_size_bound i j h, c1 i j h⟩, fun γ m ρ => ?_⟩
    have a := c2 γ (fun t => m t.succ) ρ
    have b := product_le_exponential (Sum.elim γ fun t => m t.succ) ρ (m 0)
    simp only [sum_type_reassoc, Sum.forall, Sum.elim_inl, Sum.elim_inr, and_assoc, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, and_comm (a := bit _ _ = m 0)] at a b ⊢
    have := Nat.mul_le_mul_left (2 ^ η) b
    rw [pow_succ, mul_assoc]
    rw [mul_add] at this
    omega

lemma complexity_bound_polynomial {n k σ η : ℕ} (hη : η ≤ σ) :
    η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ 10 ^ 12 * n * (k + σ + 1) ^ 5 := by
  obtain ⟨β, hβ⟩ : ∃ β, β = k + σ + 1 := ⟨_, rfl⟩
  have a : η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ β * (10 ^ 8 * n * (2 * β) ^ 3) := by gcongr <;> omega
  have b : n * β ^ 4 ≤ n * β ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← hβ]
  nlinarith [Nat.zero_le (n * β ^ 5)]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.galois_l_function

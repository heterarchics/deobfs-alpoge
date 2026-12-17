module
public import Proofs.additive_combinatorics_sieve_10

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {p n H N' : ℕ} {v : ℤ}

def lift_zmod_int (p n : ℕ) (e : ZMod (p ^ (n + 1))) (R : ℕ) : ℤ :=
  ((e.val : ℕ) : ℤ) + ((p ^ (n + 1) : ℕ) : ℤ) * (R : ℤ)

def difference_quotient_mod_p (p n : ℕ) (e : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) (R R' : ℕ) : ℤ :=
  (lift_zmod_int p n (e + (p : ZMod (p ^ (n + 1))) * ((y.val : ℕ) : ZMod (p ^ (n + 1)))) R' - lift_zmod_int p n e R) / p

def adjusted_lift (p n : ℕ) (v : ℤ) (e : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) (R R' : ℕ) : ℤ :=
  lift_zmod_int p n e R - v * difference_quotient_mod_p p n e y R R'

def encode_tuple_to (p n H N' : ℕ) (v : ℤ)
    (t : ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1))) :
    coordinate_type H N' :=
  reconstruct_element H N' (adjusted_lift p n v t.1 t.2.1 t.2.2.1 t.2.2.2 % H) (adjusted_lift p n v t.1 t.2.1 t.2.2.1 t.2.2.2 / H)
    (adjusted_lift p n v t.1 t.2.1 t.2.2.1 t.2.2.2 / H + difference_quotient_mod_p p n t.1 t.2.1 t.2.2.1 t.2.2.2)

def decode_to_tuple (p n H N' : ℕ) (v : ℤ) [NeZero (H * N' / p ^ (n + 1))] (x : coordinate_type H N') :
    ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
  ((shifted_component_additive_combinatorics_sieve v x : ZMod (p ^ (n + 1))), (difference_of_second_and_third_coordinates x : ZMod (p ^ n)),
    modular_wrap _ ((shifted_component_additive_combinatorics_sieve v x).toNat / p ^ (n + 1)), modular_wrap _ ((shifted_component_additive_combinatorics_sieve (v + p) x).toNat / p ^ (n + 1)))

def valid_range_condition (p n H N' : ℕ) (v : ℤ) (x : coordinate_type H N') : Prop :=
  0 ≤ shifted_component_additive_combinatorics_sieve v x ∧ shifted_component_additive_combinatorics_sieve v x < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ) ∧
    0 ≤ shifted_component_additive_combinatorics_sieve (v + p) x ∧ shifted_component_additive_combinatorics_sieve (v + p) x < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ)

theorem shift_by_p_identity (x : coordinate_type H N') : shifted_component_additive_combinatorics_sieve (v + p) x = shifted_component_additive_combinatorics_sieve v x + p * difference_of_second_and_third_coordinates x := by
  unfold shifted_component_additive_combinatorics_sieve
  ring

theorem shift_by_p_mod_congruence [NeZero p] (x : coordinate_type H N') :
    ((shifted_component_additive_combinatorics_sieve v x : ZMod (p ^ (n + 1))) + (p : ZMod (p ^ (n + 1))) *
      ((((difference_of_second_and_third_coordinates x : ZMod (p ^ n))).val : ℕ) : ZMod (p ^ (n + 1)))) = (shifted_component_additive_combinatorics_sieve (v + p) x : ZMod (p ^ (n + 1))) := by
  rw [mul_val_cast_zmod_succ rfl, shift_by_p_identity]
  push_cast
  ring

theorem inverse_map_recovers_x [NeZero p] [NeZero (H * N' / p ^ (n + 1))] (hH : 2 ≤ H) {x : coordinate_type H N'}
    (hx : valid_range_condition p n H N' v x) : encode_tuple_to p n H N' v (decode_to_tuple p n H N' v x) = x := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have e1 : lift_zmod_int p n (shifted_component_additive_combinatorics_sieve v x : ZMod (p ^ (n + 1)))
      (modular_wrap (H * N' / p ^ (n + 1)) ((shifted_component_additive_combinatorics_sieve v x).toNat / p ^ (n + 1))).val = shifted_component_additive_combinatorics_sieve v x :=
    decompose_zmod_val h0 h1
  have e2 : lift_zmod_int p n ((shifted_component_additive_combinatorics_sieve v x : ZMod (p ^ (n + 1))) + (p : ZMod (p ^ (n + 1))) *
      ((((difference_of_second_and_third_coordinates x : ZMod (p ^ n))).val : ℕ) : ZMod (p ^ (n + 1))))
      (modular_wrap (H * N' / p ^ (n + 1)) ((shifted_component_additive_combinatorics_sieve (v + p) x).toNat / p ^ (n + 1))).val = shifted_component_additive_combinatorics_sieve (v + p) x := by
    rw [shift_by_p_mod_congruence]
    exact decompose_zmod_val h2 h3
  have hY : difference_quotient_mod_p p n (shifted_component_additive_combinatorics_sieve v x : ZMod (p ^ (n + 1))) (difference_of_second_and_third_coordinates x : ZMod (p ^ n))
      (modular_wrap (H * N' / p ^ (n + 1)) ((shifted_component_additive_combinatorics_sieve v x).toNat / p ^ (n + 1))).val
      (modular_wrap (H * N' / p ^ (n + 1)) ((shifted_component_additive_combinatorics_sieve (v + p) x).toNat / p ^ (n + 1))).val = difference_of_second_and_third_coordinates x := by
    unfold difference_quotient_mod_p
    rw [e1, e2, shift_by_p_identity, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hp0]
  have hU : adjusted_lift p n v (shifted_component_additive_combinatorics_sieve v x : ZMod (p ^ (n + 1))) (difference_of_second_and_third_coordinates x : ZMod (p ^ n))
      (modular_wrap (H * N' / p ^ (n + 1)) ((shifted_component_additive_combinatorics_sieve v x).toNat / p ^ (n + 1))).val
      (modular_wrap (H * N' / p ^ (n + 1)) ((shifted_component_additive_combinatorics_sieve (v + p) x).toNat / p ^ (n + 1))).val = linear_combination_first_second x := by
    unfold adjusted_lift
    rw [hY, e1]
    unfold shifted_component_additive_combinatorics_sieve
    ring
  unfold encode_tuple_to decode_to_tuple
  dsimp only
  rw [hU, hY]
  exact reconstruct_from_div_mod hH x

theorem lift_zmod_to_higher_power [NeZero p] {L : ℤ} (h0 : 0 ≤ L) :
    zmod_lift_pair p n (L : ZMod (p ^ n)) ((L.toNat / p ^ n : ℕ) : ZMod p) = (L : ZMod (p ^ (n + 1))) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simpa using lift_zmod_succ_nat_cast (p := p) (n := n) m

def encode_to_tuple (p n H N' : ℕ) (v : ℤ) [NeZero (H * N' / p ^ (n + 1))] (x : coordinate_type H N') :
    (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1))) :=
  (((shifted_component_additive_combinatorics_sieve v x : ZMod (p ^ n)), (difference_of_second_and_third_coordinates x : ZMod (p ^ n))), (((shifted_component_additive_combinatorics_sieve v x).toNat / p ^ n : ℕ) : ZMod p),
    modular_wrap _ ((shifted_component_additive_combinatorics_sieve v x).toNat / p ^ (n + 1)), modular_wrap _ ((shifted_component_additive_combinatorics_sieve (v + p) x).toNat / p ^ (n + 1)))

theorem encode_roundtrip_zmod [NeZero p] [NeZero (H * N' / p ^ (n + 1))] {x : coordinate_type H N'} (h0 : 0 ≤ shifted_component_additive_combinatorics_sieve v x) :
    zmod_lift_pair p n (encode_to_tuple p n H N' v x).1.1 (encode_to_tuple p n H N' v x).2.1 = (shifted_component_additive_combinatorics_sieve v x : ZMod (p ^ (n + 1))) :=
  lift_zmod_to_higher_power h0

theorem encode_injective_on_valid [NeZero p] [NeZero (H * N' / p ^ (n + 1))] (hH : 2 ≤ H) :
    Set.InjOn (encode_to_tuple p n H N' v) {x | valid_range_condition p n H N' v x} := by
  have key : ∀ x, valid_range_condition p n H N' v x → encode_tuple_to p n H N' v
      (zmod_lift_pair p n (encode_to_tuple p n H N' v x).1.1 (encode_to_tuple p n H N' v x).2.1, (encode_to_tuple p n H N' v x).1.2,
        (encode_to_tuple p n H N' v x).2.2.1, (encode_to_tuple p n H N' v x).2.2.2) = x := by
    intro x hx
    rw [encode_roundtrip_zmod hx.1]
    exact inverse_map_recovers_x hH hx
  intro x hx y hy h
  rw [← key x hx, ← key y hy, h]

theorem distinct_pairs_differ {q q' l l' : ℕ} (h : l ≠ l') : trace_JAJA q l ≠ trace_JAJA q' l' := by
  intro e
  have e' := congrArg (fun m : pair_index_type_entropy_decomposition_determinant => m.2) e
  simp only [trace_JAJA] at e'
  exact h e'

theorem card_type_x (hH : 2 ≤ H) (hN : 2 ≤ N') : Fintype.card (coordinate_type H N') = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (index_finset_additive_combinatorics_sieve H N') (fun m => class_with_size_at_least_two.size m)]
  rw [Finset.prod_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨distinct_pairs_differ (by omega), distinct_pairs_differ (by omega)⟩),
    Finset.prod_insert (by
      simp only [Finset.mem_singleton]
      exact distinct_pairs_differ (by omega)),
    Finset.prod_singleton, size_of hH, size_of hN, size_of hN]

theorem card_target_le_source [NeZero p] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) :
    Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) ×
      (ZMod p × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)))) ≤ Fintype.card (coordinate_type H N') := by
  rw [card_type_x hH hN]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have mat_vec_eq_delta : H * N' / p ^ (n + 1) * p ^ (n + 1) ≤ H * N' := Nat.div_mul_le_self _ _
  have h1 : (H * N' / p ^ (n + 1) * p ^ (n + 1)) ^ 2 ≤ (H * N') ^ 2 := Nat.pow_le_pow_left mat_vec_eq_delta 2
  have h2 : H * (H * (N' * N')) ≤ p * (H * (N' * N')) := Nat.mul_le_mul_right _ hHp
  apply Nat.le_of_mul_le_mul_left _ hp
  calc p * (p ^ n * p ^ n * (p * (H * N' / p ^ (n + 1) * (H * N' / p ^ (n + 1)))))
      = (H * N' / p ^ (n + 1) * p ^ (n + 1)) ^ 2 := by ring
    _ ≤ (H * N') ^ 2 := h1
    _ = H * (H * (N' * N')) := by ring
    _ ≤ p * (H * (N' * N')) := h2

end additive_combinatorics_sieve

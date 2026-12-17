module
public import Proofs.index_pair_compatibility
public import Proofs.crt_encoding_decoding
public import Proofs.measure_lift_carry_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.modular_truncation_maps
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.crt_encoding_decoding

section le_pow_two
variable {q m : ℕ} [NeZero q] [NeZero m]

def box_to_zmod_up (p : (ZMod m × Fin (q / m)) × ZMod q) : ZMod q :=
  if p.2.val < q / m * m then zmod_crt_reconstruct p.1 else p.2

theorem truncation_fiber_cardinality (c : ZMod q) :
    Fintype.card {p // box_to_zmod_up (q := q) (m := m) p = c} = q / m * m := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
  have hT : ∀ y : ZMod q, (∑ s : ZMod m × Fin (q / m), if box_to_zmod_up (s, y) = c then 1 else 0) =
      (if y.val < q / m * m then (if c.val < q / m * m then 1 else 0) else 0) +
        (if y = c then (if c.val < q / m * m then 0 else q / m * m) else 0) := by
    intro y
    by_cases h : y.val < q / m * m
    · have hyc : y = c → c.val < q / m * m := fun e => e ▸ h
      simp only [box_to_zmod_up, h, ite_true]
      by_cases hc : c.val < q / m * m
      · have hs : ∀ s : ZMod m × Fin (q / m),
            (zmod_crt_reconstruct s = c) ↔ (((c.val : ZMod m), (⟨c.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hc⟩ :
              Fin (q / m))) = s) :=
          fun s => eq_comm.trans (crt_decode_encode_inverse hc s).symm
        simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hc]
        split_ifs <;> simp
      · have hs : ∀ s : ZMod m × Fin (q / m), zmod_crt_reconstruct s ≠ c := by
          rintro s rfl; exact hc (by rw [chinese_remainder_val_eq]; exact chinese_remainder_pair_lt_bound s)
        have kernel_nonzero_2 : y ≠ c := fun e => hc (e ▸ h)
        simp [hs, hc, kernel_nonzero_2]
    · simp only [box_to_zmod_up, h, ite_false]
      by_cases hyc : y = c
      · subst hyc
        simp only [h, ite_false, ite_true, zero_add]
        simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp [hyc]
  rw [Finset.sum_congr rfl fun y _ => hT y, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true]
  by_cases hc : c.val < q / m * m
  · simp only [hc, ite_true, Finset.sum_boole, Nat.cast_id, add_zero]
    have hl : (Finset.univ.filter fun y : ZMod q => y.val < q / m * m).card = q / m * m := by
      rw [← Fintype.card_subtype]; exact filter_card_fiber
    simpa using hl
  · simp [hc]

def pointwise_truncation_map {D : Type} (p : (D → ZMod m × Fin (q / m)) × (D → ZMod q)) : D → ZMod q :=
  fun j => box_to_zmod_up (p.1 j, p.2 j)

theorem pointwise_truncation_surjective {D : Type} [Fintype D] [DecidableEq D] : uniform_fiber_cardinality (pointwise_truncation_map (q := q) (m := m) (D := D)) := by
  intro c
  let e : {p // pointwise_truncation_map (q := q) (m := m) p = c} ≃
      ((j : D) → {r : (ZMod m × Fin (q / m)) × ZMod q // box_to_zmod_up r = c j}) :=
    { toFun := fun p j => ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
      invFun := fun r => ⟨(fun j => (r j).1.1, fun j => (r j).1.2), funext fun j => (r j).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, truncation_fiber_cardinality, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← mul_pow, ← mul_pow]
  ring

end le_pow_two

theorem basis_reduction_mod_a {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) (a : ℕ) {q : ℕ}
    (x : vec_mod_q D q) : basis_repr_to_zmod b a (lift_vec_to_O b x) = fun j => (((x j).val : ℕ) : ZMod a) := by
  funext j
  simp only [basis_repr_to_zmod, additive_combinatorics_sieve.Field.lift_vec_to_O, map_sum, map_zsmul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp

end spectral_character_approximation.main_structure_spectral_character_approximation.modular_truncation_maps

end

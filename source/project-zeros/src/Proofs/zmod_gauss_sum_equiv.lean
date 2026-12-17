module

public import Proofs.zmod_encode_decode

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
namespace zmod_encode_decode
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}

def affine_equiv : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (zmod_adjust_by_b P c.1 c.2, c.2)
  invFun c := (c.1 + ((P * c.2.val : ℕ) : ZMod q), c.2)
  left_inv c := by simp [zmod_adjust_by_b]
  right_inv c := by simp [zmod_adjust_by_b]

def zmod_prod_equiv_second_shift : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (c.1, zmod_residual_component P Ω c.1 c.2)
  invFun c := (c.1, c.2 + ((zmod_quotient_component P Ω c.1 : ℕ) : ZMod D))
  left_inv c := by simp [zmod_residual_component]
  right_inv c := by simp [zmod_residual_component]

def zmod_prod_equiv_second_shift_inv : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (c.1, c.2 + ((zmod_quotient_component P Ω c.1 : ℕ) : ZMod D))
  invFun c := (c.1, c.2 - ((zmod_quotient_component P Ω c.1 : ℕ) : ZMod D))
  left_inv c := by simp
  right_inv c := by simp

theorem lt_omega (sym_implies : 0 < Ω) (a : ZMod q) : zmod_quotient_component P Ω a < Ω :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ sym_implies)

theorem non_density_bound [NeZero q] [NeZero D] (hP : 1 ≤ P) (sym_implies : 1 ≤ Ω) {X'' : product_finite_type → ZMod q} {Y₀ : product_finite_type → ZMod D}
    (hU : uniform_random_variable (shifted_pair X'' Y₀)) :
    probability_x (fun ω => ¬ good_function_structure_probabilistic_independence_bounds P Ω (X'' ω) (Y₀ ω)) ≤ 10 * ((P : ℝ) * D / q + (Ω : ℝ) / D + (P : ℝ) / Ω) := by
  have hPp : 0 < P := hP
  have h_omega_pos : 0 < Ω := sym_implies
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hqp : (0 : ℝ) < q := lt_of_le_of_ne (Nat.cast_nonneg _) hq.symm
  have h_prime_2 : (0 : ℝ) < D := lt_of_le_of_ne (Nat.cast_nonneg _) hD.symm
  have h_omega_le_u : (0 : ℝ) < Ω := by exact_mod_cast h_omega_pos
  have witt_map_in_graded_ideal : (1 : ℝ) ≤ Ω := by exact_mod_cast sym_implies
  have hq_remaining : ((Fintype.card (ZMod q × ZMod D) : ℕ) : ℝ) = (q : ℝ) * D := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; push_cast; ring
  have hX : uniform_random_variable (shifted_pair (fun ω => zmod_adjust_by_b P (X'' ω) (Y₀ ω)) Y₀) := hU.comp (equiv_is_valid (affine_equiv P))
  have h_stabilizes_eventually : uniform_random_variable (fun ω => zmod_residual_component P Ω (X'' ω) (Y₀ ω)) :=
    independent_family_measure.pair_independent_snd (E := X'') (E' := fun ω => zmod_residual_component P Ω (X'' ω) (Y₀ ω))
      (hU.comp (equiv_is_valid (zmod_prod_equiv_second_shift P Ω)))
  have hA : probability_x (fun ω => (X'' ω).val < P * (Y₀ ω).val) ≤ (P : ℝ) * D / q := by
    refine le_trans (outer_measure_fintype_bound hU (fun c : ZMod q × ZMod D => c.1.val < P * c.2.val) (P * D * D) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => c.1.val < P * c.2.val).card
          ≤ (Finset.range (P * D) ×ˢ (Finset.univ : Finset (ZMod D))).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1.val, c.2))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, and_true, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              exact lt_of_lt_of_le hc (Nat.mul_le_mul_left P (ZMod.val_lt _).le)
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              exact Prod.ext (ZMod.val_injective _ h1) h2
        _ = P * D * D := by simp [Finset.card_product, ZMod.card]
    · rw [hq_remaining, div_le_div_iff₀ (mul_pos hqp h_prime_2) hqp]; push_cast; nlinarith [hqp, h_prime_2]
  have hB : probability_x (fun ω => (Y₀ ω).val < zmod_quotient_component P Ω (X'' ω)) ≤ (Ω : ℝ) / D := by
    refine le_trans (outer_measure_fintype_bound hU (fun c : ZMod q × ZMod D => c.2.val < zmod_quotient_component P Ω c.1) (q * Ω) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => c.2.val < zmod_quotient_component P Ω c.1).card
          ≤ ((Finset.univ : Finset (ZMod q)) ×ˢ Finset.range Ω).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1, c.2.val))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              exact lt_trans hc (lt_omega P Ω h_omega_pos c.1)
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              exact Prod.ext h1 (ZMod.val_injective _ h2)
        _ = q * Ω := by simp [Finset.card_product, ZMod.card]
    · rw [hq_remaining, div_le_div_iff₀ (mul_pos hqp h_prime_2) h_prime_2]; push_cast; nlinarith [hqp, h_prime_2]
  have hC : probability_x (fun ω => P * (zmod_residual_component P Ω (X'' ω) (Y₀ ω)).val % Ω < P) ≤ (P : ℝ) / Ω + (Ω : ℝ) / D := by
    refine le_trans (outer_measure_fintype_bound h_stabilizes_eventually (fun c : ZMod D => P * c.val % Ω < P) (P * D / Ω + 1) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod D => P * c.val % Ω < P).card
          ≤ (Finset.range (P * D / Ω + 1)).card := by
            apply Finset.card_le_card_of_injOn (fun c => P * c.val / Ω)
            · intro c _
              simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_coe, Finset.mem_range]
              exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left P (ZMod.val_lt c).le))
            · intro c hc c' hc' h
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc hc'
              have h' : P * c.val / Ω = P * c'.val / Ω := h
              have K := Nat.div_add_mod (P * c.val) Ω
              have K' := Nat.div_add_mod (P * c'.val) Ω
              rw [h'] at K
              apply ZMod.val_injective
              rcases lt_trichotomy c.val c'.val with hl | he | hg
              · have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hl)
                rw [Nat.mul_succ] at this
                omega
              · exact he
              · have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hg)
                rw [Nat.mul_succ] at this
                omega
        _ = P * D / Ω + 1 := Finset.card_range _
    · rw [ZMod.card, div_le_iff₀ h_prime_2]
      have h1 : ((P * D / Ω : ℕ) : ℝ) ≤ (P : ℝ) * D / Ω := by
        have := Nat.cast_div_le (α := ℝ) (m := P * D) (n := Ω)
        push_cast at this
        exact this
      have h2 : ((P : ℝ) / Ω + Ω / D) * D = P * D / Ω + Ω := by
        rw [add_mul, div_mul_cancel₀ (Ω : ℝ) hD, div_mul_eq_mul_div]
      push_cast
      rw [h2]
      linarith
  have hE : probability_x (fun ω => D ≤ (Y₀ ω).val + zmod_quotient_component P Ω (zmod_adjust_by_b P (X'' ω) (Y₀ ω))) ≤ (Ω : ℝ) / D := by
    refine le_trans (outer_measure_fintype_bound hX (fun c : ZMod q × ZMod D => D ≤ c.2.val + zmod_quotient_component P Ω c.1) (q * Ω) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => D ≤ c.2.val + zmod_quotient_component P Ω c.1).card
          ≤ ((Finset.univ : Finset (ZMod q)) ×ˢ Finset.range Ω).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1, D - 1 - c.2.val))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              have := lt_omega P Ω h_omega_pos c.1
              omega
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              have hb := ZMod.val_lt c.2
              have hb' := ZMod.val_lt c'.2
              exact Prod.ext h1 (ZMod.val_injective _ (by omega))
        _ = q * Ω := by simp [Finset.card_product, ZMod.card]
    · rw [hq_remaining, div_le_div_iff₀ (mul_pos hqp h_prime_2) h_prime_2]; push_cast; nlinarith [hqp, h_prime_2]
  have hsub : ∀ ω, ¬ good_function_structure_probabilistic_independence_bounds P Ω (X'' ω) (Y₀ ω) →
      ((((X'' ω).val < P * (Y₀ ω).val ∨ (Y₀ ω).val < zmod_quotient_component P Ω (X'' ω)) ∨
        P * (zmod_residual_component P Ω (X'' ω) (Y₀ ω)).val % Ω < P) ∨
        D ≤ (Y₀ ω).val + zmod_quotient_component P Ω (zmod_adjust_by_b P (X'' ω) (Y₀ ω))) := by
    intro ω h
    simp only [good_function_structure_probabilistic_independence_bounds, not_and_or, not_le, not_lt] at h
    tauto
  have h_pow_le_pow_29 := le_trans (filter_measure_monotone_filter_measure_lattice hsub) (density_subadditive_union _ _)
  have h_cubic := density_subadditive_union (fun ω => (X'' ω).val < P * (Y₀ ω).val ∨ (Y₀ ω).val < zmod_quotient_component P Ω (X'' ω))
    (fun ω => P * (zmod_residual_component P Ω (X'' ω) (Y₀ ω)).val % Ω < P)
  have threshold_bound_indexing_construction := density_subadditive_union (fun ω => (X'' ω).val < P * (Y₀ ω).val) (fun ω => (Y₀ ω).val < zmod_quotient_component P Ω (X'' ω))
  have h0 : (0 : ℝ) ≤ (P : ℝ) * D / q := by positivity
  have k_nonneg : (0 : ℝ) ≤ (Ω : ℝ) / D := by positivity
  have quad_plus_a4_eq_zero : (0 : ℝ) ≤ (P : ℝ) / Ω := by positivity
  linarith

end zmod_encode_decode
end additive_combinatorics_sieve

module

public import Proofs.sieve_truncated_sequence
public import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
namespace zmod_encode_decode
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}

def zmod_quotient_component (a : ZMod q) : ℕ := a.val % Ω / P

def zmod_adjust_by_b (a : ZMod q) (b : ZMod D) : ZMod q := a - ((P * b.val : ℕ) : ZMod q)

def zmod_residual_component (a : ZMod q) (b : ZMod D) : ZMod D := b - ((zmod_quotient_component P Ω a : ℕ) : ZMod D)

def div_nat_map (a : ZMod q) (b : ZMod D) : ℕ := P * (zmod_residual_component P Ω a b).val / Ω

def zmod_corrected_residual (a : ZMod q) (b : ZMod D) : ZMod D := b + ((zmod_quotient_component P Ω (zmod_adjust_by_b P a b) : ℕ) : ZMod D)

def good_function_structure_probabilistic_independence_bounds (a : ZMod q) (b : ZMod D) : Prop :=
  P * b.val ≤ a.val ∧ zmod_quotient_component P Ω a ≤ b.val ∧ P ≤ P * (zmod_residual_component P Ω a b).val % Ω ∧
    b.val + zmod_quotient_component P Ω (zmod_adjust_by_b P a b) < D

def encode_triple_forward (c : ZMod q × ℕ) : ZMod P × ℕ × ZMod D :=
  ((c.1.val : ZMod P), c.1.val / Ω - 1 - c.2,
    (((c.1.val - (c.1.val / Ω - 1 - c.2) * Ω) / P : ℕ) : ZMod D))

def conjugate_sandwich_eq_id (c : ZMod P × ℕ × ZMod D) : ℕ :=
  c.2.1 * Ω + (c.1 - ((c.2.1 * Ω : ℕ) : ZMod P)).val + P * c.2.2.val

def decode_triple_to_pair (c : ZMod P × ℕ × ZMod D) : ZMod q × ℕ :=
  ((conjugate_sandwich_eq_id P Ω c : ZMod q), conjugate_sandwich_eq_id P Ω c / Ω - 1 - c.2.1)

theorem nat_div_sub_mul_omega {n y : ℕ} (hP : 0 < P) (sym_implies : 0 < Ω) (ha : P * y ≤ n) (hb : n % Ω / P ≤ y)
    (hd : P ≤ P * (y - n % Ω / P) % Ω) :
    (n - P * y) / Ω = n / Ω - 1 - P * (y - n % Ω / P) / Ω ∧ P * (y - n % Ω / P) / Ω + 1 ≤ n / Ω := by
  have solve_linear_system := Nat.div_add_mod n Ω
  have zmod_two := Nat.div_add_mod (n % Ω) P
  have uniform_scaling_bound : n % Ω % P < P := Nat.mod_lt _ hP
  have compactness_and_coefficient_bounds := Nat.div_add_mod (P * (y - n % Ω / P)) Ω
  have prime_ideal_from_open_set : P * (y - n % Ω / P) % Ω < Ω := Nat.mod_lt _ sym_implies
  have isderm_structure : P * (y - n % Ω / P) + P * (n % Ω / P) = P * y := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hb]
  have hCA : Ω * (P * (y - n % Ω / P) / Ω) < Ω * (n / Ω) := by omega
  have lt_of_mul_lt := Nat.lt_of_mul_lt_mul_left hCA
  refine ⟨?_, by omega⟩
  obtain ⟨V, hV⟩ : ∃ V, V = n / Ω - 1 - P * (y - n % Ω / P) / Ω := ⟨_, rfl⟩
  have hA : n / Ω = V + P * (y - n % Ω / P) / Ω + 1 := by omega
  have h_in_adjoin_2 : Ω * (n / Ω) = Ω * V + Ω * (P * (y - n % Ω / P) / Ω) + Ω := by rw [hA]; ring
  rw [← hV]
  have h1 : (n - P * y - Ω * V) + Ω * V = n - P * y := by omega
  have h2 : n - P * y - Ω * V < Ω := by omega
  exact ((Nat.div_mod_unique sym_implies).2 ⟨h1, h2⟩).1

theorem encode_decode_roundtrip_zmod_encode_decode [NeZero q] [NeZero D] (hP : 0 < P) (sym_implies : 0 < Ω) {a : ZMod q} {b : ZMod D}
    (h : good_function_structure_probabilistic_independence_bounds P Ω a b) :
    encode_triple_forward P Ω (a, div_nat_map P Ω a b) = (((zmod_adjust_by_b P a b).val : ZMod P), (zmod_adjust_by_b P a b).val / Ω, zmod_corrected_residual P Ω a b) ∧
      decode_triple_to_pair P Ω (((zmod_adjust_by_b P a b).val : ZMod P), (zmod_adjust_by_b P a b).val / Ω, zmod_corrected_residual P Ω a b) = (a, div_nat_map P Ω a b) := by
  obtain ⟨ha, hb, hd, hc⟩ := h
  have hb' : a.val % Ω / P ≤ b.val := hb
  have hx : (zmod_adjust_by_b P a b).val = a.val - P * b.val := by
    have h1 : zmod_adjust_by_b P a b = ((a.val - P * b.val : ℕ) : ZMod q) := by
      unfold zmod_adjust_by_b
      rw [Nat.cast_sub ha, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a))]
  have specialization_transfer_preservation_polynomial_evaluation_and_n : (zmod_residual_component P Ω a b).val = b.val - a.val % Ω / P := by
    have h1 : zmod_residual_component P Ω a b = ((b.val - a.val % Ω / P : ℕ) : ZMod D) := by
      unfold zmod_residual_component zmod_quotient_component
      rw [Nat.cast_sub hb', ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt b))]
  have hs : zmod_quotient_component P Ω (zmod_adjust_by_b P a b) = (a.val - P * b.val) % Ω / P := by
    unfold zmod_quotient_component
    rw [hx]
  have hny : (zmod_corrected_residual P Ω a b).val = b.val + (a.val - P * b.val) % Ω / P := by
    have hc' : b.val + (a.val - P * b.val) % Ω / P < D := by rw [← hs]; exact hc
    have h1 : zmod_corrected_residual P Ω a b = ((b.val + (a.val - P * b.val) % Ω / P : ℕ) : ZMod D) := by
      unfold zmod_corrected_residual
      rw [hs, Nat.cast_add, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hc']
  have hcell : div_nat_map P Ω a b = P * (b.val - a.val % Ω / P) / Ω := by
    unfold div_nat_map
    rw [specialization_transfer_preservation_polynomial_evaluation_and_n]
  have hd' : P ≤ P * (b.val - a.val % Ω / P) % Ω := by rw [← specialization_transfer_preservation_polynomial_evaluation_and_n]; exact hd
  obtain ⟨hV, hCA⟩ := nat_div_sub_mul_omega P Ω hP sym_implies ha hb' hd'
  rw [hcell]
  rw [hx]
  generalize hxv : a.val - P * b.val = a2_2 at hV hny hs
  have ackermann_lower_bound_7 : a.val = a2_2 + P * b.val := by omega
  have residue_ring_homomorphism := Nat.div_add_mod a2_2 Ω
  have finite_cover_by_lifts := Nat.div_add_mod (a2_2 % Ω) P
  have floor_interval_norm_bounds : a2_2 % Ω % P < P := Nat.mod_lt _ hP
  generalize hC : P * (b.val - a.val % Ω / P) / Ω = C at hV hCA
  refine ⟨?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show ((a.val : ℕ) : ZMod P) = ((a2_2 : ℕ) : ZMod P)
      rw [ackermann_lower_bound_7, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    · show a.val / Ω - 1 - C = a2_2 / Ω
      exact hV.symm
    · show (((a.val - (a.val / Ω - 1 - C) * Ω) / P : ℕ) : ZMod D) = zmod_corrected_residual P Ω a b
      have zmod_prod_equiv_second_shift_inv : a.val - a2_2 / Ω * Ω = a2_2 % Ω % P + P * (a2_2 % Ω / P + b.val) := by
        have hmul : P * (a2_2 % Ω / P + b.val) = P * (a2_2 % Ω / P) + P * b.val := Nat.mul_add _ _ _
        have hcomm : a2_2 / Ω * Ω = Ω * (a2_2 / Ω) := Nat.mul_comm _ _
        omega
      rw [← hV, zmod_prod_equiv_second_shift_inv, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt floor_interval_norm_bounds, Nat.zero_add]
      unfold zmod_corrected_residual
      rw [hs, Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
  · have hsub : a2_2 - a2_2 / Ω * Ω = a2_2 % Ω := by
      have hcomm : a2_2 / Ω * Ω = Ω * (a2_2 / Ω) := Nat.mul_comm _ _
      omega
    have hle : a2_2 / Ω * Ω ≤ a2_2 := Nat.div_mul_le_self a2_2 Ω
    have hw : (((a2_2 : ℕ) : ZMod P) - ((a2_2 / Ω * Ω : ℕ) : ZMod P)).val = a2_2 % Ω % P := by
      rw [← Nat.cast_sub hle, hsub, ZMod.val_natCast]
    have h_rk_apply : conjugate_sandwich_eq_id P Ω (((a2_2 : ℕ) : ZMod P), a2_2 / Ω, zmod_corrected_residual P Ω a b) = a.val := by
      unfold conjugate_sandwich_eq_id
      simp only
      rw [hw, hny]
      have hmul : P * (b.val + a2_2 % Ω / P) = P * b.val + P * (a2_2 % Ω / P) := Nat.mul_add _ _ _
      have hcomm : a2_2 / Ω * Ω = Ω * (a2_2 / Ω) := Nat.mul_comm _ _
      omega
    unfold decode_triple_to_pair
    rw [h_rk_apply, ZMod.natCast_zmod_val]
    refine Prod.ext rfl ?_
    show a.val / Ω - 1 - a2_2 / Ω = C
    omega

theorem outer_measure_monotone_zmod_encode_decode {A B : saturation_set → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact measureReal_mono (fun ω hω => h ω hω)

theorem outer_measure_subadditive_zmod_encode_decode (A B : saturation_set → Prop) : probability_x (fun ω => A ω ∨ B ω) ≤ probability_x A + probability_x B := by
  unfold probability_x
  rw [Set.setOf_or]
  exact measureReal_union_le _ _

theorem outer_measure_fintype_bound {Γ : Type} [Fintype Γ] {E : saturation_set → Γ} (hE : proper_analytic_action_data E) (p : Γ → Prop) (N : ℕ)
    (h : ∀ [DecidablePred p], (Finset.univ.filter p).card ≤ N) :
    probability_x (fun ω => p (E ω)) ≤ (N : ℝ) / Fintype.card Γ := by
  classical
  rw [independent_family_measure.probability_of_preimage hE p]
  unfold holomorphic_function.probability_x
  gcongr
  exact_mod_cast (@h _)

end zmod_encode_decode
end additive_combinatorics_sieve

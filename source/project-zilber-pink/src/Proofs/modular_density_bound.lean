module
public import Proofs.automorphism_vector_independence
public import Proofs.field_encoding_injectivity
public import Proofs.pairwise_independence_sum
public import Proofs.uniform_zmod_outer_measure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.modular_density_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field

theorem density_bound_mod_q {q : ℕ} [NeZero q] {X : saturation_set → ZMod q} (hX : proper_analytic_action_data X) {s : saturation_set → ℤ} {a : ℝ} (ha : 0 ≤ a)
    {Q : ℕ} (hQ : 0 < Q) (hs : ∀ o, (|s o| : ℝ) ≤ a) :
    probability_x (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((q / Q * Q : ℕ) : ℤ))) ≤
      (2 * a + Q) / q := by
  classical
  set M := q / Q * Q
  set c := ⌈a⌉₊
  set f := ⌊a⌋₊
  have hfl : ((f : ℕ) : ℤ) = ⌊a⌋ := Int.natCast_floor_eq_floor ha
  have hsub : ∀ o, ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < (M : ℤ)) →
      (X o).val < c ∨ M ≤ (X o).val + f := by
    intro o h
    have hso := hs o
    have h1 : (s o : ℝ) ≤ a := le_trans (le_abs_self _) hso
    have h2 : -(s o : ℝ) ≤ a := le_trans (neg_le_abs _) hso
    by_cases h0 : 0 ≤ ((X o).val : ℤ) + s o
    · right
      have hlt : ¬ (((X o).val : ℤ) + s o < (M : ℤ)) := fun hh => h ⟨h0, hh⟩
      have approximation_bound_transfer : s o ≤ ⌊a⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
      rw [← hfl] at approximation_bound_transfer
      omega
    · left
      have hneg : (((X o).val : ℤ) : ℝ) + (s o : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge h0)
      have hx : ((X o).val : ℝ) < a := by push_cast at hneg; linarith
      exact Nat.lt_ceil.mpr hx
  have hA : probability_x (fun o => (X o).val < c) ≤ (c : ℝ) / q := by
    rw [additive_combinatorics_sieve.uniform_zmod_outer_measure.uniform_zmod_outer_measure_2 hX (· < c)]
    gcongr
    calc ((Finset.range q).filter (· < c)).card ≤ (Finset.range c).card :=
          Finset.card_le_card (fun v boolean_component_weight => by simp only [Finset.mem_filter] at boolean_component_weight; simpa using boolean_component_weight.2)
      _ = c := by simp
  have hB : probability_x (fun o => M ≤ (X o).val + f) ≤ ((q - (M - f) : ℕ) : ℝ) / q := by
    rw [additive_combinatorics_sieve.uniform_zmod_outer_measure.uniform_zmod_outer_measure_2 hX (fun v => M ≤ v + f)]
    gcongr
    calc ((Finset.range q).filter (fun v => M ≤ v + f)).card ≤ (Finset.Ico (M - f) q).card :=
          Finset.card_le_card (fun v boolean_component_weight => by
            simp only [Finset.mem_filter, Finset.mem_range] at boolean_component_weight
            simp only [Finset.mem_Ico]
            omega)
      _ = q - (M - f) := by simp
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have infimum_related_value : q % Q + M = q := Nat.mod_add_div' q Q
  have hmodlt : q % Q < Q := Nat.mod_lt q hQ
  have h_factorization_13 : ((q - (M - f) : ℕ) : ℝ) ≤ (Q : ℝ) - 1 + f := by
    have : q - (M - f) ≤ Q - 1 + f := by omega
    calc ((q - (M - f) : ℕ) : ℝ) ≤ ((Q - 1 + f : ℕ) : ℝ) := by exact_mod_cast this
      _ = (Q : ℝ) - 1 + f := by
          rw [Nat.cast_add, Nat.cast_sub (by omega)]
          simp
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : (c : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have bilinear_form_add_left_pointwise_product_bilinear_shift : (f : ℝ) ≤ a := Nat.floor_le ha
  calc probability_x (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((M : ℕ) : ℤ)))
      ≤ probability_x (fun o => (X o).val < c ∨ M ≤ (X o).val + f) := by
        unfold probability_x
        exact measureReal_mono (fun o ho => hsub o ho)
    _ ≤ probability_x (fun o => (X o).val < c) + probability_x (fun o => M ≤ (X o).val + f) := by
        unfold probability_x
        rw [Set.setOf_or]
        exact measureReal_union_le _ _
    _ ≤ (c : ℝ) / q + ((q - (M - f) : ℕ) : ℝ) / q := add_le_add hA hB
    _ ≤ (2 * a + Q) / q := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hq.le

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}

theorem joint_density_bound (T : w.bounded_ideal_data ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {Q : ℕ} (hQ : 0 < Q) (hQq : Q ≤ Y * N') {t : ℝ} {u u' : 𝓞 L}
    (hb : ∀ o j, (|(w.ext_galois_basis β).repr (u * T.local_index_type β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N') ∧
      (|(w.ext_galois_basis β).repr (u' * T.local_index_type β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N')) :
    probability_x (fun o => ¬ ∀ j, (0 ≤ (w.ext_galois_basis β).repr (T.shifted_family β N' (false, u) o) j ∧
                   (w.ext_galois_basis β).repr (T.shifted_family β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
      (0 ≤ (w.ext_galois_basis β).repr (T.shifted_family β N' (true, u') o) j ∧
        (w.ext_galois_basis β).repr (T.shifted_family β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
      2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
  classical
  have h_dot_product_pos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have h_pos_n : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hq : (0 : ℝ) < (Y : ℝ) * N' := mul_pos h_dot_product_pos h_pos_n
  rcases lt_or_ge t 0 with ht | ht
  · by_cases hD : IsEmpty w.D
    · have h0 : probability_x (fun o => ¬ ∀ j, (0 ≤ (w.ext_galois_basis β).repr (T.shifted_family β N' (false, u) o) j ∧
          (w.ext_galois_basis β).repr (T.shifted_family β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
          (0 ≤ (w.ext_galois_basis β).repr (T.shifted_family β N' (true, u') o) j ∧
          (w.ext_galois_basis β).repr (T.shifted_family β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) = 0 := by
        unfold probability_x
        simp [IsEmpty.forall_iff]
      rw [h0, Fintype.card_eq_zero]
      simp
    · exfalso
      obtain ⟨j⟩ := not_isEmpty_iff.mp hD
      obtain ⟨o⟩ := nonempty_of_isProbabilityMeasure (e7_structure)
      have h1 := (hb o j).1
      have h2 : t * ((Y : ℝ) * N') < 0 := mul_neg_of_neg_of_pos ht hq
      linarith [abs_nonneg ((((w.ext_galois_basis β).repr (u * T.local_index_type β N' o) j : ℤ)) : ℝ)]
  · set a := t * ((Y : ℝ) * N') with a_norm_sq
    have ha : 0 ≤ a := mul_nonneg ht hq.le
    have h_repr_shifted : ∀ o j, (w.ext_galois_basis β).repr (T.shifted_family β N' (false, u) o) j =
        ((T.crt_index_first β N' o j).val : ℤ) + (w.ext_galois_basis β).repr (u * T.local_index_type β N' o) j := by
      intro o j
      change (w.ext_galois_basis β).repr (inv_apply_2 (w.ext_galois_basis β) (T.crt_index_first β N' o) + u * T.local_index_type β N' o) j = _
      rw [map_add, Finsupp.add_apply, repr_component_eq_val]
    have h_repr_eq : ∀ o j, (w.ext_galois_basis β).repr (T.shifted_family β N' (true, u') o) j =
        ((T.crt_index_second β N' o j).val : ℤ) + (w.ext_galois_basis β).repr (u' * T.local_index_type β N' o) j := by
      intro o j
      change (w.ext_galois_basis β).repr (inv_apply_2 (w.ext_galois_basis β) (T.crt_index_second β N' o) + u' * T.local_index_type β N' o) j = _
      rw [map_add, Finsupp.add_apply, repr_component_eq_val]
    have hcast : (((Y * N' : ℕ) : ℝ)) = (Y : ℝ) * N' := by push_cast; ring
    have ideal_sheaf_trivial : ∀ j, probability_x (fun o => ¬ (0 ≤ (w.ext_galois_basis β).repr (T.shifted_family β N' (false, u) o) j ∧
        (w.ext_galois_basis β).repr (T.shifted_family β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
        (2 * a + Q) / ((Y : ℝ) * N') := by
      intro j
      simp only [h_repr_shifted]
      have hX : proper_analytic_action_data (fun o => T.crt_index_first β N' o j) :=
        additive_combinatorics_sieve.fiberwise_independent (E := fun j o => T.crt_index_first β N' o j) (T.v_beta_N_prime_is_nonzero β hY hN) j
      have := density_bound_mod_q (q := Y * N') hX (s := fun o => (w.ext_galois_basis β).repr (u * T.local_index_type β N' o) j) ha hQ
        (fun o => (hb o j).1)
      rwa [hcast] at this
    have h_neg_poly_bound : ∀ j, probability_x (fun o => ¬ (0 ≤ (w.ext_galois_basis β).repr (T.shifted_family β N' (true, u') o) j ∧
        (w.ext_galois_basis β).repr (T.shifted_family β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
        (2 * a + Q) / ((Y : ℝ) * N') := by
      intro j
      simp only [h_repr_eq]
      have hX : proper_analytic_action_data (fun o => T.crt_index_second β N' o j) :=
        additive_combinatorics_sieve.fiberwise_independent (E := fun j o => T.crt_index_second β N' o j) (T.v_beta_N_prime_alt_is_nonzero β hY hN) j
      have := density_bound_mod_q (q := Y * N') hX (s := fun o => (w.ext_galois_basis β).repr (u' * T.local_index_type β N' o) j) ha hQ
        (fun o => (hb o j).2)
      rwa [hcast] at this
    calc _ ≤ probability_x (fun o => ∃ j ∈ (Finset.univ : Finset w.D),
          (¬ (0 ≤ (w.ext_galois_basis β).repr (T.shifted_family β N' (false, u) o) j ∧
            (w.ext_galois_basis β).repr (T.shifted_family β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ∨
          (¬ (0 ≤ (w.ext_galois_basis β).repr (T.shifted_family β N' (true, u') o) j ∧
            (w.ext_galois_basis β).repr (T.shifted_family β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ)))) := by
          unfold probability_x
          refine measureReal_mono (fun o ho => ?_)
          obtain ⟨j, hj⟩ := not_forall.mp ho
          exact ⟨j, Finset.mem_univ _, not_and_or.mp hj⟩
      _ ≤ ∑ j ∈ (Finset.univ : Finset w.D), probability_x (fun o =>
          (¬ (0 ≤ (w.ext_galois_basis β).repr (T.shifted_family β N' (false, u) o) j ∧
            (w.ext_galois_basis β).repr (T.shifted_family β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ∨
          (¬ (0 ≤ (w.ext_galois_basis β).repr (T.shifted_family β N' (true, u') o) j ∧
            (w.ext_galois_basis β).repr (T.shifted_family β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ)))) := by
          unfold probability_x
          refine (measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
          obtain ⟨j, hj, hB⟩ := ho
          exact Set.mem_biUnion hj hB
      _ ≤ ∑ _j ∈ (Finset.univ : Finset w.D), 2 * ((2 * a + Q) / ((Y : ℝ) * N')) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have neg_low_s : ∀ A B : saturation_set → Prop, probability_x (fun o => A o ∨ B o) ≤ probability_x A + probability_x B := by
            intro A B
            unfold probability_x
            rw [Set.setOf_or]
            exact measureReal_union_le _ _
          refine (neg_low_s _ _).trans ?_
          linarith [ideal_sheaf_trivial j, h_neg_poly_bound j]
      _ = 2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, a_norm_sq]
          field_simp

end additive_combinatorics_sieve.Field.field_galois_approximation.modular_density_bounds

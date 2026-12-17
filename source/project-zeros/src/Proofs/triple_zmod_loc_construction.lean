module
public import Proofs.bounded_ideal_field_sieve
import Proofs.projection_contraction_props
import Proofs.modular_eval_independence
import Proofs.coordinate_dependence_reindex

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field

namespace triple_zmod_loc_construction

theorem injective_across_levels {a b l l' : ℕ} (h : l ≠ l') : index_split a l ≠ index_split b l' := by
  intro e
  have := congrArg Prod.snd e
  simp [index_split] at this
  exact h this

def partial_unit_update (Y M : ℕ) : product_finite_type → ZMod Y × ZMod M × ZMod M := shifted_pair (crt_push_filter Y 0) (shifted_pair (crt_push_filter M 1) (crt_push_filter M 2))

theorem triple_zmod_is_loc (Y M : ℕ) : Loc (partial_unit_update Y M) :=
  Loc.shifted_pair ⟨_, modular_update_probability.depends_on_singleton_modular_update_probability_3 Y 0⟩ (Loc.shifted_pair ⟨_, modular_update_probability.depends_on_singleton_modular_update_probability_3 M 1⟩ ⟨_, modular_update_probability.depends_on_singleton_modular_update_probability_3 M 2⟩)

theorem scaled_count_lower_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) {Y N' : ℕ}
    (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.scaled_count Y N' := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card w.D = k + 1 := ⟨Fintype.card w.D - 1, by have := w.card_D_pos; omega⟩
  unfold main_construction_data_additive_combinatorics_sieve.scaled_count
  rw [hk, pow_succ, mul_comm ((Y * N') ^ k) (Y * N'), mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < Y)]
  have : 1 ≤ (Y * N') ^ k := Nat.one_le_pow _ _ (by positivity)
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}

theorem U_satisfies_loc_condition (T : w.bounded_ideal_data ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    measurable_wrt (T.U β N') (partial_unit_update Y (w.scaled_count Y N')) := by
  intro o o' h
  have h0 : crt_push_filter Y 0 o = crt_push_filter Y 0 o' := congrArg Prod.fst h
  have h1 : crt_push_filter (w.scaled_count Y N') 1 o = crt_push_filter (w.scaled_count Y N') 1 o' := congrArg (fun x => x.2.1) h
  simp only [main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.U, main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.crt_index_first, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h0, h1]

theorem U_prime_satisfies_loc_condition (T : w.bounded_ideal_data ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    measurable_wrt (T.U' β N') (partial_unit_update Y (w.scaled_count Y N')) := by
  intro o o' h
  have h0 : crt_push_filter Y 0 o = crt_push_filter Y 0 o' := congrArg Prod.fst h
  have h2 : crt_push_filter (w.scaled_count Y N') 2 o = crt_push_filter (w.scaled_count Y N') 2 o' := congrArg (fun x => x.2.2) h
  simp only [main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.U', main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.crt_index_second, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h0, h2]

theorem satisfies_loc_condition (T : w.bounded_ideal_data ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) :
    measurable_wrt (T.log2_T_plus_one β N' l) (partial_unit_update Y (w.scaled_count Y N')) := by
  intro o o' h
  have hU := U_satisfies_loc_condition T β N' o o' h
  have hU' := U_prime_satisfies_loc_condition T β N' o o' h
  have h_aeval_eq_y : T.divisibility_witness β N' o = T.divisibility_witness β N' o' := by
    unfold main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.divisibility_witness
    rw [hU, hU']
  simp only [main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.log2_T_plus_one, main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.shifted_family, hU, hU', h_aeval_eq_y]

end triple_zmod_loc_construction

end additive_combinatorics_sieve.Field.field_galois_approximation

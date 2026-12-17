module
public import Proofs.bounded_ideal_sieve
import Proofs.projection_module_properties
import Proofs.modular_eval_independence
import Proofs.coordinate_dependence_reindex

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field

namespace triple_zmod_loc_construction

theorem injective_across_levels {a b l l' : ℕ} (h : l ≠ l') : trace_JAJA a l ≠ trace_JAJA b l' := by
  intro e
  have := congrArg Prod.snd e
  simp [trace_JAJA] at this
  exact h this

def three_way_shifted_sum (Y M : ℕ) : saturation_set → ZMod Y × ZMod M × ZMod M := pair_height_add (submodule_finite_support_basis Y 0) (pair_height_add (submodule_finite_support_basis M 1) (submodule_finite_support_basis M 2))

theorem triple_zmod_is_loc (Y M : ℕ) : Loc (three_way_shifted_sum Y M) :=
  Loc.pair_height_add ⟨_, modular_update_probability.depends_on_singleton_modular_update_probability_3 Y 0⟩ (Loc.pair_height_add ⟨_, modular_update_probability.depends_on_singleton_modular_update_probability_3 M 1⟩ ⟨_, modular_update_probability.depends_on_singleton_modular_update_probability_3 M 2⟩)

theorem scaled_count_lower_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) {Y N' : ℕ}
    (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.scaled_count Y N' := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card w.D = k + 1 := ⟨Fintype.card w.D - 1, by have := w.card_D_pos; omega⟩
  unfold main_construction_data_additive_combinatorics_sieve.scaled_count
  rw [hk, pow_succ, mul_comm ((Y * N') ^ k) (Y * N'), mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < Y)]
  have : 1 ≤ (Y * N') ^ k := Nat.one_le_pow _ _ (by positivity)
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}

theorem U_satisfies_loc_condition (T : w.bounded_ideal_data ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    measurable_wrt (T.U β N') (three_way_shifted_sum Y (w.scaled_count Y N')) := by
  intro o o' h
  have h0 : submodule_finite_support_basis Y 0 o = submodule_finite_support_basis Y 0 o' := congrArg Prod.fst h
  have h1 : submodule_finite_support_basis (w.scaled_count Y N') 1 o = submodule_finite_support_basis (w.scaled_count Y N') 1 o' := congrArg (fun x => x.2.1) h
  simp only [main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.U, main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.crt_index_first, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h0, h1]

theorem U_prime_satisfies_loc_condition (T : w.bounded_ideal_data ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    measurable_wrt (T.U' β N') (three_way_shifted_sum Y (w.scaled_count Y N')) := by
  intro o o' h
  have h0 : submodule_finite_support_basis Y 0 o = submodule_finite_support_basis Y 0 o' := congrArg Prod.fst h
  have h2 : submodule_finite_support_basis (w.scaled_count Y N') 2 o = submodule_finite_support_basis (w.scaled_count Y N') 2 o' := congrArg (fun x => x.2.2) h
  simp only [main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.U', main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.crt_index_second, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h0, h2]

theorem satisfies_loc_condition (T : w.bounded_ideal_data ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) :
    measurable_wrt (T.OpSubgroupStructure β N' l) (three_way_shifted_sum Y (w.scaled_count Y N')) := by
  intro o o' h
  have hU := U_satisfies_loc_condition T β N' o o' h
  have hU' := U_prime_satisfies_loc_condition T β N' o o' h
  have h_aeval_eq_y : T.local_index_type β N' o = T.local_index_type β N' o' := by
    unfold main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.local_index_type
    rw [hU, hU']
  simp only [main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.OpSubgroupStructure, main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.shifted_family, hU, hU', h_aeval_eq_y]

end triple_zmod_loc_construction

end additive_combinatorics_sieve.Field.field_galois_approximation

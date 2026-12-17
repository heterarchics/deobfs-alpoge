module
public import Proofs.automorphism_vector_independence
public import Proofs.house_bound_representation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.shifted_family_ideal_membership
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}

theorem difference_in_ideal_shifted_family_ideal_membership (T : w.bounded_ideal_data ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : saturation_set) :
    T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
  ((T.exists_crt_equiv β N').choose_spec (submodule_finite_support_basis Y 0 o) (submodule_finite_support_basis Y 0 o) (submodule_finite_support_basis (w.scaled_count Y N') 2 o)
    (submodule_finite_support_basis (w.scaled_count Y N') 1 o)).mpr rfl

theorem h_times_difference_identity (T : w.bounded_ideal_data ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : saturation_set) :
    T.H * T.local_index_type β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hd := T.dvd _ (difference_in_ideal_shifted_family_ideal_membership T β (N' := N') o)
  rw [show T.local_index_type β N' o = hd.choose from dif_pos hd]
  exact hd.choose_spec.symm

theorem evaluation_coincidence_implies_index_coincidence (T : w.bounded_ideal_data ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {P : Nat.Primes} (hP : P ∈ ω.S) (u : 𝓞 L) {o o' : saturation_set}
    (h₁ : T.shifted_family β N' (false, u) o = T.shifted_family β N' (false, u) o')
    (h₂ : T.shifted_family β N' (true, u + T.u P) o = T.shifted_family β N' (true, u + T.u P) o') :
    coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N') o = coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N') o' := by
  change T.U β N' o + u * T.local_index_type β N' o = T.U β N' o' + u * T.local_index_type β N' o' at h₁
  change T.U' β N' o + (u + T.u P) * T.local_index_type β N' o = T.U' β N' o' + (u + T.u P) * T.local_index_type β N' o' at h₂
  have hH : T.H ≠ 0 := fun h => T.unit P hP (by rw [h, map_zero])
  have hπ : T.H + (T.m₀ : 𝓞 L) * T.u P ≠ 0 := fun h => T.bezout_trivial_for_radical P hP (by rw [h, map_zero])
  have e₁ := h_times_difference_identity T β (N' := N') o
  have e₂ := h_times_difference_identity T β (N' := N') o'
  have key : (T.H + (T.m₀ : 𝓞 L) * T.u P) *
      ((T.U' β N' o - T.U β N' o) - (T.U' β N' o' - T.U β N' o')) = 0 := by
    linear_combination T.H * (h₂ - h₁) - T.u P * e₁ + T.u P * e₂
  have hD : T.U' β N' o - T.U β N' o = T.U' β N' o' - T.U β N' o' :=
    sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hπ)
  have hy : T.local_index_type β N' o = T.local_index_type β N' o' := mul_left_cancel₀ hH (by rw [e₁, e₂, hD])
  have ha : T.U β N' o = T.U β N' o' := by
    rw [hy] at h₁
    exact add_right_cancel h₁
  have hb : T.U' β N' o = T.U' β N' o' := by linear_combination hD + ha
  have hU : T.crt_index_first β N' o = T.crt_index_first β N' o' := w.repr_map_injective β ha
  have hU' : T.crt_index_second β N' o = T.crt_index_second β N' o' := w.repr_map_injective β hb
  exact T.depends_on_implies_membership β hY hN o o' (by rw [pair_height_add, hU, hU'])

end additive_combinatorics_sieve.Field.field_galois_approximation.shifted_family_ideal_membership

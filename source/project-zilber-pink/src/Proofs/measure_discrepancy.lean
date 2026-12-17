module

public import Proofs.measure_union_bound
public import Proofs.field_encoding_injectivity
public import Proofs.modular_measure_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.measure_discrepancy_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field product_modulus_lift_construction

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem event_probability_union_subadditivity (P Q : saturation_set → Prop) : probability_x (fun ω => P ω ∨ Q ω) ≤ probability_x P + probability_x Q := by
  have h := union_bound_probability (fun (i : Bool) ω => if i then P ω else Q ω)
  have e : (fun ω => ∃ i : Bool, (if i then P ω else Q ω)) = fun ω => P ω ∨ Q ω := by
    funext ω
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      cases i
      · exact Or.inr (by simpa using hi)
      · exact Or.inl (by simpa using hi)
    · rintro (h | h)
      · exact ⟨true, by simpa using h⟩
      · exact ⟨false, by simpa using h⟩
  rw [e] at h
  simpa [Fintype.sum_bool, add_comm] using h

theorem column_preserves_property_measure_discrepancy_bounds {n : ℕ} [NeZero n] {E : saturation_set → uniform_ball D n} (hE : proper_analytic_action_data E) (j : D) :
    proper_analytic_action_data (fun ω => E ω j) :=
  proper_analytic_action_data.comp hE (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : D => ZMod n) j) fun z => ⟨fun _ => z, rfl⟩)

theorem zmod_val_arithmetic_identity (b : Module.Basis D ℤ O) {q exponent_bound : ℕ} [NeZero q] [NeZero exponent_bound] {z : ZMod q}
    {u : ZMod exponent_bound} {s : ℤ} {B : ℕ} (hs : s.natAbs ≤ B) (h1 : B ≤ u.val) (h2 : u.val + B < exponent_bound)
    (h3 : z.val + exponent_bound < q) :
    ((z + ((u.val : ℤ) : ZMod q) - (s : ZMod q)).val : ℤ) = (z.val : ℤ) + ((u - (s : ZMod exponent_bound)).val : ℤ) := by
  have hs1 : -(B : ℤ) ≤ s := by omega
  have pfaffian_as_determinant_of_submatrix : s ≤ (B : ℤ) := by omega
  have S_maps_basis_into_U : u - (s : ZMod exponent_bound) = (((u.val : ℤ) - s : ℤ) : ZMod exponent_bound) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have teichmuller_lift_zero_teichmuller_lift_aggregation : z + ((u.val : ℤ) : ZMod q) - (s : ZMod q) = (((z.val : ℤ) + ((u.val : ℤ) - s) : ℤ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have tail_in_u : ((exponent_bound : ℕ) : ℤ) > 0 := by exact_mod_cast NeZero.pos exponent_bound
  rw [S_maps_basis_into_U, teichmuller_lift_zero_teichmuller_lift_aggregation, ZMod.val_intCast, ZMod.val_intCast]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]

theorem measure_bound_for_coordinate_mismatch (b : Module.Basis D ℤ O) {q exponent_bound : ℕ} [NeZero q] [NeZero exponent_bound]
    {Z X : saturation_set → uniform_ball D q} {U : saturation_set → uniform_ball D exponent_bound} {t : saturation_set → O} (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z) (hU : proper_analytic_action_data U)
    (hX : ∀ ω, X ω = Z ω + basis_repr_to_zmod b q (inv_apply_2 b (U ω)) - basis_repr_to_zmod b q (t ω)) {B : ℕ}
    (hB : ∀ ω, basis_repr_max_nat_abs b (t ω) ≤ B) :
    probability_x (fun ω => inv_apply_2 b (X ω) ≠ inv_apply_2 b (Z ω) + inv_apply_2 b (U ω - basis_repr_to_zmod b exponent_bound (t ω))) ≤
      (Fintype.card D : ℝ) * (2 * (B : ℝ) / exponent_bound + (exponent_bound : ℝ) / q) := by
  classical
  set A : D → saturation_set → Prop := fun j ω =>
    (U ω j).val < B ∨ (exponent_bound ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + exponent_bound) with hA
  have hsub : ∀ ω, inv_apply_2 b (X ω) ≠ inv_apply_2 b (Z ω) + inv_apply_2 b (U ω - basis_repr_to_zmod b exponent_bound (t ω)) → ∃ j, A j ω := by
    intro ω ht_result
    by_contra hc
    push_neg at hc
    apply ht_result
    apply b.repr.injective
    ext j
    obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ : B ≤ (U ω j).val ∧ (U ω j).val + B < exponent_bound ∧ (Z ω j).val + exponent_bound < q := by
      have := hc j
      simp only [hA, not_or, not_lt, not_le] at this
      exact ⟨this.1, this.2.1, this.2.2⟩
    have hs : (b.repr (t ω) j).natAbs ≤ B :=
      le_trans (Finset.le_sup (f := fun j => (b.repr (t ω) j).natAbs) (Finset.mem_univ j)) (hB ω)
    rw [map_add, Finsupp.add_apply, repr_component_eq_val b, repr_component_eq_val b, repr_component_eq_val b, hX ω]
    have key := zmod_val_arithmetic_identity b (z := Z ω j) hs g1 g2 eta2_over_eta3_cubed
    simpa [basis_repr_to_zmod, repr_component_eq_val b, Pi.sub_apply, Pi.add_apply] using key
  have hypothesis_name : ∀ j, probability_x (A j) ≤ 2 * (B : ℝ) / exponent_bound + (exponent_bound : ℝ) / q := by
    intro j
    have a1 := additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.measure_small_value_bound (column_preserves_property_measure_discrepancy_bounds hU j) B
    have a2 := additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.measure_large_value_bound (column_preserves_property_measure_discrepancy_bounds hU j) B
    have a3 := additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.measure_large_value_bound (column_preserves_property_measure_discrepancy_bounds one_point_weighted_sum_probabilistic_independence_bounds j) exponent_bound
    have one_le_I_one := event_probability_union_subadditivity (fun ω => (U ω j).val < B) (fun ω => exponent_bound ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + exponent_bound)
    have one_le_two_pow_nat := event_probability_union_subadditivity (fun ω => exponent_bound ≤ (U ω j).val + B) (fun ω => q ≤ (Z ω j).val + exponent_bound)
    have e : (2 * (B : ℝ) / exponent_bound) = (B : ℝ) / exponent_bound + (B : ℝ) / exponent_bound := by ring
    rw [e]
    exact one_le_I_one.trans (by linarith)
  calc probability_x (fun ω => inv_apply_2 b (X ω) ≠ inv_apply_2 b (Z ω) + inv_apply_2 b (U ω - basis_repr_to_zmod b exponent_bound (t ω)))
      ≤ probability_x (fun ω => ∃ j, A j ω) := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 hsub
    _ ≤ ∑ j, probability_x (A j) := union_bound_probability A
    _ ≤ ∑ _j : D, (2 * (B : ℝ) / exponent_bound + (exponent_bound : ℝ) / q) := Finset.sum_le_sum fun j _ => hypothesis_name j
    _ = (Fintype.card D : ℝ) * (2 * (B : ℝ) / exponent_bound + (exponent_bound : ℝ) / q) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end additive_combinatorics_sieve.Field.measure_discrepancy_bounds

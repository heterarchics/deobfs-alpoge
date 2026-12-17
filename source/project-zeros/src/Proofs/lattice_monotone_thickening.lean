module
public import Proofs.twisted_subspace_growth
import Proofs.submodule_relation_lattice

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant

variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι]

theorem rel_monotone_in_second_arg {R B B' : T.Sub ι} (hR : R ∈ T.C ι) (hB : B ∈ T.C ι) (hB' : B' ∈ T.C ι)
    (h_lin_form_bound : B ≤ B') (hfin : T.rel (R ⊓ B') B ≠ ⊤) {s : ℝ} (hs : 0 ≤ s) :
    T.rel (R ⊓ B') (T.power_2 s B') ≤ T.rel (R ⊓ B) (T.power_2 s B) := by
  have h_subalgebra_le : R ⊓ B ∈ T.C ι := (T.C ι).inf_mem hR hB
  have h_adjunction_bound : R ⊓ B' ∈ T.C ι := (T.C ι).inf_mem hR hB'
  have theta_in_nonunits : T.power_2 s B ≤ B := T.infl_bound_via s hs B hB
  have h_not_in_b : T.power_2 s B' ≤ B' := T.infl_bound_via s hs B' hB'
  have h_closed_ball_prop : T.power_2 s B ≤ T.power_2 s B' := (ring_like_structure_on_relation.strict_mono_iff s hB hB').2 h_lin_form_bound
  have h_matrix_eq : R ≤ T.power_2 (-s) R := by
    have h := ring_like_structure_on_relation.antitone_in_time (S := R) (show -s ≤ 0 by linarith) hR
    rwa [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hR] at h
  have hR' : T.power_2 s (T.power_2 (-s) R) = R := by
    rw [← ring_like_structure_on_relation.add_apply_2 s (-s) hR, add_neg_cancel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hR]
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : R ⊓ T.power_2 s B' = T.power_2 s (T.power_2 (-s) R ⊓ B') := by
    rw [ring_like_structure_on_relation.inf_shift_lift_convexity s (T.power_in_span_2 _ R hR) hB', hR']
  have ceiling_quotient_formula : T.rel (R ⊓ B') (R ⊓ B) = T.rel (R ⊓ B') B := by
    rw [← T.rel_inf_eq_rel (R ⊓ B') B, inf_assoc, inf_eq_right.2 h_lin_form_bound]
  have degree_formula_local_embedding_approximation : T.rel (R ⊓ B) (R ⊓ T.power_2 s B) = T.rel (R ⊓ B) (T.power_2 s B) := by
    rw [← T.rel_inf_eq_rel (R ⊓ B) (T.power_2 s B), inf_assoc, inf_eq_right.2 theta_in_nonunits]
  have unit_shift_lemma : T.rel (R ⊓ B') (R ⊓ T.power_2 s B') = T.rel (R ⊓ B') (T.power_2 s B') := by
    rw [← T.rel_inf_eq_rel (R ⊓ B') (T.power_2 s B'), inf_assoc, inf_eq_right.2 h_not_in_b]
  have pair_four_eq_neg_2 : T.rel (R ⊓ T.power_2 s B') (R ⊓ T.power_2 s B) = T.rel (R ⊓ T.power_2 s B') (T.power_2 s B) := by
    rw [← T.rel_inf_eq_rel (R ⊓ T.power_2 s B') (T.power_2 s B), inf_assoc, inf_eq_right.2 h_closed_ball_prop]
  have pair_five_eq_inv : T.rel (R ⊓ B') B ≤ T.rel (R ⊓ T.power_2 s B') (T.power_2 s B) := by
    rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds, ring_like_structure_on_relation.rel_scaled_by_t s ((T.C ι).inf_mem (T.power_in_span_2 _ R hR) hB') hB]
    exact entropy_decomposition_determinant.ultrafilter_limit_completeness.rel_monotone_left _ (inf_le_inf_right B' h_matrix_eq) B
  have h1 := T.rel_add (A := R ⊓ B') (B := R ⊓ B) (C := R ⊓ T.power_2 s B)
    (inf_le_inf_left R theta_in_nonunits) (inf_le_inf_left R h_lin_form_bound)
  have h2 := T.rel_add (A := R ⊓ B') (B := R ⊓ T.power_2 s B') (C := R ⊓ T.power_2 s B)
    (inf_le_inf_left R h_closed_ball_prop) (inf_le_inf_left R h_not_in_b)
  rw [ceiling_quotient_formula, degree_formula_local_embedding_approximation] at h1
  rw [unit_shift_lemma, pair_four_eq_neg_2] at h2
  have key : T.rel (R ⊓ B') B + T.rel (R ⊓ B') (T.power_2 s B') ≤
      T.rel (R ⊓ B') B + T.rel (R ⊓ B) (T.power_2 s B) := by
    rw [← h1, h2, add_comm]
    gcongr
  exact ENNReal.le_of_add_le_add_left hfin key

end additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms

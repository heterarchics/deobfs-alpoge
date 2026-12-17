module

public import Proofs.witt_ideal_properties
import Proofs.torus_zeta_congruence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
def eqv_scaling (D : ℕ) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × positive_valuation_set p)) : val_preserving_equiv_subgroup (Ω.Sub Unit) :=
  (𝔴.map fun l => X.indicator_nnreal_module_map_teichmuller 0 l.1 D l.2).prod
def nat_poly_bound_growth_bound_predicates (D : ℕ) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × positive_valuation_set p)) : Ω.F := X.eqv_scaling D 𝔴 • X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0))
abbrev _root_.entropy_decomposition_determinant.module_map_teichmuller.indexed_list_type (p m : ℕ) [Fact p.Prime] (ι : Type) :=
  List (localization_at_prime_derivation_existence_localization p m × (ι → positive_valuation_set p))
def _root_.entropy_decomposition_determinant.module_map_teichmuller.indexed_list_type.at (𝔴 : indexed_list_type p m ι) (i : ι) : List (localization_at_prime_derivation_existence_localization p m × positive_valuation_set p) :=
  𝔴.map fun l => (l.1, l.2 i)
def product_at_index_definition (𝔴 : indexed_list_type p m ι) (D : ℕ) (i : ι) : val_preserving_equiv_subgroup (Ω.Sub Unit) := X.eqv_scaling D (𝔴.at i)
def lie_ideal_is_full (𝔴 : indexed_list_type p m ι) (D : ℕ) (i : ι) : Ω.F := X.nat_poly_bound_growth_bound_predicates D (𝔴.at i)
theorem eval_mul_concat (𝔴 w_perm : indexed_list_type p m ι) (D : ℕ) (i : ι) :
    X.product_at_index_definition (𝔴 ++ w_perm) D i = X.product_at_index_definition 𝔴 D i * X.product_at_index_definition w_perm D i := by
  simp [product_at_index_definition, eqv_scaling, indexed_list_type.at]
theorem smul_concat (𝔴 w_perm : indexed_list_type p m ι) (D : ℕ) (i : ι) :
    X.lie_ideal_is_full (𝔴 ++ w_perm) D i = X.product_at_index_definition 𝔴 D i • X.lie_ideal_is_full w_perm D i := by
  simp [lie_ideal_is_full, nat_poly_bound_growth_bound_predicates, product_at_index_definition, eqv_scaling, indexed_list_type.at, mul_smul]
theorem additive_char_empty_list_eval (D : ℕ) (i : ι) : X.lie_ideal_is_full ([] : indexed_list_type p m ι) D i = X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0)) := by
  simp [lie_ideal_is_full, nat_poly_bound_growth_bound_predicates, eqv_scaling, indexed_list_type.at]

def _root_.entropy_decomposition_determinant.module_map_teichmuller.lift_nat_to_indexed_list (p m : ℕ) [Fact p.Prime] (𝔞 : List (ℕ × (ι → positive_valuation_set p))) : indexed_list_type p m ι :=
  𝔞.map fun l => (single_finsupp_probabilistic_independence_bounds l.1, l.2)
section
variable {𝔞 h_approx_extension : List (ℕ × (ι → positive_valuation_set p))} (nd : (𝔞.map Prod.fst).Nodup)
  (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0)
include nd h0
open Classical in
theorem eval_expansion_formula_witt_ring_over_predicate : same_charpoly_under_rep p (X.lie_ideal_is_full (lift_nat_to_indexed_list p m 𝔞)) fun D i =>
    units_to_order_iso_sub (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.coordinate_cell l.1).tor p D (Units.mk0 _ h)).prod •
      X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 + (𝔞.map fun l => if l.2 i = 0 then 0 else single_finsupp_probabilistic_independence_bounds l.1).sum)) := by
  change same_charpoly_under_rep p _ (torus_zeta_congruence.rhs X 𝔞)
  induction 𝔞 with
  | nil =>
    refine same_charpoly_under_rep.of_equality fun D i => ?_
    simp [lie_ideal_is_full, nat_poly_bound_growth_bound_predicates, eqv_scaling, lift_nat_to_indexed_list, indexed_list_type.at, torus_zeta_congruence.rhs, torus_zeta_congruence.jet_extension_exists, torus_zeta_congruence.fin_enum_to_poly_ring]
  | cons l 𝔞 ih =>
    obtain ⟨n1, shift_two⟩ := List.nodup_cons.1 nd
    refine (same_charpoly_under_rep.of_equality fun D i => ?_).trans
      (((ih shift_two fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')).smul _).trans
        (torus_zeta_congruence.cons_rhs_recurrence X h0 fun l' hl' e => n1 (e ▸ List.mem_map_of_mem hl')))
    simp [lie_ideal_is_full, nat_poly_bound_growth_bound_predicates, eqv_scaling, lift_nat_to_indexed_list, indexed_list_type.at, mul_smul]
theorem eval_perm_invariant (h : 𝔞.Perm h_approx_extension) : same_charpoly_under_rep p (X.lie_ideal_is_full (lift_nat_to_indexed_list p m 𝔞)) (X.lie_ideal_is_full (lift_nat_to_indexed_list p m h_approx_extension)) :=
  (X.eval_expansion_formula_witt_ring_over_predicate nd h0).trans (.trans (.of_equality fun D i => torus_zeta_congruence.rhs_perm_invariant X h D i)
    (X.eval_expansion_formula_witt_ring_over_predicate ((h.map Prod.fst).nodup_iff.1 nd) fun l hl => h0 l (h.mem_iff.2 hl)).symm)
theorem eval_zero_vanishing : eventually_bounded_family (X.coordinate_cell 0) p (X.lie_ideal_is_full (lift_nat_to_indexed_list p m 𝔞)) :=
  (torus_zeta_congruence.rhs_divisibility_by_zero_poly X h0).eventually_bounded_equiv (X.eval_expansion_formula_witt_ring_over_predicate nd h0).symm
end
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller

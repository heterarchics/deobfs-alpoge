module

public import Proofs.witt_vector_ideal_powers
import Proofs.single_coordinate_congruence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (alg_closure p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
def prod_X_over_list (D : ℕ) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)) : val_preserving_equiv_subgroup (Ω.Sub Unit) := (𝔴.map fun l => X.norm_tuple 0 l.1 D l.2).prod
def power_sum_product_bound (D : ℕ) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)) : Ω.F := X.prod_X_over_list D 𝔴 • X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0))
abbrev _root_.entropy_decomposition_determinant.module_map_teichmuller.indexed_weighted_list_type (p m : ℕ) [Fact p.Prime] (ι : Type) := List (localization_at_prime_derivation_existence_localization p m × (ι → alg_closure p))
def _root_.entropy_decomposition_determinant.module_map_teichmuller.indexed_weighted_list_type.at (𝔴 : indexed_weighted_list_type p m ι) (i : ι) : List (localization_at_prime_derivation_existence_localization p m × alg_closure p) := 𝔴.map fun l => (l.1, l.2 i)
def product_at_index_definition (𝔴 : indexed_weighted_list_type p m ι) (D : ℕ) (i : ι) : val_preserving_equiv_subgroup (Ω.Sub Unit) := X.prod_X_over_list D (𝔴.at i)
def bounded_degree_evaluation_transfer (𝔴 : indexed_weighted_list_type p m ι) (D : ℕ) (i : ι) : Ω.F := X.power_sum_product_bound D (𝔴.at i)
theorem product_append_multiplicative (𝔴 w_perm : indexed_weighted_list_type p m ι) (D : ℕ) (i : ι) : X.product_at_index_definition (𝔴 ++ w_perm) D i = X.product_at_index_definition 𝔴 D i * X.product_at_index_definition w_perm D i := by
  simp [product_at_index_definition, prod_X_over_list, indexed_weighted_list_type.at]
theorem additive_char_append (𝔴 w_perm : indexed_weighted_list_type p m ι) (D : ℕ) (i : ι) : X.bounded_degree_evaluation_transfer (𝔴 ++ w_perm) D i = X.product_at_index_definition 𝔴 D i • X.bounded_degree_evaluation_transfer w_perm D i := by
  rw [bounded_degree_evaluation_transfer, bounded_degree_evaluation_transfer, power_sum_product_bound, power_sum_product_bound, ← mul_smul, ← product_at_index_definition, ← product_at_index_definition, product_append_multiplicative]
theorem additive_char_nilpotent (D : ℕ) (i : ι) : X.bounded_degree_evaluation_transfer ([] : indexed_weighted_list_type p m ι) D i = X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0)) := one_smul _ _

def _root_.entropy_decomposition_determinant.module_map_teichmuller.of_nat_pairs_to_weighted_list (p m : ℕ) [Fact p.Prime] (𝔞 : List (ℕ × (ι → alg_closure p))) : indexed_weighted_list_type p m ι := 𝔞.map fun l => (single_finsupp_probabilistic_independence_bounds l.1, l.2)
section
variable {𝔞 h_approx_extension : List (ℕ × (ι → alg_closure p))} (nd : (𝔞.map Prod.fst).Nodup) (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0)
include nd h0
open Classical in
theorem additive_char_formula : approx_convergence p (X.bounded_degree_evaluation_transfer (of_nat_pairs_to_weighted_list p m 𝔞)) fun D i =>
    units_to_order_iso (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.coordinate_cell l.1).tor p D (Units.mk0 _ h)).prod •
      X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0 + (𝔞.map fun l => if l.2 i = 0 then 0 else single_finsupp_probabilistic_independence_bounds l.1).sum)) := by
  change approx_convergence p _ (torus_zeta_congruence.rhs X 𝔞)
  induction 𝔞 with
  | nil => exact approx_convergence.computable_rep_preserved_under_eq fun D i => by simp [of_nat_pairs_to_weighted_list, additive_char_nilpotent, torus_zeta_congruence.rhs, torus_zeta_congruence.unit_product_from_list, torus_zeta_congruence.to_int_finsupp]
  | cons l 𝔞 ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have ih := (ih nd.2 fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')).smul fun D i => X.norm_tuple 0 (single_finsupp_probabilistic_independence_bounds l.1) D (l.2 i)
    have ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1 := fun l' hl' e => nd.1 (List.mem_map.2 ⟨l', hl', e⟩)
    refine (approx_convergence.computable_rep_preserved_under_eq fun D i => ?_).trans (ih.trans (torus_zeta_congruence.cons_extension X h0 ha))
    simp [bounded_degree_evaluation_transfer, power_sum_product_bound, prod_X_over_list, of_nat_pairs_to_weighted_list, indexed_weighted_list_type.at, mul_smul]
theorem additive_char_perm_invariance_of_weighted_list (h : 𝔞.Perm h_approx_extension) : approx_convergence p (X.bounded_degree_evaluation_transfer (of_nat_pairs_to_weighted_list p m 𝔞)) (X.bounded_degree_evaluation_transfer (of_nat_pairs_to_weighted_list p m h_approx_extension)) :=
  (X.additive_char_formula nd h0).trans ((approx_convergence.computable_rep_preserved_under_eq (torus_zeta_congruence.rhs_invariant_under_perm X h)).trans
    (X.additive_char_formula ((h.map _).nodup_iff.1 nd) fun l hl => h0 l (h.mem_iff.2 hl)).symm)
theorem additive_char_trivial_at_zero_on_weighted_list : uniformly_bounded_sequence (X.coordinate_cell 0) p (X.bounded_degree_evaluation_transfer (of_nat_pairs_to_weighted_list p m 𝔞)) := (torus_zeta_congruence.for_zero_element X h0).small_norm_equiv (X.additive_char_formula nd h0).symm
end
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller

module

public import Proofs.witt_ideal_properties
import Proofs.torus_zeta_congruence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
def gaussian_weight (D : ℕ) (𝔴 : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : val_preserving_equiv_subgroup (Ω.Sub Unit) :=
  (𝔴.map fun l => X.combined_subspace 0 l.1 D l.2).prod
def power_2 (D : ℕ) (𝔴 : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : Ω.F := X.gaussian_weight D 𝔴 • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0))
abbrev _root_.entropy_decomposition_determinant.module_map_teichmuller.indexed_list_type (p m : ℕ) [Fact p.Prime] (ι : Type) :=
  List (finsupp_zmod_p_pow p m × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))
def _root_.entropy_decomposition_determinant.module_map_teichmuller.indexed_list_type.at (𝔴 : indexed_list_type p m ι) (i : ι) : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
  𝔴.map fun l => (l.1, l.2 i)
def product_at_index_definition (𝔴 : indexed_list_type p m ι) (D : ℕ) (i : ι) : val_preserving_equiv_subgroup (Ω.Sub Unit) := X.gaussian_weight D (𝔴.at i)
def field_element_at_index_definition (𝔴 : indexed_list_type p m ι) (D : ℕ) (i : ι) : Ω.F := X.power_2 D (𝔴.at i)
theorem eval_mul_concat (𝔴 w_perm : indexed_list_type p m ι) (D : ℕ) (i : ι) :
    X.product_at_index_definition (𝔴 ++ w_perm) D i = X.product_at_index_definition 𝔴 D i * X.product_at_index_definition w_perm D i := by
  simp [product_at_index_definition, gaussian_weight, indexed_list_type.at]
theorem smul_concat (𝔴 w_perm : indexed_list_type p m ι) (D : ℕ) (i : ι) :
    X.field_element_at_index_definition (𝔴 ++ w_perm) D i = X.product_at_index_definition 𝔴 D i • X.field_element_at_index_definition w_perm D i := by
  simp [field_element_at_index_definition, power_2, product_at_index_definition, gaussian_weight, indexed_list_type.at, mul_smul]
theorem additive_char_empty_list_eval (D : ℕ) (i : ι) : X.field_element_at_index_definition ([] : indexed_list_type p m ι) D i = X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0)) := by
  simp [field_element_at_index_definition, power_2, gaussian_weight, indexed_list_type.at]

def _root_.entropy_decomposition_determinant.module_map_teichmuller.lift_nat_to_indexed_list (p m : ℕ) [Fact p.Prime] (𝔞 : List (ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) : indexed_list_type p m ι :=
  𝔞.map fun l => (single_finsupp_probabilistic_independence_bounds l.1, l.2)
section
variable {𝔞 h_approx_extension : List (ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))} (nd : (𝔞.map Prod.fst).Nodup)
  (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0)
include nd h0
open Classical in
theorem eval_expansion_formula_witt_ring_over_predicate : approx_convergence p (X.field_element_at_index_definition (lift_nat_to_indexed_list p m 𝔞)) fun D i =>
    units_to_order_iso_sub (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.coordinate_cell l.1).tor p D (Units.mk0 _ h)).prod •
      X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + (𝔞.map fun l => if l.2 i = 0 then 0 else single_finsupp_probabilistic_independence_bounds l.1).sum)) := by
  change approx_convergence p _ (torus_zeta_congruence.rhs X 𝔞)
  induction 𝔞 with
  | nil =>
    refine approx_convergence.of_equality fun D i => ?_
    simp [field_element_at_index_definition, power_2, gaussian_weight, lift_nat_to_indexed_list, indexed_list_type.at, torus_zeta_congruence.rhs, torus_zeta_congruence.unit_product_from_list, torus_zeta_congruence.one_point_coords]
  | cons l 𝔞 ih =>
    obtain ⟨n1, composite_ceil⟩ := List.nodup_cons.1 nd
    refine (approx_convergence.of_equality fun D i => ?_).trans
      (((ih composite_ceil fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')).smul _).trans
        (torus_zeta_congruence.cons_rhs_recurrence X h0 fun l' hl' e => n1 (e ▸ List.mem_map_of_mem hl')))
    simp [field_element_at_index_definition, power_2, gaussian_weight, lift_nat_to_indexed_list, indexed_list_type.at, mul_smul]
theorem eval_perm_invariant (h : 𝔞.Perm h_approx_extension) : approx_convergence p (X.field_element_at_index_definition (lift_nat_to_indexed_list p m 𝔞)) (X.field_element_at_index_definition (lift_nat_to_indexed_list p m h_approx_extension)) :=
  (X.eval_expansion_formula_witt_ring_over_predicate nd h0).trans (.trans (.of_equality fun D i => torus_zeta_congruence.rhs_perm_invariant X h D i)
    (X.eval_expansion_formula_witt_ring_over_predicate ((h.map Prod.fst).nodup_iff.1 nd) fun l hl => h0 l (h.mem_iff.2 hl)).symm)
theorem eval_zero_vanishing : eventually_bounded_family (X.coordinate_cell 0) p (X.field_element_at_index_definition (lift_nat_to_indexed_list p m 𝔞)) :=
  (torus_zeta_congruence.rhs_divisibility_by_zero_poly X h0).eventually_bounded_equiv (X.eval_expansion_formula_witt_ring_over_predicate nd h0).symm
end
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller

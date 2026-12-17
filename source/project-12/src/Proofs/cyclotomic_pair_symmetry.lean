module

public import Proofs.over_predicate_closure
public import Proofs.twist_valuation_approx
import Proofs.omega_zeta_twist

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
def cyclotomic_element_construction (i a b : ℕ) (s : ZMod (p ^ (m + 1))) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : Ω.F :=
  units_to_order_iso ((X.coordinate_cell a).tor p D t)⁻¹ • X.ζ (lattice_elem_from_scalars i a b s)
def pair_symmetry_condition (i a b : ℕ) : Prop :=
  equiv_valuation_valuation_equivalence_properties p (ι := {q : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ × (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ // (q.1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) + q.2 = 1})
    (fun D q => X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b)) • X.cyclotomic_element_construction i a b (-1) D q.1.1) fun D q => X.cyclotomic_element_construction i a b 1 D q.1.2

theorem single_finsupp_vanishing {a b : ℕ} (h : a ≠ b) {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.divisibility_condition_algebra (Finsupp.single a 1) (lattice_elem_from_scalars 0 a b s) := by
  obtain ⟨u, rfl⟩ := hs
  have one : X.divisibility_condition_algebra (Finsupp.single a 1) (lattice_elem_from_scalars 0 a b 1) := ⟨1, .of_forall fun D _ => teichmuller_bernstein_twists.holds_at_one_teichmuller_bernstein_twists_2 X h D⟩
  have indicator_weighted_sum_circuit_complexity_encoding := one.map (modify_at_index_weight u b _) (.inl (teichmuller_bernstein_twists.witt_poly_step_fg 0 1))
  rwa [teichmuller_bernstein_twists.mul_unit_scalar h, one_mul] at indicator_weighted_sum_circuit_complexity_encoding
theorem pair_condition_holds {a b : ℕ} (h : a ≠ b) : X.pair_symmetry_condition 0 a b :=
  ⟨6, .of_forall fun D q => teichmuller_bernstein_twists.pairing_bound_with_torsion X h D q.2⟩
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller

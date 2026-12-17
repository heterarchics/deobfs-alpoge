module

public import Proofs.over_predicate_witt_ring
public import Proofs.torsion_torque_bound
import Proofs.omega_element_zeta

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
def cyclotomic_element_construction (i a b : ℕ) (s : ZMod (p ^ (m + 1))) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : Ω.F :=
  units_to_order_iso_sub ((X.coordinate_cell a).tor p D t)⁻¹ • X.ζ (build_lattice_element i a b s)
def pair_symmetry_condition (i a b : ℕ) : Prop :=
  approx_convergence p (ι := {q : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ × (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ // (q.1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) + q.2 = 1})
    (fun D q => X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) • X.cyclotomic_element_construction i a b (-1) D q.1.1) fun D q => X.cyclotomic_element_construction i a b 1 D q.1.2

theorem finsupp_single_divisibility {a b : ℕ} (h : a ≠ b) {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.divisibility_condition_algebra (Finsupp.single a 1) (build_lattice_element 0 a b s) := by
  have one : X.divisibility_condition_algebra (Finsupp.single a 1) (build_lattice_element 0 a b 1) :=
    ⟨1, .of_forall fun D _ => teichmuller_bernstein_twists.holds_at_one_teichmuller_bernstein_twists_3 X h D⟩
  have quotient_shifted_product := one.map (scale_relation hs.unit b _) (.inl (teichmuller_bernstein_twists.witt_poly_step_fg 0 1))
  rwa [teichmuller_bernstein_twists.unit_scaling_equivariance h, one_mul, IsUnit.unit_spec] at quotient_shifted_product
theorem pair_condition_holds {a b : ℕ} (h : a ≠ b) : X.pair_symmetry_condition 0 a b :=
  ⟨6, .of_forall fun D q => teichmuller_bernstein_twists.closeness_bound_sigma_tau X h D q.2⟩
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller

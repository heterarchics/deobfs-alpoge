import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

theorem h_fin_component.fin (cl : conjecture_bundle_reduced_basis_valuation) {L : Type} [Field L] (S : galois_frame_structure L) (n : ℤ) (E : ∀ i, divisor_data L (S.K i)) :
    Module.Finite L (S.poly_degree_bound_structure n E) :=
  have : Module.Finite L (Submodule.pi Set.univ fun i => (S.X i).R n (n • S.indicator_divisor i + E i)) :=
    Module.Finite.iff_fg.2 (Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 (cl.h_finite_dim_7 _ _ _))
  Submodule.finiteDimensional_of_le (S₂ := Submodule.pi Set.univ fun i => (S.X i).R n (n • S.indicator_divisor i + E i))
    (Submodule.span_le.2 fun _ hq i _ => hq.1 i)

theorem lattice_reduction_implication : implication_prop_a_b_d_to_e := by
  intro cl sk product_gaussian_measure L _ S n E T hE h1 h2 h3
  have dg : ∀ i, (n • (S.X i).K + (n • S.indicator_divisor i + E i)).degree_2 = n * S.d i + (E i).degree_2 := fun i => by
    rw [← add_assoc, ← smul_add, divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, galois_frame_structure.d]
  refine ⟨h_fin_component.fin cl S n E, (product_gaussian_measure L S ((-1) ^ n) _ (fun β => S.gen β ^ n) T (by rw [← mul_zpow]; simp)
    (fun β hβ => ⟨zpow_ne_zero _ ((sk L S).2.2.1 β).1, ?_⟩) h2 (fun i hi => ?_) fun i hi => ?_).trans
    (Finset.sum_congr rfl fun i _ => ?_)⟩
  · rw [β.2.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio ((sk L S).2.2.1 β).1, ((sk L S).2.2.1 β).2]
    simp [hE β hβ, mul_add]
  · rw [dg, (h1 i hi).1, (h1 i hi).2.1]
    have := (h1 i hi).2.2
    omega
  · rw [dg]
    linarith [h3 i hi]
  · rw [dg]
    ring

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

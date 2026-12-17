import Proofs.matrix_entry_bounds_3
import Proofs.equivariant_homomorphism
import Proofs.scalar_mul_congruence
import Proofs.annihilator_pairing_span
import Proofs.monotone_in_bound

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.inverse_square_sum_bounds
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence fast_growing_bounds_algebraic fast_growing_bounds_algebraic.K
open fast_growing_bounds_algebraic.diophantine_approximation_and_covering (monotone_in_rank_bound valuation_bound_monotone_in_radius)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : data_bundle_almost_complex_lattice_automorphic}
variable (g : fast_growing_structure F)
include g
theorem join_divisor_bound {c : ℕ} (c1 : c ≤ A 30 R) (h : ∀ U X, bounded_rational_submodule U X → ∀ y, D.compatible_tau_lie U y → ∃ N ≤ (X + 2) ^ c, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N) (red : fast_growing_bounds_algebraic.self_referential_property F) (s : bounded_integral_element_bounded_integrality D R)
    {U V : nat_le_mul_class D.n} {y m n} (u : D.compatible_tau_lie U y) (v : D.compatible_tau_lie V y) (w : D.compatible_tau_lie (U ⊔ V) y)
    (m1 : m ≤ R) (d : D.valuation_divisibility_property_bounded_integer_matrix_constructions U m) (n1 : n ≤ R) (e : D.valuation_divisibility_property_bounded_integer_matrix_constructions V n) : ∃ N ≤ iterate_99 F R, D.valuation_divisibility_property_bounded_integer_matrix_constructions (U ⊔ V) N := by
  obtain ⟨γ, hγ, r⟩ := (red D R s).1 y u.1
  have a := fun γ h => (((field_property_instance D 3).1 γ).1 h).1
  have tr := fun U (o : D.compatible_tau_lie U y) => (bounded_lattice_approximation.transpose_2 field_property_instance f_property (a γ hγ) o).1
  have k : ∀ U N, D.compatible_tau_lie U y → N ≤ R → D.valuation_divisibility_property_bounded_integer_matrix_constructions U N → bounded_rational_submodule (U.map (int_vec_to_rat γ).mulVecLin) ((sc_from_growth g s.1).tower_10_pow_100 2 * R ^ 2) := fun U N o l d => by
    obtain ⟨p, q⟩ := almost_complex_lattice_automorphic.transfer_structure_congruence.existence_of_v_under_D (bounded_lattice_approximation.map_preserves_dependence (a γ hγ) d)
    refine bounded_approximation_properties.computable_pred_nat_le_computable_function_closure_5 q (tr U o) fun i => Submodule.subset_span ⟨(q.2 _).1, _, rfl, fun j => ?_⟩
    rw [show (p *ᵥ Pi.single i 1) j = p j i by simp]
    exact ((red D _ (monotone_in_rank_bound s (J.infl_le_one_step g R))).2.1 _ _ N p r (tr U o) q j i).trans
      (by exact_mod_cast Nat.mul_le_mul_left (F (F R)) (Nat.pow_le_pow_left l 2))
  obtain ⟨N, l, bounded_of_succ⟩ := h _ _ (integral_lift_result.height_sup_le_bounded_arithmetic_instances_3 (k U m u m1 d) (k V n v n1 e)) _ (Submodule.map_sup U V (int_vec_to_rat γ).mulVecLin ▸ tr _ w)
  have : sc_reaches_class (sc_from_growth g s.1) c 4 := ⟨c1.trans (infl_bound_via_A g (n := 4) (by omega) R)⟩
  refine ⟨N, l.trans (count_in_set (sc_from_growth g s.1) _ 99), ?_⟩
  have := bounded_lattice_approximation.map_preserves_dependence (a _ (inv_mem hγ)) bounded_of_succ
  rwa [← Submodule.map_sup, ← Submodule.map_comp, ← mulVecLin_mul, show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (gl_int_to_matrix_R_inv γ).2, mulVecLin_one,
    Submodule.map_id] at this
end diophantine_approximation_bounds_7.inverse_square_sum_bounds

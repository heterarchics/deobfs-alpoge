import Proofs.monotone_valuation_implication
import Proofs.graded_algebra_evaluation
import Proofs.etale_finite_descent
set_option autoImplicit false
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.galois_descent_valuation
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius

theorem etale_smooth_eventually_preserved : opaque_monotone_property_definition := fun T m V _ _ A A' l ⟨le, e⟩ a b => by
  have l' : m.OpSubgroupStructure A' := ⟨l.1, l.2.1, l.2.2⟩
  refine ⟨m.integral_closure_top_le_B b, fun c hc s hs => away_map_etale_finite_transfer _ (fun f h => m.mem_B_iff_mem_Galois_and_integral.2 ((m.mem_B_iff_mem_Galois_and_integral.1 h).imp_left fun u g v => u g (a v))) le
    (fun x h hx => m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun g u => hx (T.ρ g).toRingEquiv (fun y k => ⟨l'.lift_matrix_invariance V (b u) k, ?_⟩) fun y k => (m.mem_B_iff_mem_Galois_and_integral.1 k).1 g u,
      (m.mem_B_iff_mem_Galois_and_integral.1 h).2⟩) s (e c hc s hs)⟩
  rw [show (T.ρ g).toRingEquiv.symm y = T.ρ g⁻¹ y from (RingEquiv.symm_apply_eq _).2 (rho_inv g y).symm]
  exact l'.lift_matrix_invariance V (inv_mem (b u)) k

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.galois_descent_valuation

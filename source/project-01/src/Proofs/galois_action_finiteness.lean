import Proofs.empty_placeholder_2
import Proofs.matrix_eigenvalue_map
import Proofs.computable_function_closure
import Proofs.alg_closure_automorphisms
import Proofs.additive_spec_hom

namespace main_construction_polynomial_degree_height_tower.W.galois_orbit_finiteness_2

open galois_stabilizer_arithmetic axiom_bundle Filter
variable {K : field_structure_def} {M X : Type} [AddCommGroup M] {F : Set algebraic_closure_Q_galois_stabilizer_arithmetic} {U V : Subgroup (stabilizer_of_intermediate_field K)} {S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic}
  {g g' h h' : stabilizer_of_intermediate_field K}

theorem galois_action_range_is_finite (z : algebraic_closure_Q_galois_stabilizer_arithmetic) : (Set.range fun g : stabilizer_of_intermediate_field K => g.1 z).Finite := by
  have hz : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  refine ((minpoly ℚ z).rootSet_finite algebraic_closure_Q_galois_stabilizer_arithmetic).subset ?_
  rintro _ ⟨g, rfl⟩
  rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hz)]
  have := Polynomial.aeval_algHom_apply (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic).toRatAlgHom z (minpoly ℚ z)
  rw [minpoly.aeval, map_zero] at this
  exact this

end main_construction_polynomial_degree_height_tower.W.galois_orbit_finiteness_2

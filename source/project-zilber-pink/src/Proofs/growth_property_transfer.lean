import Proofs.valuation_integrality_conditions
import Proofs.fibonacci_growth_bounds
import Proofs.valuation_subring_galois
import Proofs.special_element_closure

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M
open almost_complex_lattice_automorphic Matrix

theorem property_monotone_bounded_integer_matrix_constructions {F G : ℕ → ℕ} {S : zeta_measure_structure} (c2 : almost_complex_lattice_automorphic.F.main_rank_bound) (cast_to_complex : ratio_valuation_condition F S) (nm : m_def F S) (hG : ∀ R, F R ≤ G R) : galois_symmetry G S := by
  intro D c M R s l cm k σ h
  have m_divisible_by_three : OpSubgroupStructure 3 R := ⟨by norm_num, dvd_rfl, le_trans (by norm_num) s.1⟩
  have fix : ∀ a : ℂ, vanishing_ideal_cone_geometry (F R) a → σ a = a := fun a ha => h a (bounded_set_monotone_bounded_integer_matrix_constructions (hG R) (algebraic_in_bounded_set ha))
  obtain ⟨u, m, ceil_t_pow⟩ := almost_complex_lattice_automorphic.valuation_frobenius_approximation.combined_bound_conditions.exists_compatible_pair_with_theta_invariance l.1 l.2.1 (fix _ (nm D (S.C D) R rfl s M l).ζ) cm.1
    fun i j => fix _ (cast_to_complex D M R c s l cm k i j)
  refine ⟨fix _ (nm D (S.C D) R rfl s 3 m_divisible_by_three).ζ, ⟨u, m⟩, fun u' m' => almost_complex_lattice_automorphic.transfer_structure_congruence.relation_M_transitive ?_ ceil_t_pow⟩
  obtain ⟨β, a, b, e⟩ := almost_complex_lattice_automorphic.valuation_frobenius_approximation.combined_bound_conditions.two_relations_factor m m'
  simpa [almost_complex_lattice_automorphic.galois_descent_framework.special_element_closure_congruence.of_card_le_r c2 a cm.1 b.symm] using e M l.1

theorem property_main {F : ℕ → ℕ} {S : zeta_measure_structure} (c2 : almost_complex_lattice_automorphic.F.main_rank_bound) (cast_to_complex : ratio_valuation_condition F S) (nm : m_def F S) : galois_symmetry F S :=
  property_monotone_bounded_integer_matrix_constructions c2 cast_to_complex nm fun _ => le_rfl

theorem property_of_transformed {F : ℕ → ℕ} {S : zeta_measure_structure} (g : fast_growing_structure F) (c2 : almost_complex_lattice_automorphic.F.main_rank_bound) (cast_to_complex : ratio_valuation_condition F S) (nm : m_def F S) : galois_symmetry (iterate_99 F) S :=
  property_monotone_bounded_integer_matrix_constructions c2 cast_to_complex nm fun R => g.max_bound_bounded_arithmetic_instances_3_2 1

end fast_growing_bounds_algebraic.M

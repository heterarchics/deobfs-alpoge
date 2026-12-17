import Proofs.lattice_weight_support
import Proofs.bounded_field_degree_2
import Proofs.eigenvalue_torsion_height
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
open Matrix Complex almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.L Filter Topology
variable {D : data_bundle_almost_complex_lattice_automorphic} {s : approx_condition_A} {E : period_domain_seminorm_axiom_bundle s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : sq_matrix s.s.N ℂ} {x y : vec_2 D.n ℝ}
  {Z Z' a : vec_2 s.s.N ℂ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure s.l} {U : nat_le_mul_class D.n} {t : vec_2 D.n ℤ}
variable {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {P : triplet_structure e}
theorem main_result_section_Q : second_hypothesis_bundle := fun _ _ gt matrix_entry_bound_conjTranspose over_matrix_identity twisted_coeval_term D C g ite_choice => by
  obtain ⟨c₁, h, h₁⟩ := matrix_entry_bound_conjTranspose D C g ite_choice
  obtain ⟨c₂, -, h₂⟩ := over_matrix_identity D C g ite_choice
  obtain ⟨c₃, -, h₃⟩ := twisted_coeval_term g.toapprox_condition_A
  refine ⟨c₁ + c₂ + c₃, by omega, fun p _ e o c U t Λ P b γ η j ϱ G A B r a a' t1 t2 sum_bounded_by_next_growth opaque_implication_3 => ?_⟩
  obtain ⟨n, n0, k⟩ := h₂ p e o (by omega) U t Λ P b γ η j G A B r a a'
  have u := h₁ p e o (by omega) P b γ η j t B r (commutes_with_span G.1.2.2 fun z m => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, G.2.2.1 z m, neg_zero]) a
  have w := gt D _ U t _ Λ _ (structure_transfer B G A)
  refine h₃ p e.toLoc (congrArg local_data_structure_weight_decomposition_proximity.toapprox_condition_A o) (by omega) Λ b j ϱ n n0 B.2.2.2.2.2 t1 t2 sum_bounded_by_next_growth opaque_implication_3 r.2.2 fun z m =>
    (w z).2 ⟨?_, k z m⟩
  replace m := ((w _).1 m).1
  clear k n0
  induction n with
  | zero => rwa [pow_zero, one_mulVec] at m
  | succ n ih => exact ih ((u _).2 (by rwa [mulVec_mulVec z, ← pow_succ']))
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q

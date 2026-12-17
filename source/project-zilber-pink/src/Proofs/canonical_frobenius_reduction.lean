import Proofs.scalar_extension_lattices
import Proofs.base_change_frobenius_invariance

namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant

theorem exists_reduction_preserving_matrix_power (A : matroid_structure_entropy_decomposition_determinant_3) (P : Nat.Primes) :
    ∃ r : reduction_map_structure A.toadmissible_structure_entropy_decomposition_determinant (A.T_structure_bundle P) (algebraic_closure_zmod P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (algebraic_closure_zmod P)) (S : A.M.Sub ι),
      finite_strict_complete_distance.theta_log_map (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) = finite_strict_complete_distance.theta_log_map (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := exists_extension_frobenius_invariance (K' := algebraic_closure_zmod P) (descend_reduction_to_base_field (ZMod P) (extract_prime_component A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def choose_reduction_algebraic_number_theory_minkowski_2 (A : matroid_structure_entropy_decomposition_determinant_3) (P : Nat.Primes) : reduction_map_structure A.toadmissible_structure_entropy_decomposition_determinant (A.T_structure_bundle P) (algebraic_closure_zmod P) :=
  (exists_reduction_preserving_matrix_power A P).choose

noncomputable def _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.mk_canonical_reduction (A : matroid_structure_entropy_decomposition_determinant_3) : matroid_structure_entropy_decomposition_determinant_3 :=
  { A with
    res := fun P => (choose_reduction_algebraic_number_theory_minkowski_2 A P).res
    red := fun P => (choose_reduction_algebraic_number_theory_minkowski_2 A P).red
    preserves_lattice_configuration_box_element := fun P => (choose_reduction_algebraic_number_theory_minkowski_2 A P).preserves_lattice_configuration_box_element
    projection_commutes_with_F_embedding := fun P => (choose_reduction_algebraic_number_theory_minkowski_2 A P).projection_commutes_with_F_embedding
    commutes_with_action_lattice_configuration_box_element := fun P => (choose_reduction_algebraic_number_theory_minkowski_2 A P).commutes_with_action_lattice_configuration_box_element
    dual_map_preserves_submodule_join := fun P => (choose_reduction_algebraic_number_theory_minkowski_2 A P).dual_map_preserves_submodule_join
    image_map_matrix_compatibility := fun P => (choose_reduction_algebraic_number_theory_minkowski_2 A P).image_map_matrix_compatibility }

theorem canonical_reduction_satisfies_property (A : matroid_structure_entropy_decomposition_determinant_3) : frobenius_compatible A.mk_canonical_reduction :=
  fun P _ _ _ _ t S => (exists_reduction_preserving_matrix_power A P).choose_spec t S

def _root_.entropy_decomposition_determinant.entropy_structure.mk_canonical_reduction {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) : entropy_structure A.mk_canonical_reduction :=
  { d with }

theorem exists_frobenius_map_preserves_rank_algebraic_number_theory_minkowski_3 : exists_frobenius_map_preserves_rank_algebraic_number_theory_minkowski_2 := fun ⟨A⟩ => ⟨A.mk_canonical_reduction, canonical_reduction_satisfies_property A⟩

end bounded_height_framework.algebraic_number_theory_minkowski

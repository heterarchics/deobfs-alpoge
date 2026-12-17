import Proofs.monotone_in_bound
import Proofs.ominimal_definability
import Proofs.orbit_lie_algebra

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering
open almost_complex_lattice_automorphic K

theorem level_set_nonempty_diophantine_approximation_and_covering {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ} (hs : bounded_integral_element_bounded_integrality D R) :
    derivation_eval_structure (A 99 R) fun z : vec_2 D.n ℝ => z ∈ special_mu_set D.L ∧ N.coefficient_true_branch D z = N.coefficient_true_branch D D.y₀ := by
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two hs.1
  have : diophantine_approx_class (sc_from_ack_two hs.1) D 0 := ⟨hs⟩
  exact predicate_approximation_truncation (sc_from_ack_two hs.1) 99

theorem sequence_property_transfer_diophantine_approximation_and_covering {F : ℕ → ℕ} (g : fast_growing_structure F) : dedekind_zeta_nonvanishing (iterate_99 F) := fun D R b hs l => by
  have B : growth_param_conditions (A 99 R) := (sc_from_ack_two hs.1).f_preserves_bound 99
  have c : to_lex_ordering ℝ (vec_2 D.n ℝ) ≤ A 99 R := by
    show Fintype.card (Fin D.n × Unit) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    exact hs.2.1.1.trans (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) 99 R)
  obtain ⟨-, w⟩ := cardinality_bound_real B c (level_set_nonempty_diophantine_approximation_and_covering hs) (x := D.y₀) ⟨D.mem, rfl⟩
  have fin : {z ∈ special_mu_set D.L | N.coefficient_true_branch D z = N.coefficient_true_branch D D.y₀}.Finite := almost_complex_lattice_automorphic.R.card_zmod_prime D.mem
  have k := (w fin.countable).2
  have e : A 5 (A 99 R) = A 104 R := by unfold A; rw [← Function.iterate_add_apply]
  rw [e] at k
  exact k.trans ((K.infl_bound_via_A g (n := 12) (by norm_num) R).trans ((J.iterated_ack5_le_ack6 g (by norm_num) R).trans l))

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering

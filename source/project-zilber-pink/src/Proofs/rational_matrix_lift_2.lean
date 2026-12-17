import Proofs.diophantine_dependence_structure
import Proofs.proportional_determinant

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure.is_eisenstein_conjugate
open Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers

theorem proportional_entries_from : goal_d := fun v cone analytic_nullstellensatz_bound combined_symplectic_specialization_result ⟨S⟩ D Γ M M0 l le => by
  classical
  have m : ∀ N, N ∣ 3 * M → D.tag_of (3 * M) ≤ D.tag_of N := fun N d γ g => ((v.lv D N).1 γ).2 ⟨gamma_in_level3_implies_L_property v.lv g, fun i j =>
    (Int.natCast_dvd_natCast.2 d).trans ((((v.lv D _).1 γ).1 g).2 i j)⟩
  have p : 0 < 3 * M := Nat.mul_pos three_pos M0
  have f : ∀ H ≤ D.tag_of 1, ((D.tag_of (3 * M)).subgroupOf H).FiniteIndex := fun H h => ⟨fun z => ((v.fintype_index D).1 _ p).2.1
    (Subgroup.relIndex_eq_zero_of_le_right h z)⟩
  obtain ⟨w, u, G⟩ := lift_preserves_property_probabilistic_independence_bounds v.lv v.ho v.nu cone analytic_nullstellensatz_bound ((S.C D).base 3 three_pos dvd_rfl).1 ((S.C D).base _ p (dvd_mul_right 3 M)).1
    ⟨m 3 (dvd_mul_right 3 M), f _ fun _ g => congruent_implies_filtration_one v.lv (gamma_in_level3_implies_L_property v.lv g)⟩ ((m M (dvd_mul_left M 3)).trans l)
    fun y h => ⟨algebraicity_transfer v.a2 v.field_special_element_in_closure combined_symplectic_specialization_result _ three_pos dvd_rfl h, algebraicity_transfer v.a2 v.field_special_element_in_closure combined_symplectic_specialization_result _ p (dvd_mul_right 3 M) h⟩
  have := f Γ le
  obtain ⟨N, t, T⟩ := G.norm v.lv v.ho v.nu le fun γ g y => algebraic_preserved_under_action v.lv v.le_H_plus_one_times_pi v.action_preserves_subspace_and_rank v.field_special_element_in_closure (le g)
  obtain ⟨r, t, T⟩ := T.fin
  exact ⟨r, _, t, ⟨fun i => ⟨membership_in_function_space v.nu (T.theta_specialization i).1 (T.theta_specialization i).2.2, (T.theta_specialization i).2.1⟩, T.ne, T.sep⟩, fun i => (T.theta_specialization i).2.2,
    fun y h => (T.alg y h).bounded_div_instance⟩
end almost_complex_lattice_automorphic.derivation_basis_structure.is_eisenstein_conjugate

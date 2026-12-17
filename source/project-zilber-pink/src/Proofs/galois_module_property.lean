import Proofs.loc_integral_matrix_conds
import Proofs.bounded_field_degree_2
import Proofs.frobenius_lift_compatibility
import Proofs.galois_module_integrality
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
section
variable {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l}
end
section
variable {p n : ℕ} (e : Loc p)
variable {e} {g g' : sq_matrix n e.K}
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {P : triplet_structure e}
omit [Fact p.Prime] in
theorem galois_module_property_main (grp : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) (red : equivalence_relation_and_approximation) (coherence_axiom_holds : strong_equivalence_and_integral_property) (property_one_from_group_and_function : frobenius_power_compatibility) (approximation_main_estimate : auxiliary_field_reduction) : galois_module_property := fun D C g ite_choice => by
  obtain ⟨c1, -, grp⟩ := grp D C g ite_choice
  obtain ⟨c2, -, red⟩ := red D C g ite_choice
  obtain ⟨abs_le_one_cases, -, coherence_axiom_holds⟩ := coherence_axiom_holds D C g ite_choice
  obtain ⟨main_result_step_three, -, property_one_from_group_and_function⟩ := property_one_from_group_and_function D C g ite_choice
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three + g.s.N * g.s.N + 2, by omega, fun p _ e eg hc P b γ ⟨_, ⟨h, hW, hu, _, m0⟩, _, gamma_inv_map, matrix_conjugate, _⟩ => ?_⟩
  have gi := ((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := red p e eg (by omega)
  obtain ⟨n1, shift_two⟩ := coherence_axiom_holds p e eg (by omega)
  replace property_one_from_group_and_function := property_one_from_group_and_function p e eg (by omega) 1
  subst eg
  rw [pow_one, pow_one] at property_one_from_group_and_function
  have σ := e.hH.1
  have inv_apply_2 : ∀ a ∈ e.good_p_adic_elements, a * a⁻¹ = 1 := fun a h => mul_nonsing_inv a ((isUnit_iff_isUnit_det _).1 (gi a h).1)
  have ex : ∀ η ∈ e.good_p_adic_elements, approximable_by_witness (P.mul_preservation η) P → ∃! j, j ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ ∧ approx_pair_polynomial_approximation_bounds_2 (P.mul_preservation η) (P.apply_group_element_at_index j) := fun η a r =>
    let ⟨_, m, _⟩ := (shift_two _ _ _ m0).2.2.1 η a
    ((shift_two _ _ _ m).2.2.2.2.1 _ _ _ m0).2 r
  have mu : ∀ {η j η' j'}, good_tuple_structure_polynomial_representation_and_determinant_solvers P η j → good_tuple_structure_polynomial_representation_and_determinant_solvers P η' j' → good_tuple_structure_polynomial_representation_and_determinant_solvers P (η * η') (j * j') := fun a a' => ⟨(gi _ a.1).2.2 _ a'.1,
    mul_mem a.2.1 a'.2.1, mul_p_adic_valuation_galois_2_5 (P := P) _ _ ▸ mul_p_adic_valuation_galois_2_6 (P := P) _ _ ▸
      (n1 _ _ ((n1 _ _ a.2.2).2.2.1 _ a'.1)).2.1 _ (.inl ((n1 _ _ a'.2.2).2.2.2.1 _))⟩
  have un : ∀ {η j j'}, good_tuple_structure_polynomial_representation_and_determinant_solvers P η j → good_tuple_structure_polynomial_representation_and_determinant_solvers P η j' → j = j' := fun a a' => (ex _ a.1 (a.2.2.1.param_matrix P.E)).unique a.2 a'.2
  refine ⟨?_, fun η j s => ⟨fun η' j' s' => ⟨mu s s', fun k => un s (k ▸ s'), fun k => ?_⟩, fun k => ?_⟩,
    fun η a r => (ex η a ((r2 _ _).2 r).1).exists.imp fun _ h => ⟨a, h⟩⟩
  · obtain ⟨_, _, _, _, -, a, -, y', u, u', E, m, l, q⟩ := matrix_conjugate
    exact ⟨gamma_inv_map.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 (r1 _ a.2.1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  · subst k
    have h1 := (n1 _ _ ((n1 _ _ s.2.2).2.1 _ (.inl (n1 _ _ s'.2.2).1))).2.2.1 _ (gi _ s'.1).2.1
    rw [mul_p_adic_valuation_galois_2_5, mul_p_adic_valuation_galois_2_5, inv_apply_2 _ s'.1, one_p_adic_valuation_galois_2_2] at h1
    obtain ⟨-, c, x, a, -⟩ := m0
    have u : IsUnit (h.map e.K.subtype) := hu.map e.K.subtype.mapMatrix
    have m := (gi _ s.1).2.2 _ (gi _ s'.1).2.1
    obtain ⟨c', x', h', a'⟩ := (minimum_exponential_sum_implies_zero_derivative _ _ _ _ a).1 _ m
    obtain ⟨k, -, matrix_right_inverse, matrix_left_inverse⟩ := (minimum_exponential_sum_implies_zero_derivative _ _ _ _ a).2.2.2.2 _ m _ _ _ a'
    have u' : IsUnit h' := isUnit_of_mul_isUnit_left (matrix_left_inverse ▸ u)
    obtain ⟨_, -, α, -, -, e1, e2⟩ := (n1 _ _ h1).2.2.2.2 _ _ _ _ _ _ a' a u' (by
      rwa [matrix_left_inverse, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u'), Matrix.one_mul])
    rw [a.equiv_extension_pointwise_iff (approximation_main_estimate D _ ite_choice e.tower_one_lower_bound).1 u e2, map_preserves_one_p_adic_valuation_galois_2, Matrix.one_mul, show (P.mul_preservation _).a = P.a * _ from rfl, ‹P.a = 1›,
      Matrix.one_mul] at e1
    rw [← Matrix.one_mul η', e1, Matrix.mul_assoc, mul_eq_one_comm.1 (inv_apply_2 _ s'.1), Matrix.mul_one]
  · have hγ := approximation_subgroup_membership_from_level3 (e := e) gamma_inv_map
    obtain ⟨h', m, k₁, b₁, rfl⟩ := (shift_two _ _ _ m0).2.2.1 η s.1
    obtain ⟨e1, k₂, b₂, e2⟩ := ((shift_two _ _ _ m).2.2.2.2.1 _ _ _ ((shift_two _ _ _ m0).2.2.2.1 j s.2.1)).1 s.2.2
    have E_ring_hom_W_to_O : j ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring := by
      rw [← Matrix.mul_one j, ← (inverse_in_group σ hW).2.1, ← Matrix.mul_assoc, e2]
      exact mul_mem (mul_mem (mul_mem hW b₁) b₂) (inverse_in_group σ hW).1
    have w_2 : j.map e.σ = j := by
      have h1 := ((((property_one_from_group_and_function _).2 _ (((property_one_from_group_and_function P).2 _ matrix_conjugate).2.1 η s.1)).1 _ _ (((property_one_from_group_and_function P).2 _ matrix_conjugate).2.2.1 j)).2.2 s.2.2)
      have h2 := (n1 _ _ h1).2.2.1 _ (gi _ hγ).2.1
      rw [mul_p_adic_valuation_galois_2_5, mul_p_adic_valuation_galois_2_5, ← Matrix.mul_assoc, ← k, Matrix.mul_assoc, inv_apply_2 _ hγ, Matrix.mul_one,
        show ((P.mul_preservation γ).apply_group_element_at_index _).mul_preservation γ⁻¹ = ((P.mul_preservation γ).mul_preservation γ⁻¹).apply_group_element_at_index _ from rfl, mul_p_adic_valuation_galois_2_5, inv_apply_2 _ hγ, one_p_adic_valuation_galois_2_2] at h2
      exact un ⟨s.1, map_preserves_group_membership two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) s.2.1, h2⟩ s
    have nat_poly_bound_growth_bound_predicates : ∀ m : ℕ, good_tuple_structure_polynomial_representation_and_determinant_solvers P (η ^ (m + 1)) (j ^ (m + 1)) := fun m => by
      induction m with
      | zero => rwa [zero_add, pow_one, pow_one]
      | succ m ih => rw [pow_succ, pow_succ j]; exact mu ih s
    have I : ∀ g ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring, e.I g := fun g h => algebraic_group_decomposition.G_entries_in_A (e.iterate_R_ge_two (by omega)) h
    obtain ⟨f, hf⟩ := e.zmod_char_group_homomorphism e.s.N
    obtain ⟨i, i', ne, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (p ^ (e.s.N * e.s.N) + 1) => f (j ^ i.1)) (by simp)
    wlog lt : i'.1 < i.1 generalizing i i'
    · exact this i' i ne.symm hi.symm (by have := Fin.val_ne_of_ne ne; omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt lt
    have h_bound_45 : ∀ m : ℕ, (j ^ m).map e.σ = j ^ m := fun m => (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) w_2)
    have h3 := Loc.S.mul (I _ (inverse_in_group σ (pow_mem E_ring_hom_W_to_O i'.1)).1) (hf _ _ ((I j E_ring_hom_W_to_O).pow _) ((I j E_ring_hom_W_to_O).pow _) (h_bound_45 _) (h_bound_45 _) hi)
    rw [hm, add_assoc, pow_add, Matrix.mul_sub, ← Matrix.mul_assoc, (inverse_in_group σ (pow_mem E_ring_hom_W_to_O i'.1)).2.2, Matrix.one_mul] at h3
    refine ⟨E_ring_hom_W_to_O, w_2, ?_, m + 1, m.succ_pos, le_trans (show m + 1 ≤ p ^ (e.s.N * e.s.N) by have := i.2; omega) (Nat.pow_le_pow_right (by omega)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 2))), nat_poly_bound_growth_bound_predicates m, Commute.pow_left k _, fun a a' => ?_⟩
    · rw [w_2] at e1
      exact ((congrArg (· * j) e1).trans (by rw [Matrix.mul_assoc, (inverse_in_group σ E_ring_hom_W_to_O).2.2, Matrix.mul_one])).symm
    · rw [← pow_sub_one_mul a.pos.ne']
      exact Loc.S.mul (h3.i.pow _) h3 a a'
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2

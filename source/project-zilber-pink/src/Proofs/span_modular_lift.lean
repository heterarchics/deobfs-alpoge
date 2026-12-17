import Proofs.bounded_field_degree_framework
import Proofs.bounded_complex_properties_2
import Proofs.bounded_equivalence_classes
import Proofs.bounded_sum_factorial
import Proofs.spectrum_integer_gap

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework.integral_dependence_proof
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 tower_exp_and_integral_bounds fast_growing_bounds_algebraic.K
variable {R n l : ℕ} {ι : Type} {v : ι → vec_2 n ℂ}

theorem span_membership_via_orthogonality {x : vec_2 n ℂ} : x ∈ Submodule.span ℂ (Set.range v) ↔ ∀ φ : vec_2 n ℂ, (∀ t, φ ⬝ᵥ v t = 0) → φ ⬝ᵥ x = 0 := by
  refine ⟨fun h φ a => Submodule.span_induction (p := fun x _ => φ ⬝ᵥ x = 0) (by rintro _ ⟨t, rfl⟩; exact a t) (dotProduct_zero _)
    (fun _ _ _ _ p q => by rw [dotProduct_add, p, q, add_zero]) (fun c _ _ p => by rw [dotProduct_smul, p, smul_zero]) h,
    fun h => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ x).1 fun f hf => ?_⟩
  obtain ⟨φ, rfl⟩ := (dotProductEquiv ℂ (Fin n)).surjective f
  exact h φ fun t => (Submodule.mem_dualAnnihilator _).1 hf _ (Submodule.subset_span ⟨t, rfl⟩)
theorem antisymmetric_map {k : Type} [Field k] (f : k →+* ℂ) {S : Set (vec_2 n k)} {W : Submodule ℂ (vec_2 n ℂ)} (h : ∀ x ∈ S, f ∘ x ∈ W) {x}
    (hx : x ∈ Submodule.span k S) : f ∘ x ∈ W := Submodule.span_induction (p := fun x _ => f ∘ x ∈ W) h
  ((show f ∘ (0 : vec_2 n k) = 0 from funext fun _ => map_zero f) ▸ W.zero_mem)
  (fun x y _ _ p q => (show f ∘ (x + y) = f ∘ x + f ∘ y from funext fun _ => map_add f _ _) ▸ W.add_mem p q)
  (fun c x _ p => (show f ∘ (c • x) = f c • f ∘ x from funext fun _ => map_mul f _ _) ▸ W.smul_mem _ p) hx
theorem span_equality_for_constrained_vectors {U : nat_le_mul_class n} (h : basis_existence_decomposition.bounded_sum_inductive R U) : Submodule.span ℂ (unit_conjugate '' (real_span_lie U : Set (vec_2 n ℝ))) =
    Submodule.span ℂ (Set.range fun t : {x // x ∈ U ∧ basis_existence_decomposition.vector_weight_support R x} => unit_conjugate (int_to_rat_coe t.1)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨y, hy, rfl⟩
    refine antisymmetric_map Complex.ofRealHom ?_ hy
    rintro _ ⟨x, hx, rfl⟩
    exact antisymmetric_map (Complex.ofRealHom.comp (Rat.castHom ℝ)) (fun x a => Submodule.subset_span
      (Set.mem_range_self (f := fun t : {x // x ∈ U ∧ basis_existence_decomposition.vector_weight_support R x} => unit_conjugate (int_to_rat_coe t.1)) ⟨x, a⟩)) (h hx)
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨_, t.2.1, rfl⟩, rfl⟩
theorem fiber_relation_step_up {β : Type} [derivation_basis_structure ℂ β] {S : Unit × β → Prop} (b : growth_param_conditions R) (c : to_lex_ordering ℂ β ≤ R) (h : complex_invariance R S) {x} (hx : S ((), x)) :
    ∃ y, S ((), y) ∧ coordinate_integrality ℂ (A 3 R) y :=
  have z : ∀ R, to_lex_ordering ℂ Unit ≤ R := fun _ => Fintype.card_empty.trans_le (Nat.zero_le _)
  let ⟨y, p, q⟩ := (holds_free_lattice_evaluation.main_K_tensor_ranking_instance Unit β R b (z _) c _ h () () x hx).1
  ⟨y, p, fun j => denominator_monotone (holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 Unit β _ (gl_scaling_invariance.tower_one_lower_bound b) (z _) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer c) () y (fun j => j.elim) q j) gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le⟩
set_option synthInstance.maxSize 99999 in
set_option synthInstance.maxHeartbeats 300000 in
theorem joint_eigenvalue_matrix_properties (b : growth_param_conditions R) (H : frobenius_lift_framework.graded_structure n l) (L : structure_alt_jac n) (h1 : choice_admissibility H.L R) (h2 : choice_admissibility L R) (boolean_component_weight : ∀ t, basis_existence_decomposition.vector_weight_support R (v t)) :
    to_lex_ordering ℂ (sq_matrix n ℂ) ≤ A 30 R ∧ complex_invariance (A 30 R) fun p : Unit × sq_matrix n ℂ => p.2.det ≠ 0 ∧
      (∀ x, p.2 * ad H.L ℂ x = ad L ℂ (p.2 *ᵥ x) * p.2) ∧
      ∀ x : vec_2 n ℂ, (∀ i, H.wt i ≠ 0 → x i = 0) → ∀ φ : vec_2 n ℂ, (∀ t, φ ⬝ᵥ v t = 0) → φ ⬝ᵥ p.2 *ᵥ x = 0 := by
  have := holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance.sc_from_ack_two b
  have : sc_reaches_class (sc_from_ack_two b) n 0 := ⟨h1.1⟩
  have z : ∀ {L : structure_alt_jac n}, choice_admissibility L R → ∀ k, algebraic_element ℂ (sc_from_ack_two b) ((L.c k).map (Int.cast : ℤ → ℂ)) 0 := fun h k =>
    ⟨fun y => alpha_k_is_integer (h.2 k y.1 y.2.1) (P.iterate_R_ge_two b)⟩
  have := z h1
  have := z h2
  have : ∀ t, algebraic_element ℂ (sc_from_ack_two b) (v t) 0 := fun t => ⟨fun y => boolean_component_weight t y.1⟩
  clear z
  unfold ad
  exact ⟨count_in_set (sc_from_ack_two b) _ 30, bounded_equivalence_monotone (sc_from_ack_two b) 30⟩
theorem structural_decomposition_at_index_34 (approximation_main_estimate : filtration_structure_module_map_teichmuller_2.auxiliary_field_reduction) : conjecture_main_statement_bounded_field_degree_framework (A 34) := fun D 𝔱 R ite_choice b => by
  obtain ⟨-, l, H, P, m1, double_poly_map, -, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := approximation_main_estimate D 𝔱 ite_choice b.2.1
  have B := b.1.1
  obtain ⟨H', e, σ, s, β, u, sh, m⟩ := algebraic_group_decomposition.is_evaluation_lift_propagation m1 b.1.2.1.1 (algebraic_group_decomposition.R_at_least_99 B)
  have s' : choice_admissibility H'.L (A 1 R) := monotone_in_Y_bound s (algebraic_group_decomposition.partial_sum_bound_by_A B (by have := algebraic_group_decomposition.R_at_least_99 B; omega))
  rw [span_equality_for_constrained_vectors b.2.2.1] at galois_division_valuation ⊢
  obtain ⟨c, d⟩ := joint_eigenvalue_matrix_properties (v := fun t : {x // x ∈ 𝔱 ∧ basis_existence_decomposition.vector_weight_support R x} => unit_conjugate (int_to_rat_coe t.1)) (gl_scaling_invariance.tower_one_lower_bound B) H' D.L s' (monotone_in_Y_bound b.1.2.1 (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl))
    fun t i => denominator_monotone ((congrArg (vanishing_ideal_cone_geometry R) (Complex.ofReal_ratCast _)).mpr (componentwise_membership (t.2.2 i))) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)
  obtain ⟨P', ⟨p1, p2, two_pow_le_ack_three⟩, a⟩ := fiber_relation_step_up (gl_scaling_invariance.tower_one_lower_bound (gl_scaling_invariance.tower_one_lower_bound B)) c d (x := P * β) ⟨((isUnit_iff_isUnit_det _).1 (double_poly_map.mul u)).ne_zero,
    fun x => by rw [mul_assoc, m, ← mul_assoc, ad_J_is_idempotent_cubed, mulVec_mulVec, mul_assoc], fun x hx => span_membership_via_orthogonality.1 (mulVec_mulVec x P β ▸
      galois_division_valuation _ fun i hi => show ∑ j, β i j * x j = 0 from Finset.sum_eq_zero fun j _ => (eq_or_ne (H.wt j) 0).elim
        (fun z => mul_eq_zero_of_left (sh i j (by rwa [z, sub_zero])) _) fun z => mul_eq_zero_of_right _ (hx j (e ▸ z)))⟩
  exact ⟨l, H', P', monotone_in_Y_bound s' (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by omega)), fun i j => denominator_monotone (a (i, j, ())) (by rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence, gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence]), σ,
    (isUnit_iff_isUnit_det _).2 p1.isUnit, p2, fun x hx => span_membership_via_orthogonality.2 (two_pow_le_ack_three x hx)⟩
theorem S_squared_difference_bound {F : ℕ → ℕ} {S : zeta_measure_structure} (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) (approximation_main_estimate : filtration_structure_module_map_teichmuller_2.auxiliary_field_reduction) (g : fast_growing_structure F) (nm : uniform_filtration_lift_structure F S) (sl : basis_existence_decomposition.consequences F)
    (mod : M.m_property F S fun R 𝒢 => ∀ a ∈ 𝒢, fast_growing_bounds_algebraic.C.valuation_matrix_data R a) (all : M.is_valid_section F S) : uniform_liftability (iterate_99 F) S :=
  uniform_liftability_of_valid_section g holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality holds_free_lattice_evaluation.pair_action_identity leaf_2 (fun D R s => (nm.nm D 3 R s ⟨by omega, dvd_rfl, P.iterate_R_ge_two s.1⟩).r) sl (structural_decomposition_at_index_34 approximation_main_estimate) (infl_bound_via_A g (by omega)) mod all

end fast_growing_bounds_algebraic.bounded_field_degree_framework.integral_dependence_proof

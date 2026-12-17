import Proofs.bounded_approximation_existence
import Proofs.submodule_lattice_bounds
import Proofs.top_level_main_result
import Proofs.special_element_embedding

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.Top.height_lattice_bounds
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.solution_constraints almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat)
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
theorem height_bound_for_meet_join {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (lv : F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : F.axiom_equivariance) {E : data_bundle_almost_complex_lattice_automorphic} (z : fast_growing_bounds_algebraic.gl_scaling_invariance.spectral_gap_data E normalized_valuation_ratio_diophantine_approximation_and_valuation) {q : ℕ} (_ : q ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (gamma_existence_2 : fast_growing_bounds_algebraic.bounded_approximation_properties_2.polynomial_set_property E q) {N₀ : ℕ}
    (_ : N₀ ≤ fast_growing_bounds_algebraic.A 80 normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∀ y (A B G H : nat_le_mul_class E.n) X,
    (∀ U ∈ [A, B, G, H], E.compatible_tau_lie U y ∧ ∃ N ≤ X + N₀, E.valuation_divisibility_property_bounded_integer_matrix_constructions U N) → E.compatible_tau_lie ((A ⊔ B ⊔ G) ⊓ H) y →
      ∃ N ≤ (X + 2) ^ fast_growing_bounds_algebraic.A 95 normalized_valuation_ratio_diophantine_approximation_and_valuation, E.valuation_divisibility_property_bounded_integer_matrix_constructions ((A ⊔ B ⊔ G) ⊓ H) N := by
  obtain ⟨c, PP, ⟨hc, R⟩, -, h1⟩ := gamma_existence_2
  obtain ⟨a, _, ha⟩ := main_result_instance_height_bounds_and_bounded_generators E normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound z
  have hk : ∀ X, ((q * (X + N₀) ^ 2 + 2) ^ a + 2) ^ a ≤ (X + 2) ^ fast_growing_bounds_algebraic.A 95 normalized_valuation_ratio_diophantine_approximation_and_valuation := fun X => by repeat' first | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.x_le_pow_A_j_R f_preserves_bound | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_›) | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_›) | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.semiconj_map f_preserves_bound | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.mod_p_map f_preserves_bound | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.pos_sqrt_matrix f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound
  intro y A B G H X h o
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((lv E 3).1 γ).1 hγ).1
  have s : ∀ U ∈ [A, B, G, H], bounded_rational_submodule (U.map (int_vec_to_rat γ).mulVecLin) (q * (X + N₀) ^ 2) := fun U m => by
    obtain ⟨o, N, b, d⟩ := h U m
    exact mono (bounded_approximation_properties.approximation_yields_bounded_solution (h1 P hP).1 _ _ N r (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g o).1 (bounded_lattice_approximation.map_preserves_dependence g d)).1 (by gcongr)
  have inv_apply_2 : ∀ x, (int_vec_to_rat γ⁻¹).mulVecLin ((int_vec_to_rat γ).mulVecLin x) = x := fun x =>
    (mulVec_mulVec x _ _).trans ((congrArg (· *ᵥ x) (gl_int_to_matrix_R_inv (R := ℚ) γ).2).trans (one_mulVec x))
  have s' := ((ha _ _ (height_sup_le_bounded_arithmetic_instances_3 (height_sup_le_bounded_arithmetic_instances_3 (s A (by simp)) (s B (by simp))) (s G (by simp)))).2 _ (s H (by simp))).1
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_inf _ (Function.LeftInverse.injective inv_apply_2)] at s'
  obtain ⟨N, nb, bounded_of_succ⟩ := (ha _ _ s').1 _ (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g o).1
  have := bounded_lattice_approximation.map_preserves_dependence (((lv E 3).1 γ⁻¹).1 (inv_mem hγ)).1 bounded_of_succ
  rw [← Submodule.map_comp, show (int_vec_to_rat γ⁻¹).mulVecLin ∘ₗ (int_vec_to_rat γ).mulVecLin = LinearMap.id from LinearMap.ext inv_apply_2,
    Submodule.map_id] at this
  exact ⟨N, nb.trans (hk _), this⟩
theorem top_has_height_one {n : ℕ} : bounded_rational_submodule (⊤ : nat_le_mul_class n) 1 := fun x _ => by
  rw [pi_eq_sum_univ' x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, Pi.single i 1, funext fun j => ?_, fun j => ?_⟩) <;>
    simp only [cast_vec_int_to_rat, Pi.single_apply] <;> split_ifs <;> simp
theorem abs_of_componentwise_bounded {n n' : ℕ} {a : vec_2 n ℤ} {a' : vec_2 n' ℤ} {Y : ℤ} (h : ∀ i, |a i| ≤ Y) (h' : ∀ i, |a' i| ≤ Y) (i) : |vec_concat a a' i| ≤ Y := by
  obtain ⟨i | i, rfl⟩ := (exp_decay_factor n n').surjective i <;> rw [sum_elim_inl_inr]
  exacts [h i, h' i]
theorem antisymmetric_map {n X Y : ℕ} {D D' : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class n} (f : vec_2 n ℚ →ₗ[ℚ] vec_2 D.n ℚ × vec_2 D'.n ℚ) (h : bounded_rational_submodule U X) (k : ∀ a : vec_2 n ℤ, (∀ i, |a i| ≤ X) →
    ∃ (d : ℚ) (b : vec_2 D.n ℤ) (b' : vec_2 D'.n ℤ), d ≠ 0 ∧ d • f (cast_vec_int_to_rat a) = (cast_vec_int_to_rat b, cast_vec_int_to_rat b') ∧ (∀ i, |b i| ≤ Y) ∧ ∀ i, |b' i| ≤ Y) :
    bounded_rational_submodule (linear_map_lift (U.map f)) Y := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.map_le_iff_le_comap.2 (lift_equiv h fun a u l => ?_))
  obtain ⟨d, b, b', d0, e, v, v'⟩ := k a l
  rw [Submodule.mem_comap, ← Submodule.smul_mem_iff _ d0, e]
  exact Submodule.subset_span ⟨⟨_, e ▸ Submodule.smul_mem _ d (Submodule.mem_map_of_mem u), rfl⟩, vec_concat b b', (block_diag_int_cast b b').symm, abs_of_componentwise_bounded v v'⟩
theorem cast_zero_is_zero {n : ℕ} : cast_vec_int_to_rat (0 : vec_2 n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem scaled_cardinality {R : ℕ} {D D' : data_bundle_almost_complex_lattice_automorphic} (s : fast_growing_bounds_algebraic.bounded_integral_element_bounded_integrality D R) {α : Matrix (Fin D'.n) (Fin D.n) ℚ} (q : fast_growing_bounds_algebraic.neighborhood_structure R α) {T : nat_le_mul_class D'.n} (t : bounded_rational_submodule T (fast_growing_bounds_algebraic.A 9 R)) :
    bounded_rational_submodule (linear_map_lift α.mulVecLin.graph) (fast_growing_bounds_algebraic.A 40 R) ∧ bounded_rational_submodule (linear_map_lift ((⊥ : nat_le_mul_class D.n).prod T)) (fast_growing_bounds_algebraic.A 40 R) ∧
      bounded_rational_submodule (linear_map_lift ((D.exists_commute (LinearMap.ker α.mulVecLin)).prod (⊥ : nat_le_mul_class D'.n))) (fast_growing_bounds_algebraic.A 40 R) := by
  have f_preserves_bound := s.1
  choose β bound_iterated k_leq_R_bound using fun i j => fast_growing_bounds_algebraic.approximation_valuation_bounds.span_element_scaling (q i j)
  have f_i_nonzero : (R.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have e : ∀ (x : vec_2 D.n ℚ) i, x ⬝ᵥ cast_vec_int_to_rat (β i) = R.factorial * (α *ᵥ x) i := fun x i => by
    simp only [mulVec, dotProduct, cast_vec_int_to_rat, bound_iterated, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨a, _, ha⟩ := main_result_instance_height_bounds_and_bounded_generators D R f_preserves_bound (fast_growing_bounds_algebraic.approximation_valuation_bounds.implies_galois_descent_iterated_bounds_4 s)
  obtain ⟨c, _, hc⟩ := centralizer_span_property f_preserves_bound s.2.1.1
  have := s.2.1.1
  have : R ≤ R := le_rfl
  rw [LinearMap.graph_eq_range_prod, LinearMap.range_eq_map, ← Submodule.map_inr, ← Submodule.map_inl]
  refine ⟨antisymmetric_map _ top_has_height_one fun x l => ⟨_, (R.factorial : ℤ) • x, fun i => x ⬝ᵥ β i, f_i_nonzero, ?_, fun i => ?_, fun i =>
    (extract_witness_from_existential_bounded_field_degree_framework l (k_leq_R_bound i)).trans (Int.ofNat_le.2 (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound))⟩, antisymmetric_map _ t fun x l => ⟨1, 0, x, one_ne_zero, by rw [one_smul, cast_zero_is_zero]; rfl,
      by simp, fun i => (l i).trans (Int.ofNat_le.2 (fast_growing_bounds_algebraic.gl_scaling_invariance.up le_rfl))⟩, antisymmetric_map _ ((ha _ _ (hc _ _ ⟨Set.range β, Set.forall_mem_range.2 k_leq_R_bound,
        fun x => ?_⟩)).2 ⊥ (show (⊥ : nat_le_mul_class D.n) ≤ _ from bot_le)).2 fun x l => ⟨1, x, 0, one_ne_zero, by rw [one_smul, cast_zero_is_zero]; rfl,
          fun i => (l i).trans (Int.ofNat_le.2 (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)), by simp⟩⟩
  · exact Prod.ext (funext fun i => by simp [cast_vec_int_to_rat]) (funext fun i => (e (cast_vec_int_to_rat x) i).symm.trans (by simp [cast_vec_int_to_rat, dotProduct]))
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (l i)).trans (Int.ofNat_le.2 (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound))
  · simp only [Set.forall_mem_range, e, mul_eq_zero, f_i_nonzero, false_or, LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply]
theorem main_result_height_lattice_bounds (lv : F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : F.axiom_equivariance) (map_compose_law : fast_growing_bounds_algebraic.approximation_valuation_bounds.prop_diophantine_approximation_bound) (pd : fast_growing_bounds_algebraic.approximation_valuation_bounds.pairing_property) : fast_growing_bounds_algebraic.approximation_valuation_bounds.prop_affine_map_bound := fun D D' α z R s s' sα sz p_lifts_to_ring gamma_existence_2 => by
  have subspace_family_trivial := map_compose_law D' R z s.1 s'.2.1.1 sz p_lifts_to_ring.exists_commute.2
  have commutator_x : ∀ x v, α *ᵥ ad D.L ℚ x *ᵥ v = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ v := fun x v => by
    rw [mulVec_mulVec, p_lifts_to_ring.lie, mulVec_mulVec]
  have complex_test_function : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ z ∈ D'.minimal_sub_object z := toR_mem_span_toR.1 (mem_real_span_sInf.2 fun _ => And.right)
  have ad_orthogonality : ∀ t ∈ D'.minimal_sub_object z, ∀ t' ∈ D'.minimal_sub_object z, ad D'.L ℚ t *ᵥ t' = 0 := fun t a t' b =>
    p_lifts_to_ring.exists_commute.2.le (Submodule.subset_span ⟨t, a, t', b, rfl⟩)
  have l : D'.minimal_sub_object z ≤ D'.exists_commute (LinearMap.range α.mulVecLin) := sInf_le ⟨subset_of_avoidance_set, orthogonality_implies_membership_avoidance_set (by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← coe_matrix_vecMul_commute, mulVec_mulVec, p_lifts_to_ring.exists_commute.1, zero_mulVec])⟩
  have cm : ∀ x, ∀ t ∈ D'.minimal_sub_object z, ad D'.L ℚ (α *ᵥ x) *ᵥ t = 0 := fun x t a => mem_iff_ad_zero.1 (l a) _ ⟨x, rfl⟩
  generalize D'.minimal_sub_object z = T at complex_test_function ad_orthogonality cm subspace_family_trivial
  have k_leq_R_bound : ∀ x x', ∀ t ∈ T, ∀ t' ∈ T, ad D'.L ℚ (α *ᵥ x + t) *ᵥ (α *ᵥ x' + t') = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x x' t a t' b => by
    rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, cm x t' b, ad_orthogonality t a t' b, ad_antisymmetric_simultaneous_diagonalization_lie t, cm x' t a, commutator_x, neg_zero, add_zero,
      add_zero, add_zero]
  have real_to_complex : ∀ (φ : ℝ →ₗ[ℚ] ℚ) y, φ ∘ (map_to_real_x α *ᵥ y + z) = α *ᵥ (φ ∘ y) + φ ∘ z := fun φ y => by
    rw [← qlinear_map_matrix_vecMul_commute]; exact funext fun _ => φ.map_add _ _
  let K := LinearMap.ker α.mulVecLin
  have k_le_pred_submodule : ∀ y ∈ D.X, D.good_sequence_properties (D.exists_commute K) y := fun y h => ⟨h, subset_of_avoidance_set, orthogonality_implies_membership_avoidance_set fun x hx => p_lifts_to_ring.ker x hx y h⟩
  have no : ∀ y ∈ D.X, (diag_combine D D').compatible_tau_lie (linear_map_lift α.mulVecLin.graph) (vec_concat y (map_to_real_x α *ᵥ y + z)) ∧
      (diag_combine D D').compatible_tau_lie (linear_map_lift ((⊥ : nat_le_mul_class D.n).prod T)) (vec_concat y (map_to_real_x α *ᵥ y + z)) ∧
      (diag_combine D D').compatible_tau_lie (linear_map_lift ((D.exists_commute K).prod (⊥ : nat_le_mul_class D'.n))) (vec_concat y (map_to_real_x α *ᵥ y + z)) := fun y h => by
    have h' := p_lifts_to_ring.mem y h
    refine ⟨product_structure_membership h h' (fun p a q b => ?_) fun q b φ => ?_, product_of_memberships (bounded_lattice_approximation.trivial_submodule_point_properties h) (predicate_iff.2 ⟨h', fun t a t' b => ?_,
      fun t a φ => ?_⟩), product_of_memberships (strong_implies_weak_condition (k_le_pred_submodule y h)) (bounded_lattice_approximation.trivial_submodule_point_properties h')⟩
    · rw [LinearMap.mem_graph_iff] at a b ⊢
      rw [a, b]; exact (commutator_x _ _).symm
    · rw [LinearMap.mem_graph_iff] at b ⊢
      rw [b, real_to_complex]; simpa only [add_zero, mulVecLin_apply] using k_leq_R_bound (φ ∘ y) q.1 _ (complex_test_function φ) 0 T.zero_mem
    · rw [ad_orthogonality t a t' b]; exact zero_mem _
    · rw [real_to_complex, ad_additive_adjoint_structure_constants, add_mulVec, cm _ t a, ad_orthogonality _ (complex_test_function φ) t a, add_zero]; exact zero_mem _
  obtain ⟨n1, shift_two, degree_triple⟩ := no _ (mem_connectedComponentIn D.mem)
  have sp := pd D D' R s s'
  have f_preserves_bound := sp.1
  obtain ⟨a, _, ha⟩ := main_result_instance_height_bounds_and_bounded_generators _ _ f_preserves_bound (fast_growing_bounds_algebraic.approximation_valuation_bounds.implies_galois_descent_iterated_bounds_4 sp)
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := scaled_cardinality s sα subspace_family_trivial
  have : fast_growing_bounds_algebraic.A 40 R ≤ fast_growing_bounds_algebraic.A 39 (fast_growing_bounds_algebraic.A 1 R) := (fast_growing_bounds_algebraic.gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence (j := 39) (k := 1)).ge
  have u : (fast_growing_bounds_algebraic.A 40 R + 2) ^ a ≤ fast_growing_bounds_algebraic.A 50 (fast_growing_bounds_algebraic.A 1 R) := by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  obtain ⟨height_bound_implications, bound_iterated, d1⟩ := (ha _ _ t1).1 _ n1
  obtain ⟨N2, padic_valuation_prop, d2⟩ := (ha _ _ t2).1 _ shift_two
  obtain ⟨projective_three_points, card_le_two_pow_T, d3⟩ := (ha _ _ sum_bounded_by_next_growth).1 _ degree_triple
  have hk := height_bound_for_meet_join f_preserves_bound lv action_preserves_subspace_and_rank (fast_growing_bounds_algebraic.approximation_valuation_bounds.implies_galois_descent_iterated_bounds_4 sp) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) gamma_existence_2 (fast_growing_bounds_algebraic.gl_scaling_invariance.up (fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound (bound_iterated.trans u) (padic_valuation_prop.trans u)) (fast_growing_bounds_algebraic.gl_scaling_invariance.up (card_le_two_pow_T.trans u))))
  clear bound_iterated padic_valuation_prop card_le_two_pow_T u ha
  refine ⟨_, (fast_growing_bounds_algebraic.gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence (j := 95) (k := 1)).le.trans (fast_growing_bounds_algebraic.gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)), fun y h N' ⟨V, a1, a2, d⟩ => ?_⟩
  obtain ⟨n1, shift_two, degree_triple⟩ := no y h
  let U := D.exists_commute K ⊓ (V ⊔ T).comap α.mulVecLin
  have key : ∀ x ∈ U, ∀ x' ∈ U, ∃ u ∈ V, ∃ u' ∈ V, ad D'.L ℚ u *ᵥ u' = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x hx x' hx' => by
    obtain ⟨u, a, t, b, e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨u', a', t', b', e'⟩ := Submodule.mem_sup.1 hx'.2
    exact ⟨u, a, u', a', by
      rw [eq_add_neg_of_add_eq e, eq_add_neg_of_add_eq e']; exact k_leq_R_bound x x' _ (neg_mem b) _ (neg_mem b')⟩
  have h_shift : D.good_sequence_properties U y := ⟨h, fun x hx x' hx' => ⟨subset_of_avoidance_set x hx.1 x' hx'.1, by
      obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
      exact Submodule.mem_sup_left (show α *ᵥ _ ∈ V from e ▸ a1.2.1 u a u' a')⟩,
    toR_mem_span_toR.2 fun φ => ⟨toR_mem_span_toR.1 (k_le_pred_submodule y h).2.2 φ, show α *ᵥ _ ∈ V ⊔ T from eq_sub_of_add_eq (real_to_complex φ y).symm ▸
      sub_mem (Submodule.mem_sup_left (toR_mem_span_toR.1 a1.2.2 φ)) (Submodule.mem_sup_right (complex_test_function φ))⟩⟩
  have e : (linear_map_lift α.mulVecLin.graph ⊔ linear_map_lift ((⊥ : nat_le_mul_class D.n).prod V) ⊔ linear_map_lift ((⊥ : nat_le_mul_class D.n).prod T)) ⊓ linear_map_lift ((D.exists_commute K).prod ⊥) =
      linear_map_lift (U.prod ⊥) := by
    rw [product_map_preserves_sup, product_map_preserves_sup, product_map_preserves_inf]
    refine congrArg linear_map_lift (Submodule.ext fun p => ⟨fun ⟨a, b⟩ => ⟨⟨b.1, ?_⟩, b.2⟩, fun ⟨a, b⟩ => ⟨?_, a.1, b⟩⟩)
    · obtain ⟨_, a', t, ht, rfl⟩ := Submodule.mem_sup.1 a
      obtain ⟨g, hg, u, hu, rfl⟩ := Submodule.mem_sup.1 a'
      have : α.mulVecLin (g.1 + u.1 + t.1) = -(u.2 + t.2) := by
        rw [show u.1 = 0 from hu.1, show t.1 = 0 from ht.1, add_zero, add_zero, ← (LinearMap.mem_graph_iff _ _).1 hg,
          eq_neg_iff_add_eq_zero, ← add_assoc]
        exact b.2
      exact show α.mulVecLin (g.1 + u.1 + t.1) ∈ V ⊔ T from this ▸ neg_mem (Submodule.add_mem_sup hu.2 ht.2)
    · obtain ⟨u, hu, t, ht, e⟩ := Submodule.mem_sup.1 a.2
      have : p = (p.1, u + t) + (0, -u) + (0, -t) := Prod.ext (by simp) ((show p.2 = 0 from b).trans (by simp))
      exact this ▸ Submodule.add_mem_sup (Submodule.add_mem_sup ((LinearMap.mem_graph_iff _ _).2 e) ⟨rfl, neg_mem hu⟩)
        ⟨rfl, neg_mem ht⟩
  have o := product_of_memberships (strong_implies_weak_condition h_shift) (bounded_lattice_approximation.trivial_submodule_point_properties a1.1)
  rw [← e] at o
  obtain ⟨N, nb, bounded_of_succ⟩ := hk _ _ _ _ _ N' (List.forall_mem_cons.2 ⟨⟨n1, height_bound_implications, by omega, d1⟩, List.forall_mem_cons.2
    ⟨⟨product_of_memberships (bounded_lattice_approximation.trivial_submodule_point_properties h) (strong_implies_weak_condition a1), N', by omega, bottom_product_avoidance d⟩, List.forall_mem_cons.2 ⟨⟨shift_two, N2, by omega, d2⟩,
      List.forall_mem_singleton.2 ⟨degree_triple, projective_three_points, by omega, d3⟩⟩⟩⟩) o
  rw [e] at bounded_of_succ
  refine ⟨N, ⟨U, h_shift, fun x hx x' hx' => ?_, rat_matrix_integer_lift bounded_of_succ⟩, nb⟩
  obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
  have l' : D'.minimal_sub_object (map_to_real_x α *ᵥ y + z) ≤ (D.minimal_sub_object y).map α.mulVecLin ⊔ T := sInf_le ⟨fun p hp q hq => by
      obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
      obtain ⟨_, ⟨m', hm', rfl⟩, t', ht', rfl⟩ := Submodule.mem_sup.1 hq
      exact Submodule.mem_sup_left ⟨_, (projection_satisfies_relation h).2.1 m hm m' hm', (k_leq_R_bound m m' t ht t' ht').symm⟩,
    toR_mem_span_toR.2 fun φ => real_to_complex φ y ▸ Submodule.add_mem_sup ⟨_, toR_mem_span_toR.1 (projection_satisfies_relation h).2.2 φ, rfl⟩ (complex_test_function φ)⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, e'⟩ := Submodule.mem_sup.1 (l' (a2 u a u' a'))
  have c := sub_mem (subset_of_avoidance_set x hx.1 x' hx'.1) ((sInf_le (k_le_pred_submodule y h).2 : D.minimal_sub_object y ≤ _) hm)
  have f : α *ᵥ (ad D.L ℚ x *ᵥ x' - m) = t := by rw [mulVec_sub, ← e, ← e']; exact add_sub_cancel_left _ _
  rw [show ad D.L ℚ x *ᵥ x' = m from sub_eq_zero.1 ?_]
  · exact hm
  generalize ad D.L ℚ x *ᵥ x' - m = w at c f
  refine bounded_lattice_approximation.lie_module_property (U := ⊤) ⟨h, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩ trivial fun v _ => ?_
  rw [ad_trace_bilinear_form]
  refine (isNilpotent_trace_of_isNilpotent ⟨2, ext_of_mulVec_single fun i => ?_⟩).eq_zero
  rw [pow_two, zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie w, neg_eq_zero]
  refine mem_iff_ad_zero.1 c _ (show α *ᵥ _ = 0 from ?_)
  rw [commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie w, mulVec_neg, commutator_x, f, cm _ t ht, neg_zero, mulVec_zero]
end almost_complex_lattice_automorphic.Top.height_lattice_bounds
namespace almost_complex_lattice_automorphic.Top.top_level_consequences
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
theorem conditional_main_property_a_unconditional : fast_growing_bounds_algebraic.approximation_valuation_bounds.conditional_main_property_a := fun pd opaque_theorem_11 dg F S g nm transfer_of_property_G re modular_form_norm_estimates D R s => by
  obtain ⟨D', α, z, U, p_lifts_to_ring, ite_choice, sα, sz, im⟩ := transfer_of_property_G D R s
  obtain ⟨a, a1, ha⟩ := modular_form_norm_estimates D' U _ ite_choice
  have s' := ite_choice.2.2.choose_spec.1.1
  have l := fast_growing_bounds_algebraic.approximation_valuation_bounds.eval_le_constant_bound g
  replace s := fast_growing_bounds_algebraic.approximation_valuation_bounds.monotone_in_rank_bound s (l R)
  replace sz : fast_growing_bounds_algebraic.coordinate_integrality ℝ (F R) z := fun j => sz j.1
  have sp := fast_growing_bounds_algebraic.approximation_valuation_bounds.monotone_in_rank_bound (pd D D' _ s s') ((fast_growing_bounds_algebraic.gl_scaling_invariance.up le_rfl).trans (g.le _))
  replace s := fast_growing_bounds_algebraic.approximation_valuation_bounds.monotone_in_rank_bound s (l _)
  replace s' := fast_growing_bounds_algebraic.approximation_valuation_bounds.monotone_in_rank_bound s' (l _)
  replace sz := fast_growing_bounds_algebraic.approximation_valuation_bounds.valuation_bound_monotone_in_radius sz (l _)
  replace sα := fast_growing_bounds_algebraic.approximation_valuation_bounds.square_upper_bound sα (l _)
  have m_divisible_by_three : fast_growing_bounds_algebraic.OpSubgroupStructure 3 (F (F R)) := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions (F (F (F R))) := s.1.trans (l _)
  have hb := dg D D' _ _ α z _ f_preserves_bound (nm.nm D 3 _ s m_divisible_by_three).r (nm.nm D' 3 _ s' m_divisible_by_three).r (nm.nm D' 3 _ s' m_divisible_by_three).ζ p_lifts_to_ring.mem
    (nm.to_onnf_abbrev D D' α z 3 3 _ s s' m_divisible_by_three m_divisible_by_three sα sz ⟨p_lifts_to_ring.lie, p_lifts_to_ring.exists_commute, p_lifts_to_ring.mem⟩)
  obtain ⟨c, _, hc⟩ := opaque_theorem_11 D D' α z _ (fast_growing_bounds_algebraic.approximation_valuation_bounds.monotone_in_rank_bound s (l _)) (fast_growing_bounds_algebraic.approximation_valuation_bounds.monotone_in_rank_bound s' (l _)) (fast_growing_bounds_algebraic.approximation_valuation_bounds.square_upper_bound sα (l _)) (fast_growing_bounds_algebraic.approximation_valuation_bounds.valuation_bound_monotone_in_radius sz (l _)) p_lifts_to_ring (re _ _ _ sp le_rfl)
  replace a1 := a1.trans (l _)
  have : fast_growing_bounds_algebraic.A 20 (F (F (F R))) ≤ fast_growing_bounds_algebraic.A 20 (F (F (F R))) := le_rfl
  have o : ((fast_growing_bounds_algebraic.A 20 (F (F (F R))) + 1) * a + 2) * c ≤ fast_growing_bounds_algebraic.iterate_99 F R := fast_growing_bounds_algebraic.approximation_valuation_bounds.bound_witness g (i := 3) (show _ ≤ fast_growing_bounds_algebraic.A 120 (F (F (F R))) from by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  generalize fast_growing_bounds_algebraic.A 20 (F (F (F R))) = b at hb o
  intro y k η i h
  obtain ⟨k', -, d, i', h'⟩ := hb y k η i h
  obtain ⟨N', x', n'⟩ := ha _ (im y i.1) k' _ i' h'
  obtain ⟨N, x, n⟩ := hc y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have e := h.1
  replace d : (Module.finrank ℚ k' : ℝ) ≤ b * Module.finrank ℚ k := by exact_mod_cast d
  replace n : (N : ℝ) ≤ (N' + 2) ^ c := by exact_mod_cast n
  have index_three : (0 : ℝ) ≤ b := b.cast_nonneg
  have kappa_injective : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have l : (Module.finrank ℚ k' : ℝ) + b * (η + 1) + 2 ≤ (b + 1) * (Module.finrank ℚ k + η + 2) := by nlinarith
  have t : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := by linarith
  replace n' := n'.trans (pow_le_pow_left₀ (by positivity) l a)
  generalize (Module.finrank ℚ k : ℝ) + η + 2 = T at t n'
  have u : (b + 1 : ℝ) ≤ T ^ b :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self (n := b)) (pow_le_pow_left₀ zero_le_two t b)
  have v : (N' : ℝ) ≤ T ^ ((b + 1) * a) := n'.trans (by rw [pow_mul, pow_succ]; gcongr)
  have w : 1 ≤ T ^ ((b + 1) * a) := one_le_pow₀ (by linarith)
  have s : 4 ≤ T ^ 2 := by nlinarith
  refine n.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) o))
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end almost_complex_lattice_automorphic.Top.top_level_consequences
namespace almost_complex_lattice_automorphic.Top.special_element_embedding
open Module Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
theorem hom_zero_case {D D' : data_bundle_almost_complex_lattice_automorphic} {α} (h : D.Hom D' α) : fast_growing_bounds_algebraic.compatible_embedding_structure D D' α 0 :=
  have l : D'.minimal_sub_object 0 ≤ ⊥ := sInf_le ⟨(bounded_lattice_approximation.trivial_submodule_point_properties (mem_connectedComponentIn D'.mem)).2.1, zero_mem _⟩
  ⟨h.1, ⟨by rw [ad_zero_simultaneous_diagonalization_lie, Matrix.zero_mul], bottom_iff_le_closure.2 (l.trans bot_le)⟩, fun y hy => by rw [add_zero]; exact h.2 y hy⟩
theorem zero_vector_satisfies_property {n R : ℕ} (b : fast_growing_bounds_algebraic.growth_param_conditions R) : fast_growing_bounds_algebraic.coordinate_integrality ℝ R (0 : vec_2 n ℝ) := fun _ => fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (le_trans (by decide) b)
theorem of_commute_condition : fast_growing_bounds_algebraic.approximation_valuation_bounds.prop_implication_affine_bound := by
  intro dg F S g nm D D' α R s s' q h
  have m_divisible_by_three : fast_growing_bounds_algebraic.OpSubgroupStructure 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions (F R) := s.1.trans (fast_growing_bounds_algebraic.approximation_valuation_bounds.eval_le_constant_bound g _)
  have hc := dg D D' _ _ α 0 _ f_preserves_bound (nm.nm D 3 _ s m_divisible_by_three).r (nm.nm D' 3 _ s' m_divisible_by_three).r (nm.nm D' 3 _ s' m_divisible_by_three).ζ (hom_zero_case h).mem
    (nm.to_onnf_abbrev D D' α 0 3 3 _ s s' m_divisible_by_three m_divisible_by_three q (zero_vector_satisfies_property s.1) (hom_zero_case h))
  have o : fast_growing_bounds_algebraic.A 20 (F R) + 1 ≤ fast_growing_bounds_algebraic.iterate_99 F R := fast_growing_bounds_algebraic.approximation_valuation_bounds.bound_witness g (i := 1) (fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound (j := 20) le_rfl (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (a := 1) (by decide)))
  generalize fast_growing_bounds_algebraic.A 20 (F R) = c at hc o
  refine ⟨c + 1, o, fun y k η a b => ?_⟩
  obtain ⟨k', c1, c2, abs_le_one_cases, -, s, s0, main_result_step_three⟩ := hc y k η a b
  rw [add_zero] at abs_le_one_cases main_result_step_three
  have h0 := b.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e : (c : ℝ) ≤ (finrank ℚ k + η + 2) ^ c :=
    (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) c)
  exact ⟨k', c1, c2.trans (Nat.mul_le_mul_right _ c.le_succ), abs_le_one_cases, by positivity, s, s0, fun i => ⟨(main_result_step_three i).1, (main_result_step_three i).2.1,
    fun σ => ((main_result_step_three i).2.2 σ).trans (Real.exp_le_exp.2 ((mul_le_mul e (by linarith) (by linarith) (by positivity)).trans_eq
      (pow_succ _ c).symm))⟩⟩
theorem tendsto_pow_zero_of_eps : fast_growing_bounds_algebraic.approximation_valuation_bounds.prop_implication_canonical_bound := fun cl F S g nm D R s c₀ => by
  have m_divisible_by_three : fast_growing_bounds_algebraic.OpSubgroupStructure 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have p : 1 ≤ R := le_trans (by decide) s.1
  have := nm.to_onnf_abbrev D D 1 0 3 3 _ s s m_divisible_by_three m_divisible_by_three (fun i j => by
    rw [one_apply]; split_ifs; exacts [by simpa using fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.alpha_k_is_integer (K := ℚ) (c := 1) (by simpa) p, fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds p]) (zero_vector_satisfies_property s.1)
    (hom_zero_case ⟨fun x => by rw [one_mul, mul_one, one_mulVec], fun y h => by rwa [show (1 : sq_matrix D.n ℚ).map _ = 1 from coe_matrix_one, one_mulVec]⟩)
  simp only [coe_matrix_one, one_mulVec, add_zero] at this
  exact (cl D _ _ (s.1.trans (fast_growing_bounds_algebraic.approximation_valuation_bounds.eval_le_constant_bound g _)) (nm.nm D 3 _ s m_divisible_by_three).r this c₀).imp fun _ h =>
    ⟨fun P m => fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.mv_poly_height_bound_mono (h.1 P m) (fast_growing_bounds_algebraic.approximation_valuation_bounds.bound_witness g (i := 1) le_rfl), h.2⟩
end almost_complex_lattice_automorphic.Top.special_element_embedding

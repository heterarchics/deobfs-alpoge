import Mathlib
import Proofs.reindex_structure_transfer
import Proofs.homogeneous_poly_degree_bounds
import Proofs.homogenize_polynomial_ideal
import Proofs.block_diagonalization_bound
import Proofs.transcendence_degree_bounds_7
import Proofs.aeval_filtered_submodule_bound
import Proofs.transcendence_degree_derivations
import Proofs.adelic_cover_integral_basis
import Proofs.algebraic_group_decomposition
import Proofs.bounded_lattice_approximation_2
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.U.main_hypotheses_bundle_automorphic_transfer_framework_2
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic MvPolynomial Finset approximation_growth_bounds.U.iterate_covering_property
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix)
open good_triples_height (parametric_algebraic_dependence)

theorem busy_beaver_bound_by_ackermann (k x : ℕ) : approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, approximation_growth_bounds.tower_succ_recurrence, pow_add]
    have h1 : 2 ^ approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega

theorem E_function_bound_by_ackermann (R : ℕ) : approximation_growth_bounds.E 1 R ≤ ack 6 R := by
  show approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness R R ≤ ack 6 R
  exact (busy_beaver_bound_by_ackermann R R).trans ((ack_mono_right 4 (show R + R ≤ ack 2 R by rw [ack_two]; omega)).trans
    (ack_ack_lt_ack_max_add_two 4 2 R).le)

theorem U_implies {A κ : Type} {θ : A → κ → ℂ} {w ω : ℕ} {W : Set A} (h : approximation_growth_bounds.U.iterate_covering_property.integral_power_series_subring θ w ω W) : parametric_algebraic_dependence θ w ω W := fun c =>
  let ⟨_, P, p1, p2, ⟨⟨k, matrix_right_inverse, matrix_left_inverse⟩, two_pow_le_ack_three⟩, pow_four_le_two_pow⟩ := h c; ⟨P, p2, ⟨⟨k, matrix_right_inverse.trans (Nat.cast_le.1 p1), matrix_left_inverse⟩, two_pow_le_ack_three⟩, pow_four_le_two_pow⟩

theorem iterate_bound_by_composition_ackermann_dominated_approximation {f : ℕ → ℕ} (f1 : Monotone f) (lift_to_zmod_p_pow : ∀ x, approximation_growth_bounds.E 1 x ≤ f x) :
    ∀ k y, (fun e => approximation_growth_bounds.E 1 (f e))^[k] y ≤ f^[2 * k] y := by
  intro k y
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact (lift_to_zmod_p_pow _).trans (f1 (f1 ih))

theorem from_pointwise_ackermann_dominated_approximation (hX : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility), matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization (C.θ 3)) D.X) : iterate_covering_property := by
  rintro D C b f hb hr hd f1 f_i_nonzero conditional_select δ V ⟨𝒢, g1, hV⟩
  have hM : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting D.X (C.θ 3) (C.𝒯 3) := (C.base 3 (by norm_num) (by norm_num)).1.model
  have fx : approximation_growth_bounds.symplectic_structure := approximation_growth_bounds.of_lb_and
  have hb' : approximation_growth_bounds.growth_param_conditions b := hb
  have hn : Fintype.card (Fin (C.r 3)) ≤ b := by simpa using hr
  have hE := good_triples_height.A.linear_relation_at_power_level fx hM (hX D C) (Nat.add_le_add_right hn 2) (good_triples_height.A.parametric_algebraic_dependence.mono hd (Nat.le_add_right b 2))
  have bound_iterated : (b + 2) ^ good_triples_height.A.ceil_t_pow (Fintype.card (Fin (C.r 3))) + 1 ≤ approximation_growth_bounds.E 1 b :=
    approximation_growth_bounds.le_one_of_le_enum hb' (approximation_growth_bounds.Le.add (approximation_growth_bounds.Le.pow (approximation_growth_bounds.Le.add (.le_of_le_R le_rfl) .rational_num_bound)
      (approximation_growth_bounds.Le.mul (approximation_growth_bounds.Le.pow .rational_num_bound (approximation_growth_bounds.Le.mul (approximation_growth_bounds.Le.add (.le_of_le_R hn) .rational_num_bound) (approximation_growth_bounds.Le.add (.le_of_le_R hn) .rational_num_bound)))
        (approximation_growth_bounds.Le.pow (approximation_growth_bounds.Le.add (.le_of_le_R hn) .rational_num_bound) .rational_num_bound))) .rational_num_bound)
  generalize (b + 2) ^ good_triples_height.A.ceil_t_pow (Fintype.card (Fin (C.r 3))) = b₀ at hE bound_iterated
  have e : Fin (C.r 3) ≃ Fin (C.r 3) := Equiv.refl _
  have hn' : C.r 3 ≤ b := hr
  have f2 : ∀ x, x ≤ f x := fun x => (lt_ack_right 6 x).le.trans (f_i_nonzero x)
  have lift_to_zmod_p_pow : ∀ x, approximation_growth_bounds.E 1 x ≤ f x := fun x => (E_function_bound_by_ackermann x).trans (f_i_nonzero x)
  have x1 : δ + b ≤ approximation_growth_bounds.E 1 (δ + b) := approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 (δ + b)
  have c0_prime_bound : b₀ + 1 ≤ approximation_growth_bounds.E 1 (δ + b) := bound_iterated.trans (approximation_growth_bounds.E_monotone 1 (Nat.le_add_left b δ))
  have index_three : 65536 ≤ b := hb
  generalize hx₀ : approximation_growth_bounds.E 1 (δ + b) = x₀ at x1 c0_prime_bound
  have u := approximation_growth_bounds.U.iterate_covering_property.rational_num_bound (n := C.r 3) hb' hn' f1 f2 (show b ≤ x₀ by omega)
  have sY : ∀ W, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (matrix_quadratic_form_bounds.F.theta_specialization (C.θ 3)) D.is_toric_image_set V W → W ⊆ D.X := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q q_bracket_bound pm_identity ev_negation_identity using fun W (h : matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (matrix_quadratic_form_bounds.F.theta_specialization (C.θ 3)) D.is_toric_image_set V W) => approximation_growth_bounds.U.iterate_covering_property.span_membership_set fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f d → 1 ≤ d →
      (∀ W, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (matrix_quadratic_form_bounds.F.theta_specialization (C.θ 3)) D.is_toric_image_set V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin (C.r 3)) ℂ), Fs.card ≤ f d ∧ (∀ F ∈ Fs, transcendence_approximation_main.is_pull_family ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f d)
        univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (matrix_quadratic_form_bounds.F.theta_specialization (C.θ 3)) D.is_toric_image_set V W}, p < r → ∃ F ∈ Fs, F ∈ r :=
    fun {d p} G a1 a2 a3 a_le_t_minus_invR_times_J_with_Q =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, a_le_t_minus_invR_times_J_with_Q W h l⟩⟩
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := transcendence_approximation_main.ideal_decomposition_implies_prime_chain_bound (transcendence_approximation_main.implication_chain transcendence_approximation_main.approximate_derivation_structure transcendence_approximation_main.comm_square_over_spec) (C.r 3) x₀ ⊤ f
    (q '' {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (matrix_quadratic_form_bounds.F.theta_specialization (C.θ 3)) D.is_toric_image_set V W}) (by omega) (by omega) f1 f2 (Set.forall_mem_image.2 q_bracket_bound)
    fun d p hd hp hR => by
      by_cases ex : ∃ W, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (matrix_quadratic_form_bounds.F.theta_specialization (C.θ 3)) D.is_toric_image_set V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, w_of_EE_identity, w_of_WEx_identity⟩ := ex
      obtain ⟨τ, hτ⟩ := w_of_EE_identity.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := approximation_growth_bounds.U.iterate_covering_property.negated_fin_embedding fx hM hE (show b₀ + 1 ≤ d by omega) e hp hR hτ (sY _ w_of_EE_identity hτ) w_of_WEx_identity.le
        (ev_negation_identity _ w_of_EE_identity)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (pm_identity W h) (ev_negation_identity W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, matrix_right_inverse, matrix_left_inverse⟩, -⟩, ⟨σ, s1, s2⟩, cancellation_mod_three⟩ := conditional_select d V' v1 (U_implies v3)
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k matrix_left_inverse).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (matrix_left_inverse.totalDegree_le.trans matrix_right_inverse)) (by omega) fun W h l => (ev_negation_identity W h Θ k matrix_left_inverse).2 ?_
        have c1 : W ⊆ V' := approximation_growth_bounds.U.iterate_covering_property.vanishing_transfer_implies_subset v1.1 h.1.1 fun Q k a b => (ev_negation_identity W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine cancellation_mod_three W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (approximation_growth_bounds.U.iterate_covering_property.integral_lub_minimal (pm_identity W h) (ev_negation_identity W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, matrix_left_inverse⟩, -⟩ := g1 P a
        exact (v2 P k matrix_left_inverse).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, matrix_right_inverse, matrix_left_inverse⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (matrix_left_inverse.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (ev_negation_identity W h P k matrix_left_inverse).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization (C.θ 3)) W → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization (C.θ 3)) W' →
      approximation_growth_bounds.U.iterate_covering_property.compatibility_condition_extension_data_boundedness (C.θ 3) e r W → approximation_growth_bounds.U.iterate_covering_property.compatibility_condition_extension_data_boundedness (C.θ 3) e r W' → W = W' := fun a b c d =>
    (approximation_growth_bounds.U.iterate_covering_property.vanishing_transfer_implies_subset b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (approximation_growth_bounds.U.iterate_covering_property.vanishing_transfer_implies_subset a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (matrix_quadratic_form_bounds.F.theta_specialization (C.θ 3)) D.is_toric_image_set V W} := fun W h W' h' z =>
    eq h.1 h'.1 (ev_negation_identity W h) (z ▸ ev_negation_identity W' h')
  have double_submodule_via_product : x₀ ≤ (fun e => approximation_growth_bounds.E 1 (f e))^[b + 2] x₀ :=
    Function.monotone_iterate_of_id_le (f := fun e => approximation_growth_bounds.E 1 (f e))
    (fun e => (f2 e).trans (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 _)) (Nat.zero_le (b + 2)) x₀
  have triple_product_of_t_minus_one_is_zero : (fun e => approximation_growth_bounds.E 1 (f e))^[b + 2] x₀ ≤ f^[3 * b + 9] (δ + b) := by
    have h4 : x₀ ≤ f (δ + b) := by rw [← hx₀]; exact lift_to_zmod_p_pow _
    refine ((iterate_bound_by_composition_ackermann_dominated_approximation f1 lift_to_zmod_p_pow (b + 2) x₀).trans ((f1.iterate _) h4)).trans ?_
    rw [← Function.iterate_succ_apply f]
    exact Function.monotone_iterate_of_id_le f2 (by omega) (δ + b)
  generalize sym_implies : (fun e => approximation_growth_bounds.E 1 (f e))^[b + 2] x₀ = ω at u double_submodule_via_product triple_product_of_t_minus_one_is_zero
  refine ⟨t1.of_finite_image inj, ?_, fun W h => ?_⟩
  · have := (inj.ncard_image.ge.trans t2).trans (u.trans triple_product_of_t_minus_one_is_zero)
    exact_mod_cast this
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := approximation_growth_bounds.U.iterate_covering_property.negated_fin_embedding fx hM hE (show b₀ + 1 ≤ ω by omega) e (q_bracket_bound W h) (transcendence_approximation_main.R.monotone_property_in_exponent
    ((Nat.le_self_pow (by positivity) _).trans u) (sum_bounded_by_next_growth _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (ev_negation_identity W h)
  · exact absurd (a3 _ W (sY W h) (pm_identity W h) (ev_negation_identity W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (ev_negation_identity W h) v2
    intro c
    obtain ⟨e', P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := v3 c
    exact ⟨e', P, p1.trans (by exact_mod_cast triple_product_of_t_minus_one_is_zero), p2, two_pow_le_ack_three, pow_four_le_two_pow⟩

theorem F_property_from_axioms (al : almost_complex_lattice_automorphic.master_axioms) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) :
    matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization (C.θ 3)) D.X := by
  obtain ⟨B, -⟩ := C.base 3 (by norm_num) (by norm_num)
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set ⊤ D.y₀) = D.X := by
    refine Set.Subset.antisymm ?_ fun x h => almost_complex_lattice_automorphic.bounded_lattice_approximation.subset_of_saturation _ _ ⟨h, almost_complex_lattice_automorphic.L.mem_real_span_top⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    exact almost_complex_lattice_automorphic.bounded_lattice_approximation.action_preserves_parabolic (((lv D 3).1 γ).1 a).1 b.1
  have h := (al D 3 _ _ _ (by norm_num) (by norm_num) B ⊤ D.y₀
    (almost_complex_lattice_automorphic.L.strong_implies_weak_condition ⟨x0, fun _ _ _ _ => trivial, almost_complex_lattice_automorphic.L.mem_real_span_top⟩)).1
  rwa [e] at h

theorem from_axioms (al : almost_complex_lattice_automorphic.master_axioms) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) : iterate_covering_property := from_pointwise_ackermann_dominated_approximation (F_property_from_axioms al lv)

end fast_growing_bounds_algebraic.U.main_hypotheses_bundle_automorphic_transfer_framework_2

import Proofs.orbit_decomposition_hypotheses
import Proofs.group_action_composition
import Proofs.coproduct_map_properties
import Proofs.analytic_lie_extension
import Proofs.parameter_relation_monotone
import Proofs.bounded_complex_properties_2
import Proofs.bounded_equivalence_classes

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.H.algebraic_structure_lift
open Matrix almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.K.P
open fast_growing_bounds_algebraic (growth_param_conditions A fast_growing_structure iterate_99 complex_invariance bounded_integral_element_bounded_integrality uniform_filtration_lift_structure pair_in_scaled_fiber_product base_scale_factor derivation_basis_structure)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds rational_theta_series)
open matrix_quadratic_form_bounds.F (theta_specialization dim)

theorem one_2 {P κ ι : Type} [Fintype κ] [Countable ι] {X W : Set P} {θ : P → κ → ℂ} {𝒯} (p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms) (unit_shift_lemma : matrix_quadratic_form_bounds.F.base_case_prop)
    (m : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X θ 𝒯) (w : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W) (C : ι → Set P) {d : ℕ}
    (h : ∀ p ∈ W, ∃ i, p ∈ C i ∧ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) (C i) ∧ dim X (theta_specialization θ) (C i) ≤ d) : ∃ i, W ⊆ C i ∧ dim X (theta_specialization θ) (C i) ≤ d := by
  choose! s hs using fun i (c : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) (C i)) => ((unit_shift_lemma _ _ X θ).1 _ c).1
  obtain ⟨p, a, b⟩ := (p2 _ _ X θ 𝒯 m).1 W (⋃ i, (Subfield.closure (s i : Set ℂ) : Set ℂ)) w (Set.countable_iUnion fun i =>
    Set.countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))))
  obtain ⟨i, c, d, e⟩ := h p a
  obtain ⟨T, t, o⟩ := hs i d
  refine ⟨i, fun z y => o.ge ⟨(b y).1, fun f u => (b y).2 f ?_ ((o.le c).2 f u)⟩, e⟩
  obtain ⟨k, Q, h1, h2, h3⟩ := t u
  exact ⟨k, Q, h1, fun m => Set.mem_iUnion.2 ⟨i, h2 m⟩, h3⟩
theorem to_onnf_abbrev {F S} (N : uniform_filtration_lift_structure F S) {D E : data_bundle_almost_complex_lattice_automorphic} {M R : ℕ} (d : bounded_integral_element_bounded_integrality D R) (d' : bounded_integral_element_bounded_integrality E R) (l : fast_growing_bounds_algebraic.OpSubgroupStructure M R) (c : Fin D.n → Fin E.n)
    (h : ∀ x y : vec_2 E.n ℚ, (fun a => (ad E.L ℚ x *ᵥ y) (c a)) = ad D.L ℚ (fun a => x (c a)) *ᵥ fun a => y (c a))
    (m : ∀ z ∈ E.X, (fun a => z (c a)) ∈ D.X) : complex_invariance (F R) (pair_in_scaled_fiber_product E.X ((S.C E).θ 3) fun z => (S.C D).θ M fun a => z (c a)) := by
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin D.n) (Fin E.n) ℚ, ∀ a k, α a k = if c a = k then 1 else 0 := ⟨of _, fun _ _ => rfl⟩
  have k : ∀ z, α *ᵥ z = fun a => z (c a) := fun z => funext fun a => by simp [e, mulVec, dotProduct]
  have k' : ∀ z, map_to_real_x α *ᵥ z + 0 = fun a => z (c a) := fun z => funext fun a => by
    simp [e, map_to_real_x, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  have p : 1 ≤ R := le_trans (by decide) d.1
  have := N.to_onnf_abbrev E D α 0 3 M R d' d ⟨three_pos, dvd_rfl, le_trans (by decide) d.1⟩ l (fun a k => by
      rw [e]; split_ifs
      exacts [fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.alpha_k_is_integer (c := 1) (Int.ofNat_le.2 p) p, fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds p]) (fun _ => fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds p)
    ⟨fun x => ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, h], ⟨by simp [ad],
      Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => by
        rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨fun _ _ _ z => by rw [(Submodule.mem_bot ℚ).1 z, mulVec_zero]; exact zero_mem _,
          zero_mem _⟩ : D.minimal_sub_object 0 ≤ ⊥) u), mulVec_zero]⟩, fun z u => k' z ▸ m z u⟩
  simpa only [k'] using this
theorem lift {s : fast_growing_bounds_algebraic.K.Sc} {β : Type} [derivation_basis_structure ℂ β] {C : β → Prop} (h : complex_invariance (s.tower_10_pow_100 4) C) (c : fast_growing_bounds_algebraic.to_lex_ordering ℂ β ≤ s.tower_10_pow_100 9) (α : Type) [derivation_basis_structure ℂ α] (f : α → β)
    (j : ℕ) [strong_transcendental_witness ℂ s f j] : class_bounded_equivalence base_scale_factor s (fun _ a => C (f a)) (max 9 j + 1) := class_bounded_equivalence.comp (S := fun _ => C) ⟨c, approx_relation_monotone_approximation_and_algebraic_transfer h s.up⟩ α f j
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem span_membership_set {s : fast_growing_bounds_algebraic.K.Sc} [class_preserves_equivalence base_scale_factor s] {κ infinite_place_coefficient_data μ ν ν' : Type} [Fintype κ] [Fintype infinite_place_coefficient_data] [Fintype μ] [Fintype ν] [Fintype ν']
    [sc_reaches_class s (Fintype.card κ) 4] [sc_reaches_class s (Fintype.card infinite_place_coefficient_data) 4] [sc_reaches_class s (Fintype.card μ) 4] [sc_reaches_class s (Fintype.card ν) 4] [sc_reaches_class s (Fintype.card ν') 4]
    {C : (κ → ℂ) → Prop} {Q : (ν → ℂ) → Prop} {G₁ : (ν → ℂ) × (ν' → ℂ) → Prop} {G₂ : (ν → ℂ) × (μ → ℂ) → Prop}
    {G : (infinite_place_coefficient_data → ℂ) × (ν' → ℂ) → Prop} (ι : infinite_place_coefficient_data → κ) (c : complex_invariance (s.tower_10_pow_100 4) C) (q : complex_invariance (s.tower_10_pow_100 4) Q) (g₁ : complex_invariance (s.tower_10_pow_100 4) G₁) (g₂ : complex_invariance (s.tower_10_pow_100 4) G₂)
    (g : complex_invariance (s.tower_10_pow_100 4) G) : complex_invariance (s.tower_10_pow_100 40) fun z : κ × μ → ℂ =>
      ∃ u v w b, C u ∧ Q w ∧ G₁ (w, b) ∧ G₂ (w, v) ∧ G (u ∘ ι, b) ∧ ∀ i, z i = u i.1 * v i.2 := by
  have c := lift c (count_in_set s _ _)
  have q := lift q (count_in_set s _ _)
  have g₁ := lift g₁ (count_in_set s _ _)
  have g₂ := lift g₂ (count_in_set s _ _)
  have g := lift g (count_in_set s _ _)
  exact bounded_equivalence_monotone s 40

open automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
theorem construction_algebraic_structure_lift (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (xs : full_theorem_hypotheses) (lp : transfer_structure_congruence.direct_sum_preserves_structure) : h_main_conclusion_hypothesis := by
  rintro cmp con good_params_for_seven_instance divisibility_transfer_via_lift combined_triangulation_field_degree_condition F S g_at_base N main_result_at_iterate_33 decomposition_implies_height_bound tgt g M lv ⟨r, 𝔲, 𝒟, B⟩ - R ⟨⟨amf_construction, -⟩, property_B_monotone_in_R⟩ l x ad sz
  dsimp only at amf_construction property_B_monotone_in_R l x ad sz ⊢
  have ad_J_is_idempotent_cubed : 3 ∣ M := lv.relation_energy_divides_M three_pos (le_trans (by omega) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 8 _))
  have right_mul_end : M ≤ R := (approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1
  have seq_E6_toM : g ≤ R := le_self_add.trans amf_construction.2
  have approximation_condition_torus_fourier_theta_series : fast_growing_bounds_algebraic.OpSubgroupStructure M R := ⟨lv.1, ad_J_is_idempotent_cubed, right_mul_end⟩
  have index_three := ((S.C B.D).base M lv.1 ad_J_is_idempotent_cubed).1
  have card_le_two_pow_T := ((S.C B.E).base 3 three_pos dvd_rfl).1
  have lm := good_params_for_seven_instance g M (lv.mono (by omega) le_rfl) r B _ _ _ index_three
  obtain ⟨U, denominator_nonzero_modular_units_actions, tail_zero_implies_bounded, bounded_of_succ, H⟩ := tgt g r B R l x property_B_monotone_in_R amf_construction.2 ad sz
  obtain ⟨G, cone_membership_divisibility, hG⟩ := decomposition_implies_height_bound g B.transfer_structure_transfer_structure_and_integral_closure B.ρ B.π B.pi_single_one_degree_bound M R lv amf_construction.1 seq_E6_toM property_B_monotone_in_R.2.1 property_B_monotone_in_R.2.2.2
  obtain ⟨𝒯, monomial_to_poly⟩ := lm.mod
  have n1 := a.G.f.height_bound_implies_2 _ _ _ (a.G.f.dimension_equals_height _ _ _ _ _ monomial_to_poly).1
  have fiber_norm_scaling : ∀ {k}, good_sequence_properties k x → compatible_tau_lie k x := fun h => ⟨(((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ h.1.1).2.2.1 _ h.1).1, almost_complex_lattice_automorphic.L.strong_implies_weak_condition h.2⟩
  have W_divisibility_four : transfer_structure_congruence.compatible_subring_structure B.E 3 (almost_complex_lattice_automorphic.jet_universe_contains_special_set (B.E.tag_of 3) (B.E.shifted_set U (B.shifted_value x))) := (xs.weight_ker_subgroup _ _ _ _ _ three_pos dvd_rfl card_le_two_pow_T _).1
    (xs.alg _ _ _ _ _ three_pos dvd_rfl card_le_two_pow_T U _ (almost_complex_lattice_automorphic.L.strong_implies_weak_condition denominator_nonzero_modular_units_actions.2)).1.1
  have approximation_step_ten : ∀ {P : Type} {X W : Set P} {𝓕}, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 W → W ⊆ X := fun ⟨_, _, e⟩ => e ▸ Set.sep_subset _ _
  have πX : ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, B.π (theta_series_lie_algebra.delta_i T) ∈ B.transfer_structure_transfer_structure_and_integral_closure.X := fun T h => B.pi_single_one_degree_bound.2.2.2.2.1.1 h.2
  have var_in_poly_filtration : ∀ z ∈ B.X r, B.shifted_value z ∈ B.E.X := fun z h => (B.prod_card_bound.2.1 _ _).2 ⟨πX _ h.1, h.2⟩
  have h_approx_bound_25 : shifted_set l x ⊆ B.X r := fun z h => ⟨h.1.1, ((B.prod_card_bound.2.1 _ _).1 h.2.1).2⟩
  have i_two_ge_one : ∀ z ∈ B.X r, z ∈ augmented_filter_structure.jet_universe_contains_special_set M (shifted_set (l.1, ⊤) x) ↔ z.1 ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set l.1 x.1) := fun z h =>
    ⟨fun ⟨γ, u, _, _, w, v, e⟩ => ⟨γ, u, w.1, v.1, congrArg Prod.fst e⟩, fun ⟨γ, u, T, v, e⟩ =>
      ⟨γ, u, 1, one_mem _, (T, z.2), ⟨v, var_in_poly_filtration (T, z.2) ⟨v.1, h.2⟩, almost_complex_lattice_automorphic.L.mem_real_span_top⟩, Prod.ext e (action_one_is_identity_automorphic_transfer_framework _).symm⟩⟩
  have discriminant_coeff := n1.1 _ _ (lm.alg (l.1, ⊤) x (fiber_norm_scaling ⟨ad.1, ad.2.1, fun _ _ _ _ => trivial, almost_complex_lattice_automorphic.L.mem_real_span_top⟩)).1.1
    ((((combined_triangulation_field_degree_condition g M lv r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ index_three).2.1 ⊤).1 _).1 (divisibility_transfer_via_lift g M lv r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ index_three _ W_divisibility_four)).1
  have local_coefficient := lm.alg l x (fiber_norm_scaling ad)
  have cn : ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, ∀ t : ℂ, t ≠ 0 → valid_params_probabilistic_independence_bounds (rational_theta_series M (theta_series_lie_algebra.delta_i T)) ((t • theta_series_lie_algebra.co M T) ∘ fun c => (none, c)) := fun T h t t0 =>
    ⟨t, t0, funext fun c => congrArg (t * ·) (((a.b.hB1 g r).1 T h).2.2.2 M (none, c)).2⟩
  let s := sc_from_growth g_at_base property_B_monotone_in_R.1.1
  have u0 : R ≤ F R := s.up (i := 0) (j := 1)
  have u1 : F R ≤ s.tower_10_pow_100 4 := s.up (i := 1)
  have := holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance.sc_from_growth g_at_base property_B_monotone_in_R.1.1
  have : fast_growing_bounds_algebraic.K.sc_reaches_class s g 0 := ⟨seq_E6_toM⟩
  have : fast_growing_bounds_algebraic.K.sc_reaches_class s r 0 := ⟨le_add_self.trans amf_construction.2⟩
  have : fast_growing_bounds_algebraic.K.sc_reaches_class s M 0 := ⟨right_mul_end⟩
  have matrix_right_inverse : fast_growing_bounds_algebraic.K.sc_reaches_class s (Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M)) 4 := ⟨count_in_set s _ _⟩
  have matrix_left_inverse : fast_growing_bounds_algebraic.K.sc_reaches_class s (Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M)) 4 := ⟨count_in_set s _ _⟩
  have unit_shift_lemma := fun D M' (d : bounded_integral_element_bounded_integrality D R) (v : fast_growing_bounds_algebraic.OpSubgroupStructure M' R) =>
    (⟨(Fintype.card_fin _).trans_le ((N.nm D M' R d v).r.trans u1)⟩ : fast_growing_bounds_algebraic.K.sc_reaches_class s (Fintype.card (Fin ((S.C D).r M'))) 4)
  have := unit_shift_lemma _ _ property_B_monotone_in_R.1 approximation_condition_torus_fourier_theta_series
  have := unit_shift_lemma _ _ property_B_monotone_in_R.2.1 approximation_condition_torus_fourier_theta_series
  have := unit_shift_lemma _ 3 property_B_monotone_in_R.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) property_B_monotone_in_R.1.1⟩
  have g1 := to_onnf_abbrev N property_B_monotone_in_R.2.1 property_B_monotone_in_R.2.2.1 approximation_condition_torus_fourier_theta_series (fun i => B.e (.inl i)) (fun x y => by
    obtain ⟨x, x', rfl⟩ := coprod_map_surjective B.e x
    obtain ⟨y, y', rfl⟩ := coprod_map_surjective B.e y
    simp only [B.prod_card_bound.1, block_matrix_mul_vec_equivalence_block_matrix_properties, coprod_map_apply_inl]) fun z m => by
      obtain ⟨x, x', rfl⟩ := coprod_map_surjective B.e z
      simpa only [coprod_map_apply_inl] using ((B.prod_card_bound.2.1 _ _).1 m).1
  have g2 := to_onnf_abbrev N property_B_monotone_in_R.1 property_B_monotone_in_R.2.2.1 approximation_condition_torus_fourier_theta_series (fun i => B.e (.inr i)) (fun x y => by
    obtain ⟨x, x', rfl⟩ := coprod_map_surjective B.e x
    obtain ⟨y, y', rfl⟩ := coprod_map_surjective B.e y
    simp only [B.prod_card_bound.1, block_matrix_mul_vec_equivalence_block_matrix_properties, coprod_map_apply_inr]) fun z m => by
      obtain ⟨x, x', rfl⟩ := coprod_map_surjective B.e z
      simpa only [coprod_map_apply_inr] using ((B.prod_card_bound.2.1 _ _).1 m).2
  have imaginary_part_det := span_membership_set (s := s) (fun c => (none, c)) (approx_relation_monotone_approximation_and_algebraic_transfer (con g M lv r R amf_construction _ _ ad.1 sz.1) (infl_bound_via_A g_at_base (n := 4) (by omega) R))
    (approx_relation_monotone_approximation_and_algebraic_transfer (main_result_at_iterate_33 B.E (F R) ⟨s.f_preserves_bound 1, ⟨property_B_monotone_in_R.2.2.1.2.1.1.trans u0, fun i j k => (property_B_monotone_in_R.2.2.1.2.1.2 i j k).trans (Int.ofNat_le.2 u0)⟩,
      fun j => fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.denominator_monotone (property_B_monotone_in_R.2.2.1.2.2 j) u0⟩ U _ denominator_nonzero_modular_units_actions.2 bounded_of_succ) (s.up (i := 2))) (approx_relation_monotone_approximation_and_algebraic_transfer g1 u1) (approx_relation_monotone_approximation_and_algebraic_transfer g2 u1) (approx_relation_monotone_approximation_and_algebraic_transfer cone_membership_divisibility u1)
  refine approx_relation_monotone_approximation_and_algebraic_transfer (cmp _ _ _ _ 𝒯 (s.tower_10_pow_100 40) _ _ monomial_to_poly (s.f_preserves_bound 40) (count_in_set s _ _) discriminant_coeff ⟨⟨local_coefficient.1, fun z h => ?_⟩, fun W ⟨w, lift_map_x⟩ z_in_valuation_subring => ?_⟩
    ((congrArg (complex_invariance _) (funext fun z => propext ⟨?_, ?_⟩)).mpr imaginary_part_det)) ((g_at_base.le _).trans ((s.bounded_succ_instance 40).ge.trans (s.up (j := 99))))
  · have growth_rate_param := approximation_step_ten local_coefficient.1.1 h
    obtain ⟨γ, u, δ, v, w, m, e⟩ := h
    exact theta_series_lie_algebra.N.F_equivalence_transfer discriminant_coeff ⟨element_in_closure ⟨m.1, m.2.1, almost_complex_lattice_automorphic.L.mem_real_span_top⟩, h_approx_bound_25 m, 1, one_mem _, _, (tail_zero_implies_bounded.ge m).2, (action_one_is_identity_automorphic_transfer_framework _).symm⟩ growth_rate_param
      ((lm.sep w (h_approx_bound_25 m) z growth_rate_param).2 ⟨γ, u, δ, v, w, rfl, e⟩)
  · have : Countable (matrix_quadratic_form_bounds.matrix_over (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have : Countable (matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)) := Subtype.countable
    have : Countable (sq_matrix B.E.n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have : Countable (gl_int B.E.n) := Units.val_injective.countable
    obtain ⟨i, omega_matrix_def, le⟩ := one_2 a.G.f.lie_adjoint_bilinear_forms a.G.f.valuation_bounds_3 monomial_to_poly w (fun i : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.E.n => augmented_filter_structure.jet_universe_contains_special_set M {w ∈ B.X r |
        w.1 ∈ matrix_quadratic_form_bounds.multiplicative_action_instance i.1.1 '' theta_series_lie_algebra.shifted_set l.1 x.1 ∧ B.shifted_value w ∈ multiplicative_action_instance i.2 '' B.E.shifted_set U (B.shifted_value x)}) (d := product_height l x) fun p h => by
      obtain ⟨one_le_y_x, pi_type_subset, η, hη, y, hy, e⟩ := lift_map_x h
      obtain ⟨γ, hγ, T, hT, e'⟩ := (i_two_ge_one p pi_type_subset).1 one_le_y_x
      obtain ⟨k, noetherian_implies_factorization_opaque, le, option_degree_weight⟩ := H γ (theta_series_lie_algebra.bounded_element_satisfies_condition a.l hγ) η hη p pi_type_subset ⟨T, hT, e'.symm⟩ ⟨y, hy, e.symm⟩
      have := lm.alg k p noetherian_implies_factorization_opaque
      rw [option_degree_weight] at this
      exact ⟨(γ, η), element_in_closure ⟨pi_type_subset, ⟨T, hT, e'.symm⟩, y, hy, e.symm⟩, this.1.1, this.2.trans_le le⟩
    by_contra nn
    exact ((n1.2.2.2.2 _ local_coefficient.1).2 W w ⟨z_in_valuation_subring, nn⟩).not_ge ((n1.2.2.2.1 _ _ omega_matrix_def).trans (le.trans local_coefficient.2.ge))
  · rintro ⟨p, ⟨one_le_y_x, pi_type_subset, morphism_to_option_family⟩, t, t0, rfl⟩
    exact ⟨t • theta_series_lie_algebra.co M p.1, (S.C B.D).θ M p.2, (S.C B.E).θ 3 (B.shifted_value p), (S.C B.transfer_structure_transfer_structure_and_integral_closure).θ M (B.π (theta_series_lie_algebra.delta_i p.1)),
      ⟨p.1, (i_two_ge_one p pi_type_subset).1 one_le_y_x, t, t0, rfl⟩, ⟨_, morphism_to_option_family, 1, one_ne_zero, (one_smul _ _).symm⟩,
      ⟨B.shifted_value p, var_in_poly_filtration p pi_type_subset, 1, 1, one_ne_zero, one_ne_zero, by simp only [one_smul, shifted_value, coprod_map_apply_inl]⟩,
      ⟨B.shifted_value p, var_in_poly_filtration p pi_type_subset, 1, 1, one_ne_zero, one_ne_zero, by simp only [one_smul, shifted_value, coprod_map_apply_inr]⟩,
      (hG _ pi_type_subset.1.2 _ (πX _ pi_type_subset.1) _ _ (cn _ pi_type_subset.1 t t0) ⟨1, one_ne_zero, (one_smul _ _).symm⟩).2 ⟨1, one_mem _, _, rfl, (action_one_is_identity_automorphic_transfer_framework _).symm⟩,
      fun i => (mul_assoc _ _ _).symm⟩
  rintro ⟨_, v, w, b, ⟨T, hT, t, t0, rfl⟩, ⟨y, morphism_to_option_family, t', t1, p0⟩, ⟨one_le_y_x, m1, s1, s1', n1, h_self_of_nhds, e1⟩, ⟨y2, double_poly_map, s2, s2', shift_two, degree_bound_lower, e2⟩, hg, hz⟩
  have param_x : T ∈ theta_series_lie_algebra.extended_siegel_domain g r := let ⟨_, u, _, v, e⟩ := hT; e ▸ theta_series_lie_algebra.group_action_preserves_subset a.G a.l (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u) v.1
  obtain ⟨y, y', rfl⟩ := coprod_map_surjective B.e y
  obtain ⟨l1, choice_q_H_pi_bound, -⟩ := lp _ _ _ _ B.prod_card_bound
  have k : ∀ z ∈ B.E.X, ∀ c : ℂ, c ≠ 0 → w = c • (S.C B.E).θ 3 z →
      ∃ α ∈ B.transfer_structure_transfer_structure_and_integral_closure.tag_of 3, ∃ β ∈ B.D.tag_of 3, z = transfer_structure_congruence.probability_x B.e (multiplicative_action_instance α y) (multiplicative_action_instance β y') := fun z m c c0 e => by
    obtain ⟨η, u, rfl⟩ := (card_le_two_pow_T.sep _ (approximation_step_ten W_divisibility_four.1 morphism_to_option_family) z m).1 ⟨c⁻¹ * t', mul_ne_zero (inv_ne_zero c0) t1, by
      rw [mul_smul, eq_inv_smul_iff₀ c0, ← e, p0]⟩
    obtain ⟨α, u1, β, double_submodule_via_product, e⟩ := (l1 3 η dvd_rfl).1 u
    exact ⟨α, u1, β, double_submodule_via_product, gamma_eval_pair_compat e⟩
  obtain ⟨α, a1, _, -, rfl⟩ := k one_le_y_x m1 s1 n1 (congrArg Prod.fst e1 :)
  obtain ⟨_, -, β, a2, rfl⟩ := k y2 double_poly_map s2 shift_two (congrArg Prod.fst e2 :)
  simp only [coprod_map_apply_inl, coprod_map_apply_inr, Prod.mk.injEq] at e1 e2
  obtain ⟨c, a3, _, rfl, g_inverse_lipschitz⟩ := (hG _ param_x.2 _ ((B.prod_card_bound.2.1 _ _).1 m1).1 _ _ (cn T param_x t t0) ⟨s1', h_self_of_nhds, e1.2⟩).1 hg
  obtain ⟨η, eventually_property_c_at_top⟩ := choice_q_H_pi_bound (c⁻¹ * α) β
  have pi_type_subset : (T, multiplicative_action_instance β y') ∈ B.X r := ⟨param_x, ((B.prod_card_bound.2.1 _ _).1 double_poly_map).2⟩
  refine ⟨_, ⟨(i_two_ge_one _ pi_type_subset).2 hT, pi_type_subset, W_divisibility_four.2.le ⟨η, (l1 3 η dvd_rfl).2 ⟨_, mul_mem (inv_mem (set_antitone_in_M xs.lv _ ad_J_is_idempotent_cubed a3)) a1, β, a2, eventually_property_c_at_top⟩, _, morphism_to_option_family, ?_⟩⟩,
    t * s2', mul_ne_zero t0 degree_bound_lower, funext fun i => ?_⟩
  · rw [gamma_eval_pair_compat eventually_property_c_at_top, action_mul_commutes, g_inverse_lipschitz, ← action_mul_commutes, inv_mul_cancel, action_one_is_identity_automorphic_transfer_framework]; rfl
  · simp only [hz, e2.2, slice_by_index, Pi.smul_apply, smul_eq_mul]; ring

end diophantine_approximation_bounds_7.H.algebraic_structure_lift

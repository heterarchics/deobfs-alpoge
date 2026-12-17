import Proofs.orbit_growth_bounds
import Proofs.ackermann_growth_bound_2
import Proofs.automorphic_transfer_hypotheses_3
import Proofs.growth_bound_monotonicity
import Proofs.lie_ideal_dimension_bounds_2
import Proofs.diagonalization_degree_one

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.substitution
attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness
open fast_growing_bounds_algebraic (fast_growing_structure vanishing_ideal_cone_geometry bounded_integral_element_bounded_integrality)
open approximation_growth_bounds (growth_param_conditions E Le E_geq_R_monotone_lower_bound)
open approximation_growth_bounds.U (A)
theorem rational_num_bound {F : ℕ → ℕ} (g : fast_growing_structure F) (hF : ∀ R, fast_growing_bounds_algebraic.growth_param_conditions R → F R ≤ ack 11 R) {s g₀ g' r R M b δ : ℕ} (hR : R = E 8 (F (F (s + 65536))))
    (l : g₀ + r ≤ R) (l' : g' ≤ R) (hM : M = (E 9 (g₀ + g' + 65536) + F R).factorial)
    (hb : b ≤ ((r + 0) * (r + 0) + 1) * M ^ (g₀ + g' + (g₀ + g'))) : ack 6 (F (ack 6 (ack 8 (F (ack 6 (δ + F (R + M)) + R + M) + M +
      (r + 0)) + (b + 65536)) + R + M) + F (R + M)) ≤ ack 14 (δ + s + 1) := by
  refine le_trans ?_ ((ack_le_ack (show 12 ≤ 13 by norm_num) ((lt_ack_right 10 _).le.trans ((fast_growing_bounds_algebraic.B.fin (δ + s)).trans
    ((ack_succ_right_le_ack_succ_left 12 _).trans (ack_le_ack (show 13 ≤ 13 + 1 by norm_num) le_rfl))))).trans_eq (ack_succ_succ 13 _).symm)
  obtain ⟨x, hx⟩ : ∃ x, δ + s + 65536 = x := ⟨_, rfl⟩
  obtain ⟨pair_set_bounded_dependence_structure, d, t⟩ : growth_param_conditions x ∧ δ ≤ x ∧ s + 65536 ≤ x := ⟨(Nat.le_add_left _ _).trans_eq hx, by omega, by omega⟩
  rw [hx]
  have f : ∀ {k a}, A 6 x k a → A 6 x (k + 1) (F a) := fun h => (g.mono h).trans ((hF _ (A.tower_one_lower_bound pair_set_bounded_dependence_structure)).trans (approximation_growth_bounds.U.ackermann_monotone_step 11 le_rfl))
  have a0 : A 6 x 18 R := hR.trans_le (fast_growing_bounds_algebraic.B.a_E_j_commute pair_set_bounded_dependence_structure (f (f (A.le_of_le_R (k := 0) t))) 8)
  have component_x : A 6 x 20 (g₀ + g' + 65536) :=
    A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.add (Le.le_of_le_R ((Nat.le_of_add_right_le l).trans a0)) (Le.le_of_le_R (l'.trans a0))) Le.rational_num_bound)
  have iterated_ackermann_bound_galois_descent_iterated_bounds : A 6 x 38 (E 9 (g₀ + g' + 65536)) := fast_growing_bounds_algebraic.B.a_E_j_commute pair_set_bounded_dependence_structure component_x 9
  have am : A 6 x 40 M := hM.trans_le (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.le_factorial (Le.add (Le.le_of_le_R iterated_ackermann_bound_galois_descent_iterated_bounds) (Le.le_of_le_R (f a0).mono))))
  have ad : ∀ k {a}, A 6 x (40 + k) a → A 6 x (40 + k + 2 + 1) (F (a + R + M)) := fun k _ h =>
    f (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.add (Le.le_of_le_R h) (Le.le_of_le_R (a0.mono (by omega)))) (Le.le_of_le_R (am.mono (by omega)))))
  have a1 : A 6 x 43 (F (R + M)) := f (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R a0.mono) (Le.le_of_le_R am)))
  have a3 : A 6 x 49 _ := ad 6 ((A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R (A.le_of_le_R d)) (Le.le_of_le_R a1))).A_succ_ack_step (r := 6))
  have ar : A 6 x 40 (r + 0) := (Nat.le_of_add_left_le l).trans a0.mono
  have a_le_t_minus_invR_times_J_with_Q : A 6 x 52 _ := (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.add (Le.le_of_le_R a3) (Le.le_of_le_R am.mono)) (Le.le_of_le_R ar.mono))).A_succ_ack_step (r := 8)
  have recursive_sequence_def : A 6 x 40 (g₀ + g') := (Nat.le_add_right _ _).trans component_x.mono
  have ad_orthogonality : A 6 x 42 b := hb.trans (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.mul (Le.add (Le.mul (Le.le_of_le_R ar) (Le.le_of_le_R ar)) Le.rational_num_bound)
    (Le.pow (Le.le_of_le_R am) (Le.add (Le.le_of_le_R recursive_sequence_def) (Le.le_of_le_R recursive_sequence_def)))))
  have iterate_ack_four_le_ack_six : A 6 x 58 _ := ad 15 ((A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R a_le_t_minus_invR_times_J_with_Q) (Le.add (Le.le_of_le_R ad_orthogonality.mono) (Le.self_2 le_rfl)))).A_succ_ack_step (r := 6))
  exact ((A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R iterate_ack_four_le_ack_six) (Le.le_of_le_R a1.mono))).A_succ_ack_step (r := 6)).mono
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework
variable {n R R' : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {Γ : Subgroup (gl_int n)}
theorem ht {x : Fin n → ℚ} (h : rational_bounded_by R x) (l : R ≤ R') : rational_bounded_by R' x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem predicate_monotone_in_radius_v2 {V} (h : involutive_structure D μ₀ Γ R V) (l : R ≤ R') : involutive_structure D μ₀ Γ R' V := h.imp fun _ t => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := t.1 m; ⟨k, a.trans l, s, f, fun χ o => ⟨ht (b χ o).1 l, (b χ o).2⟩, c⟩, t.2⟩
theorem property_C_monotone {C C' : ℕ → ℕ} (h : bounded_finiteness_of_irreducible_components D μ₀ Γ C) (l : ∀ δ, C δ ≤ C' δ) : bounded_finiteness_of_irreducible_components D μ₀ Γ C' := fun V v => ⟨(h V v).1, fun δ c =>
  let ⟨a, b, d⟩ := (h V v).2 δ c; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z => ⟨predicate_monotone_in_radius_v2 z.1 (l δ), z.2⟩⟩⟩
theorem property_R_monotone (h : choice_admissibility D R) (l : R ≤ R') : choice_admissibility D R' := ⟨h.1.trans l, fun i j k => (h.2.1 i j k).trans (Nat.cast_le.2 l), ht h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ m => ⟨m.1, ht m.2 l⟩)⟩
theorem property_R_monotone_with_params (h : witt_eval2_map_commute D μ₀ Γ R) (l : R ≤ R') : witt_eval2_map_commute D μ₀ Γ R' := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem property_z_monotone_in_R {K : Type} [CommRing K] {z : K} (h : vanishing_ideal_cone_geometry R z) (l : R ≤ R') : vanishing_ideal_cone_geometry R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem sd {D : data_bundle_almost_complex_lattice_automorphic} (h : bounded_integral_element_bounded_integrality D R) (l : R ≤ R') : bounded_integral_element_bounded_integrality D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun j => property_z_monotone_in_R (h.2.2 j) l⟩
theorem property_B_monotone_in_R {g : ℕ} {B : augmented_filter_structure g} (h : basis_good_condition B R) (l : R ≤ R') : basis_good_condition B R' := ⟨sd h.1 l, sd h.2.1 l, sd h.2.2.1 l, fun x y z => property_z_monotone_in_R (h.2.2.2 x y z) l⟩
theorem property_embedding_monotone_in_R {g r : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲} (h : good_parameters_condition e R) (l : R ≤ R') : good_parameters_condition e R' :=
  let ⟨a, b, c, d, f, i⟩ := h
  ⟨property_R_monotone a l, b.trans l, property_B_monotone_in_R c l, fun x y => property_z_monotone_in_R (d x y) l, fun x y z => property_z_monotone_in_R (f x y z) l,
    i.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ k => ⟨fun x y => (k.1 x y).trans (Nat.cast_le.2 l), k.2⟩⟩)⟩
theorem Z_satisfies_relation (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) {D : data_bundle_almost_complex_lattice_automorphic} (h : bounded_integral_element_bounded_integrality D R) (l : R < R') : fast_growing_bounds_algebraic.B.witt_congruence_pair D R' :=
  ⟨(sd h l.le).1, (sd h l.le).2.1, D.y₀, mem_connectedComponentIn D.mem, fun i => by
    obtain ⟨P, a, b, c, d⟩ := h.2.2 (i, ())
    have := (bounded_complex_number_property_holds_root_norm_and_integrality R (algebraMap ℝ ℂ (D.y₀ i)) ⟨P, a, b, c, by
      rw [Polynomial.aeval_algebraMap_apply, show Polynomial.aeval (D.y₀ i) P = 0 from d, map_zero]⟩).1
    rw [norm_algebraMap'] at this
    exact this.trans (by exact_mod_cast l)⟩
theorem snd (u : main_hypotheses_bundle_automorphic_transfer_framework_3) (go : good_triples_height.main_prop_statement_good_triples_height) (al : theta_series_lie_algebra.spectral_and_dimension_conditions 6) {g M : ℕ} (lv : good_triples_height.OpSubgroupStructure 6 g M) (r : ℕ) :
    (∃ 𝒯, matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting (theta_series_lie_algebra.extended_siegel_domain g r) (theta_series_lie_algebra.co M) 𝒯) ∧ matrix_quadratic_form_bounds.F.least_witness_exists (theta_series_lie_algebra.extended_siegel_domain g r) (matrix_quadratic_form_bounds.F.theta_specialization (theta_series_lie_algebra.co M)) (theta_series_lie_algebra.lie_ideal_dimension_bounds.diophantine_approximation_structure_automorphic_transfer_framework M) := by
  have h_mu_property := (go g M lv).good
  obtain ⟨⟨𝒯, product_height⟩, -⟩ := u.b.exists_reduction_family_2 g r M _ _ h_mu_property
  obtain ⟨D₀, ε, -, d⟩ := good_triples_height.siegel_parabolic_covering.diagonalization_with_degree_one u.l.orbit_stabilizer_axioms_2 (u.b.ps_val_galois g r M _ _ h_mu_property) product_height
  have group_span_via_action : matrix_quadratic_form_bounds.F.least_witness_exists _ (matrix_quadratic_form_bounds.F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D₀.θ Set.univ) _ := (u.G.f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ D₀.model (al g M lv r ⊥ D₀).1).1
  rw [theta_series_lie_algebra.lie_ideal_dimension_bounds.invariant_under_reindexing_lie_ideal_dimension_bounds ε d] at group_span_via_action
  exact ⟨⟨𝒯, product_height⟩, group_span_via_action⟩
theorem combined_hypothesis_result (u : main_hypotheses_bundle_automorphic_transfer_framework_3) (go : good_triples_height.main_prop_statement_good_triples_height) (al : theta_series_lie_algebra.spectral_and_dimension_conditions 6) (on : automorphic_forms_lie_algebra.local_trivialization_exists) (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) : bounded_height_prop_diophantine_approximation_bounds_8_2 :=
    fun main_growth_bound_from_scalar_valuation sat fintype_index bal h_full_step_2 F to_onnf_abbrev hF emb block_to_move_alt mp up bounded_of_succ n D μ₀ Γ s h₀ h₁ h₂ h₃ => by
  have lt := F_strictly_exceeds_identity to_onnf_abbrev
  obtain ⟨g, r, B, 𝔲, e, s1⟩ := emb n D μ₀ h₀ (s + 65536) (Nat.le_add_left _ _) (property_R_monotone h₁ (Nat.le_add_right _ _))
  obtain ⟨m₀, c₀, s2⟩ := block_to_move_alt n D μ₀ h₀ g r B 𝔲 e h₃ _ s1
  obtain ⟨g', m, c, q, q0, q_bracket_bound, cs, reindex_family_via_equiv_structure_transfer_via_reindexing⟩ := bal B.D g m₀ c₀ _ (Z_satisfies_relation bounded_complex_number_property_holds_root_norm_and_integrality s1.2.2.1.1 (lt _)) s2
  choose! τ p_lifts_to_ring using on g' _ m _ _ c B.D.mem
  replace s1 := property_embedding_monotone_in_R s1 ((lt _).le.trans (E_geq_R_monotone_lower_bound 8 _))
  have height_zero_real := (lt (s + 65536)).le.trans ((lt _).le.trans (E_geq_R_monotone_lower_bound 8 _))
  generalize hR : approximation_growth_bounds.E 8 (F (F (s + 65536))) = R at s1 height_zero_real q_bracket_bound cs
  obtain ⟨M, hM⟩ : ∃ M, M = (approximation_growth_bounds.E 9 (g + g' + 65536) + F R).factorial := ⟨_, rfl⟩
  have lv : ∀ k ≤ 9, good_triples_height.OpSubgroupStructure k (g + g') M := fun k l => ⟨(Nat.factorial_pos _).trans_eq hM.symm,
    (Nat.factorial_dvd_factorial ((approximation_growth_bounds.E_mono_left l _).trans (Nat.le_add_right _ _))).trans hM.symm.dvd⟩
  obtain ⟨Λ, lb, i_two_ge_one, m1⟩ := mp n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs p_lifts_to_ring q0 q_bracket_bound reindex_family_via_equiv_structure_transfer_via_reindexing (lv 9 le_rfl)
    ((Nat.factorial_dvd_factorial (Nat.le_add_left _ _)).trans hM.symm.dvd)
  obtain ⟨⟨𝒯, product_height⟩, group_span_via_action⟩ := snd u go al (lv 6 (by norm_num)) (r + 0)
  have monomial_to_poly : Monotone fun δ => F (δ + R + M) := fun _ _ l => to_onnf_abbrev.mono (by omega)
  have r1 : R ≤ F (R + M) := (Nat.le_add_right _ _).trans (lt _).le
  have k := main_growth_bound_from_scalar_valuation n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ (fun δ => ack 8 (δ + M + (r + 0))) lb.1 product_height group_span_via_action m1 (Nat.le_add_left _ _)
    (Nat.le_add_right _ _) monomial_to_poly (fun x => (by omega : x ≤ x + R + M).trans (lt _).le)
    (bounded_of_succ n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs p_lifts_to_ring q0 q_bracket_bound reindex_family_via_equiv_structure_transfer_via_reindexing (lv 9 le_rfl) Λ lb m1)
    (up n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs p_lifts_to_ring q0 q_bracket_bound reindex_family_via_equiv_structure_transfer_via_reindexing (lv 9 le_rfl) Λ lb) fun δ V v =>
      let ⟨ω, w, a, b, c⟩ := h_full_step_2 _ M (lv 9 le_rfl) _ δ V v
      have w := (Nat.le_mul_self ω).trans w
      ⟨a, b.trans w, fun W o i => (c W o i).imp fun _ p => ⟨p.1, fast_growing_bounds_algebraic.B.theta_specialization p.2.1 w, p.2.2⟩⟩
  exact property_C_monotone (fintype_index n D μ₀ h₀ Λ Γ _ _ ((Nat.le_add_left _ _).trans (height_zero_real.trans r1)) (property_R_monotone s1.1 r1) i_two_ge_one (property_R_monotone_with_params h₂ (by omega))
    (fun _ _ l => monomial_to_poly (ack_mono_right 6 (Nat.add_le_add_right (ack_mono_right 8 (Nat.add_le_add_right (Nat.add_le_add_right (monomial_to_poly l) _) _)) _)))
    (sat n D μ₀ h₀ Λ _ lb.1 k)) fun δ => rational_num_bound to_onnf_abbrev hF hR.symm s1.2.1 cs.1 hM (good_triples_height.siegel_parabolic_covering.card_bound_finite_set _ _ _)
end diophantine_approximation_bounds_7.substitution

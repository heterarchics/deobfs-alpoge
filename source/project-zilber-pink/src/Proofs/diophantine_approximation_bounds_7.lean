import Proofs.iterated_power_inequalities
import Proofs.approximation_valuation_bounds
import Proofs.growth_bound_monotonicity
import Proofs.spectral_gap_jacobian_bounds
import Proofs.growth_bound_estimates_2
import Proofs.torsion_lift_propagation
import Proofs.adjoint_lie_algebra_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_valuation_bounds
open almost_complex_lattice_automorphic Matrix MvPolynomial fast_growing_bounds_algebraic.B gl_scaling_invariance
open matrix_quadratic_form_bounds (triplet_structure lift_matrix_invariance approx_mod_integer valid_params_probabilistic_independence_bounds rational_theta_series separating_model_data)
open approximation_growth_bounds (E)
open descent_approximation_framework.filtered_ring_approximation (equivariant_function_characterization_filtered_ring_approximation)
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
theorem ackermann_monotone_in_level (j : ℕ) : Monotone (A j) := by unfold A; exact (ack_mono_right 6).iterate j
theorem bound_via_sequence_A {R a j k x : ℕ} (f_preserves_bound : growth_param_conditions R) (h : a ≤ E j x) (u : x ≤ A k R) (l : j ≤ 999 := by decide) : a ≤ A (3 + k) R :=
  (single_finsupp_probabilistic_independence_bounds (tower_one_lower_bound f_preserves_bound) (h.trans (approximation_growth_bounds.E_monotone j u)) l).trans_eq A_composition_law_bounded_growth_height_transcendence
theorem diophantine_approximation_property_approximation_valuation_bounds_2 {D : data_bundle_almost_complex_lattice_automorphic} {Λ s} (l : Λ ≤ D.tag_of 3) (h : witt_eval2_map_commute D.L D.y₀ Λ s) : matrix_determinant_diophantine_approximation.filtration_pair D Λ s := by
  obtain ⟨-, T, t1, t2⟩ := h
  choose f f1 f2 using fun q : D.tag_of 3 ⧸ Λ.subgroupOf (D.tag_of 3) => t2 _ (descent_approximation_framework.filtered_ring_approximation.gamma_in_level3_implies_L_property q.out.2)
  have i : Function.Injective fun q => (⟨f q, f1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (f2 q)) (f2 q')
    rw [show f q = f q' from congrArg Subtype.val e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact q.out_eq.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 this)).trans q'.out_eq)
  have := Finite.of_injective _ i
  exact ⟨l, Nat.card_pos, (Nat.card_le_card_of_injective _ i).trans (by simpa using t1)⟩
theorem homogeneous_factorization_via_span {κ : Type} {n : ℕ} (n0 : 0 < n) {a a' : κ → ℂ} {t : ℂ} (t0 : t ≠ 0) (h : a ≠ 0)
    (e : ∀ I : Fin n → κ, ∏ l, a' (I l) = t * ∏ l, a (I l)) : valid_params_probabilistic_independence_bounds a a' := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0
  obtain ⟨o, (u : a o ≠ 0)⟩ := Function.ne_iff.1 h
  have k := fun i => e (Fin.cons i fun _ => o)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_fin] at k
  have v : a' o ^ n ≠ 0 := right_ne_zero_of_mul ((k o).trans_ne (mul_ne_zero t0 (mul_ne_zero u (pow_ne_zero _ u))))
  exact ⟨t * a o ^ n / a' o ^ n, div_ne_zero (mul_ne_zero t0 (pow_ne_zero _ u)) v, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v, k]; ring⟩
theorem theta_product_proportionality {g p : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {τ : _ → triplet_structure g} {𝒥} (h : matrix_determinant_diophantine_approximation.section_retraction_structure D 1 τ p 1 𝒥) (b : ℕ) : matrix_determinant_diophantine_approximation.section_retraction_structure D 1 τ (p * b) b (𝒥 ^ b) :=
  ⟨⟨(good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).pow_mem h.jet_implies.1 b, h.jet_implies.2⟩, let ⟨C, c, e⟩ := h.p_adic_norm_formula; ⟨C ^ b, pow_pos c b, fun y u => by
    rw [← mul_pow, ← pow_one (Matrix.det _), ← e y u, Pi.pow_apply, norm_pow]; ring⟩, fun γ a δ c d e y u => by
      have := congrArg (· ^ b) (h.eqv γ a δ c d e y u)
      simpa only [mul_pow, pow_one, ← pow_mul, Pi.pow_apply] using this⟩

theorem local_trivialization_main_conclusion (on : automorphic_forms_lie_algebra.local_trivialization_exists) : main_conclusion_approximation_valuation_bounds_2 := by
  rintro bounded_search_existence bal cocycle_image_convex witt_ideal B_holds mul divisibility_property_for_object base_case_degree_property_conclusion rational_predicate_implication reduction_growth_bound_conclusion sep val F isomorphism_property_F D R₀ s submatrix_2 ⟨g₀, a1, m₀, a2, c₀, h1, h2, -⟩ B l M iterated_schwartz_lemma_alg_closed
  replace s := monotone_in_rank_bound s l
  have b₀ := s.1
  have ht : ∀ {q : ℚ}, vanishing_ideal_cone_geometry R₀ q → rational_bounded_by (A 1 B) q := fun h =>
    ⟨base_three_property_automorphism_valuation_transfer ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (prop_implies_succ h).2)).trans l), base_three_property_automorphism_valuation_transfer ((prop_implies_succ h).1.trans l)⟩
  have n0 : witt_congruence_pair D (A 1 B) := ⟨tower_one_lower_bound b₀, (monotone_in_rank_bound s (base_three_property_automorphism_valuation_transfer le_rfl)).2.1, _, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, fun i => by
    have := (K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality B _ (K.dependence_transfer.algebraic_element_preserved_forward Complex.ofRealHom (s.2.2 (i, ())))).1
    exact ((Complex.norm_real _).ge.trans this).trans (by exact_mod_cast gl_scaling_invariance.ad b₀ (j := 0) (base_three_property_automorphism_valuation_transfer le_rfl) (ring_hom_agreement_on_vanishing_elements b₀ (a := 1) (by decide)))⟩
  obtain ⟨g, m, c, q, q0, q_bracket_bound, cs, reindex_family_via_equiv_structure_transfer_via_reindexing⟩ := bal D g₀ m₀ c₀ _ n0 ⟨base_three_property_automorphism_valuation_transfer (a1.trans l), base_three_property_automorphism_valuation_transfer (a2.trans l), fun _ _ _ => ht (h1 _ _ _),
    fun _ _ _ => ht (h2 _ _ _)⟩
  obtain ⟨y, u, tr, -⟩ := bounded_search_existence D _ n0
  choose! τ p_lifts_to_ring using on g _ m _ _ c D.mem
  have r1 : E 8 (A 1 B) ≤ A 4 B := bound_via_sequence_A b₀ le_rfl le_rfl
  have theta_log_map : approximation_growth_bounds.tag_of g ≤ A 7 B := A_factorial_bound b₀ ((ack_le_ack (Nat.le_succ 5) (gl_scaling_invariance.ad b₀ (cs.1.trans r1) (ring_hom_agreement_on_vanishing_elements b₀ (by decide)))).trans_eq tower_law_A.symm)
  have g_at_base := (divisibility_property_for_object g _ (Nat.factorial_pos _) dvd_rfl).1
  have ad_scaling_real_extended : (0 : ℝ) < 1 / matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g := one_div_pos.2 (by exact_mod_cast matrix_quadratic_form_bounds.N.positivity_siegel_theta_bound_2 g)
  have gamma_existence_2 : ∀ k, bounded_inverse_approximation g (A k (A 10 B)) := fun k => ⟨_, ad_scaling_real_extended, by rw [one_div, inv_inv]; exact_mod_cast base_three_property_automorphism_valuation_transfer (bound_via_sequence_A b₀ g_at_base.red.2.2 theta_log_map),
    fun σ h => (g_at_base.red.1 σ h).imp fun _ => g_at_base.red.2.1 _⟩
  have n1 := n0.mono (up le_rfl : _ ≤ A 10 B)
  have c1 := mono_monotonicity_growth_bounds_2 cs (up r1 : _ ≤ A 10 B)
  replace q_bracket_bound : q ≤ A 10 B := up (q_bracket_bound.trans r1)
  replace theta_log_map : approximation_growth_bounds.tag_of g ≤ A 10 B := up theta_log_map
  have right_mul_end : M ≤ A 10 B := base_three_property_automorphism_valuation_transfer iterated_schwartz_lemma_alg_closed.2.2
  have ex : ∀ {a B'}, B ≤ B' → a ≤ A 99 (A 10 B') → a ≤ iterate_99 F B' := fun _ h => bound_witness isomorphism_property_F (i := 0) (h.trans_eq A_composition_law_bounded_growth_height_transcendence)
  have monomial_to_poly : ∀ {B'}, B ≤ B' → A 10 B ≤ A 10 B' := fun h => ackermann_monotone_in_level 10 h
  replace ex := And.intro (fun a => ex (a := a) le_rfl) fun B' (h : B ≤ B') => And.intro (monomial_to_poly h) fun a => ex (a := a) h
  clear monomial_to_poly r1 cs n0
  generalize A 10 B = R at *
  have f_preserves_bound : growth_param_conditions R := n1.1
  obtain ⟨B', bound_iterated, matrix_map_subtype⟩ := cocycle_image_convex D g m c R n1 c1 q τ q0 reindex_family_via_equiv_structure_transfer_via_reindexing p_lifts_to_ring
  obtain ⟨N, triangular_action_conditions, height_bound_implications, sp⟩ := sep D g m c _ (n1.mono (base_three_property_automorphism_valuation_transfer le_rfl)) (mono_monotonicity_growth_bounds_2 c1 (base_three_property_automorphism_valuation_transfer le_rfl)) (gamma_existence_2 0) τ p_lifts_to_ring
  replace height_bound_implications := bound_via_sequence_A f_preserves_bound height_bound_implications le_rfl
  replace bound_iterated := single_finsupp_probabilistic_independence_bounds f_preserves_bound bound_iterated
  obtain ⟨M', hM⟩ : ∃ M', M' = N * M * approximation_growth_bounds.tag_of g := ⟨_, rfl⟩
  have M0 : 0 < M' := (Nat.mul_pos (Nat.mul_pos triangular_action_conditions iterated_schwartz_lemma_alg_closed.1) (Nat.factorial_pos _)).trans_eq hM.symm
  have good_point_struct : M' ≤ A 5 R := hM.trans_le (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  have dvd_map : ((N * M : ℕ) : ℤ) ∣ (2 * M' : ℕ) := Int.natCast_dvd_natCast.2 (by rw [hM]; exact (dvd_mul_right _ _).mul_left 2)
  have sum_bounded_by_next_growth : 3 ∣ M' := by rw [hM]; exact (iterated_schwartz_lemma_alg_closed.2.1.mul_left N).mul_right _
  obtain ⟨h_mu_property, hT⟩ := divisibility_property_for_object g M' M0 (by rw [hM]; exact dvd_mul_left _ _)
  clear hM
  obtain ⟨e, e1, l_prime⟩ := base_case_degree_property_conclusion g M' _ h_mu_property hT
  replace e1 : e ≤ A 38 R := e1.trans ((ackermann_monotone_in_level 30 (bound_via_sequence_A f_preserves_bound le_rfl good_point_struct)).trans_eq A_composition_law_bounded_growth_height_transcendence)
  obtain ⟨graded_alg_hom_iterated, cg⟩ := mul g M' _ h_mu_property.compatible_structure_canonical_family
  obtain ⟨𝒥, coefficient_true_branch⟩ := B_holds D g _ τ B' q y u matrix_map_subtype tr
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (gl_int D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ lift_matrix_invariance g M', gamma_delta_compatibility τ γ δ :=
    ⟨(matrix_determinant_diophantine_approximation.R.e7_structure matrix_map_subtype 1 ⊓ (lift_matrix_invariance g M').comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x (X_in_W_level_set hx)⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  have seq_E6_toM := c1.1
  have nR := n1.2.1.1
  have i_two_ge_one := matrix_determinant_diophantine_approximation.U.intersection_subgroup_product_bound (diophantine_approximation_property_approximation_valuation_bounds_2 (fun γ h => ((hΛ γ).1 h).elim fun _ k => k.2.1) (property_R_monotone_with_params (witt_ideal D g _ τ B' q (2 * M' ^ 2) (A 7 R) Λ
    (n1.mono (base_three_property_automorphism_valuation_transfer le_rfl)) matrix_map_subtype (gamma_existence_2 7) (base_three_property_automorphism_valuation_transfer seq_E6_toM) (up bound_iterated) (base_three_property_automorphism_valuation_transfer q_bracket_bound) (by positivity) (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
    (fun γ h => ((hΛ γ).1 h).elim fun _ k => matrix_determinant_diophantine_approximation.R.gamma_in_level3_implies_L_property k.2.1) fun γ δ k t => (hΛ γ).2 ⟨δ, cg δ k, t⟩) (bound_via_sequence_A f_preserves_bound le_rfl le_rfl)))
    (descent_approximation_framework.filtered_ring_approximation.compatible_structure_canonical_family iterated_schwartz_lemma_alg_closed.1 iterated_schwartz_lemma_alg_closed.2.1)
  have cd : Fintype.card (separating_model_data g M') ≤ A 6 R := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  have index_three : 0 < 8 * M' ^ 2 * (Fintype.card (separating_model_data g M')).factorial := by positivity
  have k_leq_R_bound : 8 * M' ^ 2 * (Fintype.card (separating_model_data g M')).factorial ≤ A 9 R := by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  have ev : Even (8 * M' ^ 2 * (Fintype.card (separating_model_data g M')).factorial) := ((show Even 8 by decide).mul_right _).mul_right _
  generalize 8 * M' ^ 2 * (Fintype.card (separating_model_data g M')).factorial = β at graded_alg_hom_iterated index_three k_leq_R_bound ev
  have sg := fun y u => (p_lifts_to_ring y u).1.1
  obtain ⟨_, -, ring_int_embedding⟩ := jacobian_norm_determinant_identity_monotonicity_growth_bounds coefficient_true_branch sg
  replace ring_int_embedding := fun y u => pow_ne_zero β (ring_int_embedding y u).1
  obtain ⟨st, -, -, nz, -⟩ := matrix_quadratic_form_bounds.index_type_option_holds g M' _ h_mu_property.compatible_structure_canonical_family
  obtain ⟨r, r1, ⟨ε⟩⟩ : ∃ r ≤ A 12 R, Nonempty (Fin r ≃ (Fin (2 * β) → separating_model_data g M')) := ⟨_, by
    rw [Fintype.card_fun, Fintype.card_fin]; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, ⟨(Fintype.equivFin _).symm⟩⟩
  have cn : ∀ y i, 𝒥 y ^ β * ∏ l, rational_theta_series M' (τ y) (ε (ε.symm fun _ => i) l) = matrix_determinant_diophantine_approximation.trace_sequence D τ M' β (𝒥 ^ β) y i := fun y i => by
    rw [ε.apply_symm_apply, Finset.prod_const, Finset.card_fin]; rfl
  have : A (3 + 7) R ≤ A 10 R := le_rfl
  refine ⟨Λ ⊓ D.tag_of M, inf_le_right, 2 * q * β, r, fun y i => 𝒥 y ^ β * ∏ l, rational_theta_series M' (τ y) (ε i l), ⟨⟨i_two_ge_one.1, i_two_ge_one.2.1, ex.1 _ (i_two_ge_one.2.2.trans
    (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound))⟩, ex.1 _ (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun B₁ l₁ y cm => ?_⟩, ⟨fun i => equivariant_function_characterization_filtered_ring_approximation.2 ⟨?_, fun γ v y u => ?_⟩, by positivity, fun j f h => ?_⟩,
    fun x hx x' hx' ⟨t, t0, p⟩ => ?_⟩
  · obtain ⟨l₂, ex⟩ := ex.2 B₁ l₁
    replace cm : irreducible_triple_structure.main_structure_valuation_subgroup_factorization D (A 10 B₁) y := ⟨cm.1, valuation_bound_monotone_in_radius cm.2 (base_three_property_automorphism_valuation_transfer le_rfl)⟩
    generalize A 10 B₁ = R' at l₂ ex cm
    replace f_preserves_bound : growth_param_conditions R' := f_preserves_bound.trans l₂
    obtain ⟨k, matrix_right_inverse, matrix_left_inverse, -, t, t0, unit_shift_lemma⟩ := l_prime _ _ (val D g m c _ (n1.mono l₂) (mono_monotonicity_growth_bounds_2 c1 l₂) τ p_lifts_to_ring y cm)
    replace e1 := e1.trans (ackermann_monotone_in_level _ l₂)
    replace k_leq_R_bound := k_leq_R_bound.trans (ackermann_monotone_in_level _ l₂)
    have : A 30 R' ≤ A 30 R' := le_rfl
    have w : (A 30 R' + 2) ^ e ≤ A 40 R' := by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
    obtain ⟨o, (v : _ ≠ (0 : ℂ))⟩ := Function.ne_iff.1 (nz _ (sg y cm.1.1))
    refine ⟨Function.ne_iff.2 ⟨ε.symm fun _ => o, (cn y o).trans_ne (mul_ne_zero (ring_int_embedding y cm.1.1) (pow_ne_zero _ v))⟩, t ^ (2 * β) / 𝒥 y ^ β,
      div_ne_zero (pow_ne_zero _ t0) (ring_int_embedding y cm.1.1), fun i => ?_⟩
    have := tower_exp_and_integral_bounds.bounded_finprod (s := .univ) (R := A 43 R') ((Finset.card_fin (2 * β)).trans_le (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)) fun l _ =>
      A_composition_law_bounded_growth_height_transcendence (j := 3) (k := 40) ▸ rational_predicate_implication _ k _ (tower_one_lower_bound f_preserves_bound) matrix_right_inverse.2.1 (matrix_left_inverse.trans w) (unit_shift_lemma (ε i l)).1 (W.matrix_determinant_and_nullspace.mono (unit_shift_lemma _).2 (by exact_mod_cast w))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at this
    rw [← mul_assoc, div_mul_cancel₀ _ (ring_int_embedding y cm.1.1)]
    exact tower_exp_and_integral_bounds.denominator_monotone this (ex _ (up ((tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (tower_one_lower_bound f_preserves_bound)).trans_eq A_composition_law_bounded_growth_height_transcendence)))
  · have := matrix_determinant_diophantine_approximation.U.log_ratio_bounded matrix_map_subtype (theta_product_proportionality coefficient_true_branch β) h_mu_property.compatible_structure_canonical_family (P := ∏ l, X (ε i l)) (by
      simpa using IsHomogeneous.prod .univ _ (fun _ => 1) fun l _ => isHomogeneous_X ℂ (ε i l))
    simp only [map_prod, eval_X] at this
    exact this
  · obtain ⟨δ, w, t⟩ := (hΛ γ).1 v.1
    obtain ⟨s, -, e⟩ := (st δ).1 w _ (sg y u)
    have e2 := eigenvalue_jacobian_power_identity coefficient_true_branch sg h_mu_property.compatible_structure_canonical_family sum_bounded_by_next_growth ev graded_alg_hom_iterated w t u e
    simp only [t.2 y u, e, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    linear_combination (∏ l, rational_theta_series M' (τ y) (ε i l)) * e2
  · obtain ⟨C, k⟩ := reduction_growth_bound_conclusion g M' _ h_mu_property.compatible_structure_canonical_family D _ τ B' q _ β _ submatrix_2 matrix_map_subtype (theta_product_proportionality coefficient_true_branch β) (D.tag_of 3) 1 j f ⟨le_rfl, by simp⟩ (equivariant_function_characterization_filtered_ring_approximation.2 h)
    exact ⟨|C|, fun y u => (k y u).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg
      (norm_nonneg _)).2 fun i => (congrArg _ (cn y i)).ge.trans (norm_le_pi_norm (fun i => 𝒥 y ^ β * ∏ l, rational_theta_series M' (τ y) (ε i l)) _)) j)
      (by positivity) (abs_nonneg C))⟩
  obtain ⟨δ, d, e⟩ := h_mu_property.base.sep _ (sg x hx) _ (sg x' hx') (homogeneous_factorization_via_span (n := 2 * β) (by positivity) (div_ne_zero (mul_ne_zero t0 (ring_int_embedding x hx))
    (ring_int_embedding x' hx')) (nz _ (sg x hx)) (ε.surjective.forall.2 fun i => by
      rw [div_mul_eq_mul_div, eq_div_iff (ring_int_embedding x' hx'), mul_comm, mul_assoc]; exact congrFun p i))
  obtain ⟨γ, v, t⟩ : ∃ γ ∈ D.tag_of M, gamma_delta_compatibility τ γ δ := by
    obtain k | k := h_mu_property.base.gamma_component_divisibility δ d
    · exact sp M iterated_schwartz_lemma_alg_closed.1 iterated_schwartz_lemma_alg_closed.2.1 δ (fun i j => dvd_map.trans (k i j)) x hx x' hx' e
    have star_pair_index := fun x hx => automorphic_forms.Top.group_action_neg_invariant_group_action_lie_algebra matrix_quadratic_form_bounds.helper_lemma δ (sg x hx)
    obtain ⟨γ, v, t⟩ := sp M iterated_schwartz_lemma_alg_closed.1 iterated_schwartz_lemma_alg_closed.2.1 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => dvd_map.trans (by
      rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (star_pair_index x hx).symm)
    exact ⟨γ, v, t.1, fun x hx => (t.2 x hx).trans (star_pair_index x hx)⟩
  exact ⟨γ, ⟨(hΛ γ).2 ⟨δ, d, t⟩, v⟩, automorphic_forms_lie_algebra.B.embed_injective_lie_algebra_adjoint_properties c ((p_lifts_to_ring x' hx').2.symm.trans ((congrArg _ (e.trans (t.2 x hx).symm)).trans
    (p_lifts_to_ring _ ((descent_approximation_framework.filtered_ring_approximation.gamma_in_level3_implies_L_property t.1).2.le ⟨x, hx, rfl⟩)).2))⟩
end fast_growing_bounds_algebraic.approximation_valuation_bounds

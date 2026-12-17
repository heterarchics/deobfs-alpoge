import Proofs.orbit_decomposition_hypotheses
import Proofs.bounded_sequence_interpolation
import Proofs.valuation_entry_bounds
import Proofs.parameter_relation_monotone

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace fast_growing_bounds_algebraic.degree_bound_opaque_growth
open almost_complex_lattice_automorphic Matrix almost_complex_lattice_automorphic.L MvPolynomial fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.gl_scaling_invariance fast_growing_bounds_algebraic.approximation_valuation_bounds fast_growing_bounds_algebraic.irreducible_triple_structure.nonvanishing_interpolation_bounds
open matrix_quadratic_form_bounds (matrix_over fin_g_coproduct separating_model_data valid_params_probabilistic_independence_bounds omega_is_good toR int_matrix_to_real_matrix_quadratic_form_bounds rational_theta_series symm_implies)
open irreducible_triple_structure (contraction_like_map main_structure_valuation_subgroup_factorization rho_fixes_matrix_kappa)
open descent_approximation_framework.filtered_ring_approximation (equivariant_function_characterization_filtered_ring_approximation compatible_structure_canonical_family)
attribute [local irreducible] fast_growing_bounds_algebraic.A
variable {g R : ℕ} {D : data_bundle_almost_complex_lattice_automorphic}
theorem complex_analytic_bound (map_compose_law : prop_diophantine_approximation_bound) {ρ π} (s : transfer_structure_congruence.is_valid_representation_pair (g := g) D ρ π) (f_preserves_bound : growth_param_conditions R) (nR : D.n ≤ R) (seq_E6_toM : g ≤ R) (h1 : ∀ i, neighborhood_structure R (ρ (Pi.single i 1)))
    {τ} (m : τ ∈ symm_implies g) (c : main_structure_valuation_subgroup_factorization D R (π τ)) : tau_condition τ (A 30 R) := by
  obtain ⟨⟨hy, cm⟩, al⟩ := c
  choose K matrix_right_inverse using fun i => (s.2.2.1 (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [cast_vec_int_to_rat, e]⟩
  have matrix_left_inverse : ∀ i p q, |K i p q| ≤ R := fun i p q => by simpa [matrix_right_inverse, omega_is_good] using (prop_implies_succ (h1 i p q)).2
  have : R ≤ R := le_rfl
  have : A 9 R ≤ A 9 R := le_rfl
  have : A 12 R ≤ A 12 R := le_rfl
  have : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le nR
  have : Fintype.card (fin_g_coproduct g) ≤ A 1 R := by rw [Fintype.card_sum, Fintype.card_fin]; exact gl_scaling_invariance.ad f_preserves_bound (base_three_property_automorphism_valuation_transfer seq_E6_toM) (base_three_property_automorphism_valuation_transfer seq_E6_toM)
  let U : Set (matrix_over g ℤ) := {M | (∃ x ∈ D.minimal_sub_object (π τ), omega_is_good M = ρ x) ∧ ∀ p q, |M p q| ≤ A 12 R}
  have mapped_G_satisfies_condition : ∀ M ∈ U, ∀ M' ∈ U, M * M' = M' * M := by
    rintro M ⟨⟨x, u, e⟩, -⟩ M' ⟨⟨x', u', e'⟩, -⟩
    refine matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.intEmbed_injective ?_
    rw [matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.int_to_rat_mul, matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.int_to_rat_mul, e, e', ← sub_eq_zero, ← s.2.2.2.1, mem_iff_ad_zero.1 (transfer_structure_congruence.p_adic_density_averaging.bottom_iff_le_closure.1 cm u') x u, map_zero]
  have sp : matrix_quadratic_form_bounds.cast_to_complex τ ∈ Submodule.span ℝ ((fun M : matrix_over g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) := by
    generalize e : Submodule.span ℝ ((fun M : matrix_over g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) = W
    rw [s.2.2.2.2.2 τ m]
    refine W.smul_mem _ ((real_span_le_iff (W := W.comap (Fintype.linearCombination ℝ fun i => toR (ρ (Pi.single i 1))))).2 (fun x u => ?_)
      (projection_satisfies_relation hy).2.2)
    have := transfer_structure_congruence.integral_lift_result.lift_equiv (W := (W.restrictScalars ℚ).comap (Fintype.linearCombination ℚ fun i => toR (ρ (Pi.single i 1))))
      (map_compose_law D R _ f_preserves_bound nR al cm) (fun a u l => e ▸ Submodule.subset_span ⟨of fun p q => ∑ i, a i * K i p q, ⟨⟨_, u, by
        rw [pi_eq_sum_univ' (cast_vec_int_to_rat a), map_sum]
        ext p q
        simp only [map_smul, matrix_right_inverse]
        simp [omega_is_good, cast_vec_int_to_rat, Matrix.sum_apply]⟩, fun p q => (relation_weakening fun i => abs_mul_le_mul_abs (l i) (matrix_left_inverse i p q)).trans (Int.ofNat_le.2 (by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound))⟩,
          Matrix.ext fun p q => by simp [Fintype.linearCombination_apply, Matrix.sum_apply, matrix_right_inverse, cast_vec_int_to_rat, toR, omega_is_good, Rat.smul_def]⟩) u
    rw [Submodule.mem_comap, Fintype.linearCombination_apply]
    simp only [int_to_rat_coe, Rat.cast_smul_eq_qsmul]
    exact this
  have j : ∀ p q, |J (Fin g) ℤ p q| ≤ (1 : ℕ) := by
    rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  exact ⟨m, U, fun M u => ⟨mapped_G_satisfies_condition M u, (Commute.span_left (by
    rintro _ ⟨M', u', rfl⟩
    exact (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.determinant_mul_lie_lattice_entry_bounds _ _).symm.trans ((congrArg int_matrix_to_real_matrix_quadratic_form_bounds (mapped_G_satisfies_condition M' u' M u)).trans (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.determinant_mul_lie_lattice_entry_bounds _ _))) _ sp).eq, (neg_le_abs _).trans
      ((relation_weakening fun p => col_span_le_submodule (col_span_le_submodule (col_span_le_submodule j (N := Mᵀ) fun p q => u.2 q p) j) u.2 p p).trans (Int.ofNat_le.2 (by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound)))⟩, sp⟩
theorem homogeneous_poly_degree_bound {κ : Type} {Λ k j} {s : vec_2 D.n ℝ → κ → ℂ} (h : ∀ i, (s · i) ∈ submodule_from_subgroup_and_condition Λ k) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    (fun y => eval (s y) P) ∈ submodule_from_subgroup_and_condition Λ (k * j) := ⟨good_tuple_structure_polynomial_representation_and_determinant_solvers.mvpoly_eval_mem_bounded_diff_on (fun i => (h i).1) P, fun γ u y v =>
  (congrArg (eval · P) (funext fun i => (h i).2 γ u y v)).trans ((theta_series_lie_algebra.hom_preserves_smul p _ (s y)).trans (by rw [pow_mul]))⟩
theorem product_construction_preserves_opaque_property {σ τ : Type} [Fintype σ] [Fintype τ] {m : ℕ} (B : growth_param_conditions R) (l : Fintype.card σ + Fintype.card τ ≤ R) (l₁ : m ≤ R)
    (l' : Fintype.card (τ × (Fin m → σ)) ≤ R) {Z : (τ × (Fin m → σ) → ℂ) → Prop} (z : complex_invariance R Z) :
    complex_invariance (A 1 (A 1 (A 1 R))) fun p : (σ → ℂ) × (τ → ℂ) => Z fun i => p.2 i.1 * ∏ l, p.1 (i.2 l) := by
  have n := dimension_product_bound.le.trans l
  have q : hermitian_complex_structure ℂ (A 1 (A 1 R)) fun (p : (σ → ℂ) × (τ → ℂ)) (i : τ × (Fin m → σ)) => p.2 i.1 * ∏ l, p.1 (i.2 l) := fun i => by
    refine ⟨X (Sum.inr (i.1.1, ())) * ∏ l, X (Sum.inl (i.1.2 l, ())), tower_exp_and_integral_bounds.mv_poly_height_bound_mono (tower_exp_and_integral_bounds.mv_poly_height_bound_mul (base_three_property_automorphism_valuation_transfer n) (tower_exp_and_integral_bounds.variable_satisfies (P.iterate_R_ge_two (tower_one_lower_bound B)) _)
      (tower_exp_and_integral_bounds.mv_poly_height_bound_mono (tower_exp_and_integral_bounds.product_card_bound_analytic_combinatorics n ((Finset.card_fin m).trans_le l₁) fun _ _ => tower_exp_and_integral_bounds.variable_satisfies (P.iterate_R_ge_two B) _) (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k B)) (P.iterate_R_ge_two (tower_one_lower_bound B)))
        (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (tower_one_lower_bound B)), fun p => ?_⟩
    simp only [ev, map_mul, map_prod, eval_X]
    rfl
  exact rho_fixes_matrix_kappa (P.approx_relation_comp (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer n)) (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (rank_K_K_reaches_class_zero.le.trans l'))) (P.iterate_R_ge_two (tower_one_lower_bound (tower_one_lower_bound B))) q (rho_fixes_matrix_kappa z (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer le_rfl)))) (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (tower_one_lower_bound (tower_one_lower_bound B)))
theorem rational_num_bound {F : ℕ → ℕ} (isomorphism_property_F : fast_growing_structure F) (f_preserves_bound : growth_param_conditions R) {σ : Type} [Fintype σ] {k i w r m : ℕ} (_ : k ≤ R) (_ : i ≤ R) (_ : w ≤ R)
    (c : Fintype.card σ ≤ R) (_ : r ≤ R) (_ : m ≤ R) : ∃ d, 1 + (k * i + w * (i * 1)) = d ∧ d ≤ F R ∧ (w + k) * d ≤ F R ∧
      Fintype.card σ + Fintype.card (Fin r) ≤ F R ∧ Fintype.card (Fin r × (Fin m → σ)) ≤ F R := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  generalize Fintype.card σ = c at *
  refine ⟨_, rfl, le_trans ?_ (isomorphism_property_F.le R), le_trans ?_ (isomorphism_property_F.le R), le_trans ?_ (isomorphism_property_F.le R), le_trans ?_ (isomorphism_property_F.le R)⟩ <;>
  repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound
theorem main_height_implication_unconditional (go : good_triples_height.main_prop_statement_good_triples_height) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (nu : good_tuple_structure_polynomial_representation_and_determinant_solvers.ackermann_growth_bounds_3) (cl : irreducible_triple_structure.list_extension_existence) : diophantine_approximation_bounds_7.H.h_main_hypothesis_b := by
  intro main_conclusion_under_hypotheses_antisymmetric_forms_and_lie_algebra_coordinates _ _ map_compose_law _ base_case_degree_property_conclusion rational_predicate_implication F S isomorphism_property_F nm to_rat_alg_hom val g D ρ π s M R not_dvd_eight modular_e6 seq_E6_toM sd h1
  obtain ⟨⟨h_mu_property, -⟩, hT⟩ := (go g M (not_dvd_eight.mono (by decide) le_rfl)).pure
  have iterated_schwartz_lemma_alg_closed : OpSubgroupStructure M R := ⟨not_dvd_eight.1, not_dvd_eight.relation_energy_divides_M (by norm_num) (approximation_growth_bounds.le_R_implies_le_E 8 (by omega)), h_mu_property.le.1.trans modular_e6⟩
  obtain ⟨Λ, k, m, H, t, h_l_exists_2, km, ht, H0, bound_n_H⟩ := main_conclusion_under_hypotheses_antisymmetric_forms_and_lie_algebra_coordinates g D ρ π s M _ R h_mu_property.compatible_structure_canonical_family iterated_schwartz_lemma_alg_closed.2.1 sd.1 seq_E6_toM iterated_schwartz_lemma_alg_closed.2.2 sd.2.1.1
  obtain ⟨rr, ⟨w, w_of_EE_identity, ⟨𝒯, b, -⟩, w_is_grade_zero, f_i_nonzero, -, full⟩, -⟩ := nm.nm D M R sd iterated_schwartz_lemma_alg_closed
  obtain ⟨e, e1, coefficient_true_branch⟩ := base_case_degree_property_conclusion g M _ h_mu_property hT
  replace val : irreducible_triple_structure.Val F D R ((S.C D).θ M) := val D M R sd iterated_schwartz_lemma_alg_closed
  generalize (S.C D).θ M = θ at *
  have Q := (to_rat_alg_hom D R sd).1
  have m_divisible_by_three := (compatible_structure_canonical_family (D := D) iterated_schwartz_lemma_alg_closed.1 iterated_schwartz_lemma_alg_closed.2.1).1
  have proper_subgroup_existence : Λ.relIndex (D.tag_of M) ≠ 0 := fun e => h_l_exists_2.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right m_divisible_by_three e)
  have u := eval_le_constant_bound isomorphism_property_F
  have i_two_ge_one := bound_A_by_F isomorphism_property_F ((Subgroup.relIndex_le_of_le_right m_divisible_by_three h_l_exists_2.2.1.ne').trans h_l_exists_2.2.2)
  have matrix_right_inverse := bound_A_by_F isomorphism_property_F (le_self_add.trans km)
  have m1 := bound_A_by_F isomorphism_property_F (le_add_self.trans km)
  have c1 : Fintype.card (separating_model_data g M) ≤ F R := (show _ = M ^ (2 * g) by simp [two_mul]).trans_le (h_mu_property.le.2.trans (modular_e6.trans (u R)))
  obtain ⟨d, hd, D4_vec_mul_injective, complex_sum_bounded_by, c2, abs_le_one_cases⟩ := rational_num_bound isomorphism_property_F (sd.1.trans (u R)) matrix_right_inverse i_two_ge_one w_of_EE_identity c1 rr m1
  have double_submodule_via_product : F (F R) ≤ F^[4] R := (u _).trans (u _)
  have u0 : R ≤ F (F R) := (u _).trans (u _)
  have f_preserves_bound : growth_param_conditions (F^[4] R) := sd.1.trans (u0.trans double_submodule_via_product)
  have n0 : ∀ y ∈ D.X, (fun I : Fin m → separating_model_data g M => H y * ∏ l, rational_theta_series M (t y) (I l)) ≠ 0 := fun y o z => by
    obtain ⟨j, P, ring_int_embedding, p, n, -⟩ := bound_n_H.coannihilator_map_to_series y o
    exact n (by simpa [z, ring_int_embedding.ne'] using theta_series_lie_algebra.hom_preserves_smul p 0 0)
  have f1 : ∀ i : _ × (Fin m → separating_model_data g M), (fun y => θ y i.1 * (H y * ∏ l, rational_theta_series M (t y) (i.2 l))) ∈ submodule_from_subgroup_and_condition Λ (w + k) := fun i =>
    ⟨mul_mem (s := good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D) (f_i_nonzero _).1 (bound_n_H.theta_specialization.2.2.2.2 _).1, fun γ o y v => (congrArg₂ (· * ·) ((f_i_nonzero _).2 γ (bound_n_H.theta_specialization.2.2.2.1.1 o) y v)
      ((bound_n_H.theta_specialization.2.2.2.2 _).2 γ o y v)).trans ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (pow_add _ _ _).symm))⟩
  refine ⟨_, rho_fixes_matrix_kappa (product_construction_preserves_opaque_property (tower_one_lower_bound (tower_one_lower_bound f_preserves_bound)) (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (c2.trans double_submodule_via_product))) (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (m1.trans ((u _).trans double_submodule_via_product)))) (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (abs_le_one_cases.trans double_submodule_via_product)))
    (cl _ _ {y | main_structure_valuation_subgroup_factorization D (F (F (F R))) y} (fun y i => θ y i.1 * (H y * ∏ l, rational_theta_series M (t y) (i.2 l))) d (A 37 (F^[4] R)) (tower_one_lower_bound f_preserves_bound) (base_three_property_automorphism_valuation_transfer (abs_le_one_cases.trans double_submodule_via_product))
      (base_three_property_automorphism_valuation_transfer (D4_vec_mul_injective.trans double_submodule_via_product)) fun y c => ?_)) (bound_witness isomorphism_property_F (i := 4) (j := 41) (by rw [A_composition_law_bounded_growth_height_transcendence, A_composition_law_bounded_growth_height_transcendence, A_composition_law_bounded_growth_height_transcendence, A_composition_law_bounded_growth_height_transcendence])), ?_⟩
  · refine A_composition_law_bounded_growth_height_transcendence (j := 1) (k := 36) ▸ product_of_bounded_sequences (tower_one_lower_bound f_preserves_bound) ((val _ (u0.trans (u _)) y c).mono (base_three_property_automorphism_valuation_transfer le_rfl)) ⟨n0 y c.1.1, ?_⟩
    obtain ⟨τ, o, rfl⟩ := s.2.2.2.2.1.2.2 c.1.1
    have z := u0.trans double_submodule_via_product
    obtain ⟨K, matrix_right_inverse, matrix_left_inverse, -, a, a0, unit_shift_lemma⟩ := coefficient_true_branch _ _ (complex_analytic_bound map_compose_law s f_preserves_bound (sd.2.1.1.trans z) (seq_E6_toM.trans z) (fun i => square_upper_bound (h1 i) z) o (c.mono (u _)))
    have v := nat_poly_bound_growth_bound_predicates (j := 31) f_preserves_bound (gl_scaling_invariance.ad (j := 30) (b := 2) f_preserves_bound le_rfl (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))) (up (e1.trans (irreducible_triple_structure.ackermann_monotone_in_level 30 (modular_e6.trans z))))
    refine ⟨a ^ m / H (π τ), div_ne_zero (pow_ne_zero _ a0) (H0 _ c.1.1), fun I => ?_⟩
    rw [← mul_assoc, div_mul_cancel₀ _ (H0 _ c.1.1), ht τ o, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact tower_exp_and_integral_bounds.denominator_monotone (tower_exp_and_integral_bounds.bounded_finprod ((Finset.card_fin m).trans_le (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (m1.trans ((u _).trans double_submodule_via_product))))) fun l _ => rational_predicate_implication _ K _ (tower_one_lower_bound f_preserves_bound) matrix_right_inverse.2.1
      (matrix_left_inverse.trans v) (unit_shift_lemma (I l)).1 (W.matrix_determinant_and_nullspace.mono (unit_shift_lemma _).2 (by exact_mod_cast v))) ((tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (tower_one_lower_bound (tower_one_lower_bound f_preserves_bound))).trans_eq (by rw [A_composition_law_bounded_growth_height_transcendence, A_composition_law_bounded_growth_height_transcendence]))
  rintro τ o y p _ _ ⟨a, a0, rfl⟩ ⟨c, c0, rfl⟩
  have x := s.2.2.2.2.1.1 o
  have a1 := div_ne_zero (pow_ne_zero m a0) (H0 _ x)
  have v : ∀ I : Fin m → separating_model_data g M, ∏ l, (a • rational_theta_series M τ) (I l) = a ^ m / H (π τ) * (H (π τ) * ∏ l, rational_theta_series M (t (π τ)) (I l)) := fun I => by
    rw [← mul_assoc, div_mul_cancel₀ _ (H0 _ x), ht τ o, ← Fin.prod_const, ← Finset.prod_mul_distrib]; rfl
  simp only [v]
  refine ⟨fun h => ?_, fun ⟨γ, i, _, q, e⟩ j l P hP z => ?_⟩
  · obtain ⟨γ, i, r, height_zero_real, e⟩ := conjugate_sandwich_eq_id lv ho nu proper_subgroup_existence w_is_grade_zero one_pos n0 full (fun _ _ => ⟨1, fun _ _ => one_ne_zero, fun P q => by
      simpa using homogeneous_poly_degree_bound bound_n_H.theta_specialization.2.2.2.2 q⟩) p (smul_ne_zero c0 (b.model.ne y p)) (smul_ne_zero a1 (n0 _ x))
        fun P q z => h _ hd.le P q fun y c => z y c.1.1
    obtain ⟨δ, j, _, rfl, e'⟩ := bound_n_H.sep _ x _ (good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv i p) ⟨r⁻¹ * _, mul_ne_zero (inv_ne_zero height_zero_real) a1, by
      rw [mul_smul, e, inv_smul_smul₀ height_zero_real]⟩
    obtain ⟨r, height_zero_real, e⟩ := (b.sep y p _ (good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv i p)).2 ⟨γ, i, rfl⟩
    obtain ⟨r', r1, e''⟩ := (b.sep _ x _ (good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv i p)).2 ⟨δ, j, e'⟩
    exact ((b.sep _ x y p).1 ⟨r⁻¹ * r', mul_ne_zero (inv_ne_zero height_zero_real) r1, by rw [mul_smul, ← e'', e, inv_smul_smul₀ height_zero_real]⟩).imp
      fun γ i => ⟨i.1, _, rfl, i.2⟩
  obtain ⟨r, -, e⟩ := (b.sep _ x y p).2 ⟨γ, i, q ▸ e⟩
  refine (congrArg (eval · P) (funext fun i => ?_)).trans ((theta_series_lie_algebra.hom_preserves_smul hP (c * r * (a ^ m / H (π τ))) _).trans (mul_eq_zero_of_right _
    (Q.bounded_vanishing_extends _ u0 Λ _ ((Nat.mul_le_mul_left _ l).trans complex_sum_bounded_by) _ (irreducible_triple_structure.subgroup_index_bound_monotone_in_ring h_l_exists_2 ((bound_A_by_F isomorphism_property_F le_rfl).trans (u _))) (equivariant_function_characterization_filtered_ring_approximation.2 (homogeneous_poly_degree_bound f1 hP)) z _ x)))
  simp only [e, Pi.smul_apply, smul_eq_mul]
  ring
end fast_growing_bounds_algebraic.degree_bound_opaque_growth

import Proofs.theta_trivial_product_subgroup
import Proofs.ackermann_growth_bound_2
import Proofs.growth_bound_monotonicity
import Proofs.special_element_closure

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.theta_transformation_determinant_condition
attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.S automorphic_transfer_framework.ideal_saturation_main_theorems
open matrix_quadratic_form_bounds (multiplicative_submultiplicative approx_mod_integer valid_params_probabilistic_independence_bounds omega_is_good lift_matrix_invariance)
open theta_series_lie_algebra (co star_preserves_lie_bracket fixes_low_vectors)
open approximation_growth_bounds (E le_one_of_le_enum E_geq_R_monotone_lower_bound)
open fast_growing_bounds_algebraic (fast_growing_structure iterate_99)
open fast_growing_bounds_algebraic.B (gamma_delta_compatibility bounded_inverse_approximation witt_congruence_pair)

def torsion_approximation_property_approximation_valuation_bounds_2 : Prop := fast_growing_bounds_algebraic.B.simplified_uniform_bound fun D g _ c R => bounded_inverse_approximation g R → ∀ τ, fast_growing_bounds_algebraic.B.morphism_data_spectral_diophantine_framework c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ M, 0 < M → 3 ∣ M → ∀ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g,
  approx_mod_integer (N * M) δ.1 1 → ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ x) → ∃ γ ∈ D.tag_of M, gamma_delta_compatibility τ γ δ
theorem mono {F G : ℕ → ℕ} (h : trace_inequality_bound_good_uniformization_hypotheses F) (l : ∀ R, F R ≤ G R) : trace_inequality_bound_good_uniformization_hypotheses G := fun n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s k f p p' b v d =>
  (h n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s k f p p' b v ((Nat.factorial_dvd_factorial (l R)).trans d)).imp fun _ o =>
    ⟨o.1, ⟨o.2.1.1, o.2.1.2.imp fun _ t => ⟨t.1.trans (l _), t.2⟩⟩, o.2.2⟩
theorem product_norm_bound_spectral_bounds_and_nilpotency (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (pt : automorphic_forms_lie_algebra.hodge_locus_property) (reindex_family_via_equiv_structure_transfer_via_reindexing : theta_series_lie_algebra.lie_ideal_dimension_bounds.prop_forall_lambda_zero) (h_mu_property : good_triples_height.main_prop_statement_good_triples_height) (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) (cocycle_image_convex : fast_growing_bounds_algebraic.B.bounded_evaluation_scheme) (witt_ideal : fast_growing_bounds_algebraic.B.lie_ideal_nerette_bound)
    (mul : fast_growing_bounds_algebraic.B.bounded_fiber_membership) (sp : torsion_approximation_property_approximation_valuation_bounds_2) {F : ℕ → ℕ} (isomorphism_property_F : fast_growing_structure F) (gp : factorial_divisibility_condition F) : trace_inequality_bound_good_uniformization_hypotheses (iterate_99 F) := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R property_embedding_monotone_in_R cs p_lifts_to_ring q0 q_bracket_bound mul_e2_eq_self ⟨M0, _⟩ dvd_map
  have sd := property_embedding_monotone_in_R.2.2.1.1
  have b : approximation_growth_bounds.growth_param_conditions R := sd.1
  have b' : approximation_growth_bounds.growth_param_conditions (R + M) := b.mono (Nat.le_add_right _ _)
  have i0 : ∀ k R, R ≤ F^[k] R := fun k R => iterate_F_monotone_diophantine_approximation_bounds_8 isomorphism_property_F (Nat.zero_le k) R
  have scaled_basis_function : 65536 ≤ F R := b.trans (i0 1 R)
  obtain ⟨L, hL⟩ : ∃ L, (F R).factorial = L := ⟨_, rfl⟩
  have h_zero_smul : 0 < L := hL ▸ Nat.factorial_pos _
  have gl_int_to_matrix_R : ∀ G ≤ g + g', ∀ M, 0 < M → L ∣ M → good_triples_height.good_triples_structure G M (E 95 M) := fun G l M o d => h_mu_property G M ⟨o, .trans (hL ▸
    Nat.factorial_dvd_factorial ((approximation_growth_bounds.E_monotone 6 (le_one_of_le_enum b (.add (.Le_antitone l (.add (.le_of_le_R (le_of_add_le_left property_embedding_monotone_in_R.2.1)) (.le_of_le_R cs.1))) .rational_num_bound))).trans
      ((approximation_growth_bounds.E_add_cancel 6 1 R).trans_le (iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) isomorphism_property_F b le_rfl)))) d⟩
  have height_zero_real : R + 1 ≤ L := (F_strictly_exceeds_identity isomorphism_property_F R).trans_le (hL ▸ Nat.self_le_factorial _)
  have r1 : R + 1 ≤ E 95 L := height_zero_real.trans (E_geq_R_monotone_lower_bound _ _)
  have r2 : E 95 L ≤ F^[3] R := iterate_bound_step_diophantine_approximation_bounds_8 isomorphism_property_F (b.trans (le_of_lt height_zero_real)) ((hL ▸ le_one_of_le_enum scaled_basis_function (.le_factorial (.le_of_le_R le_rfl))).trans (iterate_bound_step_diophantine_approximation_bounds_8 (m := 1) isomorphism_property_F scaled_basis_function le_rfl))
  have n1 : witt_congruence_pair B.D (E 95 L) := fast_growing_bounds_algebraic.B.witt_congruence_pair.mono ⟨b.mono (Nat.le_succ R), ⟨sd.2.1.1.trans (Nat.le_succ R), fun i j k =>
    (sd.2.1.2 i j k).trans (Nat.cast_le.2 (Nat.le_succ R))⟩, _, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, fun i => by
      obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := sd.2.2 (i, ())
      exact ((Complex.norm_real _).ge.trans (bounded_complex_number_property_holds_root_norm_and_integrality R _ ⟨P, p1, p2, two_pow_le_ack_three, (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom _ P).trans
        ((congrArg _ pow_four_le_two_pow).trans (map_zero _))⟩).1).trans_eq (Nat.cast_succ R).symm⟩ r1
  have c1 := fast_growing_bounds_algebraic.B.mono_monotonicity_growth_bounds_2 cs (le_of_lt r1)
  have g_at_base := gl_int_to_matrix_R g' (Nat.le_add_left _ _) L h_zero_smul dvd_rfl
  have gamma_existence_2 : ∀ R', E 95 L ≤ R' → bounded_inverse_approximation g' R' := fun R' l => ⟨_, g_at_base.good.red.1, by
    rw [one_div, inv_inv]; exact_mod_cast g_at_base.pure.1.1.red.2.2.trans l, g_at_base.good.red.2⟩
  obtain ⟨shift_le_out, bound_iterated, matrix_map_subtype⟩ := cocycle_image_convex B.D g' m c _ n1 c1 q τ q0 mul_e2_eq_self p_lifts_to_ring
  obtain ⟨N, triangular_action_conditions, height_bound_implications, sp⟩ := sp B.D g' m c _ n1 c1 (gamma_existence_2 _ le_rfl) τ p_lifts_to_ring
  have block_matrix_assembly := b.mono (i0 4 R)
  replace dvd_map : N * L ∣ M := ((Nat.mul_dvd_mul (Nat.dvd_factorial triangular_action_conditions (height_bound_implications.trans (iterate_bound_step_diophantine_approximation_bounds_8 isomorphism_property_F n1.1 r2))) hL.symm.dvd).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ((le_one_of_le_enum block_matrix_assembly (.add (.le_of_le_R le_rfl)
      (.le_of_le_R (iterate_F_monotone_diophantine_approximation_bounds_8 isomorphism_property_F (m := 1) (by norm_num) R)))).trans ((iterate_bound_step_diophantine_approximation_bounds_8 isomorphism_property_F block_matrix_assembly le_rfl).trans (iterate_F_monotone_diophantine_approximation_bounds_8 isomorphism_property_F (by norm_num) R)))))).trans dvd_map
  have lie_algebra_map_abbrev : L ∣ M := dvd_of_mul_left_dvd dvd_map
  have m_divisible_by_three : 3 ∣ L := hL ▸ Nat.dvd_factorial three_pos (le_trans (by norm_num) scaled_basis_function)
  have G' := (gl_int_to_matrix_R g' (Nat.le_add_left _ _) M M0 lie_algebra_map_abbrev).good
  have m0 := a.b.ps_val_galois g r L _ _ (gl_int_to_matrix_R g (Nat.le_add_right _ _) L h_zero_smul dvd_rfl).good
  have m1 := a.b.ps_val_galois g r M _ _ (gl_int_to_matrix_R g (Nat.le_add_right _ _) M M0 lie_algebra_map_abbrev).good
  have fx : ∀ v : vec_2 B.D.n ℝ, W.over_morphism_component_properties 1 *ᵥ v = v := fun v => by rw [show W.over_morphism_component_properties 1 = 1 from almost_complex_lattice_automorphic.L.coe_matrix_one, one_mulVec]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (gl_int B.D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ lift_matrix_invariance g' M, gamma_delta_compatibility τ γ δ :=
    ⟨(matrix_determinant_diophantine_approximation.R.e7_structure matrix_map_subtype 1 ⊓ (lift_matrix_invariance g' M).comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x ⟨hx, fx x⟩⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  replace sp : ∀ δ ∈ lift_matrix_invariance g' M, ∀ x ∈ B.D.X, ∀ x' ∈ B.D.X, τ x' = matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ x) → ∃ γ ∈ B.D.tag_of L, gamma_delta_compatibility τ γ δ :=
    fun δ d x hx x' hx' e => by
      have dvd_map : ((N * L : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (dvd_map.mul_left 2)
      obtain k | k := G'.base.gamma_component_divisibility δ d
      · exact sp L h_zero_smul m_divisible_by_three δ (fun i j => dvd_map.trans (k i j)) x hx x' hx' e
      have star_pair_index := fun x hx => automorphic_forms.Top.group_action_neg_invariant_group_action_lie_algebra matrix_quadratic_form_bounds.helper_lemma δ (p_lifts_to_ring x hx).1.1
      obtain ⟨γ, o, t⟩ := sp L h_zero_smul m_divisible_by_three ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => dvd_map.trans (by
        rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (star_pair_index x hx).symm)
      exact ⟨γ, o, t.1, fun x hx => (t.2 x hx).trans (star_pair_index x hx)⟩
  have fin24_to_fin4_integer_table : F^[4] R ≤ F^[4] (R + M) := isomorphism_property_F.mono.iterate 4 (Nat.le_add_right _ _)
  have etale_lifting_2 := (r2.trans (iterate_F_monotone_diophantine_approximation_bounds_8 isomorphism_property_F (n := 4) (by norm_num) R)).trans fin24_to_fin4_integer_table
  have i_two_ge_one := witt_ideal B.D g' _ τ shift_le_out q (2 * M ^ 2) _ Λ (n1.mono etale_lifting_2) matrix_map_subtype (gamma_existence_2 _ etale_lifting_2) (c1.1.trans etale_lifting_2) ((bound_iterated.trans (iterate_bound_step_diophantine_approximation_bounds_8 isomorphism_property_F n1.1 r2)).trans fin24_to_fin4_integer_table)
    (q_bracket_bound.trans ((le_of_lt r1).trans etale_lifting_2)) (by positivity) ((le_one_of_le_enum b' (.mul .rational_num_bound (.pow (.le_of_le_R (Nat.le_add_left _ _)) .rational_num_bound))).trans
      (iterate_bound_step_diophantine_approximation_bounds_8 isomorphism_property_F b' (i0 3 _))) (fun γ h => ((hΛ γ).1 h).elim fun _ k => matrix_determinant_diophantine_approximation.R.gamma_in_level3_implies_L_property k.2.1)
    fun γ δ k t => (hΛ γ).2 ⟨δ, (mul g' M _ G'.compatible_structure_canonical_family).2 δ k, t⟩
  obtain ⟨Γ₀, g1, -⟩ := gp n D μ₀ h₀ g r B 𝔲 e R property_embedding_monotone_in_R L h_zero_smul hL.dvd
  obtain ⟨Γ₁, g2, inv_gamma_mul_eq_one⟩ := gp n D μ₀ h₀ g r B 𝔲 e R property_embedding_monotone_in_R M M0 (hL.dvd.trans lie_algebra_map_abbrev)
  obtain ⟨iterate_three_eq_compose, T, t1, t2⟩ := property_R_monotone_with_params e a x.lv m1 g2 inv_gamma_mul_eq_one i_two_ge_one
  have le_two_pow_T := b'.mono (i0 5 _)
  refine ⟨isomorphism_data_affine_map_intertwining e M Λ, ⟨⟨iterate_three_eq_compose, T, T.finite_toSet, t2⟩, fun γ ⟨β, s, δ, d, k⟩ => let ⟨δ', d1, d2⟩ := (hΛ δ).1 d; ⟨β, s, δ, δ', d1, d2, k⟩⟩,
    ⟨iterate_three_eq_compose, T, (t1.trans (le_one_of_le_enum le_two_pow_T (.mul (.le_of_le_R (iterate_F_monotone_diophantine_approximation_bounds_8 isomorphism_property_F (m := 1) (by norm_num) _)) (.le_of_le_R (iterate_bound_step_diophantine_approximation_bounds_8 isomorphism_property_F (n1.1.mono etale_lifting_2) le_rfl))))).trans
      ((iterate_bound_step_diophantine_approximation_bounds_8 isomorphism_property_F le_two_pow_T le_rfl).trans (iterate_F_monotone_diophantine_approximation_bounds_8 isomorphism_property_F (n := 99) (by norm_num) _)), t2⟩,
    base_case_zero_index e a p_lifts_to_ring pt (a.b.ps_val_galois _ _ M _ _ (gl_int_to_matrix_R _ le_rfl M M0 lie_algebra_map_abbrev).good) h₀ (fun γ ⟨β, s, δ, d, k⟩ μ h =>
      ring_hom_maps_integer_cast (R := ℂ) γ ▸ (k.co_exp_ad_eq_xi a ((m1.mem β).1 s).1 (i_two_ge_one.1 δ d) h).1) fun μ h μ' h' => ?_⟩
  obtain ⟨⟨x1, c0_prime_bound⟩, -⟩ := sigma_mu_in_BX e h
  obtain ⟨⟨one_le_y_x, y2⟩, -⟩ := sigma_mu_in_BX e h'
  refine (polynomial_nat_bounded_by_power a m1 G'.compatible_structure_canonical_family x1 one_le_y_x (p_lifts_to_ring _ c0_prime_bound).1.1 (p_lifts_to_ring _ y2).1.1).trans ⟨fun ⟨p, p'⟩ => ?_, ?_⟩
  · obtain ⟨β, s, w⟩ := m1.sep _ x1 _ one_le_y_x p
    obtain ⟨δ', d1, d2⟩ := G'.base.sep _ (p_lifts_to_ring _ c0_prime_bound).1.1 _ (p_lifts_to_ring _ y2).1.1 p'
    obtain ⟨δ, d3, D4_vec_mul_injective⟩ := sp δ' d1 _ c0_prime_bound _ y2 d2
    have complex_sum_bounded_by : (e.σ μ').2 = multiplicative_action_instance δ (e.σ μ).2 := automorphic_forms_lie_algebra.B.embed_injective_lie_algebra_adjoint_properties c ((p_lifts_to_ring _ y2).2.symm.trans ((congrArg _ (d2.trans (D4_vec_mul_injective.2 _ c0_prime_bound).symm)).trans
      (p_lifts_to_ring _ ((matrix_determinant_diophantine_approximation.R.gamma_in_level3_implies_L_property D4_vec_mul_injective.1).2.le ⟨_, c0_prime_bound, rfl⟩)).2))
    have s0 := divisor_bound_monotone reindex_family_via_equiv_structure_transfer_via_reindexing M0 lie_algebra_map_abbrev s
    obtain ⟨γ, o, k⟩ := equiv_iff_orbit.1 ((g1.2.2 μ h μ' h').1.1 ⟨β, s0, δ, d3, _, rfl, Prod.ext w complex_sum_bounded_by⟩)
    obtain ⟨β', s', δ₁, derivation_six_is_zero, R'⟩ := g1.2.1 γ o
    have fin_sum_inclusion : ∀ {β}, β ∈ star_preserves_lie_bracket g r L → fixes_low_vectors β := fun h => ((m0.mem _).1 h).1
    obtain ⟨h_derivation_bound_2, h_d8⟩ := ((x.lv _ L).1 _).1 derivation_six_is_zero
    have v := (projection_pair_data.co_exp_ad_eq_xi a (fin_sum_inclusion s') h_derivation_bound_2 (γ := int_vec_to_rat γ) R' h).2
    rw [ring_hom_maps_integer_cast, ← k] at v
    have mm := mul_mem (inv_mem s0) s'
    have e1 := uniform_valuation_injectivity a (fin_sum_inclusion mm) (congruence_mod_four e a m0 (hL ▸ Nat.dvd_factorial two_pos (le_trans (by norm_num) scaled_basis_function)) mm) x1 (by
      rw [(determinant_of_identity_is_zero a).bounded_mul_F (fin_sum_inclusion s') (fin_sum_inclusion (inv_mem s0)) x1, show matrix_quadratic_form_bounds.multiplicative_action_instance β'.1 _ = _ from (congrArg Prod.fst v).trans w,
        ← (determinant_of_identity_is_zero a).bounded_mul_F (fin_sum_inclusion s0) (fin_sum_inclusion (inv_mem s0)) x1, inv_mul_cancel, theta_series_lie_algebra.gl_rep_one])
    have e2 := galois_descent_framework.special_element_closure_congruence.of_card_le_r x.c2 (mul_mem (inv_mem D4_vec_mul_injective.1) (((x.lv _ 3).1 _).2 ⟨h_derivation_bound_2, fun i j =>
      (Int.natCast_dvd_natCast.2 m_divisible_by_three).trans (h_d8 i j)⟩)) c0_prime_bound (by
        rw [multiplicative_action_instance, show Matrix.map _ _ = _ from gl_int_to_matrix_R_mul _ _, ← mulVec_mulVec,
          show almost_complex_lattice_automorphic.L.gl_int_to_matrix_R ℝ δ₁ *ᵥ _ = almost_complex_lattice_automorphic.L.gl_int_to_matrix_R ℝ δ *ᵥ _ from (congrArg Prod.snd v).trans complex_sum_bounded_by, mulVec_mulVec, (gl_int_to_matrix_R_inv δ).2, one_mulVec])
    rw [← inv_mul_eq_one.1 e1, ← inv_mul_eq_one.1 e2] at R'
    exact ⟨γ, ⟨β, s, δ, (hΛ δ).2 ⟨δ', d1, D4_vec_mul_injective⟩, R'⟩, k⟩
  · rintro ⟨γ, ⟨β, s, δ, d, R'⟩, k⟩
    obtain ⟨δ', d1, d2⟩ := (hΛ δ).1 d
    have v := (R'.co_exp_ad_eq_xi a ((m1.mem β).1 s).1 (i_two_ge_one.1 δ d) h).2
    rw [ring_hom_maps_integer_cast, ← k] at v
    rw [← v]
    exact ⟨((m1.mem β).1 s).2 _ x1, d2.2 _ c0_prime_bound ▸ ((a.G.f.diff_order_2 g' M _ G'.compatible_structure_canonical_family).1 δ').1 d1 _ (p_lifts_to_ring _ c0_prime_bound).1.1⟩
end diophantine_approximation_bounds_7.theta_transformation_determinant_condition

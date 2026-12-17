import Proofs.bounded_degree_composition
import Proofs.ring_equiv_polynomial_rename
import Proofs.zeta_gamma_growth_bound
import Proofs.subgroup_monotone_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.sl2_triple_quadratic_forms
open almost_complex_lattice_automorphic MvPolynomial analytic_homogeneous_polynomial_framework fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex fast_growing_bounds_algebraic.K gl_scaling_invariance Q.H
open pair_factorization_definitions.triple_lift (ring_equiv_scales_partition mulVec_single_diag)

theorem bind1_total_degree_bound_polynomial_degree_composition {σ τ : Type} {R : ℕ} {P : σ → MvPolynomial τ ℂ} (h : ∀ i, (P i).totalDegree ≤ R) (H : MvPolynomial σ ℂ) :
    (bind₁ P H).totalDegree ≤ R * H.totalDegree := by
  conv_lhs => rw [H.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d m => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i))) ?_)
  rw [← Finset.sum_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (le_totalDegree m)
theorem iterate_f_bound (x : ℕ) : A 9 (entropy_bound_function x) ≤ entropy_bound_function (x + 1) := by
  have : ∀ j m y, ack m (y + j) ≤ ack (m + j) y := fun j => j.rec (fun _ _ => le_rfl) fun j i m y =>
    (ack_succ_right_le_ack_succ_left m (y + j)).trans ((i _ y).trans_eq (by rw [Nat.add_right_comm, Nat.add_assoc m j]))
  exact (J.ack_iterate_le_ack_succ_ackermann_iterate_bounds_2 6 9 _).trans ((this 9 7 _).trans ((ack_mono_left _ (by decide)).trans_eq (ack_succ_succ 19 (x + 9)).symm))
theorem span_eps_image {x y : ℕ} (h : x < y) : entropy_bound_function x + 1 ≤ entropy_bound_function y := ack_strictMono_right 20 (Nat.add_lt_add_right h 9)
attribute [local irreducible] A entropy_bound_function
variable (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (theta_specialization : good_tuple_structure_polynomial_representation_and_determinant_solvers.analytic_torsor_property) (subgroup_finiteness_property_base : B.efficient_domain_existence) (n1 : matrix_quadratic_form_bounds.F.height_bound_implications)
include lv fr ho
theorem height_inv_real_le_two {D : data_bundle_almost_complex_lattice_automorphic} {r k : ℕ} {θ : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {Γ} (le : Γ ≤ D.tag_of 1) (h : ∀ i, modular_form_structure D.L D.y₀ Γ k (θ i)) :
    ∃ φ, ∀ y ∈ D.X, span_membership_set D.L D.y₀ θ {y} = analytic_homogeneous_polynomial_framework.differential_matrix_data {y} φ := by
  obtain ⟨d, d0, standard_derivative_on_ratfunc, up', -⟩ := good_tuple_structure_polynomial_representation_and_determinant_solvers.main_structure_graded_algebra_evaluation_complex.exists_with_subfield_closure lv fr ho le
  choose φ _ p2 using fun i => up' _ _ (h i)
  have w_is_grade_zero := fun y F h => pow_ne_zero k (d0 y F h)
  have l_fixes_vector_c : ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → (φ · y) = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  refine ⟨fun y i => φ i y, fun y u => Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, rfl, F, h, s, s0, e⟩
    exact ⟨_, rfl, _, div_ne_zero s0 (w_is_grade_zero _ F h), by beta_reduce; rw [l_fixes_vector_c _ F h, smul_smul, div_mul_cancel₀ _ (w_is_grade_zero _ F h)]; exact e⟩
  · rintro ⟨_, rfl, s, s0, e⟩
    exact (standard_derivative_on_ratfunc _ u).elim fun F h => ⟨_, rfl, F, h, _, mul_ne_zero s0 (w_is_grade_zero _ F h), by beta_reduce at e; rw [e, l_fixes_vector_c _ F h, smul_smul]; rfl⟩
include theta_specialization subgroup_finiteness_property_base n1
theorem fin : exists_torsion_bound := fun wronskian_growth_bound iterated_power_tower_bounded_height_finiteness monomial_inverse_map n L J M s m sl M0 block_matrix_type l Γ fintype_index r' Θ h_q m₀ => by
  obtain ⟨R, bad_reduction_condition, k, B, r, θ, ζ, 𝒬, entropy_bound_m, monomial_to_poly, q_bracket_bound, pm_identity⟩ := iterated_power_tower_bounded_height_finiteness n L J M s m sl M0 block_matrix_type l Γ fintype_index r' Θ h_q m₀
  obtain ⟨reindex_family_via_equiv_structure_transfer_via_reindexing, el⟩ := monomial_inverse_map n L J M R m ⟨sl.1.trans k, fun a b c => (sl.2 a b c).trans (Int.ofNat_le.2 k)⟩ M0 block_matrix_type (l.trans k) r θ ζ monomial_to_poly
  have m1 : tag_of L J M ≤ tag_of L J 1 := fun _ u => good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one (D := ⟨n, L, J, m⟩) lv (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property (M := M) lv u)
  obtain ⟨φ, c1⟩ := monomial_to_poly.form.elim fun _ u => height_inv_real_le_two (D := ⟨n, L, J, m⟩) lv fr ho m1 u.2.2.1
  obtain ⟨Z, c2⟩ := entropy_bound_m.form.elim fun _ u => height_inv_real_le_two (D := ⟨n, L, J, m⟩) lv fr ho (inf_le_right.trans m1) u.2.2.1
  have integer_matrix_one : ∀ y ∈ affine_set L J, Z y ∈ span_membership_set L J Θ {y} := fun y u => (c2 y u).ge ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩
  have ev_negation_identity : ∀ y ∈ affine_set L J, ∀ x ∈ span_membership_set L J Θ {y}, ∀ P ∈ 𝒬, ∃ t : ℂ, cauchy_approximation P x = t • φ y := fun y u x w P p =>
    ((pm_identity y u x w).1 P p).elim (fun e => ⟨0, e.trans (zero_smul _ _).symm⟩) fun e => by
      obtain ⟨_, rfl, t, -, e⟩ := (c1 y u).le e
      exact ⟨t, e⟩
  have hc : ∀ j (G : MvPolynomial (Fin r) ℂ), (homogeneousComponent j G).IsHomogeneous j := homogeneousComponent_isHomogeneous
  have im : ∀ y ∈ affine_set L J, ∀ G, (∀ x ∈ span_membership_set L J θ {y}, eval x G = 0) ↔
      ∀ P ∈ 𝒬, ∀ j ≤ G.totalDegree, ∀ x ∈ span_membership_set L J Θ {y}, eval (cauchy_approximation P x) (homogeneousComponent j G) = 0 := fun y u G => by
    refine ⟨fun h P p j o x w => (ev_negation_identity y u x w P p).elim fun t e => ?_, fun h x w => ?_⟩
    · rw [e, theta_series_lie_algebra.hom_preserves_smul (hc j G), (row_update_single G _).1 (fun s z => h _ ((c1 y u).ge ⟨y, rfl, s, z, rfl⟩)) j o, mul_zero]
    obtain ⟨P, p, a⟩ := (pm_identity y u _ (integer_matrix_one y u)).2
    obtain ⟨t, e⟩ := ev_negation_identity y u _ (integer_matrix_one y u) P p
    obtain ⟨_, rfl, s, z, rfl⟩ := (c1 y u).le w
    refine (row_update_single G _).2 (fun j o => ?_) s z
    have := h P p j o _ (integer_matrix_one _ u)
    rw [e, theta_series_lie_algebra.hom_preserves_smul (hc j G)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul (e ▸ a)))
  have determinant_approximation_bound : zeta_separation_structure L J Θ (Γ ⊓ tag_of L J M) (entropy_bound_function s) ζ := ⟨entropy_bound_m.card.trans bad_reduction_condition.le, entropy_bound_m.form.imp fun _ u => ⟨u.1, u.2.1.trans bad_reduction_condition.le, u.2.2⟩, entropy_bound_m.ne,
    entropy_bound_m.sep, entropy_bound_m.alg.imp fun _ u => ⟨u.1, integrality_level_monotone u.2.1 bad_reduction_condition.le, u.2.2⟩, entropy_bound_m.eqn.imp fun _ => Exists.imp fun _ u => ⟨fun P p => integrality_level_monotone (u.1 P p) bad_reduction_condition.le, u.2⟩⟩
  suffices h : _ ∧ _ from ⟨ζ, determinant_approximation_bound, h.1, h.2, iterate_bound_main (D := ⟨n, L, J, m⟩) lv fr ho theta_specialization subgroup_finiteness_property_base n1 wronskian_growth_bound sl.1 M0 fintype_index determinant_approximation_bound h.1 h.2⟩
  have index_three : 65536 ≤ R := B
  refine ⟨fun V c => ⟨wronskian_growth_bound n L J r' Θ _ _ ζ Γ V entropy_bound_m inf_le_left c, fun δ d e K e0 f z matrix_map_K_to_C => ?_⟩, fun Γ' a S => ⟨fun ω c => ?_, (el Γ' a S).2⟩⟩
  · have ceil_t_pow := fun P p i d => IntermediateField.adjoin_simple_le_iff.2 z ((q_bracket_bound P p i).2 d)
    have matrix_map_subtype : group_action_separation_structure L J θ (Γ ⊓ tag_of L J M) Θ K R := ⟨entropy_bound_m.form.imp fun _ u => ⟨u.2.1, u.2.2.1⟩, entropy_bound_m.sep, fun σ fx y u => by
      obtain ⟨𝓔, 𝓧, -, eq⟩ := entropy_bound_m.eqn
      have w := fun P x => mulVec_single_diag (ι := Fin r') σ (fx ζ z) x P
      obtain ⟨y₀, a, b⟩ := integer_matrix_one y u
      have h0 := eq.le ⟨y₀, Set.singleton_subset_iff.2 u a, b⟩
      obtain ⟨y', u', b'⟩ : σ ∘ Z y ∈ span_membership_set L J Θ (affine_set L J) := eq.ge ⟨fun P p => (w P _).trans (by rw [h0.1 P p, map_zero]),
        h0.2.imp fun P p => ⟨p.1, (w P _).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
      obtain ⟨x, hx, t, t0, e⟩ : σ ∘ Z y ∈ analytic_homogeneous_polynomial_framework.differential_matrix_data {y'} Z := (c2 y' u').le ⟨y', rfl, b'⟩
      rw [show x = y' from hx] at e
      obtain ⟨P, p, o⟩ := (pm_identity y u _ (integer_matrix_one y u)).2
      obtain ⟨a, e1⟩ := ev_negation_identity y u _ (integer_matrix_one y u) P p
      obtain ⟨b, e2⟩ := ev_negation_identity y' u' _ ⟨y', rfl, b'⟩ P p
      have g_inverse_lipschitz : cauchy_approximation P (σ ∘ Z y) = σ ∘ cauchy_approximation P (Z y) := funext fun i => by
        have : MvPolynomial.map σ.toRingHom (P i) = P i := MvPolynomial.ext _ _ fun d => (coeff_map _ _ _).trans (fx _ (ceil_t_pow P p i d))
        exact (congrArg (eval (σ ∘ Z y)) this.symm).trans ((eval_map _ _ _).trans (eval₂_comp σ.toRingHom (Z y) (P i)).symm)
      have a0 := (map_ne_zero σ).2 (left_ne_zero_of_smul (e1 ▸ o))
      have index_three : b ≠ 0 := fun v => o (_root_.funext fun i => σ.injective ((congrFun (g_inverse_lipschitz.symm.trans e2) i).trans (by simp [v])))
      refine ⟨_, u', (congrArg _ (c1 _ u)).trans ((ring_equiv_scales_partition σ (div_ne_zero index_three a0) (_root_.funext fun i => ?_)).trans (c1 _ u').symm),
        (congrArg _ (c2 _ u)).trans ((ring_equiv_scales_partition σ t0 e).trans (c2 _ u').symm)⟩
      have := congrFun (g_inverse_lipschitz.symm.trans e2) i
      rw [e1] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a0, mul_comm]
      exact (map_mul σ _ _).symm.trans this⟩
    obtain ⟨a1, a2, a3⟩ := galois_stability_and_bound_framework.triple_lift.set_monotone_in_bound reindex_family_via_equiv_structure_transfer_via_reindexing (lt_of_lt_of_le (by omega) (s_leq_bound_function R)) (rho_commutes_with_smul.mono bad_reduction_condition.le) Γ
      ⟨fintype_index.1, fintype_index.2.imp fun _ t => ⟨t.1.trans k, t.2⟩⟩ V c r' Θ δ d e K e0 f z matrix_map_subtype matrix_map_K_to_C
    have one_le_I_one : ∀ e, (R : ℝ) * saturation_set n (entropy_bound_function R) δ e ≤ saturation_set n (entropy_bound_function (entropy_bound_function s)) δ e := fun e => by
      exact_mod_cast galois_stability_and_bound_framework.triple_lift.bound_monotone_in_kappa n δ e (s_leq_bound_function R) le_rfl (span_eps_image bad_reduction_condition)
    have one_le_two_pow_nat : ∀ e, (saturation_set n (entropy_bound_function R) δ e : ℝ) ≤ saturation_set n (entropy_bound_function (entropy_bound_function s)) δ e := fun e =>
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.2 (by omega))).trans (one_le_I_one e)
    have d0 := Real.rpow_nonneg d.cast_nonneg (1 / (e : ℝ))
    refine ⟨a1, a2.trans (mul_le_mul_of_nonneg_right (one_le_two_pow_nat e) d0), fun W o => ⟨?_, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q =>
      ⟨fun x m i => (q.1 x m i).trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) d.cast_nonneg) (mul_le_mul_of_nonneg_right (one_le_two_pow_nat 1) d.cast_nonneg) _), q.2⟩⟩⟩⟩
    obtain ⟨Y, ⟨𝒢, g1, g2⟩, c⟩ := (a3 W o).1
    refine ⟨Y, ⟨{H | ∃ G ∈ 𝒢, ∃ P ∈ 𝒬, ∃ j ≤ G.totalDegree, H = bind₁ P (homogeneousComponent j G)}, ?_, g2.trans (Set.ext fun y =>
      and_congr_right fun u => ⟨fun h => ?_, fun h G g => (im y u G).2 fun P p j o x w =>
        (theta_series_lie_algebra.eval_bind_eval _ _ _).symm.trans (h _ ⟨G, g, P, p, j, o, rfl⟩ x w)⟩)⟩, c⟩ <;> rintro _ ⟨G, g, P, p, j, o, rfl⟩
    · refine ⟨(Nat.cast_le.2 ((bind1_total_degree_bound_polynomial_degree_composition (fun i => (q_bracket_bound P p i).1.1) _).trans (Nat.mul_le_mul_left _ ((hc j G).totalDegree_le.trans o)))).trans ?_,
        mem_range_up_iff_coeff_in_K.1 (bind_preserves_polynomials_over_field (homogeneous_component_preserves_field j (mem_range_up_iff_coeff_in_K.2 (g1 G g).2)) fun i => mem_range_up_iff_coeff_in_K.2 (ceil_t_pow P p i))⟩
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (g1 G g).1 R.cast_nonneg).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (one_le_I_one e) d0))
    · exact fun x w => (theta_series_lie_algebra.eval_bind_eval _ _ _).trans ((im y u G).1 (h G g) P p j o x w)
  obtain ⟨η, ⟨P₀, p⟩, 𝓔, x, y⟩ := (el Γ' a S).1 ω c
  have E : A 9 (entropy_bound_function (ω + R)) ≤ entropy_bound_function (ω + entropy_bound_function s) := (iterate_f_bound _).trans (rho_commutes_with_smul.mono (by omega))
  have existence_of_dvr_extension : R ≤ entropy_bound_function (ω + R) := le_add_self.trans (s_leq_bound_function _)
  beta_reduce at p x ⊢
  generalize entropy_bound_function (ω + R) = N, entropy_bound_function (ω + entropy_bound_function s) = E' at E existence_of_dvr_extension p x ⊢
  have BN : growth_param_conditions N := B.trans existence_of_dvr_extension
  have B' := tower_one_lower_bound (j := 4) BN
  obtain ⟨-, -, ξ, a1, -, -, a3, -⟩ := holds_free_lattice_evaluation.pair_action_identity _ {z | vanishing_ideal_cone_geometry (A 4 N) z} B' fun _ h => h
  have e : A 1 (A 4 N) ≤ A 1 (A 4 N) := le_rfl
  have e' : A 5 (A 4 N) ≤ E' := A_composition_law_bounded_growth_height_transcendence.le.trans E
  refine ⟨ξ, frame_e_is_root_of_cubic (tower_exp_and_integral_bounds.denominator_monotone a1 ((gl_scaling_invariance.up e).trans e')), {H | spectral_gap_data E' H ∧ ∀ v ∈ jet_universe_contains_special_set (tag_of L J M) S, ∀ x ∈ span_membership_set L J Θ {v},
    aeval (fun o => o.elim ξ x) H = 0}, fun _ => And.left, Set.ext fun v => ⟨fun h => ⟨(y.le h).1, fun H g => g.2 v h⟩, fun h =>
      y.ge ⟨h.1, fun G g => ?_⟩⟩⟩
  obtain ⟨G', g1, g2⟩ := modify_omega BN (monomial_to_poly.card.trans existence_of_dvr_extension) (analytic_homogeneous_polynomial_framework.shadowing_orbit_matrix_bounds.root_of_integer_poly_is_algebraic BN p.1 p.2.1 p.2.2) (x G g)
  refine fun x₁ o₁ => (g2 x₁).symm.trans ((im v h.1 G').2 (fun P p' j o w w' => ?_) x₁ o₁)
  obtain ⟨Q, s1, s2⟩ := ultrametric_alg_closed_embedding (tower_one_lower_bound (j := 3) BN) ((Fintype.card_fin r').trans_le (base_three_property_automorphism_valuation_transfer (entropy_bound_m.card.trans existence_of_dvr_extension)))
    ((Fintype.card_fin r).trans_le (base_three_property_automorphism_valuation_transfer (monomial_to_poly.card.trans existence_of_dvr_extension))) (fun i => mv_poly_pred_monotone (q_bracket_bound P p' i).1 (base_three_property_automorphism_valuation_transfer existence_of_dvr_extension)) (H := homogeneousComponent j G')
    ⟨(hc j G').totalDegree_le.trans (o.trans g1.1), fun d => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [g1.2 d, tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (ring_hom_agreement_on_vanishing_elements BN (by decide))]⟩
  obtain ⟨H, h1, h2⟩ := fin_n_vector holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality a3 (R := E') ((gl_scaling_invariance.up (gl_scaling_invariance.ad B' e (base_three_property_automorphism_valuation_transfer le_rfl))).trans e') ((gl_scaling_invariance.up (filter_mul_step B' (A_factorial_bound B' e) (gl_scaling_invariance.up e))).trans e')
    (mv_poly_pred_monotone s1 A_composition_law_bounded_growth_height_transcendence.le)
  exact (s2 w).symm.trans ((h2 w).1 (h.2 H ⟨h1, fun t u z z' => (h2 z).2 ((s2 z).trans ((im t (y.le u).1 G').1
    (fun x o => (g2 x).trans ((y.le u).2 G g x o)) P p' j o z z'))⟩ w w'))
end fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.sl2_triple_quadratic_forms

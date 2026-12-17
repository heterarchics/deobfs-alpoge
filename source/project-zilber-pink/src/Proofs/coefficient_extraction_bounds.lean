import Proofs.valuation_eval_auxiliary
import Proofs.separated_points_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level proj_second_component inner_product_of_Z_up image_density_property)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (action_composition_group_action_height_bounds_2 group_action_preserves_subset vector_x int_matrix_mul_compat_complex evaluation_map_well_defined zero_mem_V lam_ge_1)
open Z.covering_condition_weight_decomposition_proximity (gamma_in_level3_implies_L_property)
theorem coefficient_extraction_quadratic_form_packing_bounds {n c : ℕ} (a : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_at_n_from_valuation_extension_auxiliary_evaluations_8 n c) : fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun h : bounded_existence_for_predicate auxiliary_data_weight_decomposition_proximity => h n) c := ⟨a.1, fun D l ι q δ R k s x hx d0 d1 height_zero_real derivation_vanishes_on_k0 sep tail_span => by
  classical
  rw [← Finset.sum_image (f := fun y => √(t_pow_r_eq D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, distance_self_zero_quadratic_form_packing_bounds]))]
  refine a.2 D l δ R k _ x hx d0 d1 height_zero_real derivation_vanishes_on_k0 fun y m => ?_
  obtain ⟨i, inverse_right_mul_eq_one, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, tail_span i inverse_right_mul_eq_one, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex Filter Topology Asymptotics Metric almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open frobenius_lift_framework (integrated)
open W (derivation_as_end)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level proj_second_component inner_product_of_Z_up image_density_property)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition action_composition_group_action_height_bounds_2 gl_rep_one group_action_preserves_subset evaluation_map_well_defined zero_mem_V analytic_implies_continuous_galois_analytic_approximation)
open Z.covering_condition_weight_decomposition_proximity (gamma_in_level3_implies_L_property)
attribute [local irreducible] t_pow_r_eq coercion_difference matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up data_bundle_almost_complex_lattice_automorphic.twisted_determinant
theorem coefficient_bound_existence {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (cn : image_density_property) (norm_le_of_product_norm_le : domain_regular_axiom) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) {n c₀ c₁ c₂ : ℕ} (_ : c₀ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c₁ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c₂ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (nu : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_at_n_from_valuation_extension_auxiliary_evaluations_6 n c₀) (chart_existence_from_domain_regular : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_at_n_from_valuation_extension_auxiliary_evaluations_7 n c₁) (ta : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_at_n_from_valuation_extension_auxiliary_evaluations_8 n c₂) : ∃ c ≤ fast_growing_bounds_algebraic.A 12 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_at_n_from_valuation_extension_auxiliary_evaluations_5 n c := by
  classical
  obtain ⟨p0, nu⟩ := nu
  obtain ⟨p1, chart_existence_from_domain_regular⟩ := chart_existence_from_domain_regular
  obtain ⟨p2, ta⟩ := coefficient_extraction_quadratic_form_packing_bounds ta
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ c₀ * (c₂ * 2 ^ c₂) := ⟨_, rfl⟩
  refine ⟨4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2 + 2, by subst hH; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun D Γ M Z Ξ l lv tail_span j k hk => ?_⟩
  have N : seminorm_structure c₀ D := fun x a y b => let ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, _⟩ := nu D l x a y b
    ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, ((norm_le_of_product_norm_le D y b).2.2.1 x a).2.2.1, u4⟩
  have extended_sum_with_sigma := fun y : Ξ => (tail_span y y.2).1
  have : ∀ y : Ξ, ∃ β χ, matrix_determinant_diophantine_approximation.matrix_inverse_data c₁ D 1 y.1 (d := derivation_as_end D) β χ := fun y => by
    obtain ⟨d, -, e, h⟩ := chart_existence_from_domain_regular D l 1 y ⟨⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩, mul_one _, one_mulVec _, extended_sum_with_sigma y⟩
    obtain rfl := e rfl
    exact h
  choose β χ ch using this
  obtain ⟨m, g, m0, m1, hg⟩ := scaled_product_sum j
  have kappa_injective : (4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2) * ((Z + 2) ^ 2 * (j + 1)) ≤ k := by
    rw [pow_add, mul_assoc] at hk
    exact (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le).trans hk
  have matrix_right_inverse : c₀ * c₂ * 2 ≤ k := (le_add_self.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans kappa_injective
  have matrix_left_inverse : 256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) ≤ k / 4 := (Nat.le_div_iff_mul_le four_pos).2
    (le_trans (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ le_self_add)) kappa_injective)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (lt_of_lt_of_le (by positivity) matrix_right_inverse)
  have c1 : (1 : ℝ) ≤ c₁ := Nat.one_le_cast.2 p1
  have double_poly_map : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  have A1 := one_le_pow₀ (n := c₀) (one_le_two (α := ℝ))
  have germ_valuation_axioms := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 p2) (one_le_pow₀ (n := c₂) (one_le_two (α := ℝ)))
  replace hH : (H : ℝ) = 2 ^ c₀ * (c₂ * 2 ^ c₂) := by exact_mod_cast hH
  have edge_valuation_dichotomy : (0 : ℝ) ≤ Z := Z.cast_nonneg
  obtain ⟨ε, ε0, h_lam_eq_3⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * H * (Z + 2) * ε = 1 := ⟨_, by rw [hH]; positivity, mul_inv_cancel₀ (by rw [hH]; positivity)⟩
  have h1 : H * ε * (Z + 2) = 1 / 4 := by linarith
  have h2 : 2 ^ c₀ * ε ≤ H * ε := mul_le_mul_of_nonneg_right (hH ▸ le_mul_of_one_le_right (by positivity) germ_valuation_axioms) ε0.le
  have h3 := le_mul_of_one_le_left ε0.le A1
  have h4 : H * ε ≤ 1 / 8 := by nlinarith
  let a : (Fin (derivation_as_end D) → Fin j) → Fin (derivation_as_end D) → ℂ := fun I l => (ε / (2 * m) : ℝ) • g (I l)
  have a1 : ∀ I, ‖a I‖ ≤ ε := fun I => (pi_norm_le_iff_of_nonneg ε0.le).2 fun l => (norm_smul _ _).trans_le (by
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg _).1 ε0.le)
  have a2 := fun I => mem_ball_zero_iff.2 ((a1 I).trans_lt (show ε < 1 by linarith))
  have pi_type_subset := fun y I => ((ch y).pt _ (a2 I)).1.1
  have dl : ∀ y I, coercion_difference D y.1 (χ y (a I)) ≤ ε ^ 2 := fun y I => le_trans (by simpa only [(ch y).surj_onto_image.1, zero_sub, norm_neg] using
    (((ch y).pt 0 (mem_ball_self one_pos)).2.2 _ (a2 I)).2) (pow_le_pow_left₀ (norm_nonneg _) (a1 I) 2)
  have d1 : (ε / (2 * m)) ^ 2 / c₁ ≤ ε ^ 2 := (div_le_self (by positivity) c1).trans
    (pow_le_pow_left₀ (by positivity) (div_le_self ε0.le (by linarith)) 2)
  have e1 : ε ^ 2 ≤ 1 := pow_le_one₀ ε0.le (by linarith)
  let e := (Fintype.equivFinOfCardEq (α := Ξ × (Fin (derivation_as_end D) → Fin j)) (n := Ξ.card * j ^ good_dim D.L D.y₀) (by simp)).symm
  obtain ⟨f, theta_specialization, hf⟩ := sup_of_scaled_elements cn norm_le_of_product_norm_le matrix_entry_bound_conjTranspose N p0 (ta D l) p2 lv.2.2.2 (P := fun i => χ (e i).1 (a (e i).2)) (fun _ => pi_type_subset _ _)
    (by positivity) (d1.trans e1) (fun i i' γ q l => by
      rw [← e.injective.eq_iff]
      generalize e i = u at l ⊢
      generalize e i' = u' at l ⊢
      obtain ⟨⟨y, I⟩, y', I'⟩ := u, u'
      have property_N := gamma_in_level3_implies_L_property (lv.2.2.2 q)
      have t1 := N.f_j_in_trivial_submodule (z := multiplicative_action_instance γ y') (extended_sum_with_sigma y) (pi_type_subset y I) ((dl y I).trans e1)
      have t2 := N.f_j_in_trivial_submodule (z := multiplicative_action_instance γ y') (pi_type_subset y I) (group_action_preserves_subset property_N (pi_type_subset y' I')) (l.le.trans (d1.trans e1))
      rw [dist_invariant_under_isometry cn property_N, (N _ (extended_sum_with_sigma y') _ (pi_type_subset y' I')).2.2.2.1] at t2
      obtain ⟨rfl, z⟩ := (tail_span y y.2).2 y' y'.2 γ q (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (dist_quadratic_form.symm.trans_le <| show _ ≤ 10 * (H * ε) ^ 2 from
        calc _ ≤ 2 * (1 * 1 * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (1 * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := t1.trans (by
              simp only [one_mul]
              gcongr
              exacts [dl y I, t2.trans (by gcongr; exacts [l.le.trans d1, dl y' I'])])
          _ ≤ 2 * (2 ^ c₀ * 2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := by gcongr
          _ = 10 * (2 ^ c₀ * ε) ^ 2 := by ring
          _ ≤ _ := by gcongr) edge_valuation_dichotomy) (by nlinarith [mul_le_mul h4 (show H * ε * Z ≤ 1 / 4 by linarith) (by positivity) (by norm_num)]))
      obtain rfl := Subtype.ext z
      refine ⟨Prod.ext rfl (funext fun r => by_contra fun n => l.not_ge ?_), rfl⟩
      rw [gl_rep_one, div_le_iff₀' (by positivity)]
      refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (norm_le_pi_norm _ r)) 2) (((ch y').pt _ (a2 I)).2.2 _ (a2 I')).1
      rw [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) ((hg _).2 _ n)) matrix_right_inverse (by
      have u1 : (m : ℝ) ^ 2 ≤ 2 * (j + 1) := by exact_mod_cast m1
      have double_submodule_via_product : c₂ * 2 ^ c₂ ≤ (H : ℝ) := hH ▸ le_mul_of_one_le_left (by positivity) A1
      rw [div_pow, div_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc _ = 8 * (c₂ * 2 ^ c₂) * c₂ * c₁ * m ^ 2 * (1 : ℝ) ^ 2 := by ring
        _ ≤ 8 * H * c₂ * c₁ * (2 * (j + 1)) * (4 * H * (Z + 2) * ε) ^ 2 := by rw [h_lam_eq_3]; gcongr
        _ = (256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) : ℕ) * ε ^ 2 := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 matrix_left_inverse) (by positivity))
  refine ⟨f, theta_specialization, fun b o => norm_le_zero_iff.1 ?_⟩
  have := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖b‖ * (1 / 8) + ‖b‖ / 2)).2 fun i => ((hf b).2 i).trans (add_le_add
    ((seminorm_growth_bound cn norm_le_of_product_norm_le matrix_entry_bound_conjTranspose N (extended_sum_with_sigma _) (ch _) (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.sum_preserves_S _ fun i => (symplectic_family_condition D).smul_mem (theta_specialization i).1 (b i)) (hf b).1 (o _ (e i).1.2)
      (mem_ball_zero_iff.1 (a2 _))).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (le_trans ?_ h4)
        (norm_nonneg _)))) le_rfl)
  · linarith [norm_nonneg b]
  have u := mul_le_mul_of_nonneg_left (a1 (e i).2) (zero_le_one.trans A1)
  exact (mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (by linarith) k.succ_ne_zero).trans u)
    (by positivity)).trans_eq (by rw [hH]; ring)
end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q

import Proofs.galois_span_weight_bounds
import Proofs.lattice_approximation_reduction
import Mathlib.Analysis.Complex.PhragmenLindelof

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.H
open Matrix Complex Filter Topology
open W (p_adic_norm_formula over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level image_density_property uniformly_expressible_family shift_le_out auxiliary_structure_parametric_polynomial_construction_3)
open N (is_good_transform is_fixed_point_condition)
open N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt analytic_at_iff_subalgebra_membership)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.Y (inverse_branch_def inverse_branch_satisfies_equation co_exp_ad_eq_xi trace_via_single_entries hom_composition_action e2_is_unit norm_identity_upper_half_plane e2_at_zero_is_one family_in_subalgebra real_inverse_unique analytic_composition_real_to_complex indicator_nnreal_module_map_teichmuller)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (vector_x gamma_decomposition_galois_analytic_approximation zero_mem_V)
open U
open scoped N.special_point_condition

theorem phragmen_lindelof_upper_half_plane {F : ℂ → ℂ} {A M : ℝ} {e : ℕ} (d : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (g : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ A * (1 + ‖ζ‖) ^ e) (b : ∀ s : ℝ, ‖F s‖ ≤ M) : ‖F I‖ ≤ M := by
  have q : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → 0 ≤ ((2⁻¹ : ℝ) * (w * w)).im := fun w a b => by
    rw [im_ofReal_mul, mul_im]; nlinarith [mul_nonneg a b]
  have := PhragmenLindelof.quadrant_I (f := fun w => F ((2⁻¹ : ℝ) * (w * w))) (C := M) (z := 1 + I)
    (DifferentiableOn.diffContOnCl fun w m => by
      rw [closure_reProdIm, closure_Ioi] at m
      exact ((d _ (q w m.1 m.2)).comp w (f := fun w : ℂ => (2⁻¹ : ℝ) * (w * w)) (by fun_prop)).differentiableWithinAt)
    ⟨1, one_lt_two, e, Asymptotics.IsBigO.of_bound |A| (eventually_inf_principal.2 (.of_forall fun w m => by
      rw [Real.rpow_one, Real.exp_nat_mul, Real.norm_of_nonneg (by positivity)]
      refine (g _ (q w (le_of_lt m.1) (le_of_lt m.2))).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ e)
        (by positivity) (abs_nonneg A))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (norm_nonneg w), norm_nonneg w]))⟩
    (fun s _ => by simpa only [ofReal_mul] using b (2⁻¹ * (s * s)))
    (fun s _ => by
      rw [show ((2⁻¹ : ℝ) : ℂ) * (s * I * (s * I)) = (-(2⁻¹ * (s * s)) : ℝ) by push_cast; linear_combination 2⁻¹ * s * s * I_mul_I]
      exact b _) (by simp) (by simp)
  rwa [show ((2⁻¹ : ℝ) : ℂ) * ((1 + I) * (1 + I)) = I by push_cast; linear_combination 2⁻¹ * I_mul_I] at this

variable {D : data_bundle_almost_complex_lattice_automorphic} {x h : vec_2 D.n ℝ} {f : vec_2 D.n ℝ → ℂ} {k M : ℕ} {P : gl_int D.n} {T : ℝ}
theorem bounded_orbit_under_group_action (T : ℝ) (M0 : 0 < M) : ∃ R, ∀ x P, bounded_quadratic_form_condition_main_reduction_assembly D x P T → ∃ γ ∈ D.tag_of M, ‖multiplicative_action_instance γ x‖ ≤ R := by
  by_cases t : 2 ≤ T
  swap
  · exact ⟨0, fun x P s => absurd s.2.1 t⟩
  have good_point_struct : (0 : ℤ) < M := by exact_mod_cast M0
  obtain ⟨S, -, h⟩ := zmod_char_group_homomorphism le_rfl t (A := {p : vec_2 D.n ℝ × gl_int D.n // bounded_quadratic_form_condition_main_reduction_assembly D p.1 p.2 T}) (·.1.1) (·.1.2) (·.2)
    (fun a (i : Fin D.n × Fin D.n) => ((a.1.2.1 i.1 i.2 % M : ℤ) : ℝ)) (N := fun _ => M) (fun _ => M.cast_nonneg) fun a i => by
      exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ good_point_struct.ne')).trans_le (Int.emod_lt_of_pos _ good_point_struct).le
  refine ⟨∑ a ∈ S, ∑ i, T ^ (D.n + exp_decay_factor D.n) * ‖fin2_to_int_embedding a.1.2 i‖, fun x P s => ?_⟩
  obtain ⟨a, m, g, e⟩ := h ⟨(x, P), s⟩
  refine ⟨_, Subgroup.subset_closure ⟨membership_implies_condition g, fun p q => ?_⟩, le_trans ?_ (Finset.single_le_sum
    (f := fun a : {p : vec_2 D.n ℝ × gl_int D.n // bounded_quadratic_form_condition_main_reduction_assembly D p.1 p.2 T} => ∑ i, T ^ (D.n + exp_decay_factor D.n) * ‖fin2_to_int_embedding a.1.2 i‖) (fun _ _ => by positivity) m)⟩
  · rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (Int.ModEq.dvd (Int.cast_injective (integers_separated_by_one ⟨_, rfl⟩ ⟨_, rfl⟩ (e (p, k)))).symm) _
  rw [← (fin2_to_int_embedding a.1.2).sum_repr (multiplicative_action_instance _ x)]
  refine norm_sum_le_of_le _ fun i _ => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (congrArg abs (repr_invariance_under_change_of_basis x i)).trans_le (ad_orthogonality t (s.restrict_upper le_rfl ((quadratic_form_bound_on_lattice (L.X_mem_domain_of_L s.1)).trans (nat_le_pow_main_reduction_assembly le_rfl t)) i) le_rfl)
theorem function_invariant_under_group_action_phragmen_lindelof_decay (h : D.symplectic_change_of_basis M k f) {γ} (i : γ ∈ D.tag_of M) (m : x ∈ D.X) : p_adic_norm_formula D k f (multiplicative_action_instance γ x) = p_adic_norm_formula D k f x :=
  equivariant_value_invariance (membership_implies_condition i) m (by rw [h.2 γ i x m, norm_mul, norm_pow]; rfl)
theorem height_function_bounded_on_set (T : ℝ) (M0 : 0 < M) (h : D.symplectic_change_of_basis M k f) : ∃ C, ∀ x P, bounded_quadratic_form_condition_main_reduction_assembly D x P T → p_adic_norm_formula D k f x ≤ C := by
  obtain ⟨R, r⟩ := bounded_orbit_under_group_action (D := D) T M0
  obtain ⟨A, e, b⟩ := h.1.2
  refine ⟨|A| * (1 + R) ^ e, fun x P s => ?_⟩
  obtain ⟨γ, i, l⟩ := r x P s
  have m := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (membership_implies_condition i) s.1
  exact (function_invariant_under_group_action_phragmen_lindelof_decay h i s.1).ge.trans ((ball_bounds m).trans ((b _ m).trans (mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) (by linarith) e) (by positivity) (abs_nonneg A))))
theorem act_on_subgroup (s : bounded_quadratic_form_condition_main_reduction_assembly D x P T) {Z : vec_2 D.n ℝ} {ρ : ℝ} (z : 𝐐[D, x] Z Z ≤ ρ) (m : exp_quadratic_approx Z *ᵥ x ∈ D.X) :
    bounded_quadratic_form_condition_main_reduction_assembly D (exp_quadratic_approx Z *ᵥ x) P ((1 + 8 * (D.n * (1 + ρ) ^ 2)) * T) := by
  have C := matrix_entry_bound_conjTranspose s.1
  have product_triple_homomorphism := (C.twisted_form_nonneg Z).trans z
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have t := s.2.1
  have kappa_injective := quadratic_form_bound_on_lattice (L.X_mem_domain_of_L s.1)
  have matrix_right_inverse := (C.has_transition Z x).trans (mul_le_mul z kappa_injective (C.twisted_form_nonneg x) product_triple_homomorphism)
  have matrix_left_inverse := (C.has_transition Z _).trans (mul_le_mul z matrix_right_inverse (C.twisted_form_nonneg _) product_triple_homomorphism)
  have unit_shift_lemma := C.integral_add_strict (x + ⁅Z, x⁆) ((2⁻¹ : ℝ) • ⁅Z, ⁅Z, x⁆⁆)
  rw [← exp_approx_action_on_vector, N.A.quadratic_form_scalar_homogeneity_filtration_weight_decomposition] at unit_shift_lemma
  refine ⟨m, by nlinarith [mul_nonneg n0 (sq_nonneg (1 + ρ))], fun i => (swap_sum_components C _ _).trans (mul_le_mul ?_ (s.2.2 i) (C.twisted_form_nonneg _)
    (by positivity))⟩
  linarith [C.integral_add_strict x ⁅Z, x⁆, mul_nonneg product_triple_homomorphism n0, mul_nonneg product_triple_homomorphism (mul_nonneg product_triple_homomorphism n0)]
theorem norm_squared_times_weight_bounded (T ρ : ℝ) (M0 : 0 < M) (h : D.symplectic_change_of_basis M k f) : ∃ C, ∀ x P (a : D.cone_data_approximation_admissibility) c (s : ℝ), bounded_quadratic_form_condition_main_reduction_assembly D x P T →
    (∀ j, 𝐐[D, x] (int_to_real_matrix_map (a.N j)) (int_to_real_matrix_map (a.N j)) ≤ ρ) → ‖normalized_ratio_power a c k f x s‖ ^ 2 * inner_product_of_Z_up D x ^ k ≤ C := by
  obtain ⟨C, b⟩ := height_function_bounded_on_set ((1 + 8 * (D.n * (1 + D.n ^ 2 * ((2 * M) ^ 2 * |ρ|)) ^ 2)) * T) M0 h
  refine ⟨C ^ 2, fun x P a c s S q => ?_⟩
  have good_point_struct : (0 : ℝ) < 2 * M := by positivity
  obtain ⟨γ, g1, g2, eta2_over_eta3_cubed⟩ := indicator_nnreal_module_map_teichmuller property_N a M fun j => ⌊s * c j / (2 * M)⌋
  have t := eigenvector_property_of_scaled_map a (fun j => s * c j - ⌊s * c j / (2 * M)⌋ * (2 * M)) S.1 1
  have t' := (hom_composition_action property_N S.1 (G_is_in_domain _ _ _) t (gamma_decomposition_galois_analytic_approximation g2).1).1 ((gamma_decomposition_galois_analytic_approximation g2).2.2 _ t.1)
  rw [show integer_cast_bound_at_level D γ * G a _ _ = G a c s by
    rw [eta2_over_eta3_cubed, G, G, ← (property_N D).2.1]
    exact congrArg (fun z => D.e2 (a.cone_vector z)) (funext fun j => by simp only [unit_conjugate, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)] at t'
  have e := norm_power_identity_phragmen_lindelof_decay (f := f) (k := k) S.1 t'
  rw [ofReal_im, mul_zero, ofReal_zero, mul_zero, norm_at_zero_equals, function_invariant_under_group_action_phragmen_lindelof_decay h g1 t.1] at e
  refine e.trans_le (pow_le_pow_left₀ weight_function_nonneg_phragmen_lindelof_decay (b _ P (act_on_subgroup S ?_ t.1)) 2)
  have m : (a.m : ℝ) ≤ D.n := by exact_mod_cast (by simpa using a.ind.fintype_card_le_finrank : a.m ≤ D.n)
  rw [one_smul]
  refine ((matrix_entry_bound_conjTranspose S.1).sum_quadratic_bound_filtration_weight_decomposition (A := (2 * M) ^ 2 * |ρ|) fun j _ => ?_).trans (by rw [Finset.card_fin]; gcongr)
  rw [N.A.quadratic_form_scalar_homogeneity_filtration_weight_decomposition]
  exact mul_le_mul (pow_le_pow_left₀ (Int.sub_floor_div_mul_nonneg _ good_point_struct) (Int.sub_floor_div_mul_lt _ good_point_struct).le 2)
    ((q j).trans (le_abs_self ρ)) ((matrix_entry_bound_conjTranspose S.1).twisted_form_nonneg _) (sq_nonneg _)
variable (hx : x ∈ D.X)
include hx
theorem polynomial_growth_bound_phragmen_lindelof_decay {a : D.cone_data_approximation_admissibility} {c : vec_2 a.m ℝ} (T : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, is_fixed_point_condition D (G a c ζ) x y) (hf : f ∈ D.tempered_analytic_functions) :
    ∃ (A : ℝ) (e : ℕ), ∀ ζ : ℂ, 0 ≤ ζ.im → ‖normalized_ratio_power a c k f x ζ‖ ≤ A * (1 + ‖ζ‖) ^ e := by
  obtain ⟨-, A, e, hA⟩ := hf
  obtain ⟨C, _, c1, -⟩ := (small_nats_distinct_mod_p_private D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (c1 _ zero_mem_V).2.2.2.2
  obtain ⟨B, b, e_base_sequence, hB⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.e2_norm_polynomial_bound a small_nats_distinct_mod_p_private
  have g_at_base := weight_positive_phragmen_lindelof_decay hx
  refine ⟨|A| * (1 + C * (B * (1 + ‖unit_conjugate c‖) ^ b) ^ 2 / inner_product_of_Z_up D x) ^ e / inner_product_of_Z_up D x ^ k, b * 2 * e, fun ζ z => ?_⟩
  obtain ⟨y, t⟩ := T ζ z
  have matrix_right_inverse := norm_monotone_on_imaginary_axis hx T le_rfl (mul_nonneg zero_le_two z)
  rw [ofReal_zero, mul_zero, norm_at_zero_equals] at matrix_right_inverse
  have matrix_left_inverse : ‖normalized_ratio_power a c k f x ζ‖ * inner_product_of_Z_up D x ^ k ≤ ‖f y‖ := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, ← norm_power_identity_phragmen_lindelof_decay hx t]
    exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (pow_le_one₀ g_at_base.le (weight_at_most_one hx)) two_ne_zero).trans
      (pow_le_pow_left₀ g_at_base.le matrix_right_inverse k)) (sq_nonneg _)) weight_function_nonneg_phragmen_lindelof_decay).2.trans (ball_bounds t.1)
  have unit_shift_lemma := (hB (ζ • unit_conjugate c) x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖ζ • unit_conjugate c‖ ≤ (1 + ‖unit_conjugate c‖) * (1 + ‖ζ‖) by rw [norm_smul]; linarith [norm_nonneg ζ, norm_nonneg (unit_conjugate c)]) b) e_base_sequence)
  have pair_four_eq_neg_2 : ‖y‖ ≤ C * (B * (1 + ‖unit_conjugate c‖) ^ b) ^ 2 / inner_product_of_Z_up D x * (1 + ‖ζ‖) ^ (b * 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ g_at_base, pow_mul, mul_assoc, ← mul_pow, mul_assoc, ← mul_pow]
    refine (mul_le_mul_of_nonneg_left matrix_right_inverse (norm_nonneg y)).trans ?_
    rw [← abs_le_one_cases hx t, ← mul_assoc]
    exact mul_le_mul (c1 y t.1).2.2.1 (pow_le_pow_left₀ (norm_nonneg _) unit_shift_lemma 2) (sq_nonneg _) C0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, pow_mul _ _ e, ← mul_pow]
  exact matrix_left_inverse.trans ((hA y t.1).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) (by
    linarith [one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg ζ) : (1 : ℝ) ≤ 1 + ‖ζ‖) (n := b * 2)]) e) (by positivity) (abs_nonneg A)))
open L Finset in
theorem sq_implies (m : h ∈ D.pp x) : ∃ (s : ℕ) (τ : Fin s → ℝ) (κ : Fin s → vec_2 D.n ℝ) (Y : vec_2 D.n ℝ), Lie.symplectic_change_of_basis D.L x h τ κ ∧
    ad D.L ℝ (∑ j, κ j) *ᵥ Y = Y ∧ D.structure_morphism_data (I • unit_conjugate Y) x (NormedSpace.exp (ad D.L ℝ h) *ᵥ x) ∧
      ∀ σ : ℝ, 0 ≤ σ → ∃ y, D.structure_morphism_data (I • unit_conjugate (σ • Y)) x y := by
  obtain ⟨s, e, l, -, sum_bounded_by_next_growth, o', t2⟩ := lemma_n D x hx h m
  have p := X_mem_domain_of_L hx
  have o : sl2_triple_structure_simultaneous_diagonalization_lie D.L x e := ⟨o'.mapped_G_satisfies_condition, o'.def_complement_element, o'.sl2⟩
  obtain rfl : h = lattice_reindexing_linear_maps D.L x e l := t2.trans (sum_congr rfl fun i _ => by rw [construct_H_from_e, smul_smul, mul_comm]; rfl)
  refine ⟨s, l, fun a => construct_H_from_e D.L x (e a), ∑ i, (-2 * (Real.exp (l i) - 1)) • e i, ⟨rfl, fun a => ⟨(sum_bounded_by_next_growth a).1, fun z => (sum_bounded_by_next_growth a).2 ?_,
    pp_radical_membership_iff_commuting_power_condition.2 (construct_H_satisfies_anti_commutation p _), ?_⟩, fun a a' d => ⟨?_, ?_⟩, fun ε => ?_⟩, ?_, ?_, fun σ z => ?_⟩
  · rw [← o.main_result_step_two a, z, ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, o.ad_action_on_y p, mulVec_sub, o.main_result_step_two, o.ad_action_on_eigenbasis_diagonal p, mulVec_sub, mulVec_neg, o.main_result_step_two,
      o.ad_action_on_eigenbasis_diagonal p, neg_neg]
  · have := o.h_lift_zmod p (Pi.single a 1) (Pi.single a' 1)
    rwa [single_basis_evaluation, single_basis_evaluation] at this
  · rw [Lie.commutator_x, Lie.commutator_x, o.ad_action_on_y p, mulVec_sub, o.embed_inr_to_complex d, o.ad_action_off_diagonal_vanishes p d, sub_self]
  · have := o.minimal_polynomial_annihilates_ad p (ε := fun a => ((ε a : ℤ) : ℝ)) fun a => by rcases Int.units_eq_one_or (ε a) with q | q <;> simp [q]
    simpa only [lattice_reindexing_linear_maps, Int.cast_smul_eq_zsmul, Units.smul_def] using this
  · have := o.weighted_ad_eigenvalue fun _ => 1
    simp only [lattice_reindexing_linear_maps, one_smul] at this
    simp only [mulVec_sum, mulVec_smul, this]
  · obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie p) ((weighted_sum_satisfies_condition_simultaneous_diagonalization_lie (e := e) p l).sym p)
    have a := o.primrec_fst_of_tuple p _ c Real.exp
    simp only [← (ex_eq_ad_exp c).1, Real.exp_neg, Real.exp_zero, one_smul] at a
    convert trivial_prop_assertion D _ e (fun i => Real.exp (l i)) x hx o' fun i => Real.exp_pos _ using 1
    rw [a, y0_in_domain_X, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [show N.coefficient_true_branch D x = left_mult_conjugation D.L x from rfl]; module)
  · rw [show σ • ∑ i, (-2 * (Real.exp (l i) - 1)) • e i = ∑ i, (-2 * (1 + σ * (Real.exp (l i) - 1) - 1)) • e i from
      smul_sum.trans (sum_congr rfl fun i _ => by module)]
    exact ⟨_, trivial_prop_assertion D _ e (fun i => 1 + σ * (Real.exp (l i) - 1)) x hx o' fun i => by
      linarith [mul_nonneg z (sub_nonneg.2 (Real.one_le_exp (sum_bounded_by_next_growth i).1.le))]⟩
omit hx

theorem quadratic_form_reverse_bound (unit_valuation_one_implies_isometry : spectral_decomposition_property_matrix_determinant_diophantine_approximation) : level_raising_bound := fun D T M k f M0 hf => by
  obtain ⟨c₀, -, unit_valuation_one_implies_isometry⟩ := unit_valuation_one_implies_isometry D.n
  obtain ⟨C, b⟩ := norm_squared_times_weight_bounded T (T ^ c₀) M0 hf
  refine ⟨√(C * ((2 ^ (D.n * 2)) ^ 2) ^ k), fun y x h S => Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := existence_of_approximating_polynomial S
  have hx := K.1
  obtain ⟨s, τ, κ, Y, F, e, t, u⟩ := sq_implies hx S.pt.2.2.1
  obtain ⟨a, a1, a2⟩ := (unit_valuation_one_implies_isometry D le_rfl T 1 y x h s τ κ one_pos S F).2.2.1
  obtain ⟨c, rfl⟩ : ∃ c, local_index_type a c = Y := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((a1.top Y).1 e)
  replace t : is_fixed_point_condition D (G a c I) x y := by rw [G, exponential_linearity, S.pt.2.2.2]; exact t
  replace u : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, is_fixed_point_condition D (G a c ζ) x y := fun ζ z => analytic_continuation_imaginary_axis hx (by
    rw [G, exponential_linearity, show (I * ζ.im) • unit_conjugate (local_index_type a c) = I • unit_conjugate (ζ.im • local_index_type a c) from funext fun i => by simp [unit_conjugate, mul_assoc]]
    exact u _ z)
  obtain ⟨A, e, g⟩ := polynomial_growth_bound_phragmen_lindelof_decay (k := k) hx u hf.1
  have g_at_base := weight_positive_phragmen_lindelof_decay hx
  have kappa_injective := fun s => b x P a c s K fun j => quadratic_form_equals_bilinear x _ ▸ a2 j
  have matrix_right_inverse := pow_le_pow_left₀ (norm_nonneg _) (phragmen_lindelof_upper_half_plane (M := √(C / inner_product_of_Z_up D x ^ k))
    (fun ζ z => (u ζ z).elim fun _ t => (analyticity_of hx t hf.1.1).differentiableAt) g fun s =>
      Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).2 (kappa_injective s))) 2
  have C0 : 0 ≤ C := le_trans (by positivity) (kappa_injective 0)
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at matrix_right_inverse
  have matrix_left_inverse := norm_inequality_via_pointwise_bound hx (S := {ζ | 0 ≤ ζ.im}) u (u := I * (2 * I.im : ℝ)) (v := I) (t := 2⁻¹) (by norm_num) (by norm_num) fun r m => by
    have m : r.im < 0 := not_le.1 m
    have k := norm_add_le (I - r) I
    have k' := (le_abs_self _).trans (abs_im_le_norm (I - r))
    rw [sub_im, I_im] at k'
    rw [norm_I] at k
    rw [show I * (2 * I.im : ℝ) - r = I - r + I by rw [I_im]; push_cast; ring]
    linarith
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at matrix_left_inverse
  have unit_shift_lemma := reduce_mod_n_eq_map hx t
  have height_zero_real : 0 ≤ t_pow_r_eq D y x := div_nonneg (mul_pos (weight_positive_phragmen_lindelof_decay t.1) g_at_base).le (sq_nonneg _)
  have pair_four_eq_neg_2 : ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a c x (I * (2 * I.im : ℝ))‖ * t_pow_r_eq D y x ≤ inner_product_of_Z_up D x * (2 ^ (D.n * 2)) ^ 2 :=
    le_of_mul_le_mul_right (by
      rw [mul_assoc, unit_shift_lemma, mul_left_comm, mul_assoc, ← mul_pow, ← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) matrix_left_inverse 2) g_at_base.le) (pow_pos (norm_pos_iff.2 (nonzero_phragmen_lindelof_decay hx t)) 2)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← norm_power_identity_phragmen_lindelof_decay hx t, mul_assoc, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) pair_four_eq_neg_2 k) (sq_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right matrix_right_inverse (by positivity)

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.H

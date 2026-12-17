module

public import Proofs.shifted_sequence_convergence
public import Proofs.lift_measure_construction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime]

section admissible_data_probabilistic_independence_bounds
theorem linear_independence_two_elements {d d' : finsupp_zmod_p p} {φ : witt_vector_height_bounds p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := LinearIndependent.pair_iff.2 fun s t e => by
  have ht : t = 0 := by simpa [h, h'] using congrArg φ e
  exact ⟨by simpa [ht, hd] using e, ht⟩
theorem finsupp_lapply_property (a : ℕ) : is_nonzero_vanishing_eventually p (Finsupp.lapply a) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single a 1),
    (eventually_ne_atTop a).mono fun n hn => by simp [e, hn.symm]⟩

variable {M : finite_strict_complete_distance.{0} (alg_closure p)} (B : admissible_data_probabilistic_independence_bounds p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ')
  {d d' : finsupp_zmod_p p} {φ φ' : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ) (hφ' : is_nonzero_vanishing_eventually p φ')
include hγ hγ' hφ hφ'
theorem fin_n_prod_distrib (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.is_invariant k)
    (hk' : B.is_invariant k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by simp [e])
  have o₁ := B.H_dominates_image hγ hφ h₁
  have o₂ := B.H_dominates_image hγ' hφ' h₂
  have p₁ : ∀ k, B.is_invariant k → normed_smul_metric_space.sieve_parameter_conditions (B.F γ d) (B.H γ φ) k := fun k hk =>
    (o₁.step_decomposition_iff k).1 ((hk.invariant_extends_to_all_levels hγ).2.2 d φ hφ h₁)
  have p₂ : ∀ k, B.is_invariant k → normed_smul_metric_space.sieve_parameter_conditions (B.F γ' d') (B.H γ' φ') k := fun k hk =>
    (o₂.step_decomposition_iff k).1 ((hk.invariant_extends_to_all_levels hγ').2.2 d' φ' hφ' h₂)
  have p₃ : normed_smul_metric_space.sieve_parameter_conditions (B.F γ' d') (B.H γ' φ') (B.F γ d) := by
    rw [normed_smul_metric_space.sieve_parameter_conditions, B.pairing_f_f_orthogonal hγ hγ' (linear_independence_two_elements hd h₃ h₂), B.pairing_f_h_zero_when_phi_vanishes hγ hγ' hφ' hd h₃, add_zero]
  rw [← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc o₂ (normed_smul_metric_space.sieve_parameter_conditions.box o₂ (p₂ k hk) p₃) (p₂ k' hk'), add2_comm _ k',
    ← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc o₁ (p₁ k' hk') (p₁ k hk), add2_comm k' k,
    normed_smul_metric_space.sieve_parameter_conditions.shift_assoc o₂ (p₂ _ (B.invariant_set_is_open.cone.box _ hk _ hk')) p₃]
theorem integral_bound_with_valuation (hδ : measurable_bdd_above_condition p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0) (h₃ : φ' d = 0)
    (h₄ : φ' d' = 1) : ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ inner_product_form (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have hd' : d' ≠ 0 := fun e => by simp [e] at h₄
  have hs : d + d' ≠ 0 := fun e => by simpa [h₁, h₂] using congrArg φ e
  have li := linear_independence_two_elements hd h₃ (h₄.trans_ne one_ne_zero)
  have h_independence := linear_independence_two_elements (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : is_nonzero_vanishing_eventually p (φ' - φ) := ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d',
    (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩
  obtain ⟨𝒦, flat, mem, -⟩ := B.flat_comm_sum_sum_sum ![d', d + d'] ![φ' - φ, φ] (Fin.forall_fin_two.2 ⟨hψ, hφ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  have h_gamma_sub_delta := hγ.sub_2 hδ.1
  have h_gamma_sub_delta_2 := hγ'.sub_2 hδ.1
  have split : B.F γ d' ⊞₂ B.F γ' (d + d') =
      (B.F δ d ⊞₂ B.F δ d') ⊞₂ (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d')) := by
    rw [← B.f_add_d_shifts_under_independent_pair hδ li, add2_comm _ (B.F δ d')]
    conv_lhs => rw [← add_tsub_cancel_of_le le, ← add_tsub_cancel_of_le le', B.indicator_add_union hδ h_gamma_sub_delta hd', B.indicator_add_union hδ h_gamma_sub_delta_2 hs]
    exact add_add_comm_cone flat (mem _ 0 hδ).1 (mem _ 0 h_gamma_sub_delta).1 (mem _ 1 hδ).1 (mem _ 1 h_gamma_sub_delta_2).1
  have i₁ := inner_add_le_right (B.F δ d) (B.F δ d ⊞₂ B.F δ d') (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d'))
  have i₂ := inner_add_le_right (B.F δ d) (B.F δ d) (B.F δ d')
  have i₃ := inner_add_le_right (B.F δ d) (B.F (γ - δ) d') (B.F (γ' - δ) (d + d'))
  rw [B.f_f_invariant_under_relation hδ hδ hd, B.pairing_f_f_orthogonal hδ hδ li] at i₂
  rw [B.pairing_f_f_orthogonal hδ h_gamma_sub_delta li, B.pairing_f_f_orthogonal hδ h_gamma_sub_delta_2 h_independence] at i₃
  rw [split]
  linarith
end admissible_data_probabilistic_independence_bounds

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}
theorem single_image (m : ℕ) : reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j) = Finsupp.single m 1 := by
  rw [reduce_mod_p_probabilistic_independence_bounds_2, Finsupp.mapRange_single, digit_map_one_at_one]
theorem coeff_additive_scaled_grid_lattice (a b : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_2 (a + b) = reduce_mod_p_probabilistic_independence_bounds_2 a + reduce_mod_p_probabilistic_independence_bounds_2 b := Finsupp.mapRange_add digit_zero_additive_probabilistic_independence_bounds_2 a b
theorem nonzero_on_basis (m : ℕ) : reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j) ≠ 0 := by simp [single_image]
theorem on_multilinear_form_constructions : shifted_sequence_property_multilinear_form_constructions fun m => lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j) := fun _ _ _ i => independent_family_from_embedding_probabilistic_independence_bounds_2 1 i
theorem existence_g_with_prescribed_values {m : ℕ} (hm : m ≠ 0) : ∃ g : transfer_structure_congruence p j, derivation_wronskian_property_transfer g 0 = single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m ∧ derivation_wronskian_property_transfer g m = single_finsupp_probabilistic_independence_bounds m := by
  obtain ⟨g, hg⟩ := chain_factorization (p := p) (n := j) ![single_finsupp_probabilistic_independence_bounds m, single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m] (by
    convert linear_independence_two_elements (p := p) (d := Finsupp.single m (1 : ZMod p))
      (d' := Finsupp.single 0 (1 : ZMod p) + Finsupp.single m (1 : ZMod p)) (φ := Finsupp.lapply 0)
      (by simp) (by simp [hm.symm]) (by simp [hm.symm]) using 1
    funext i
    fin_cases i <;> simp [coeff_additive_scaled_grid_lattice, single_image]) ⟨![m, 0], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hm, hm.symm]⟩
  exact ⟨g, hg 1, hg 0⟩
theorem decomposition_single_support (g : transfer_structure_congruence p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    V_sum W even_embedding g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • kernel_quotient_path_construction W (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g a)) ⊞₂ t • kernel_quotient_path_construction W (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g b)) := by
  have level : ∀ (n n' : W.M.F) (c : ℝ≥0), tag_of n n' c = c • n := fun n n' c => by
    simp [tag_of, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg)]
  have supp : (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)).support = {a, b} := by
    ext i
    by_cases h : i = a <;> by_cases h' : i = b <;> simp_all [Finsupp.single_apply, eq_comm]
  rw [V_sum, supp, finsum_pair hab, (truncation_is_of g a).top, (truncation_is_of g b).top]
  simp [hab, hab.symm, level]

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j} {O : valuation_lift_structure D η l G} (h : sieve_parameter_conditions p η l)
  (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : reduction_structure_residue_map_module_structure W (j + 1)} (hx : O.Lift ϱ β x) {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem equiv_scaled_map (c : ℝ≥0) : Eqv fun E : product_finite_type → ZMod (p ^ (j + 1)) => c • kernel_quotient_path_construction W E := fun g E hE => by
  rw [smul_comm, group_action_on g hE.1]
include h hG
theorem single_i_maps_to_W_lift (g : transfer_structure_congruence p j) (i : ℕ) (c : ℝ≥0) : eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single i c) (c • kernel_quotient_path_construction W (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i))) :=
  single_index_box_relation h hG g i (equiv_scaled_map c) (le_const_map.smul c) fun L hL => by
    rw [bregman_smul_left, (hG.G_up_n_properties h j.le_succ).2.2.2.2.1 L hL]
include hx hm
theorem group_action_one_two_finsupp (hc : c ≠ 0) (le : c ≤ ϱ) :
    eventually_approximation_probabilistic_independence_bounds G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ)) (convolution_smoothing c x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m))) := by
  obtain ⟨g, g₀, g₁⟩ := existence_g_with_prescribed_values (p := p) (j := j) hm
  have h_kernel_cond : ϱ ≠ 0 := (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
  have := eventually_approximation_probabilistic_independence_bounds.box h hG (hx.lift_finsupp_single h hG g m) (single_i_maps_to_W_lift h hG g 0 c)
  rw [g₀, g₁, lift_to_zmod_p_pow, lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials] at this
  refine eventually_approximation_probabilistic_independence_bounds.congr h hG this ?_
  rw [decomposition_single_support g hm h_kernel_cond hc, decomposition_single_support 1 hm h_kernel_cond hc, g₀, g₁, lift_to_zmod_p_pow, lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials, add2_comm, add2_comm (ϱ • _)]
  exact Le.le_scale_up (equiv_scaled_map c) (le_const_map.smul c) le _ _ (on_multilinear_form_constructions.shifted_pair hm.symm)

theorem decomposition_of_transformed_element (le : c ≤ ϱ) : O.A_is_normal (convolution_smoothing c x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m))) =
    ((ϱ • O.G' (single_finsupp_probabilistic_independence_bounds m) ⊞₂ c • O.G' (single_finsupp_probabilistic_independence_bounds 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.A_is_normal (c • computable_function_closure_3 D η l j (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m))) := by
  obtain ⟨g, g₀, g₁⟩ := existence_g_with_prescribed_values (p := p) (j := j) hm
  have pair := on_multilinear_form_constructions (p := p) (j := j).shifted_pair hm.symm
  have rel_U_K_gaussian_formula : uniform_random_variable (probabilistic_independence_bounds.shifted_pair (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j))) := by
    rw [lift_to_zmod_p_pow, lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials]
    exact measurable_add_snd_of_pair pair
  have hS := indep_of_pair_snd rel_U_K_gaussian_formula
  have map_stab : reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [coeff_additive_scaled_grid_lattice, single_image, single_image]
  have h_nonzero_mod_p : reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j) ≠ 0 := fun e => by simpa [map_stab, hm.symm] using DFunLike.congr_fun e 0
  have linear_form_in_pi_rho := (O.lift_one_one_map h hG).smul h hG c
  have l_sq_le_g := fun c => (O.lift_one_zero_succ h hG).smul h hG c
  simp only [mul_one] at linear_form_in_pi_rho l_sq_le_g
  have split : convolution_smoothing c x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m)) = (x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m)) ⊞₂ c • lift_one_plus G (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m))) ⊞₂
      c • computable_function_closure_3 D η l j (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m)) := by
    rw [← (isometry_and_assoc_independent (pair_indep_of_joint_measurable rel_U_K_gaussian_formula) (hx.Z_equiv.phi_satisfies_property _ (indep_of_pair_fst rel_U_K_gaussian_formula)) (hx.Z_equiv.eqv.holds_operator_norm_indicator_properties (indep_of_pair_fst rel_U_K_gaussian_formula))
      (linear_form_in_pi_rho.Z_equiv.eqv.holds_operator_norm_indicator_properties hS) ((config_range_nonempty_closed _).1.smul c _ ((hG.D_operator_satisfies_condition h).eqv.holds_operator_norm_indicator_properties hS))).2, ← smul_sup_x, hG.lifted_G_plus_D_equals_W h hS,
      lift_to_zmod_p_pow, lift_to_zmod_p_pow, lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials]
    rfl
  have u₁ := hx.lift_finsupp_single h hG g m
  have sum_problem_instance_parameters := linear_form_in_pi_rho.lift_finsupp_single h hG g 0
  have u₃ := single_i_maps_to_W_lift h hG g 0 c
  have v₁ := (l_sq_le_g ϱ).lift_finsupp_single h hG g m
  have v₂ := (l_sq_le_g c).lift_finsupp_single h hG g 0
  have w₁ := (l_sq_le_g ϱ).lift_finsupp_single h hG 1 m
  have w₂ := (l_sq_le_g c).lift_finsupp_single h hG 1 0
  have C0 := (asymptotic_vanishing h hG g 0).2
  rw [g₀] at sum_problem_instance_parameters u₃ v₂ C0
  rw [g₁] at u₁ v₁
  have add : ∀ᶠ d in atTop, inner_product_form (mf_truncation G d) ((x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m)) ⊞₂ c • lift_one_plus G (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m))) ⊞₂
      c • computable_function_closure_3 D η l j (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m))) = inner_product_form (mf_truncation G d) (x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m)) ⊞₂ c • lift_one_plus G (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m))) +
        inner_product_form (mf_truncation G d) (c • computable_function_closure_3 D η l j (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m))) := by
    filter_upwards [eventually_approximation_probabilistic_independence_bounds.box h hG u₁ sum_problem_instance_parameters, eventually_approximation_probabilistic_independence_bounds.box h hG u₁ u₃, C0] with d e₁ e₂ e₃
    have e₃ := (e₃ ⊥ bot_le).1
    rw [bot_eq_x h hG] at e₃
    rw [← split, e₁.2, bregman_smul_right, e₃, mul_zero, add_zero, ← e₂.2, lift_to_zmod_p_pow, lift_to_zmod_p_pow, lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials]
    rfl
  have conv_eq : ϱ • O.G' (single_finsupp_probabilistic_independence_bounds m) ⊞₂ c • O.G' (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m) = ϱ • O.G' (single_finsupp_probabilistic_independence_bounds m) ⊞₂ c • O.G' (single_finsupp_probabilistic_independence_bounds 0) := by
    have e := (l_sq_le_g c).mono h hG (l_sq_le_g ϱ) le (fun _ _ => by simp) _ _ pair
    rw [← eval_poly_add_gl2_transform_polynomials, add2_comm, add2_comm (c • _)] at e
    simp only [← O.T.limit_map_preserves_smul]
    rw [← (map_preserves_dist_and_structure h hG O.T (subset_closure ⟨_, v₁⟩) (subset_closure ⟨_, v₂⟩)).2.1, e]
    exact (map_preserves_dist_and_structure h hG O.T (subset_closure ⟨_, w₁⟩) (subset_closure ⟨_, w₂⟩)).2.1
  have eval_with_bound : ∀ (c : ℝ≥0) (a : localization_at_prime_derivation_existence_localization p j), reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0 → O.Z.is_invariant (c • O.G' a) := fun c a ha =>
    O.Z.invariant_set_is_open.cone.smul c _ (O.nonzero_elem_has_nonzero_measure h hG ha)
  have const : c • (1 : ℝ → ℝ≥0) = fun _ => c := funext fun _ => mul_one c
  rw [split, valuation_lift_structure.A_is_normal, (O.T.additive_norm_implies_isometry add).2, (map_preserves_dist_and_structure h hG O.T (subset_closure ⟨_, u₁⟩) (subset_closure ⟨_, sum_problem_instance_parameters⟩)).2.1,
    ← valuation_lift_structure.A_is_normal, ← valuation_lift_structure.A_is_normal, hx.lift_eval_nonzero h hG (nonzero_on_basis m), linear_form_in_pi_rho.lift_eval_nonzero h hG h_nonzero_mod_p, map_stab, single_image, const,
    fin_n_prod_distrib O.Z hx.invariant_extends_to_all_levels (measurable_bdd_above_condition.const c) (finsupp_lapply_property m) (finsupp_lapply_property 0) (by simp) (by simp [hm.symm])
      (by simp [hm.symm]) (eval_with_bound _ _ (nonzero_on_basis m)) (eval_with_bound _ _ h_nonzero_mod_p), conv_eq]

omit hx hm in
theorem square_of_G_prime (m : ℕ) : norm_from_origin (O.G' (single_finsupp_probabilistic_independence_bounds m)) ^ 2 = j * eval_option_pl_u η := by
  rw [valuation_lift_structure.G', valuation_lift_structure.A_is_normal, finite_strict_complete_distance.submodule_morphism.to_module_map, (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ _ 0).2]
  exact hG.rep_norm_squared h ((nonzero_a_gives_independent (nonzero_on_basis m)).comp (lift_map_is_injective j.le_succ))

theorem quadratic_integral_bound (le : c ≤ ϱ) : c * c * (j * eval_option_pl_u η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
    inner_product_form (O.A_is_normal (convolution_smoothing c x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m))))
      (c • O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ : measurable_bdd_above_condition p ((fun _ => c) ⊓ β) := (measurable_bdd_above_condition.const c).min hx.invariant_extends_to_all_levels.1
  have pair := on_multilinear_form_constructions (p := p) (j := j).shifted_pair hm.symm
  have rel_U_K_gaussian_formula : uniform_random_variable (probabilistic_independence_bounds.shifted_pair (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p j)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j))) := by
    rw [lift_to_zmod_p_pow, lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials]
    exact pointwise_sum_is_sum_free pair
  have norm_squared_bound := (O.lift_one_zero_succ h hG).Z_equiv
  have fixes_extends_to_complex : stabilizer_of_fixed_point (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j)) (c • computable_function_closure_3 D η l j (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m))) :=
    (config_range_nonempty_closed _).1.smul c _ ((hG.D_operator_satisfies_condition h).eqv.holds_operator_norm_indicator_properties (indep_of_pair_snd rel_U_K_gaussian_formula))
  have k₀ := O.nonzero_elem_has_nonzero_measure h hG (nonzero_on_basis 0)
  have k₁ := O.nonzero_elem_has_nonzero_measure h hG (nonzero_on_basis m)
  have cone := O.Z.invariant_set_is_open.cone
  have ne : ∀ m, (Finsupp.single m 1 : finsupp_zmod_p p) ≠ 0 := fun m => by simp
  have ne' : (Finsupp.single 0 1 + Finsupp.single m 1 : finsupp_zmod_p p) ≠ 0 := fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0
  have a₁ : 0 ≤ inner_product_form (O.G' (single_finsupp_probabilistic_independence_bounds 0)) (O.G' (single_finsupp_probabilistic_independence_bounds m)) :=
    (inner_prod_independent_families (pair_indep_of_joint_measurable pair) (norm_squared_bound.phi_satisfies_property _ (indep_of_pair_fst pair)) (norm_squared_bound.eqv.holds_operator_norm_indicator_properties (indep_of_pair_fst pair))
      (norm_squared_bound.eqv.holds_operator_norm_indicator_properties (indep_of_pair_snd pair))).ge.trans (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ _ _).1
  have a₂ : 0 ≤ inner_product_form (O.G' (single_finsupp_probabilistic_independence_bounds 0)) (O.A_is_normal (c • computable_function_closure_3 D η l j (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m)))) :=
    (inner_prod_independent_families (pair_indep_of_joint_measurable rel_U_K_gaussian_formula) (norm_squared_bound.phi_satisfies_property _ (indep_of_pair_fst rel_U_K_gaussian_formula)) (norm_squared_bound.eqv.holds_operator_norm_indicator_properties (indep_of_pair_fst rel_U_K_gaussian_formula)) fixes_extends_to_complex).ge.trans
      (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ _ _).1
  have a₃ := inner_add_le_right (O.G' (single_finsupp_probabilistic_independence_bounds 0)) (ϱ • O.G' (single_finsupp_probabilistic_independence_bounds m)) (c • O.G' (single_finsupp_probabilistic_independence_bounds 0))
  have a₄ := inner_add_le_right (O.G' (single_finsupp_probabilistic_independence_bounds 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [bregman_smul_right, bregman_smul_right, dist_self_eq_norm_sq, square_of_G_prime h hG] at a₃
  rw [(k₀.invariant_extends_to_all_levels hx.invariant_extends_to_all_levels).1 _ (ne m), (k₀.invariant_extends_to_all_levels (measurable_bdd_above_condition.const c)).1 _ ne'] at a₄
  have b₁ := (admissible_data_probabilistic_independence_bounds.is_invariant.invariant_extends_to_all_levels (cone.box _ (cone.smul ϱ _ k₁) _ (cone.smul c _ k₀)) hδ).1 _ (ne 0)
  have b₂ := integral_bound_with_valuation O.Z hx.invariant_extends_to_all_levels (measurable_bdd_above_condition.const c) (finsupp_lapply_property 0) (finsupp_lapply_property m) hδ inf_le_right inf_le_left
    (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp) (by simp [hm.symm]) (by simp [hm]) (by simp)
  have b₃ := O.good_pair_M_positive h hG hδ (fixes_extends_to_complex.mono (Z' := main_implication_from_degree (variable_set_upto_n _ even_embedding _)) fun _ _ e =>
    eval_depends_on_finite_vars even_embedding (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩) (ne 0)
  have three : ∀ z k b w : O.T.N.F, inner_product_form z k + inner_product_form z b + inner_product_form z w ≤ inner_product_form z ((k ⊞₂ b) ⊞₂ w) := fun z k b w =>
    (add_le_add (inner_add_le_right z k b) le_rfl).trans (inner_add_le_right z _ w)
  rw [decomposition_of_transformed_element h hG hx hm le]
  refine le_trans ?_ (inner_add_le_right _ _ _)
  rw [bregman_smul_right, dist_symm_normed_cone_structure _ (O.G' _), dist_symm_normed_cone_structure _ (O.Z.F _ _)]
  refine add_le_add ?_ (le_trans ?_ (three _ _ _ _))
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (three _ _ _ _)) c.2
    linarith [mul_nonneg ϱ.coe_nonneg a₁]
  · rw [dist_symm_normed_cone_structure] at b₁
    linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution

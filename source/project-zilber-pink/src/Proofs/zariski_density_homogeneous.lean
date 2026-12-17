import Proofs.automorphic_transfer_hypotheses_3
import Proofs.galois_scalar_factorization
import Proofs.poly_vanishing_composite

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
open Matrix Complex automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers Filter Topology Metric
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct separating_model_data multiplicative_submultiplicative anti_commutes_with_J symm_implies cast_to_complex den rational_theta_series coefficient_true_branch lift_matrix_invariance valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.poly_q (gamma_existence_2 equiv_mod_iff_map_eq rel_dvd_of_dvd unit_mul_inv)
theorem existence_of_factorization_with_section (a2 : matrix_quadratic_form_bounds.differential_order) (st : matrix_quadratic_form_bounds.power_existence_for_subgroups) (lc : matrix_quadratic_form_bounds.jet_extension_local) (delta_eq_difference : matrix_quadratic_form_bounds.good_uniformization_hypotheses.s_unit_equation_bound) (map_ofReal_formula : matrix_quadratic_form_bounds.good_uniformization_hypotheses.rational_point_modular_growth) (theta_specialization : automorphic_forms_lie_algebra.analytic_torsor_property) (fr : realization_and_frame_condition) (lv : F.theta_abelian_variety_heights) {g N D ρ π 𝒯}
    (s : is_valid_representation_pair D ρ π) (ad_J_is_idempotent_cubed : 3 ∣ N) (lam_eq : matrix_quadratic_form_bounds.filtration_pair g N 𝒯) : ∃ (Λ : _) (k r : ℕ) (H : _ → ℂ) (t : _ → triplet_structure g), (∀ τ ∈ symm_implies g, t (π τ) = τ) ∧
      (∀ y ∈ D.X, H y ≠ 0) ∧ separation_data_structure D N Λ k fun y (I : Fin r → separating_model_data g N) => H y * ∏ l, rational_theta_series N (t y) (I l) := by
  classical
  obtain ⟨b, rfl, h⟩ := good_config_implies_basis s
  have l1 := matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds
  have choice_q_H_pi_bound := matrix_quadratic_form_bounds.helper_lemma
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 lam_eq
  obtain ⟨e, e0, -, cancellation_mod_three⟩ := st g N 𝒯 lam_eq
  replace lc := lc g N 𝒯 lam_eq
  obtain ⟨triangular_action_conditions, -, _, c', _, -, -, -, -, -, B⟩ := lam_eq
  obtain ⟨t, ht⟩ : ∃ t : vec_2 D.n ℝ → triplet_structure g, ∀ τ ∈ symm_implies g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : vec_2 D.n ℝ → Prop}, (∀ τ ∈ symm_implies g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, q0, h2⟩ := h.wt ht fr theta_specialization
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : multiplicative_submultiplicative g →* gl_int D.n, (∀ β, preserves_structure D.L D.y₀ (Φ β)) ∧ ∀ β, structure_equiv_lift b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.exists_dual_element_for_beta choice_q_H_pi_bound
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).is_lift_unique h.inj (unit_mul_inv _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (lift_matrix_invariance g N).map Φ ≤ D.tag_of N := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D N).1 _).2 ⟨f1 β, matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 (((f2 β).truncated_composition_in_kernel N).is_lift_unique (w' := gamma_existence_2 N β⁻¹.1) (h.coord_injective_zmod triangular_action_conditions)
      (by rw [← map_mul, unit_mul_inv, map_one]) fun x => ?_)⟩
    rcases B.gamma_component_divisibility β u with a | a <;> rw [equiv_mod_iff_map_eq.1 (rel_dvd_of_dvd (dvd_mul_left N 2) a)] <;> simp
  have nm : ∀ i, (fun y => rational_theta_series N (t y) i) ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D := fun i => h.product_height ht fr theta_specialization (f := fun τ => rational_theta_series N τ i) (B.jet_implies i)
    (automorphic_forms.matrix_trace_polynomial_growth.norm_eval_has_polynomial_growth delta_eq_difference map_ofReal_formula _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ symm_implies g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  refine ⟨(lift_matrix_invariance g N).map Φ, p * e, r + 1, fun y => H y ^ (p * e), t, ht, fun y m => (H0 y m).1,
    ⟨mul_pos p0 e0, triangular_action_conditions, ad_J_is_idempotent_cubed, ⟨le, ⟨fun z => ?_⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (prod_preserves_S fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩
  · refine (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (lift_matrix_invariance g N))).index_ne_zero ?_
    rw [Subgroup.index_comap]
    refine Subgroup.relIndex_eq_zero_of_le_right (fun γ u => ?_) z
    obtain ⟨β, a⟩ := h.surjectivity_onto_X choice_q_H_pi_bound l1 (gamma_in_level3_implies_L_property lv u)
    exact ⟨β, Units.ext ((f2 β).is_lift_unique h.inj (unit_mul_inv _) a)⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    obtain ⟨c, c1, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (n0 τ m)
    have w := (cancellation_mod_three 1 _ (MvPolynomial.isHomogeneous_X ℂ c)).inv β u τ m
    simp only [MvPolynomial.eval_X, a, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at w
    beta_reduce
    rw [← h.multiplicative_action_instance choice_q_H_pi_bound (f2 β) m, ht τ m, ht _ (matrix_quadratic_form_bounds.poly_q.group_action_preserves_subset choice_q_H_pi_bound β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, mul_right_cancel₀ (pow_ne_zero _ c1) w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (n0 τ m)
    have a' : ∀ i, rational_theta_series N τ' i * (H (π τ') ^ (p * e) * rational_theta_series N τ' c ^ r) = rational_theta_series N τ i * (z * (H (π τ) ^ (p * e) * rational_theta_series N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, matrix_map_subtype, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have g_at_base := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (theta_proportionality g_at_base (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 g_at_base))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.multiplicative_action_instance choice_q_H_pi_bound (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (n0 _ o.2)
    exact im y a (has_deriv_at_zero_under_base_conditions B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a (h.matrix_eq_entrywise ht fr theta_specialization i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (coeff_is_integral (f := fun r => rational_theta_series N (t (y r))) (fun x => H (y x) ^ (p * e) * rational_theta_series N (t (y x)) c ^ r) (fun i => composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a (nm i).1)
        (((composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a h1.1).pow _).mul ((composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [matrix_map_subtype] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.Z_F_family τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → separating_model_data g N => H y ^ (p * e) * ∏ l, rational_theta_series N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * matrix_quadratic_form_bounds.Z_F_family N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, matrix_quadratic_form_bounds.Z_F_family]
    obtain ⟨l, hl⟩ := (threshold_count ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.coord_injective)
    have pc : ContinuousOn π (symm_implies g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (cast_to_complex x)
        rw [h.cast_to_complex x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (matrix_right_inverse v), matrix_left_inverse.image_of_continuousOn (pc.mono matrix_right_inverse), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := unit_shift_lemma S u x v (scaling_factor_existence r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := max_bound_bounded_arithmetic_instances_3_2 (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → separating_model_data g N => H (π x) ^ (p * e) * ∏ l, rational_theta_series N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (rational_theta_series N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (matrix_quadratic_form_bounds.Z_F_family N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖rational_theta_series N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.multiplicative_action_instance choice_q_H_pi_bound (f2 β) (matrix_right_inverse v')⟩
end almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
namespace automorphic_transfer_framework.transfer_structure_and_integral_closure
open almost_complex_lattice_automorphic MvPolynomial Finset
theorem P_holds_for_algebra_map {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, mul_sum]
  exact sum_congr rfl fun m u => by
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [← h (mem_support_iff.1 u), mul_left_comm, Finsupp.weight_apply]; simp [Finsupp.sum]
theorem product_of_homogeneous_is_homogeneous {κ : Type} {n d : ℕ} {f : Fin n → MvPolynomial κ ℂ} (h : ∀ i, (f i).IsHomogeneous d) : (∏ i, f i).IsHomogeneous (n * d) := by
  simpa using IsHomogeneous.prod univ f (fun _ => d) fun i _ => h i
theorem main_result_zariski_density_homogeneous (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (wp : transfer_structure_congruence.separation_product_closure) (wz : transfer_structure_congruence.separation_property_transfer_structure_congruence) (st : matrix_quadratic_form_bounds.power_existence_for_subgroups) (delta_eq_difference : matrix_quadratic_form_bounds.good_uniformization_hypotheses.s_unit_equation_bound) (map_ofReal_formula : matrix_quadratic_form_bounds.good_uniformization_hypotheses.rational_point_modular_growth) (theta_specialization : automorphic_forms_lie_algebra.analytic_torsor_property) :
    def_zariski_dense_subset := fun g => (a.b.base_data_prop g).imp fun _ h => ⟨h.1, fun M m0 l r 𝔲 𝒟 ad_J_is_idempotent_cubed B κ _ θ 𝒯 b W c => by
  classical
  obtain ⟨_, _, G⟩ := h.2 M m0 l
  obtain ⟨Λ, k, n, H, t, ht, H0, w⟩ := transfer_structure_congruence.def_family_of_subgroups.existence_of_factorization_with_section a.G.f.diff_order_2 st a.G.f.jet_ext_local delta_eq_difference map_ofReal_formula theta_specialization x.congruence_lift_step x.lv B.pi_single_one_degree_bound ad_J_is_idempotent_cubed G.compatible_structure_canonical_family
  obtain ⟨k', w'⟩ := transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition.base_existence_key x.loc b m0 ad_J_is_idempotent_cubed
  obtain ⟨_, w⟩ := wp _ _ _ _ B.prod_card_bound _ _ _ _ _ _ _ _ _ w w'
  obtain ⟨T, s, e⟩ := wz _ _ _ _ _ _ w W ⟨c.1, Set.Subset.antisymm (fun _ ⟨γ, u, v⟩ => c.2.le ⟨γ, ((x.lv _ 3).1 γ).2 ((((x.lv _ M).1 γ).1 u).imp_right
    fun o i j => (Int.natCast_dvd_natCast.2 ad_J_is_idempotent_cubed).trans (o i j)), v⟩)
    fun z u => ⟨1, one_mem _, z, u, by simp [multiplicative_action_instance]⟩⟩
  have X : ∀ q ∈ B.X r, B.π (theta_series_lie_algebra.delta_i q.1) ∈ B.transfer_structure_transfer_structure_and_integral_closure.X := fun q u => B.pi_single_one_degree_bound.2.2.2.2.1.1 u.1.2
  refine ⟨{f ∈ _ | ∀ q ∈ B.X r, B.shifted_value q ∈ W → f q = 0}, Set.sep_subset _ _, Set.ext fun p => and_congr_right fun u =>
    ⟨fun v f o => o.2 p u v, fun v => e.ge ⟨(B.prod_card_bound.2.1 _ _).2 ⟨X p u, u.2⟩, fun f o => ?_⟩⟩⟩
  obtain ⟨d, P, hP, -, rfl⟩ := s o
  obtain ⟨γ, m, g_at_base, g1⟩ := 𝒟.gen p.1 u.1 (univ.image fun c => Finsupp.single (none, c) 1) (by
    simp [theta_series_lie_algebra.equivalent_quadratic_forms, theta_series_lie_algebra.fin_enum_to_poly_ring])
  choose j hj using fun c => g1 _ (mem_image_of_mem _ (mem_univ c))
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (b.model.ne _ u.2)
  obtain ⟨a₀, a0⟩ := Function.ne_iff.1 (𝒟.model.ne _ u.1)
  have matrix_right_inverse : ∀ q ∈ B.X r, ∀ c, ∏ l, 𝒟.θ q.1 (j c l) = matrix_quadratic_form_bounds.rational_theta_series M (theta_series_lie_algebra.delta_i q.1) c * γ.prod fun k e => theta_series_lie_algebra.co M q.1 k ^ e := fun q u c => by
    rw [← (((a.b.hB1 g r).1 _ u.1).2.2.2 M (none, c)).2]
    exact (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ => pow_add _).trans (by
      rw [← hj, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _]; simp)
  have matrix_left_inverse : ∀ q ∈ B.X r, (H (B.π (theta_series_lie_algebra.delta_i q.1)) ^ k') ^ d * eval (augmented_filter_structure.slice_by_index 𝒟.θ θ q) (aeval (fun I : (Fin k' → Fin n → _) × (Fin k → κ) =>
      ((∏ i, ∏ l, ∏ o, .X (j (I.1 i l) o, i₀)) * ∏ i, .X (a₀, I.2 i) : MvPolynomial _ ℂ)) P) =
      ((((γ.prod fun k e => theta_series_lie_algebra.co M q.1 k ^ e) * θ q.2 i₀ ^ m) ^ n) ^ k' * 𝒟.θ q.1 a₀ ^ k) ^ d * eval (transfer_structure_congruence.slice_by_index B.e (fun x (I : Fin k' → Fin n → _) =>
        ∏ i, H x * ∏ l : Fin n, matrix_quadratic_form_bounds.rational_theta_series M (t x) (I i l)) (fun x (I : Fin k → κ) => ∏ i, θ x (I i)) (B.shifted_value q)) P := fun q u => by
    rw [show ∀ x G, eval x (aeval G P) = eval (fun I => eval x (G I)) P from fun _ _ => eval₂Hom_bind₁ _ _ _ _, ← P_holds_for_algebra_map hP, ← P_holds_for_algebra_map hP]
    refine congrArg (eval · P) (funext fun I => ?_)
    simp [augmented_filter_structure.slice_by_index, transfer_structure_congruence.slice_by_index, augmented_filter_structure.shifted_value, transfer_structure_congruence.probability_x, prod_mul_distrib, matrix_right_inverse q u, show (t fun i => B.π (theta_series_lie_algebra.delta_i q.1) i) = theta_series_lie_algebra.delta_i q.1 from ht _ u.1.2]
    ring
  generalize hQ : (aeval _ P : MvPolynomial (Fin 𝒟.n × κ) ℂ) = Q at matrix_left_inverse
  have q0 : eval (augmented_filter_structure.slice_by_index 𝒟.θ θ p) Q = 0 := v (fun q => eval (augmented_filter_structure.slice_by_index 𝒟.θ θ q) Q) ⟨⟨_, Q, hQ ▸ hP.aeval _ fun I => (product_of_homogeneous_is_homogeneous fun _ => product_of_homogeneous_is_homogeneous fun _ =>
    product_of_homogeneous_is_homogeneous fun _ => isHomogeneous_X _ _).mul (product_of_homogeneous_is_homogeneous fun _ => isHomogeneous_X _ _), fun _ => trivial, rfl⟩, fun q u z => (mul_eq_zero.1
      ((matrix_left_inverse q u).trans (mul_eq_zero_of_right _ ((e.le z).2 _ o)))).resolve_left (pow_ne_zero _ (pow_ne_zero _ (H0 _ (X q u))))⟩
  exact (mul_eq_zero.1 ((matrix_left_inverse p u).symm.trans (mul_eq_zero_of_right _ q0))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _
    (pow_ne_zero _ (mul_ne_zero (prod_ne_zero_iff.2 fun k v => pow_ne_zero _ (g_at_base k v)) (pow_ne_zero _ i0)))) (pow_ne_zero _ a0)))⟩
theorem divisibility_transfer_via_lift (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (st : matrix_quadratic_form_bounds.power_existence_for_subgroups) (delta_eq_difference : matrix_quadratic_form_bounds.good_uniformization_hypotheses.s_unit_equation_bound) (map_ofReal_formula : matrix_quadratic_form_bounds.good_uniformization_hypotheses.rational_point_modular_growth) (theta_specialization : automorphic_forms_lie_algebra.analytic_torsor_property) : def_zariski_dense_subset :=
  main_result_zariski_density_homogeneous a x y.wp y.wz st delta_eq_difference map_ofReal_formula theta_specialization
end automorphic_transfer_framework.transfer_structure_and_integral_closure

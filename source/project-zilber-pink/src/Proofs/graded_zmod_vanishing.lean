import Proofs.inverse_branch_analyticity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y
open Matrix Complex Filter Topology Metric
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition structural_axioms arc_relation_property)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt unit_product stability_inverse analytic_at_iff_subalgebra_membership)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V gamma_decomposition_galois_analytic_approximation)

theorem block_embed (ch : arc_relation_property) (property_N : structural_axioms) (galois_span : N.spectral_data_statement) (cn : image_density_property) : assignment_family := by
  intro D M a K M0 hK extend_scalars_submodule_theta_series_lie_algebra
  obtain ⟨c1, c2⟩ := (ch D).1 _ zero_mem_V
  have pp : ∀ ξ, D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ ξ = D.pm D.y₀ *ᵥ ξ := fun ξ => by
    rw [mulVec_mulVec]; exact congrArg (· *ᵥ ξ) (N.matrix_regularity_and_sqrt.conjugate_matrix_is_idempotent (N.matrix_regularity_and_sqrt.uniform_ball zero_mem_V))
  have a0 : ∀ ξ, is_good_transform D (D.e2 (D.pm D.y₀ *ᵥ ξ)) := fun ξ => (property_N D).1 _ (((property_N D).2.2 _ zero_mem_V).2.1 _ (pp ξ))
  obtain ⟨G, hG⟩ : ∃ G : (Fin a.m → ℂ) × vec_2 D.n ℂ → sq_matrix D.n ℂ, G = fun p => D.e2 (a.cone_vector p.1) * D.e2 (D.pm D.y₀ *ᵥ p.2) :=
    ⟨_, rfl⟩
  have ga : ∀ p, is_good_transform D (G p) := fun p => hG ▸ unit_product (e2_is_unit property_N a _) (a0 _)
  have analytic : ∀ p, matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt p) G := fun p => hG ▸ (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (D := D) (is_polynomial_function_analytic_geometry_and_lie_algebra.cluster_set_def (analytic_at_iff_subalgebra_membership.2 analyticAt_fst) _)).mul
    (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 ((matrix_entrywise_polynomial_growth_bound.const _).map_submodule_by_linear (analytic_at_iff_subalgebra_membership.2 analyticAt_snd)))
  have ad : ∀ z z' ξ, G (z + z', ξ) = D.e2 (a.cone_vector z) * G (z', ξ) := fun z z' ξ => by
    simp only [hG, (property_N D).2.1, mul_assoc]
  have span_of_algebra_map_image : ∀ x ∈ D.X, ∀ ξ, D.co D.y₀ x = D.pm D.y₀ *ᵥ ξ → ∀ z y, D.structure_morphism_data (a.cone_vector z) x y ↔ is_fixed_point_condition D (G (z, ξ)) D.y₀ y :=
    fun x hx ξ e z y => hG ▸ hom_composition_action property_N zero_mem_V (a0 ξ) (e ▸ (c2 x hx).2.1) (e2_is_unit property_N a z)
  have sp : ∀ z' ξ, (∃ y, is_fixed_point_condition D (G (z', ξ)) D.y₀ y) → ∀ z y,
      D.structure_morphism_data (a.cone_vector z) (inverse_branch_def D.y₀ (G (z', ξ))) y ↔ is_fixed_point_condition D (G (z + z', ξ)) D.y₀ y := fun z' ξ h z y =>
    ad z z' ξ ▸ hom_composition_action property_N zero_mem_V (ga _) (inverse_branch_satisfies_equation h) (e2_is_unit property_N a z)
  have O_leq_V_subring : IsOpen {p | ∃ y, is_fixed_point_condition D (G p) D.y₀ y} := isOpen_iff_mem_nhds.2 fun p ⟨y, t⟩ =>
    (co_exp_ad_eq_xi property_N galois_span zero_mem_V (analytic p) ga t).1.mono fun q h => ⟨_, h⟩
  obtain ⟨η, h1, eta_pos⟩ := ((((Continuous.tendsto' (f := fun (η : ℝ) (_ : Fin a.m) => -(I * η)) (by fun_prop) 0 0
    (by ext; simp)).eventually ((hK.image_of_continuousOn (c1.mono extend_scalars_submodule_theta_series_lie_algebra)).eventually_forall_of_forall_eventually
      (P := fun z ξ => ∃ y, is_fixed_point_condition D (G (z, ξ)) D.y₀ y) (by
        rintro _ ⟨x, hx, rfl⟩
        exact O_leq_V_subring.mem_nhds ((a.pos 0 (fun _ => le_rfl) x (extend_scalars_submodule_theta_series_lie_algebra hx)).imp fun y =>
          (span_of_algebra_map_image x (extend_scalars_submodule_theta_series_lie_algebra hx) _ (c2 x (extend_scalars_submodule_theta_series_lie_algebra hx)).1.symm 0 y).1)))).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨c, hc⟩ : ∃ c : Fin a.m → ℂ, c = fun _ => -(I * η) := ⟨_, rfl⟩
  rw [← hc] at h1
  have ci : ∀ z : Fin a.m → ℂ, (∀ j, -η < (z j).im) → ∀ j, 0 ≤ ((z - c) j).im := fun z h j => by
    simp only [hc, Pi.sub_apply, sub_neg_eq_add, add_im, I_mul_im, ofReal_re]; linarith [h j]
  have nhds_eventually : IsOpen {ξ | ∃ y, is_fixed_point_condition D (G (c, ξ)) D.y₀ y} := O_leq_V_subring.preimage (f := fun ξ => (c, ξ)) (by fun_prop)
  have ex : ∀ z : Fin a.m → ℂ, (∀ j, -η < (z j).im) → ∀ ξ, (∃ y, is_fixed_point_condition D (G (c, ξ)) D.y₀ y) →
      ∃ y, is_fixed_point_condition D (G (z, ξ)) D.y₀ y := fun z h ξ m => (a.pos _ (ci z h) _ (inverse_branch_satisfies_equation m).1).imp fun y t => by
    simpa only [sub_add_cancel] using (sp c ξ m _ y).1 t
  have cayley_transform_cayley_transform_exponential := fun p (h : ∃ y, is_fixed_point_condition D (G p) D.y₀ y) => (cn D).1 _ (ga p) _ zero_mem_V _ (inverse_branch_satisfies_equation h)
  refine ⟨η, eta_pos, _, nhds_eventually, h1, fun x hx m z hz => (ex z hz _ m).imp fun y => (span_of_algebra_map_image x hx _ (c2 x hx).1.symm z y).2,
    fun k f hf => ?_⟩
  obtain ⟨Θ, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := ext M0 eta_pos nhds_eventually (F := fun p => f (inverse_branch_def D.y₀ (G p)) / D.twisted_determinant (G p) D.y₀ ^ k) (fun z hz ξ m => by
      obtain ⟨m1, -, double_poly_map⟩ := co_exp_ad_eq_xi property_N galois_span zero_mem_V (analytic (z, ξ)) ga (inverse_branch_satisfies_equation (ex z hz ξ m))
      exact (analytic_composition_real_to_complex hf.1.1 (m1.mono fun q h => h.1) double_poly_map).div (AnalyticAt.pow (family_in_subalgebra (analytic (z, ξ)) D.y₀) k)
        (pow_ne_zero _ (cayley_transform_cayley_transform_exponential _ (ex z hz ξ m)).1)) (fun z hz ξ m n => by
      obtain ⟨γ, g1, g2, eta2_over_eta3_cubed⟩ := indicator_nnreal_module_map_teichmuller property_N a M n
      have t := inverse_branch_satisfies_equation (ex z hz ξ m)
      have t' := (gamma_decomposition_galois_analytic_approximation g2).2.2 _ t.1
      have n0 := ((cn D).1 _ (gamma_decomposition_galois_analytic_approximation g2).1 _ t.1 _ t').1
      beta_reduce
      rw [ad, ← eta2_over_eta3_cubed, trace_via_single_entries property_N zero_mem_V (unit_product (gamma_decomposition_galois_analytic_approximation g2).1 (ga _)) ((hom_composition_action property_N zero_mem_V (ga _) t (gamma_decomposition_galois_analytic_approximation g2).1).1 t'),
        hf.2 γ g1 _ t.1, (cayley_transform_cayley_transform_exponential _ (ex z hz ξ m)).2.1, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero _ n0)) fun ξ m => by
    have t1 : Tendsto (fun w => (c, w)) (𝓝 ξ) (𝓝 (c, ξ)) := Continuous.tendsto (by fun_prop) _
    obtain ⟨C, e, C0, hC⟩ := grow_function property_N a cn hf.1 k (‖inverse_branch_def D.y₀ (G (c, ξ))‖ + 1)
    have ring_int_embedding := norm_pos_iff.2 (cayley_transform_cayley_transform_exponential _ m).1
    refine ⟨C * (1 + ‖c‖) ^ e / (‖D.twisted_determinant (G (c, ξ)) D.y₀‖ / 2) ^ k, e, ?_⟩
    filter_upwards [nhds_eventually.mem_nhds m, (((co_exp_ad_eq_xi property_N galois_span zero_mem_V (analytic (c, ξ)) ga (inverse_branch_satisfies_equation m)).2.1.mono_right nhdsWithin_le_nhds).comp
      t1).norm.eventually_le_const (lt_add_one _), ((AnalyticAt.continuousAt (family_in_subalgebra (analytic (c, ξ)) D.y₀)).tendsto.comp
        t1).norm.eventually_const_le (half_lt_self ring_int_embedding)] with w m1 double_poly_map ad_J_is_idempotent_cubed z hz
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + c := ⟨_, (sub_add_cancel z c).symm⟩
    have := hC _ (inverse_branch_satisfies_equation m1).1 double_poly_map z' _ (by simpa only [add_sub_cancel_right] using ci _ hz)
      ((sp c w m1 z' _).2 (inverse_branch_satisfies_equation (ex _ hz w m1)))
    have n1 : 1 + ‖z'‖ ≤ (1 + ‖c‖) * (1 + ‖z' + c‖) := by
      nlinarith [norm_le_add_norm_add z' c, mul_nonneg (norm_nonneg c) (norm_nonneg (z' + c))]
    rw [show D.twisted_determinant (G (z' + c, w)) D.y₀ = _ by rw [ad, (cayley_transform_cayley_transform_exponential _ m1).2.1], mul_pow, ← div_div, norm_div, norm_pow,
      div_mul_eq_mul_div, mul_assoc, ← mul_pow]
    exact div_le_div₀ (by positivity) (this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) n1 e) C0))
      (by positivity) (pow_le_pow_left₀ (by positivity) ad_J_is_idempotent_cubed k)
  refine ⟨Θ, bound_iterated, fun x hx m z y hz t => ?_, fun wronskian_growth_bound => card_le_two_pow_T fun z hz ξ m j => ?_⟩
  · have t' := (span_of_algebra_map_image x hx _ (c2 x hx).1.symm z y).1 t
    rw [k_leq_R_bound z hz _ m, trace_via_single_entries property_N zero_mem_V (ga _) t', shift_identity_analytic_inverse_branch _ x, show D.e2 (a.cone_vector z) * D.e2 (D.co D.y₀ x) =
      G (z, D.co D.y₀ x) by simp only [hG, (c2 x hx).1], div_mul_cancel₀ _ (pow_ne_zero _ (cayley_transform_cayley_transform_exponential _ ⟨y, t'⟩).1)]
  · have m1 := ex z hz ξ m
    have := (wronskian_growth_bound a _ (inverse_branch_satisfies_equation m1).1 j (fun t => inverse_branch_def D.y₀ (G ((Pi.single j (I * t) : Fin a.m → ℂ) + z, ξ))) fun t ht => by
      obtain ⟨y, t'⟩ := a.pos (Pi.single j (I * t)) (fun i => by by_cases e : i = j <;> simp [e, ht]) _ (inverse_branch_satisfies_equation m1).1
      exact (sp z ξ m1 (Pi.single j (I * t)) _).2 (inverse_branch_satisfies_equation ⟨y, (sp z ξ m1 (Pi.single j (I * t)) y).1 t'⟩)).div_const
          (D.twisted_determinant (G (z, ξ)) D.y₀ ^ k)
    rw [zero_div] at this
    exact this.congr fun t => by rw [div_div, ← mul_pow, ← (cayley_transform_cayley_transform_exponential _ m1).2.1, ← ad]

theorem vanishing_implies_zero_under_admissible_transform (property_N : structural_axioms) (cn : image_density_property) : vanishing_implies_zero_property := by
  intro D k f kappa_injective ⟨C, hC⟩ a x hx j y hy
  obtain ⟨c1, -, -, c2, B, b, abs_le_one_cases, -⟩ := cn D
  obtain ⟨p, hp⟩ := poly_eval_comp a (proj_second_component D x) (Pi.single j 1) x
  have z0 : a.cone_vector 0 = 0 := by simp [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector]
  have d : 0 < p.degree := not_le.1 fun h => by
    obtain ⟨v, boolean_component_weight⟩ : ∃ v : vec_2 D.n ℝ, v = fun i => (a.N j i : ℝ) := ⟨_, rfl⟩
    have fix : ∀ s : ℝ, x = (1 + s • ad D.L ℝ v + (2⁻¹ * s ^ 2) • ad D.L ℝ v ^ 2) *ᵥ x := fun s => by
      obtain ⟨y, t⟩ := a.pos ((s : ℂ) • Pi.single j 1) (fun i => by by_cases e : i = j <;> simp [e]) x hx
      have e1 := norm_identity_upper_half_plane property_N a cn hx t
      have e2 : ‖p.eval (s : ℂ)‖ = ‖p.eval 0‖ := by rw [Polynomial.eq_C_of_degree_le_zero h]; simp
      rw [show -star ((s : ℂ) • Pi.single j 1 : Fin a.m → ℂ) + (s : ℂ) • Pi.single j 1 = 0 by
        ext i; by_cases e : i = j <;> simp [e], z0, e2_at_zero_is_one, mul_one, ← inner_product_of_Z_up] at e1
      rw [hp, hp, zero_smul, z0, e2_at_zero_is_one, mul_one, ← inner_product_of_Z_up, (c1 _ (e2_is_unit property_N a _) x hx y t).2.1, norm_mul] at e2
      obtain rfl : x = y := by_contra fun c => (c2 x hx y t.1 c).ne (mul_left_cancel₀ (abs_le_one_cases x hx).1.ne' (by
        linear_combination (‖D.twisted_determinant (proj_second_component D x) y‖ ^ 2) * e1 - inner_product_of_Z_up D y * (inner_product_of_Z_up D x + ‖D.twisted_determinant (proj_second_component D x) y‖ *
          ‖D.twisted_determinant (D.e2 (a.cone_vector ((s : ℂ) • Pi.single j 1))) x‖) * e2))
      refine real_inverse_unique (show is_fixed_point_condition D (ofRealHom.mapMatrix _) x x from ?_)
      convert (show is_fixed_point_condition D (D.e2 (a.cone_vector ((s : ℂ) • Pi.single j 1))) x x from t) using 1
      rw [show a.cone_vector ((s : ℂ) • Pi.single j 1) = (s : ℂ) • unit_conjugate v by
        rw [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), boolean_component_weight]; ext i; simp [unit_conjugate], data_bundle_almost_complex_lattice_automorphic.e2, L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow,
        show ad D.L ℂ (unit_conjugate v) = ofRealHom.mapMatrix (ad D.L ℝ v) from N.matrix_regularity_and_sqrt.ad_map_eq v, ← map_pow, map_add, map_add, map_one]
      congr 1
      · congr 1; ext; simp
      · ext; simp [mul_assoc]
    have h1 := fix 1
    have h2 := fix (-1)
    simp only [add_mulVec, smul_mulVec, one_mulVec] at h1 h2
    have h3 : ad D.L ℝ x *ᵥ v = 0 := by
      rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]; linear_combination (norm := module) (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h1
    have h4 := (P.scaled_y0 hx).2.dotProduct_mulVec_pos (x := v) fun e => a.ind.ne_zero j (funext fun i =>
      Int.cast_eq_zero.1 (congrFun (boolean_component_weight.symm.trans e) i))
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h3,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, L.ad_trace_bilinear_form, (isNilpotent_trace_of_isNilpotent ⟨2, by
        rw [sq, ← mul_assoc, boolean_component_weight, ad_int_cast_ring_hom_map, ← map_mul, ← map_mul, (a.mapped_G_satisfies_condition j j j).2, map_zero, zero_mul]⟩).eq_zero,
      neg_zero] at h4
    exact lt_irrefl _ h4
  have t1 : Tendsto (fun t : ℝ => ‖p.eval (2 * I * t)‖ ^ k) atTop atTop := (tendsto_pow_atTop kappa_injective.ne').comp
    (p.tendsto_norm_atTop d (by
      simp only [norm_mul, norm_I, norm_real, mul_one]
      exact tendsto_norm_atTop_atTop.const_mul_atTop (by simp)))
  refine squeeze_zero_norm' (a := fun t : ℝ => √(C / ‖p.eval (2 * I * t)‖ ^ k)) ?_ (by
    simpa only [Real.sqrt_zero] using ((tendsto_const_nhds (x := C)).div_atTop t1).sqrt)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have e := norm_identity_upper_half_plane property_N a cn hx (hy t ht)
  have g_at_base := (abs_le_one_cases _ (hy t ht).1).1
  rw [show -star (Pi.single j (I * t) : Fin a.m → ℂ) + Pi.single j (I * t) = (2 * I * t) • Pi.single j 1 by
    ext i; by_cases e : i = j <;> simp [e]; ring, ← hp] at e
  refine Real.le_sqrt_of_sq_le ?_
  rw [← e, norm_div, norm_pow, div_pow, mul_pow, pow_right_comm, ← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (pow_pos g_at_base k)).2 (hC _ (hy t ht).1)) (pow_nonneg (sq_nonneg _) _)

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y

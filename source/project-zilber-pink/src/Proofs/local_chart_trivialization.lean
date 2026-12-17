import Proofs.fundamental_domain_coords

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_coordinate_subalgebra
open Matrix Complex almost_complex_lattice_automorphic Filter Topology augmented_filter_structure automorphic_transfer_framework.L
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds cast_to_complex)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (sym restrict_upper antisym_to_sym_linear sym_is_symm_inv sym_inv_x bounded_coefficient_condition_bounded_growth_radical entropy_bound_function)
open theta_series_lie_algebra (co real_cast_bound_at_level delta_i abs_ev twist_unit at_5 extended_siegel_domain)
open theta_series_lie_algebra.good_uniformization_hypotheses (nonvanishing_product_set dx_ratio_eq_co_ratio algebraic_independence_product_invariance)
variable {g r M : ℕ} {B : augmented_filter_structure g} {κ : Type} [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ} {W : Set (B.P r)} {G : group_action_analytic_solution.main_structure_unitary_approximation_setup} {Φ : group_action_analytic_solution.upper_triangle_function G → B.P r}

theorem analytic_extension_composition (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {A : Set ℂ} {T : ℂ → triplet_structure (g + r)} (m : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, T u ∈ extended_siegel_domain g r) (h : weakly_in_subalgebra (ex A) T)
    (j : weakly_in_subalgebra (ex A) fun u => real_cast_bound_at_level (cast_to_complex (delta_i (T u)))) : weakly_in_subalgebra (ex A) fun u => theta_series_lie_algebra.to_onnf_abbrev (T u) := by
  have mu : ∀ {a b c : Type} [Fintype b] (P : Matrix a b ℝ) (Q : Matrix b c ℝ), real_cast_bound_at_level (P * Q) = real_cast_bound_at_level P * real_cast_bound_at_level Q :=
    fun _ _ => Matrix.map_mul (f := ofRealHom)
  have trace_zero_sl2_subalgebra : ∀ {a b : Type} (P Q : Matrix a b ℝ), real_cast_bound_at_level (P - Q) = real_cast_bound_at_level P - real_cast_bound_at_level Q := fun _ _ => Matrix.ext fun _ _ => ofReal_sub _ _
  have z : weakly_in_subalgebra (ex A) fun u => twist_unit (T u) := .of_entries fun i j => h.matrix_eq_entrywise _ _
  have z' : ∀ f : ℂ → ℝ, (∀ t, |f t| ≤ ‖t‖) → weakly_in_subalgebra (ex A) fun u => real_cast_bound_at_level (fromRows ((twist_unit (T u)).map f) (0 : Matrix (Fin g) _ ℝ)) := fun f b =>
    .of_entries (Sum.rec (fun i j => ex_plus_one_le_2n_plus_51 (z.matrix_eq_entrywise i j) fun u _ _ => (norm_real _).trans_le (b _)) fun i j => (ex A).zero_mem)
  have v : weakly_in_subalgebra (ex A) fun u => real_cast_bound_at_level (abs_ev (T u)) := ((z' re abs_re_le_norm).sub_2 (j.mul (z' im abs_im_le_norm))).energy_minus_max_def fun u _ => by
    rw [← mu, ← trace_zero_sl2_subalgebra, cast_to_complex, fromBlocks_mul_fromRows]
    congr 1
    ext (i | i) k <;> simp [abs_ev, Matrix.mul_assoc]
  have v2 : weakly_in_subalgebra (ex A) fun u => real_cast_bound_at_level (abs_ev (T u)).toRows₂ := .of_entries fun i j => v.matrix_eq_entrywise (Sum.inr i) j
  have s : weakly_in_subalgebra (ex A) fun u => at_5 (T u) := (weakly_in_subalgebra.of_entries fun i j => h.matrix_eq_entrywise _ _).add (((v2.transpose_2.mul z).add (z.transpose_2.mul v2)).smul _)
  have w : weakly_in_subalgebra (ex A) fun u => real_cast_bound_at_level (cast_to_complex (delta_i (T u)) * abs_ev (T u)) := (j.mul v).energy_minus_max_def fun u _ => mu _ _
  have b : weakly_in_subalgebra (ex A) fun u => real_cast_bound_at_level (theta_series_lie_algebra.make_tuple (abs_ev (T u)) (cast_to_complex (delta_i (T u)) * abs_ev (T u))) :=
    (((w.transpose_2.mul (.const (real_cast_bound_at_level (J (Fin g) ℝ)))).mul v).sub_2 ((v.transpose_2.mul (.const (real_cast_bound_at_level (J (Fin g) ℝ)))).mul w)).energy_minus_max_def fun u _ => by
      rw [theta_series_lie_algebra.make_tuple, trace_zero_sl2_subalgebra, mu _ (abs_ev _), mu _ (J _ _), mu _ (_ * _), mu _ (J _ _)]; rfl
  have p := (v.smul I).sub_2 w
  refine weakly_in_subalgebra.energy_minus_max_def (.of_entries fun i k => ?_) fun u h => (a.l.complex_conjugation_axioms_2 g r _ (m u h)).2.2.1
  obtain ⟨i, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective i
  obtain ⟨k, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective k
  simp only [theta_series_lie_algebra.submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  have c := (ex A).algebraMap_mem
  rcases i with i | i | i <;> rcases k with k | k | k
  exacts [j.matrix_eq_entrywise i k, c _, p.matrix_eq_entrywise i k, neg_mem ((p.transpose_2.mul (.const _)).matrix_eq_entrywise i k), c _, ((s.smul _).sub_2 (b.smul _)).matrix_eq_entrywise i k, c _, c _, c _]

variable (θ Φ) in
structure Loc (c₀ : theta_series_lie_algebra.coefficient_sum_type g r M × κ) (𝒰 : Finset (theta_series_lie_algebra.coefficient_sum_type g r M × κ)) (U : group_action_analytic_solution.proper_analytic_action_data G (Option (theta_series_lie_algebra.coefficient_sum_type g r M × κ))) : Prop where
  top : U.Γ = ⊤
  om : U.Ω = G.X ∩ Φ ⁻¹' nonvanishing_product_set (B.X r) (slice_by_index (co M) θ) 𝒰
  x : U.x = fun v => dx_ratio_eq_co_ratio (slice_by_index (co M) θ) c₀ 𝒰 (Φ v)
  analytic : ∀ v ∈ G.X, (∀ k, AnalyticAt ℂ (fun v => co M (Φ v).1 k) v) ∧ ∀ i, AnalyticAt ℂ (fun v => θ (Φ v).2 i) v
  zero_set_periodic_point_existence : U.Ω.Nonempty → ∃ P, group_action_analytic_solution.ideal_is_prime_zero_locus U P
  conn : IsPreconnected U.Ω
  sep : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → Φ v' ∈ jet_universe_contains_special_set M {Φ v}
  primitive_root_conjugacy : ∀ β, group_action_analytic_solution.is_admissible_parametrization U β → (weakly_in_subalgebra (ex approx_star) fun u => (theta_series_lie_algebra.to_onnf_abbrev (Φ (β u)).1, unit_conjugate (Φ (β u)).2)) ∧
    (∀ i j, (fun u => (Real.exp |(at_5 (Φ (β u)).1 i j).im| : ℂ)) ∈ ex approx_star) ∧
    (fun u => (co M (Φ (β u)).1 c₀.1)⁻¹) ∈ ex approx_star ∧ (fun u => (θ (Φ (β u)).2 c₀.2)⁻¹) ∈ ex approx_star
theorem coordinate_map_equivalence {𝒯 hl_bound} (y : full_theorem_hypotheses) (graded_alg_hom_iterated : theta_series_lie_algebra.main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (b : B.D.Base M θ hl_bound) {z z' : B.P r} (m : z ∈ B.X r) (h : z' ∈ jet_universe_contains_special_set M {z}) :
    valid_params_probabilistic_independence_bounds (slice_by_index (co M) θ z) (slice_by_index (co M) θ z') ∧ valid_params_probabilistic_independence_bounds (slice_by_index (co M) θ z') (slice_by_index (co M) θ z) := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  obtain ⟨s, s0, e⟩ := ((graded_alg_hom_iterated.mem γ).1 u).2 _ m.1
  obtain ⟨t, t0, e'⟩ := (b.sep _ m.2 _ ((((y.lv _ M).1 δ).1 v).1.2.le ⟨_, m.2, rfl⟩)).2 ⟨δ, v, rfl⟩
  refine ⟨⟨s * t, mul_ne_zero s0 t0, funext fun i => ?_⟩, s⁻¹ * t⁻¹, by simp [s0, t0], funext fun i => ?_⟩ <;>
    simp only [slice_by_index, e, e', Pi.smul_apply, smul_eq_mul] <;> field_simp
theorem equiv_extension_preserves_injectivity (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (map_to_V : combined_structural_conditions_analytic_coordinate_subalgebra) (M0 : 0 < M) {c h_main_conditions b_element 𝒯} (h_mu_property : theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c h_main_conditions) (b : B.D.Base M θ b_element)
    (monomial_to_poly : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting (B.X r) (slice_by_index (co M) θ) 𝒯) {p} (pi_type_subset : p ∈ B.X r) : ∃ c₀ 𝒰, c₀ ∈ 𝒰 ∧ p ∈ nonvanishing_product_set (B.X r) (slice_by_index (co M) θ) 𝒰 ∧
      ∀ W G Φ π, isomorphism_data_affine_map_intertwining M W G Φ π → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (matrix_quadratic_form_bounds.F.theta_specialization (slice_by_index (co M) θ)) (jet_universe_contains_special_set M W) → ∃ U, Loc θ Φ c₀ 𝒰 U := by
  classical
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M c h_main_conditions h_mu_property
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (monomial_to_poly.ne p pi_type_subset)
  obtain ⟨h_finset_bound, u₁⟩ : ∃ 𝒰 : Finset _, ∀ k, k ∈ 𝒰 ↔ co M p.1 k ≠ 0 := ⟨Finset.univ.filter _, fun k => Finset.mem_filter_univ k⟩
  obtain ⟨set_2, sum_problem_instance_parameters⟩ : ∃ 𝒰 : Finset _, ∀ k, k ∈ 𝒰 ↔ θ p.2 k ≠ 0 := ⟨Finset.univ.filter _, fun k => Finset.mem_filter_univ k⟩
  have u : ∀ k, k ∈ h_finset_bound ×ˢ set_2 ↔ slice_by_index (co M) θ p k ≠ 0 := fun k => by rw [Finset.mem_product, u₁, sum_problem_instance_parameters, slice_by_index, mul_ne_zero_iff]
  have c0 := (u c₀).2 n₀
  obtain ⟨c1, c2⟩ := Finset.mem_product.1 c0
  refine ⟨c₀, _, c0, ⟨pi_type_subset, Finset.prod_ne_zero_iff.2 fun k => (u k).1⟩, fun W G Φ π h e2_matrix_product => ?_⟩
  have X : ∀ v ∈ G.X, Φ v ∈ B.X r := fun v m => h.im.2 (h.im.1.le ⟨v, m, rfl⟩)
  have om : ∀ z, z ∈ nonvanishing_product_set (B.X r) (slice_by_index (co M) θ) (h_finset_bound ×ˢ set_2) ↔ z.1 ∈ nonvanishing_product_set (extended_siegel_domain g r) (co M) h_finset_bound ∧ z.2 ∈ nonvanishing_product_set B.D.X θ set_2 := fun z => by
    simp only [nonvanishing_product_set, Set.mem_ofPred, Finset.prod_ne_zero_iff, Finset.mem_product, slice_by_index, mul_ne_zero_iff]
    exact ⟨fun m => ⟨⟨m.1.1, fun k i => (m.2 (k, c₀.2) ⟨i, c2⟩).1⟩, m.1.2, fun k i => (m.2 (c₀.1, k) ⟨c1, i⟩).2⟩,
      fun m => ⟨⟨m.1.1, m.2.1⟩, fun k i => ⟨m.1.2 _ i.1, m.2.2 _ i.2⟩⟩⟩
  have tower_one_lower_bound : theta_series_lie_algebra.good_uniformization_hypotheses.growth_param_conditions h_main_conditions h_finset_bound := ⟨(graded_alg_hom_iterated.off _ pi_type_subset.1).1.imp fun T i => ⟨i.1, fun k j => (u₁ _).2 (Finset.prod_ne_zero_iff.1 i.2 k j)⟩,
    fun o => ((graded_alg_hom_iterated.off _ pi_type_subset.1).2 o).imp fun k => (u₁ _).2⟩
  obtain ⟨U₁, i₁, mu, -⟩ := (map_to_V.units_map_matrix g r M c h_main_conditions h_mu_property).2 _ tower_one_lower_bound _ c1
  obtain ⟨C, hC⟩ := y.chart_data_nonempty B.D
  obtain ⟨a', ρ, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, pair_relation_preserves_integrality, h₁, h₂⟩ := hC M
  obtain ⟨T, t1, t2⟩ := b.model.Z_F_family _ pi_type_subset.2
  obtain ⟨U₂, -, delta_x_expansion_sum, delta_eq_difference, -⟩ := y.ub B.D C M a' ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality κ θ b_element M0 b T t1 set_2
    (fun k j => (sum_problem_instance_parameters _).2 (Finset.prod_ne_zero_iff.1 t2 k j)) _ c2
  obtain ⟨Q₁, q₁⟩ := mv_polynomial_eval_compatibility_under_embedding (.sectL _ c₀.2) (𝒰 := h_finset_bound ×ˢ set_2) (𝒰' := h_finset_bound) (Finset.map_subset_iff_subset_preimage.2 fun k i => by simpa [c2])
  obtain ⟨Q₂, q₂⟩ := mv_polynomial_eval_compatibility_under_embedding (.sectR c₀.1 _) (𝒰 := h_finset_bound ×ˢ set_2) (𝒰' := set_2) (Finset.map_subset_iff_subset_preimage.2 fun k i => by simpa [c1])
  obtain ⟨L₁, L₂, R, s⟩ := split (r := r) C
  have e1 := fun v m => sym_is_symm_inv (X v m).1.1
  have e2 := fun v m => C.bij.2 _ (X v m).2
  have a1 : ∀ v ∈ G.X, AnalyticAt ℂ (fun v => restrict_upper (Φ v).1) v ∧ AnalyticAt ℂ (fun v => C.cd (Φ v).2) v := fun v m =>
    ⟨((L₁.analyticAt _).comp (h.analytic v m).1).congr ((G.op.eventually_mem m).mono fun v m => (s _ (X v m)).1),
      ((L₂.analyticAt _).comp (h.analytic v m).1).congr ((G.op.eventually_mem m).mono fun v m => (s _ (X v m)).2.1)⟩
  have analytic : ∀ v ∈ G.X, (∀ k, AnalyticAt ℂ (fun v => co M (Φ v).1 k) v) ∧ ∀ i, AnalyticAt ℂ (fun v => θ (Φ v).2 i) v := fun v m => by
    obtain ⟨-, -, 𝓗, H, -, -, H', -⟩ := a.max_bound_bounded_arithmetic_instances_3_2 g r
    obtain ⟨h_mod_exists, -, -, -, H''⟩ := y.mod B.D C
    exact ⟨fun k => ((((H _).1 (H' M k)).1 _ ((e1 v m).symm.subst (motive := (· ∈ extended_siegel_domain g r)) (X v m).1)).comp
      (f := fun v => restrict_upper (Φ v).1) (a1 v m).1).congr ((G.op.eventually_mem m).mono fun v m => congrArg (co M · k) (e1 v m)), fun i =>
      (((H'' _).1 (b.jet_implies i).1 _ (e2 v m).1).comp (f := fun v => C.cd (Φ v).2) (a1 v m).2).congr
        ((G.op.eventually_mem m).mono fun v m => congrArg (θ · i) (e2 v m).2.1)⟩
  have a2 : ∀ k, ∀ v ∈ G.X, AnalyticAt ℂ (fun v => slice_by_index (co M) θ (Φ v) k) v := fun k v m => ((analytic v m).1 k.1).mul ((analytic v m).2 k.2)
  have a3 : AnalyticOnNhd ℂ (fun v => ∏ k ∈ h_finset_bound ×ˢ set_2, slice_by_index (co M) θ (Φ v) k) G.X := fun v m =>
    Finset.analyticAt_fun_prod _ fun k _ => a2 k v m
  generalize h_finset_bound ×ˢ set_2 = 𝒰 at *
  set Ω := G.X ∩ Φ ⁻¹' nonvanishing_product_set (B.X r) (slice_by_index (co M) θ) 𝒰
  have o : IsOpen Ω := isOpen_iff_mem_nhds.2 fun v m => ((G.op.eventually_mem m.1).and
    ((a3 v m.1).continuousAt.eventually_ne m.2.2)).mono fun v m => ⟨m.1, X v m.1, m.2⟩
  have n := fun v (m : v ∈ Ω) => Finset.prod_ne_zero_iff.1 m.2.2 _ c0
  have a_le_t_minus_invR_times_J_with_Q : AnalyticOnNhd ℂ (fun v => dx_ratio_eq_co_ratio (slice_by_index (co M) θ) c₀ 𝒰 (Φ v)) Ω := fun v m => analyticAt_pi_iff.2 (Option.rec
    (((a2 _ v m.1).pow _).div (a3 v m.1) m.2.2) fun k => (a2 k v m.1).div (a2 _ v m.1) (n v m))
  have f1 : ∀ v ∈ Ω, restrict_upper (Φ v).1 ∈ U₁.Ω ∧ U₁.x (restrict_upper (Φ v).1) = fun o => MvPolynomial.eval (dx_ratio_eq_co_ratio (slice_by_index (co M) θ) c₀ 𝒰 (Φ v)) (Q₁ o) :=
    fun v m => by
      simp only [i₁.2.1, i₁.2.2, Set.mem_preimage, e1 v m.1]
      exact ⟨((om _).1 m.2).1, q₁ _ _ _ _ _ _ _ (θ (Φ v).2 c₀.2) c1 (fun _ => rfl) m.2.2⟩
  have f2 : ∀ v ∈ Ω, C.cd (Φ v).2 ∈ U₂.Ω ∧ U₂.x (C.cd (Φ v).2) = fun o => MvPolynomial.eval (dx_ratio_eq_co_ratio (slice_by_index (co M) θ) c₀ 𝒰 (Φ v)) (Q₂ o) :=
    fun v m => by
      simp only [delta_x_expansion_sum, delta_eq_difference, Set.mem_inter_iff, Set.mem_preimage, (e2 v m.1).2.1]
      exact ⟨⟨(e2 v m.1).1, ((om _).1 m.2).2⟩, q₂ _ _ _ _ _ _ _ _ c2 (fun k => mul_comm (co M (Φ v).1 c₀.1) (θ (Φ v).2 k)) m.2.2⟩
  have pa := fun z m z' i => algebraic_independence_product_invariance c₀ 𝒰 (coordinate_map_equivalence y graded_alg_hom_iterated b (z := z) (z' := z') m i).1
  refine ⟨⟨⊤, Ω, _, o, fun _ _ _ m => m.1, fun γ _ v m => ?g1, a_le_t_minus_invR_times_J_with_Q, fun v m => ?g2, fun K k => ?eta2_over_eta3_cubed⟩,
    rfl, rfl, rfl, analytic, fun ne => ?analytic_zeta_polynomial_dependence_result, ?integer_null_vector_existence_result, fun v m v' m' e => ?existence_bound_lie_auxiliary, fun β xl => ?main_hypotheses_implication_lie_lattice_entry_bounds⟩
  case g1 =>
    have i := (((group_action_analytic_solution.prove_group_action_analyticity G v).2 γ m.1).2.2.2 1).1
    have j := ((h.height_range_card _).1 ⟨γ, rfl⟩).1
    have := pa _ m.2.1 _ ⟨_, j.1, _, j.2, _, rfl, (h.analytic v m.1).2.2 γ⟩
    exact ⟨⟨i, X _ i, this.1 m.2.2⟩, this.2⟩
  case g2 =>
    have d := fun k => (analyticAt_pi_iff.1 (a_le_t_minus_invR_times_J_with_Q v m) k).differentiableAt
    obtain ⟨f, hf⟩ := theta_series_lie_algebra.good_uniformization_hypotheses.finite_subset_dual_separating (fun k => (fderiv ℂ (fun v => dx_ratio_eq_co_ratio (slice_by_index (co M) θ) c₀ 𝒰 (Φ v) k) v).toLinearMap)
      fun z e => (h.analytic v m.1).2.1 (by
        replace e : fderiv ℂ (fun v => dx_ratio_eq_co_ratio (slice_by_index (co M) θ) c₀ 𝒰 (Φ v)) v z = 0 := by rw [fderiv_pi d]; exact funext e
        rw [((R.hasFDerivAt.comp v ((a1 v m.1).1.differentiableAt.hasFDerivAt.prodMk (a1 v m.1).2.differentiableAt.hasFDerivAt)
          ).congr_of_eventuallyEq ((G.op.eventually_mem m.1).mono fun v m => (s _ (X v m)).2.2.symm)).fderiv, map_zero]
        exact (congrArg R (Prod.ext (mk_derivative_from_leibniz (a_le_t_minus_invR_times_J_with_Q v m) (a1 v m.1).1 (U₁.analytic _ (f1 v m).1) ((o.eventually_mem m).mono fun v m => (f1 v m).2)
          (U₁.derivative_injectivity _ (f1 v m).1) e) (mk_derivative_from_leibniz (a_le_t_minus_invR_times_J_with_Q v m) (a1 v m.1).2 (U₂.analytic _ (f2 v m).1) ((o.eventually_mem m).mono fun v m => (f2 v m).2)
            (U₂.derivative_injectivity _ (f2 v m).1) e))).trans R.map_zero)
    refine ⟨f, ?_⟩
    rw [fderiv_pi fun p => d (f p)]
    exact (injective_iff_map_eq_zero _).2 fun z e => hf z (congrFun e)
  case eta2_over_eta3_cubed =>
    obtain ⟨K₁, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := U₁.proper _ (k.image (continuous_pi fun o => MvPolynomial.continuous_eval (Q₁ o)))
    obtain ⟨K₂, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := U₂.proper _ (k.image (continuous_pi fun o => MvPolynomial.continuous_eval (Q₂ o)))
    have i : (sym '' K₁) ×ˢ (C.pt '' K₂) ⊆ nonvanishing_product_set (B.X r) (slice_by_index (co M) θ) 𝒰 := fun z ⟨⟨_, i, e⟩, _, j, e'⟩ =>
      (om z).2 ⟨e ▸ i₁.2.1.le (matrix_right_inverse i), e' ▸ (delta_x_expansion_sum.le (l1 j)).2⟩
    obtain ⟨K', m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := h.coannihilator_map_to_series _ (fun z m => (i m).1) ((matrix_left_inverse.image antisym_to_sym_linear.continuous_of_finiteDimensional).prod
      (choice_q_H_pi_bound.image_of_continuousOn (C.analytic.1.continuousOn.mono fun v m => (delta_x_expansion_sum.le (l1 m)).1)))
    refine ⟨K', fun v m => ?_, double_poly_map, fun v m e => ?_⟩
    · obtain ⟨m, γ, u, δ, w, z, j, e⟩ := m1 m
      exact ⟨m, X v m, (pa z (i j).1 _ ⟨γ, u, δ, w, z, rfl, e⟩).1 (i j).2⟩
    · obtain ⟨γ, u, j⟩ := unit_shift_lemma _ (f1 v m).1 ⟨_, e, (f1 v m).2.symm⟩
      obtain ⟨δ, -, j'⟩ := m_divisible_by_three _ (f2 v m).1 ⟨_, e, (f2 v m).2.symm⟩
      refine (ad_J_is_idempotent_cubed v m.1 γ (i₁.1.le u) δ.1 δ.2 ⟨⟨_, j, ?_⟩, _, j', ?_⟩).imp fun _ i => ⟨trivial, i⟩
      · exact ((map_to_V.delta_eq_difference _ _).2 γ (U₁.unit_sum_preservation_hypothesis_r3 γ u _ (f1 v m).1)).2.1.trans (congrArg _ (e1 v m.1))
      · exact ((congrArg _ (group_action_analytic_solution.extend_action_on_domain δ (e2 v m.1).1)).trans (pair_relation_preserves_integrality.scaled_y0 δ (e2 v m.1).1)).trans (congrArg _ (e2 v m.1).2.1)
  case analytic_zeta_polynomial_dependence_result =>
    obtain ⟨v₀, m₀⟩ := ne
    obtain ⟨T, t1, t2⟩ := monomial_to_poly.Z_F_family p pi_type_subset
    obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := (theta_series_lie_algebra.good_uniformization_hypotheses.prime_ideal_zero_locus_existence_assertion _ _ (B.X r) (slice_by_index (co M) θ) 𝒰 c₀ c0).2 (fun x e => monomial_to_poly.image x
      (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 e _ c0⟩) ⟨T, t1, Finset.prod_ne_zero_iff.2 fun k i =>
        Finset.prod_ne_zero_iff.1 e _ ((u k).2 (Finset.prod_ne_zero_iff.1 t2 k i))⟩) _ e2_matrix_product
      ⟨_, element_in_closure (h.im.1.le ⟨v₀, m₀.1, rfl⟩), m₀.2⟩
    refine ⟨P, p1, Set.ext fun x => ⟨fun i => ?_, fun ⟨v, m, e⟩ => e ▸ (two_pow_le_ack_three _ m.2).2 (element_in_closure (h.im.1.le ⟨v, m.1, rfl⟩))⟩⟩
    obtain ⟨z, m, rfl⟩ := p2 i
    obtain ⟨γ, u, δ, w, z', j, e⟩ := (two_pow_le_ack_three z m).1 i
    obtain ⟨v, j', rfl⟩ := h.im.1.ge j
    have := algebraic_independence_product_invariance c₀ 𝒰 (coordinate_map_equivalence y graded_alg_hom_iterated b (X v j') ⟨γ, u, δ, w, _, rfl, e⟩).2
    exact ⟨v, ⟨j', X v j', this.1 m.2⟩, this.2⟩
  case integer_null_vector_existence_result =>
    convert theta_series_lie_algebra.good_uniformization_hypotheses.P.analytic_composition_basic_property _ _ _ G.op h.cocycle_image_convex a3 using 1
    exact Set.ext fun v => and_congr_right fun m => and_iff_right (X v m)
  case existence_bound_lie_auxiliary =>
    have i := fun k => (div_eq_div_iff (n v m) (n v' m')).1 (congrFun e (some k))
    obtain ⟨n1, shift_two⟩ := mul_ne_zero_iff.1 (n v m)
    obtain ⟨degree_triple, square_cubic_bound⟩ := mul_ne_zero_iff.1 (n v' m')
    obtain ⟨γ, u, e⟩ := graded_alg_hom_iterated.sep _ m.2.1.1 _ m'.2.1.1 ⟨_, div_ne_zero degree_triple n1, funext fun k => by
      have := i (k, c₀.2); simp only [slice_by_index, Pi.smul_apply, smul_eq_mul] at this ⊢; field_simp at this ⊢; linear_combination -this⟩
    obtain ⟨δ, w, e'⟩ := (b.sep _ m.2.1.2 _ m'.2.1.2).1 ⟨_, div_ne_zero square_cubic_bound shift_two, funext fun k => by
      have := i (c₀.1, k); simp only [slice_by_index, Pi.smul_apply, smul_eq_mul] at this ⊢; field_simp at this ⊢; linear_combination -this⟩
    exact ⟨γ, u, δ, w, _, rfl, Prod.ext e e'⟩
  case main_hypotheses_implication_lie_lattice_entry_bounds =>
    obtain ⟨bound_iterated, k_leq_R_bound, t, card_le_two_pow_T⟩ := xl
    have d1 : AnalyticOnNhd ℂ (fun u => restrict_upper (Φ (β u)).1) bounded_coefficient_condition_bounded_growth_radical := fun u m => (a1 _ (k_leq_R_bound m).1).1.comp (bound_iterated u m)
    obtain ⟨t', -, block_matrix_assembly⟩ := extremal_finite_product_iff.2 fun o => mv_polynomial_eval_in_subalgebra (extremal_finite_product_iff.1 (extend_scalars_mem (A := bounded_coefficient_condition_bounded_growth_radical) fun u m _ =>
      ((norm_real _).trans (norm_norm _)).trans_le (card_le_two_pow_T u m))) (Q₁ o)
    have xl : theta_series_lie_algebra.good_uniformization_hypotheses.is_admissible_parametrization U₁ fun u => restrict_upper (Φ (β u)).1 := ⟨d1, fun u m => (f1 _ (k_leq_R_bound m)).1, t', fun u m =>
      (f1 _ (k_leq_R_bound m)).2 ▸ ((norm_real _).trans (norm_norm _)).symm.trans_le (block_matrix_assembly u m m)⟩
    obtain ⟨t1, -, s1⟩ := map_to_V.primitive_root_conjugacy g r _ U₁ mu _ xl
    obtain ⟨𝓜, -, s2, cancellation_mod_three, -⟩ := map_to_V.stabilizer_axioms g r M c h_main_conditions h_mu_property _ tower_one_lower_bound _ c1 U₁ i₁ mu
    have g_inverse_lipschitz := fun u (m : u ∈ bounded_coefficient_condition_bounded_growth_radical) => sym_is_symm_inv (A := delta_i (Φ (β u)).1) (k_leq_R_bound m).2.1.1.2.1
    obtain ⟨t2, existence_bound_nat_param⟩ := map_to_V.main_implication_9 g (fun u => restrict_upper (delta_i (Φ (β u)).1)) (fun u m => analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1
      ((h.analytic _ (k_leq_R_bound m).1).1.comp (bound_iterated u m)) (Sum.inl (_, _))) fun u m => (g_inverse_lipschitz u m).symm.subst (motive := (· ∈ matrix_quadratic_form_bounds.symm_implies g)) (k_leq_R_bound m).2.1.1.2
    obtain ⟨sum_bounded_by_next_growth, k, iterated_ack_right_bound⟩ := y.scalar_form_under_central_commutation B.D (fun u => (Φ (β u)).2) (fun u m => (k_leq_R_bound m).2.1.2) fun u m => analyticAt_pi_iff.2 fun i =>
      analyticAt_pi_iff.1 ((h.analytic _ (k_leq_R_bound m).1).1.comp (bound_iterated u m)) (Sum.inr i)
    have preserves_mem : ∀ (t : ℝ) (k : ℕ), (fun u => ((t * entropy_bound_function u ^ k : ℝ) : ℂ)) ∈ ex approx_star := fun t k => by
      simp only [ofReal_mul, ofReal_pow]; exact (ex approx_star).smul_mem (pow_mem extremal k) (t : ℂ)
    obtain ⟨-, opaque_implication_3, k', e6_weight_finset⟩ := b.jet_implies c₀.2
    refine ⟨(((analytic_extension_composition a (fun u m => (k_leq_R_bound m).2.1.1) (((weakly_in_subalgebra.iInf_mem_x fun p => .of_exists_and_bound (extremal_iff_property.2 ⟨t1, fun u i j => (s1 u i j).2.1 p⟩)).linear_combination_of_evaluations antisym_to_sym_linear).energy_minus_max_def
      fun u m => (e1 _ (k_leq_R_bound m).1).symm) (.of_entries fun i j => extremal_real_bound_membership (preserves_mem t2 1) fun u _ m => (norm_real _).trans_le ?_)).linear_combination_of_evaluations (.inl ℂ _ _)).add
        ((weakly_in_subalgebra.iInf_mem_x fun i => .of_exists_and_bound (extremal_real_bound_membership (preserves_mem sum_bounded_by_next_growth k) fun u _ m => (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (iterated_ack_right_bound u m)))).linear_combination_of_evaluations
          (.inr ℂ _ _))).energy_minus_max_def fun u _ => Prod.ext (add_zero _).symm (zero_add _).symm, fun i j => extend_scalars_mem (C := t1) fun u m m' => ?_,
      ex_plus_one_le_2n_plus_51 (extremal_iff_property.2 ((cancellation_mod_three _ (s2 _ c1)).1 _ xl)) fun u _ m => by simp only [e1 _ (k_leq_R_bound m).1, le_refl], inverse_extremal_growth_bound map_to_V.unit_shift_lemma (C := |opaque_implication_3| * (1 + |sum_bounded_by_next_growth|) ^ k') (c := k * k')
        (fun u m => (((analytic _ (k_leq_R_bound m).1).2 _).comp (bound_iterated u m)).differentiableAt.differentiableWithinAt)
        (fun u m => right_ne_zero_of_mul (n _ (k_leq_R_bound m))) fun u m => (e6_weight_finset _ (k_leq_R_bound m).2.1.2).trans ?_⟩
    · rw [pow_one, ← g_inverse_lipschitz u m]; exact (existence_bound_nat_param u m).2 i j
    · rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← e1 _ (k_leq_R_bound m').1]; exact (s1 u m.1 m.2).2.2 i j
    · have i : 1 ≤ entropy_bound_function u ^ k := one_le_pow₀ (by
        rw [entropy_bound_function, le_div_iff₀ m, Complex.sq_norm, normSq_apply]; simp; nlinarith [mul_self_nonneg u.re, show 0 < u.im from m])
      rw [pow_mul, mul_assoc, ← mul_pow, add_mul, one_mul]
      exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) (add_le_add i ((iterated_ack_right_bound u m).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans i)))) _) (by positivity) (abs_nonneg _)
end automorphic_transfer_framework.analytic_coordinate_subalgebra

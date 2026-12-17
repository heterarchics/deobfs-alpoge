import Mathlib
import Proofs.pigeonhole_analytic_degeneration
import Proofs.eisenstein_lattice_quotient

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace weierstrass_height_lattice.discriminant_log_bound_local_ring_discriminant

open Filter Topology ideal_geometry_conjectures.F ideal_geometry_conjectures.multivariate_system_framework ideal_geometry_conjectures.F.pattern_combinatorics_and_projections

noncomputable section

section isderm_implies
variable {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T graded_data_structure atTop) {S : ultrafilter_limit_homomorphism N ℓ}
include hT

theorem constant_sequence_is_T_S_bounded (a : ℕ → ℂ) : has_analytic_factorization T S fun m _ => a m := by
  simpa using closure_under_scalar_mult_pattern_combinatorics_and_projections N ℓ T hT S a _ (constants_and_coordinates_in_class_pattern_combinatorics_and_projections N ℓ T hT S).1

theorem finite_sum_preserves_T_S_bounded {α : Type} (s : Finset α) (f : α → ℕ → X N ℓ → ℂ) (h : ∀ i, has_analytic_factorization T S (f i)) :
    has_analytic_factorization T S fun m x => ∑ i ∈ s, f i m x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_sequence_is_T_S_bounded hT fun _ => 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using sum_closure_property_pattern_combinatorics_and_projections N ℓ T hT S _ _ (h i) ih

theorem product_preserves_vanishing {α : Type} (s : Finset α) (f : α → ℕ → X N ℓ → ℂ) (h : ∀ i, has_analytic_factorization T S (f i)) :
    has_analytic_factorization T S fun m x => ∏ i ∈ s, f i m x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_sequence_is_T_S_bounded hT fun _ => 1
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using product_closure_property_elliptic_curve_torsion_height_bounds N ℓ T hT S _ _ (h i) ih

theorem mv_poly_eval_preserves_T_S_bounded {ι : Type} [Fintype ι] (u : ℕ → X N ℓ → ι → ℂ) (h : ∀ e, has_analytic_factorization T S fun m x => u m x e)
    (P : ℕ → MvPolynomial ι ℂ) {δ : ℕ} (hP : ∀ m, (P m).totalDegree ≤ δ) :
    has_analytic_factorization T S fun m x => MvPolynomial.eval (u m x) (P m) := by
  classical
  have h1 : ∀ m x, MvPolynomial.eval (u m x) (P m) = ∑ μ ∈ Finset.Icc 0 (Finsupp.equivFunOnFinite.symm
      fun _ : ι => δ), (P m).coeff μ * ∏ e, ∏ _i ∈ Finset.range (μ e), u m x e := fun m x => by
    simp only [Finset.prod_const, Finset.card_range]
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (fun μ hμ => Finset.mem_Icc.mpr ⟨bot_le, fun e => ?_⟩) fun μ _ hμ => by
      rw [MvPolynomial.notMem_support_iff.mp hμ, zero_mul]
    exact ((MvPolynomial.monomial_le_degreeOf e hμ).trans (MvPolynomial.degreeOf_le_totalDegree _ e)).trans (hP m)
  simp only [h1]
  exact finite_sum_preserves_T_S_bounded hT _ _ fun μ => closure_under_scalar_mult_pattern_combinatorics_and_projections N ℓ T hT S _ _ (product_preserves_vanishing hT _ _ fun e => product_preserves_vanishing hT _ _ fun _ => h e)

end isderm_implies

theorem analytic_composition_T_S_bounded {N k : ℕ} {T : ℕ → ℝ} (hT : ∀ m, 1 ≤ T m) {S : ultrafilter_limit_homomorphism N 0} {z : ℕ → Fin k → ℂ} {p : Fin k → ℂ}
    (hz : Tendsto z graded_data_structure (𝓝 p)) (q : Fin k → Fin N) {F : (Fin k → ℂ) → ℂ} (hF : AnalyticAt ℂ F p) :
    has_analytic_factorization T S fun m x => F fun j => z m j + x.1 (q j) := by
  refine ⟨⟨k, 0, fun m => z m - p, fun _ => Fin.elim0, Fin.elim0, fun _ j => j.elim0,
    tendsto_sub_nhds_zero_iff.mpr hz⟩, fun w => F fun j => p j + w.1 j + w.2.2 (q j),
    fun C => Eventually.of_forall fun m x _ => (pi_norm_le_iff_of_nonneg
      (Real.rpow_nonneg (zero_le_one.trans (hT m)) _)).mpr fun j => j.elim0, ?_, fun _ => 1,
    fun _ => one_ne_zero, Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by simp [sieve_parameter_conditions.arg]⟩
  refine hF.comp_of_eq (AnalyticAt.pi fun j => (analyticAt_const.add ?_).add ?_) (funext fun j => by simp)
  · exact ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ (Fin k → ℂ)
      ((Fin 0 → ℂ) × (Fin N → ℂ)))).analyticAt _
  · exact ((ContinuousLinearMap.proj (q j)).comp ((ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin k → ℂ) _))).analyticAt _

variable {k c e : ℕ} (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (ρ : ℝ) (T : ℕ → ℝ) (a : ℕ → Fin c → Fin k → ℂ)

abbrev base_iteration_existence_corollary : cone_data_transcendence_cone_existence where
  K := k
  ι := Fin c × Fin e
  L := Fin c
  clifford_algebra_relations m d ζ := ζ ∈ Z ∧ ∀ l, ∑ j, a m l j * ζ j = ∑ r, β r * d (l, r)
  full_data_transcendence_bounded_freeness m d ζ := ζ ∈ Z ∧ ‖ζ‖ ≤ ρ ∧ (∀ u, |(d u : ℝ)| ≤ T m) ∧ ∀ l, ∑ j, a m l j * ζ j = ∑ r, β r * (d (l, r) : ℂ)
  R l m ζ := MvPolynomial.C (∑ j, a m l j * ζ j) - ∑ r, MvPolynomial.monomial (Finsupp.single (l, r) 1) (β r)

theorem diophantine_setup_has_property : (base_iteration_existence_corollary Z β ρ T a).density_condition_good_points_density := by
  have h : ∀ (l : Fin c) (w : ℂ) (d : Fin c × Fin e → ℂ), MvPolynomial.eval d (MvPolynomial.C w -
      ∑ r, MvPolynomial.monomial (Finsupp.single (l, r) 1) (β r)) = w - ∑ r, β r * d (l, r) :=
    fun l w d => by simp [MvPolynomial.eval_monomial]
  refine ⟨fun l m ζ => (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_C _).trans_le zero_le_one)
    (MvPolynomial.totalDegree_finsetSum_le fun r _ => (MvPolynomial.totalDegree_monomial_le _ _).trans
      (by simp))), fun m d ζ h1 l => (h _ _ _).trans (sub_eq_zero.mpr (h1.2 l)),
    fun m d d' ζ ζ' h1 h2 h3 => ⟨h1.1, h1.2.1, h2.2.2.1, fun l => sub_eq_zero.mp ((h _ _ _).symm.trans (h3 l))⟩⟩

theorem diophantine_setup_T_S_bounded (morphism_evaluation_at_points : locally_analytic_description Z) : reduction_exists (base_iteration_existence_corollary Z β ρ T a) T := by
  intro S g hT hR hB _ Pm δ hδ hP
  classical
  have valuation_subring_integral : ∀ m, (T m : ℂ) ≠ 0 := fun m => by exact_mod_cast (zero_lt_one.trans_le (hT.2 m)).ne'
  have analytic_approx_2 : ∀ m (η : ℝ), 0 < η → 1 ≤ T m ^ η := fun m η h => Real.one_le_rpow (hT.2 m) h.le
  have hρ : ∀ᶠ m in graded_data_structure, ∀ x ∈ S m, ∀ j, ‖x.1 j‖ ≤ |ρ| := hR.mono fun m hm x hx j =>
    ((norm_le_pi_norm _ j).trans (hm x hx).1.2.1).trans (le_abs_self ρ)
  obtain ⟨prime_ideal_with_homogeneous_conditions, ⟨q⟩⟩ := Finite.exists_equiv_fin ((Fin c × Fin e) ⊕ Fin k)
  let φ : Fin prime_ideal_with_homogeneous_conditions → ℕ → X k 0 → ℂ := fun i m x => Sum.elim (fun u => (g m x u : ℂ) / T m) x.1 (q.symm i)
  obtain ⟨S', x0, η, hS, hB', hη, h0, h1⟩ := ideal_geometry_conjectures.GL.rational_matrix_norm_bounds.concentration_refined_cover_point ideal_geometry_conjectures.F.analytic_extension_and_refinement_transfer.finite_cover_decomposition_property_holds
    ideal_geometry_conjectures.F.analytic_extension_and_refinement_transfer.f_holds _ T hT S prime_ideal_with_homogeneous_conditions φ (fun i η hη => ⟨1 + |ρ|, (hR.and hρ).mono fun m hm =>
      ⟨0, fun x hx => by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (analytic_approx_2 m η hη))
        obtain ⟨u | j, rfl⟩ := q.surjective i <;> simp only [φ, Equiv.symm_apply_apply, sub_zero]
        · refine le_add_of_le_of_nonneg ?_ (abs_nonneg ρ)
          rw [Sum.elim_inl, norm_div, Complex.norm_intCast, Complex.norm_real]
          exact div_le_one_of_le₀ (((hm.1 x hx).1.2.2.1 u).trans (le_abs_self _)) (norm_nonneg _)
        · exact le_add_of_nonneg_of_le zero_le_one (hm.2 x hx j)⟩⟩) hB
  have hR' := holds_respects_refinement hR hS
  obtain ⟨p, -, hp⟩ := (isCompact_closedBall (0 : Fin k → ℂ) ρ).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun m => (x0 m).1) (le_principal_iff.mpr ((h0.and hR').mono fun m hm =>
      mem_closedBall_zero_iff.mpr (hm.2 _ hm.1).1.2.1))
  replace hp : Tendsto (fun m => (x0 m).1) graded_data_structure (𝓝 p) := hp
  obtain ⟨N, F, hF, hU⟩ := morphism_evaluation_at_points p
  have h2 : ∀ᶠ m in graded_data_structure, ∀ x ∈ S' m, ‖fun i => φ i m x - φ i m (x0 m)‖ ≤ T m ^ (-η) :=
    (eventually_all.mpr h1).mono fun m hm x hx => (pi_norm_le_iff_of_nonneg
      (Real.rpow_nonneg (zero_le_one.trans (hT.2 m)) _)).mpr fun i => hm i x hx
  have h3 : ∀ᶠ m in graded_data_structure, ∀ x ∈ S' m, (∀ i, F i x.1 = 0) ∧ ∀ᶠ ζ in 𝓝 x.1, (∀ i, F i ζ = 0) → ζ ∈ Z := by
    obtain ⟨ε, hε, hU⟩ := Metric.eventually_nhds_iff.mp hU
    filter_upwards [eventually_all.mpr h1, hR', Metric.tendsto_nhds.mp hp _ (half_pos hε),
      ((tendsto_rpow_neg_atTop hη).comp hT.1).eventually_lt_const (half_pos hε)] with m e1 e2 phi_preserves_sum_condition bounded_rational_projection_from_linear_map x hx
    refine hU (((dist_triangle _ (x0 m).1 _).trans_lt (add_lt_add ((dist_pi_lt_iff (half_pos hε)).mpr
      fun j => ?_) phi_preserves_sum_condition)).trans_eq (add_halves ε)) (e2 x hx).1.1
    simpa [φ, dist_eq_norm] using (e1 (q (.inr j)) x hx).trans_lt bounded_rational_projection_from_linear_map
  obtain ⟨nonarchimedean_valuation_sum_bound, ⟨r⟩⟩ := Finite.exists_equiv_fin ((Fin c × Fin e) ⊕ Fin c ⊕ Fin N)
  let isomorphism_property_O : ℕ → X prime_ideal_with_homogeneous_conditions 0 → Fin c × Fin e → ℂ := fun m y u => g m (x0 m) u + T m * y.1 (q (.inl u))
  let entry_in_O : ℕ → X prime_ideal_with_homogeneous_conditions 0 → Fin k → ℂ := fun m y j => (x0 m).1 j + y.1 (q (.inr j))
  let f : (Fin c × Fin e) ⊕ Fin c ⊕ Fin N → ℕ → X prime_ideal_with_homogeneous_conditions 0 → ℂ := Sum.elim
    (fun u m y => MvPolynomial.eval (isomorphism_property_O m y) (Pm u m)) (Sum.elim
      (fun l m y => ∑ j, a m l j * entry_in_O m y j + -1 * ∑ s, β s * isomorphism_property_O m y (l, s)) fun i m y => F i (entry_in_O m y))
  let emb : ℕ → X k 0 → X prime_ideal_with_homogeneous_conditions 0 := fun m x => (fun i => φ i m x - φ i m (x0 m), 0)
  have hg : ∀ m x, isomorphism_property_O m (emb m x) = int_to_complex_embedding_multivariate_system_framework (g m x) := fun m x => funext fun u => by
    have := valuation_subring_integral m
    simp only [isomorphism_property_O, emb, φ, int_to_complex_embedding_multivariate_system_framework, Equiv.symm_apply_apply, Sum.elim_inl]; field_simp; ring
  have hz : ∀ m x, entry_in_O m (emb m x) = x.1 := fun m x => funext fun j => by simp [entry_in_O, emb, φ]
  have im : ∀ {P : ℕ → X prime_ideal_with_homogeneous_conditions 0 → Prop}, is_pull_family S' (fun m x => P m (emb m x)) →
      is_pull_family (embedding_data_multivariate_system_framework.pushforward_3 (M := base_iteration_existence_corollary Z β ρ T a) ⟨prime_ideal_with_homogeneous_conditions, 0, 0, nonarchimedean_valuation_sum_bound, emb, isomorphism_property_O, entry_in_O, fun i => f (r.symm i), fun _ => 0,
        fun u => q (.inl u), fun m => g m (x0 m), Fin.elim0⟩ S') P := fun h => h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := (@Finset.mem_image _ _ (_) _ _ _).mp hy
    exact hm x hx
  refine ⟨S', ⟨prime_ideal_with_homogeneous_conditions, 0, 0, nonarchimedean_valuation_sum_bound, emb, isomorphism_property_O, entry_in_O, fun i => f (r.symm i), fun _ => 0, fun u => q (.inl u),
    fun m => g m (x0 m), Fin.elim0⟩, hS, hB', fun m x _ y _ h => ?_, ⟨η, hη, im h2⟩, fun i => ?_, fun i => im ?_,
    fun u => ⟨r (.inl u), fun m y => by simp [f]⟩, fun m x _ => hg m x, fun m x _ => hz m x,
    fun u v h => Sum.inl_injective (q.injective h), fun _ _ _ => rfl,
    ⟨0, .of_forall fun m => ⟨(x0 m).1, (LinearMap.funLeft ℂ ℂ fun j => q (.inr j)).comp (LinearMap.fst ℂ _ _),
      fun _ => rfl, fun y => ?_⟩⟩, fun _ _ => Subsingleton.elim _ _, ?_,
    fun κ h => absurd (Subsingleton.elim _ _) h, le_rfl, .of_forall fun _ _ _ _ _ => rfl,
    fun _ => ⟨0, .of_forall fun m y y' => (pi_norm_le_iff_of_nonneg (by rw [Real.rpow_zero]; positivity)).mpr
      fun j => j.elim0⟩,
    im (h3.mono fun m hm x hx => ?_), .of_forall fun m y _ => .of_forall fun y' _ _ h4 h5 => ?_⟩
  · exact Prod.ext ((hz m x).symm.trans ((congrArg (entry_in_O m) h).trans (hz m y))) (Subsingleton.elim _ _)
  · have g1 := fun S u => sum_closure_property_pattern_combinatorics_and_projections prime_ideal_with_homogeneous_conditions 0 T hT.1 S _ _ (constant_sequence_is_T_S_bounded hT.1 fun m => (g m (x0 m) u : ℂ))
      (closure_under_scalar_mult_pattern_combinatorics_and_projections prime_ideal_with_homogeneous_conditions 0 T hT.1 S (fun m => T m) _ ((constants_and_coordinates_in_class_pattern_combinatorics_and_projections prime_ideal_with_homogeneous_conditions 0 T hT.1 S).2 (q (.inl u))))
    show has_analytic_factorization T _ (f (r.symm i))
    rcases r.symm i with u | l | i
    · exact mv_poly_eval_preserves_T_S_bounded hT.1 isomorphism_property_O (g1 _) _ (hδ u)
    · exact sum_closure_property_pattern_combinatorics_and_projections prime_ideal_with_homogeneous_conditions 0 T hT.1 _ _ _ (finite_sum_preserves_T_S_bounded hT.1 _ _ fun j => closure_under_scalar_mult_pattern_combinatorics_and_projections prime_ideal_with_homogeneous_conditions 0 T hT.1 _ _ _
        (sum_closure_property_pattern_combinatorics_and_projections prime_ideal_with_homogeneous_conditions 0 T hT.1 _ _ _ (constant_sequence_is_T_S_bounded hT.1 _) ((constants_and_coordinates_in_class_pattern_combinatorics_and_projections prime_ideal_with_homogeneous_conditions 0 T hT.1 _).2 _)))
        (closure_under_scalar_mult_pattern_combinatorics_and_projections prime_ideal_with_homogeneous_conditions 0 T hT.1 _ (fun _ => -1) _ (finite_sum_preserves_T_S_bounded hT.1 _ _ fun s =>
          closure_under_scalar_mult_pattern_combinatorics_and_projections prime_ideal_with_homogeneous_conditions 0 T hT.1 _ (fun _ => β s) _ (g1 _ _)))
    · exact analytic_composition_T_S_bounded hT.2 hp _ (hF i)
  · show is_pull_family S' fun m x => f (r.symm i) m (emb m x) = 0
    rcases r.symm i with u | l | i <;> simp only [f, Sum.elim_inl, Sum.elim_inr, hg, hz]
    · exact holds_respects_refinement (hP u) hS
    · exact hR'.mono fun m hm x hx => by simp [(hm x hx).1.2.2.2 l, int_to_complex_embedding_multivariate_system_framework]
    · exact h3.mono fun m hm x hx => (hm x hx).1 i
  · rw [Real.rpow_zero, one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => (norm_le_pi_norm y.1 _).trans (norm_fst_le y)
  · rw [show ideal_geometry_conjectures.GL.Loc T S = ⊤ from eq_top_iff.mpr fun μ _ η hη => ⟨∑ j, |(μ j : ℝ)| * |ρ|,
      hρ.mono fun m hm => ⟨0, fun x hx => by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (analytic_approx_2 m η hη))
        rw [sub_zero]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hm x hx j)) (abs_nonneg _)))⟩⟩]
    simp
  · have g1 : Tendsto (entry_in_O m) (𝓝 (emb m x)) (𝓝 x.1) := Continuous.tendsto' (by fun_prop) _ _ (hz m x)
    refine (g1.eventually (hm x hx).2).mono fun y hy h4 _ => ⟨hy fun i => ?_, fun l => ?_⟩
    · simpa [f] using h4 (r (.inr (.inr i)))
    · simpa [f, add_neg_eq_zero] using h4 (r (.inr (.inl l)))
  · refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
    obtain ⟨u | j, rfl⟩ := q.surjective i
    · exact mul_left_cancel₀ (valuation_subring_integral m) (add_left_cancel (congrFun h4 u))
    · exact add_left_cancel (congrFun h5 j)

theorem pauler_main_bound_result : pauler_main_bound := by
  intro k c e Z β ρ ε morphism_evaluation_at_points hε
  classical
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  choose T hT a symmetric_positive_definite_imaginary pure_shimura_hypothesis hc hA using fun m : ℕ => kernel_nonzero m
  choose G hG using fun m ζ h => (pure_shimura_hypothesis m ζ h).2.2
  refine final_consequence_chain ideal_geometry_conjectures.GL.gl_separation_existence.local_stability_under_furstenberg_existence analytic_linear_factor_bounds.reduction_preserves_structure_result analytic_linear_factor_bounds.locality_transfer_result analytic_linear_factor_bounds.analytic_zeta_polynomial_dependence_holds
    analytic_polynomial_strata.no_analytic_curve_contradiction_holds analytic_polynomial_strata.pullback_descent_with_analytic_section_proved analytic_polynomial_strata.proves_main_prop analytic_linear_factor_bounds.pullback_polynomial_vanishing_result analytic_linear_factor_bounds.concentration_implies_locality_result
    analytic_polynomial_strata.gl_main_theorem_instance_1 analytic_polynomial_strata.gl_secondary_theorem _ (fun m => max (T m) m) (diophantine_setup_has_property Z β ρ _ a) ideal_geometry_conjectures.transcendental_integrability.main_dichotomy_holds
    ideal_geometry_conjectures.B.good_configuration_one_point_action_gl_transform.zero_set_finiteness_bound_algebraic_closure_finiteness analytic_extension_and_refinement_transfer.finite_cover_decomposition_property_holds analytic_extension_and_refinement_transfer.f_holds (diophantine_setup_T_S_bounded Z β ρ _ a morphism_evaluation_at_points)
    (fun m => (symmetric_positive_definite_imaginary m).image fun z => (z, 0)) (fun m x => if h : x.1 ∈ symmetric_positive_definite_imaginary m then G m x.1 h else 0)
    ⟨tendsto_atTop_mono (fun m => le_max_right _ _) (tendsto_natCast_atTop_atTop.mono_left
      Nat.hyperfilter_le_atTop), fun m => (hT m).trans (le_max_left _ _)⟩
    (.of_forall fun m x hx => ?_) ⟨min ε 1, lt_min hε one_pos, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    simp only [dif_pos hz]
    exact ⟨⟨(pure_shimura_hypothesis m z hz).1, (pure_shimura_hypothesis m z hz).2.1, fun u => ((hG m z hz).1 u).trans (le_max_left _ _),
      (hG m z hz).2⟩, hA m z hz⟩
  · filter_upwards [(eventually_ge_atTop 1).filter_mono Nat.hyperfilter_le_atTop] with m hm
    rw [Finset.card_image_of_injective _ fun z w h => (Prod.ext_iff.mp h).1]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 1 ≤ T m ^ ε := Real.one_le_rpow (hT m) hε.le
    refine le_trans ?_ (hc m).le
    rcases le_total (T m) (m : ℝ) with h | h
    · rw [max_eq_right h]
      exact ((Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)).trans_eq (Real.rpow_one _)).trans
        (le_mul_of_one_le_right (by linarith) h1)
    · rw [max_eq_left h]
      exact (Real.rpow_le_rpow_of_exponent_le (hT m) (min_le_left _ _)).trans
        (le_mul_of_one_le_left (by linarith) hm1)

theorem all_E_satisfy : ∀ E, zero_sum_existence E := by
  intro E n ValuationDivisibilityCondition p
  let over_structure_monomial_vanishing : ((Fin n → ℂ) → ℂ) → Prop := fun g => ∃ w : (Fin n → ℂ) → ℂ, AnalyticAt ℂ w p ∧
    AnalyticAt ℂ (fun ζ => w ζ * g ζ) p ∧ ∀ ζ, (∀ i, ζ i ∉ E.L.lattice) → w ζ ≠ 0
  have hp : ∀ i, AnalyticAt ℂ (fun ζ : Fin n → ℂ => ζ i) p := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt p
  have h1 : ∀ (f : ℂ → ℂ) (i : Fin n), Meromorphic f → AnalyticOnNhd ℂ f E.L.latticeᶜ → over_structure_monomial_vanishing fun ζ => f (ζ i) := by
    intro f i h h'
    by_cases hi : p i ∈ E.L.lattice
    · obtain ⟨k, hk⟩ := h (p i)
      exact ⟨fun ζ => (ζ i - p i) ^ k, ((hp i).sub analyticAt_const).pow k, hk.comp_of_eq (hp i) rfl,
        fun ζ hζ => pow_ne_zero _ (sub_ne_zero.mpr fun e => hζ i (e ▸ hi))⟩
    · exact ⟨fun _ => 1, analyticAt_const, analyticAt_const.mul ((h' _ hi).comp_of_eq (hp i) rfl),
        fun _ _ => one_ne_zero⟩
  have h2 : ∀ G : MvPolynomial (Fin n ⊕ Fin n) ℚ,
      over_structure_monomial_vanishing fun ζ => MvPolynomial.aeval (Sum.elim (fun i => shifted_weierstrass_p_weierstrass_height_lattice E (ζ i)) fun i => half_derivative_weierstrass_p E (ζ i)) G := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C a => exact ⟨fun _ => 1, analyticAt_const, by simpa using analyticAt_const, fun _ _ => one_ne_zero⟩
    | add G H hG hH =>
      obtain ⟨w, a1, a2, a3⟩ := hG
      obtain ⟨v, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := hH
      refine ⟨w * v, a1.mul box_power, ((a2.mul box_power).add (a1.mul box_scalar_multiple)).congr (.of_forall fun ζ => ?_),
        fun ζ h => mul_ne_zero (a3 ζ h) (card_le_two_pow_threshold ζ h)⟩
      simp only [Pi.add_apply, Pi.mul_apply, map_add]; ring
    | mul_X G i hG =>
      obtain ⟨w, a1, a2, a3⟩ := hG
      obtain ⟨v, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ : over_structure_monomial_vanishing fun ζ => Sum.elim (fun i => shifted_weierstrass_p_weierstrass_height_lattice E (ζ i)) (fun i => half_derivative_weierstrass_p E (ζ i)) i := by
        rcases i with i | i
        · exact h1 (shifted_weierstrass_p_weierstrass_height_lattice E) i (fun z => (E.L.meromorphic_weierstrassP z).add (.const _ _))
            (E.L.analyticOnNhd_weierstrassP.add analyticOnNhd_const)
        · exact h1 (half_derivative_weierstrass_p E) i (fun z => (E.L.meromorphic_derivWeierstrassP z).div (.const _ _))
            E.L.analyticOnNhd_derivWeierstrassP.div_const
      refine ⟨w * v, a1.mul box_power, (a2.mul box_scalar_multiple).congr (.of_forall fun ζ => ?_),
        fun ζ h => mul_ne_zero (a3 ζ h) (card_le_two_pow_threshold ζ h)⟩
      simp only [Pi.mul_apply, map_mul, MvPolynomial.aeval_X]; ring
  choose w _ h3 h4 using h2
  refine ⟨_, _, fun i => h3 (ValuationDivisibilityCondition.equivFin.symm i), .of_forall fun ζ hζ =>
    ⟨fun i => mul_eq_zero_of_right _ (hζ.2 _ (ValuationDivisibilityCondition.equivFin.symm i).2), ?_⟩⟩
  refine (eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
    (E.L.isClosed_lattice.isOpen_compl.mem_nhds (hζ.1 i))).mono fun ζ' h5 reduction_coordinate_height_dichotomy => ⟨h5, fun G hG => ?_⟩
  have h7 := reduction_coordinate_height_dichotomy (ValuationDivisibilityCondition.equivFin ⟨G, hG⟩)
  rw [Equiv.symm_apply_apply] at h7
  exact (mul_eq_zero.mp h7).resolve_left (h4 G ζ' h5)

end

end weierstrass_height_lattice.discriminant_log_bound_local_ring_discriminant

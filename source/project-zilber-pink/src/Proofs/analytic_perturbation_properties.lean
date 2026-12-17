import Proofs.analytic_path_lie_extension

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
namespace N
theorem analytic_perturbation_preserves_property {T U : ℂ → triplet_structure (g + r)} (hT : analytic_matrix_path_property T) {S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, AnalyticAt ℂ S fun i j => T t i j) (S_maps_basis_into_U : ∀ t, U t = T t + corner_pair g (Matrix.of (S (T t)))) :
    smooth_decay_condition (matrix_eq_entrywise U) := fun p => by
  simp only [matrix_eq_entrywise, S_maps_basis_into_U, Matrix.add_apply, corner_pair, reindex_apply, submatrix_apply]
  generalize finSumFinEquiv.symm p.1 = i, finSumFinEquiv.symm p.2 = j
  refine (hT.1 p).fun_add ?_
  rcases i with i | i <;> rcases j with j | j
  iterate 3 exact differentiableOn_const (0 : ℂ)
  exact fun t h => (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((h1 t h).comp_of_eq (analytic_on_ball_from hT t h) rfl) i)
    j).differentiableAt.differentiableWithinAt
theorem subalgebra_dimension_bound (l : symplectic_orbit_axioms_bundle) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {p : triplet_structure (g + r)} (hp : p ∈ extended_siegel_domain g r) :
    (extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲).map (matrix_block_embedding ℂ g r) ≤ idempotent_trace_decomposition (pair_well_formed g 𝔲) p := by
  rintro _ ⟨S, d1, rfl⟩
  obtain ⟨-, m1, -, double_poly_map⟩ := ((l.orbit_stabilizer_axioms_2 g r).2.2 p hp).2.2.2.2.2 𝔲 hu
  obtain ⟨𝒬, q_bracket_bound, pm_identity⟩ := l.tangential_ideal_stmt g r _ _ m1
  refine pm_identity _ fun P hP => ?_
  rw [funext fun t : ℂ => q_bracket_bound P hP (p + t • matrix_block_embedding ℂ g r S) (double_poly_map.ge ⟨_, Submodule.smul_mem _ t d1, by rw [← map_smul]; rfl⟩),
    deriv_const]
theorem local_analytic_and_property_near_point {T : ℂ → triplet_structure (g + r)} (hT : analytic_matrix_path_property T) {S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ}
    (h : AnalyticAt ℂ S (T 0)) {P : triplet_structure (g + r) → Prop} (h' : ∀ᶠ p in 𝓝[extended_siegel_domain g r] (T 0), P p) :
    ∀ᶠ t in 𝓝 0, (AnalyticAt ℂ S fun i j => T t i j) ∧ P (T t) :=
  have c := (analytic_on_ball_from hT 0 (mem_ball_self one_pos)).continuousAt
  (c.eventually h.eventually_analyticAt).and (((tendsto_nhdsWithin_iff (f := T)).2
    ⟨c, eventually_of_mem (ball_mem_nhds _ one_pos) hT.2⟩).eventually h')
end N
open N

theorem property_theta_series_lie_algebra_2 (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (ju : analytic_continuation_statement) (cons_vector_def : equivalence_invariance_statement) : vanishing_on_subvariety := fun g =>
    chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (b.base_data_prop g) (ju g)) (cons_vector_def g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ju⟩, cons_vector_def⟩ r 𝔲 D V T₁ hV hT₁ h1 h2 ⟨t₀, t1, t2⟩ => by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have hp := hT₁.2 0 z0
  obtain ⟨⟨_, -, s1⟩, s2⟩ := b.local_analytic_stratification g r M c 𝒯 hg 𝔲 D
  obtain ⟨Z, -, one_point_weighted_sum_probabilistic_independence_bounds⟩ := s1 _ hp
  obtain ⟨cancellation_mod_three, -, -, S, existence_bound_nat_param, iterated_ack_right_bound⟩ := s2 Z _ one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨T, hT, e0, r1, -, r2, minimum_exponential_sum_implies_zero_derivative⟩ := modification_preserving_properties l hT₁ (P := fun p => p ∈ V ∧ (AnalyticAt ℂ S fun i j => p i j) ∧
    Matrix.of (S p) ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲 ∧ p + corner_pair g (Matrix.of (S p)) ∈ Z.Z) ((eventually_of_mem (ball_mem_nhds _ one_pos) h1).and
      (local_analytic_and_property_near_point hT₁ existence_bound_nat_param iterated_ack_right_bound)) ⟨t₀, t1, fun e => t2 (by rw [e]; exact y_in _ hp)⟩
  rw [e0] at hp cancellation_mod_three t2 ⊢
  have m := fun T h => ((l.orbit_stabilizer_axioms_2 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  obtain ⟨U, S_maps_basis_into_U⟩ : ∃ U : ℂ → triplet_structure (g + r), ∀ t, U t = T t + corner_pair g (Matrix.of (S (T t))) := ⟨_, fun _ => rfl⟩
  have a1 : ∀ t ∈ ball (0 : ℂ) 1, U t ∈ shifted_set (pair_well_formed g 𝔲) (T t) := fun t h => (m _ (hT.2 t h)).2.2.2.ge ⟨_, (r1 t h).2.2.1, S_maps_basis_into_U t⟩
  have a3 := analytic_perturbation_preserves_property hT (fun t h => (r1 t h).2.1) S_maps_basis_into_U
  have a_le_t_minus_invR_times_J_with_Q := a1 0 z0
  have w := fun T T' h h' => ((l.orbit_topology g r _ T (m T h).2.1).2.1 T' h').2.1
  have hV' := ((((b.transc_rank_props g r M c 𝒯 hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).2
  refine ((cons_vector_def r 𝔲 D V hV _ hp).1 _ a_le_t_minus_invR_times_J_with_Q.1 ((D.sep _ hp _ a_le_t_minus_invR_times_J_with_Q.1).2 (element_in_closure _ a_le_t_minus_invR_times_J_with_Q))).2 (ju r 𝔲 D V Z U hV
    ⟨a3, fun t h => (a1 t h).1⟩ (cancellation_mod_three a_le_t_minus_invR_times_J_with_Q) (fun t h => ⟨hV' _ (r1 t h).1 (a1 t h), by rw [S_maps_basis_into_U]; exact (r1 t h).2.2.2⟩) ?_
      fun 𝔩 bound_iterated k_leq_R_bound => rank_bound_from_vanishing G hT.1 a3 (r2 _ h2) (U := idempotent_trace_decomposition (𝔩 ⊓ combined_lie_algebra 𝔲 (U 0)) (U 0)) fun Δ h => ?_)
  · by_contra! h
    refine t2 (minimum_exponential_sum_implies_zero_derivative _ _ (m _ hp).2.1 (fun t ht => ?_) t₀ t1)
    rw [← w _ _ hp a_le_t_minus_invR_times_J_with_Q, ← h t ht, w _ _ (hT.2 t ht) (a1 t ht)]
    exact y_in _ (hT.2 t ht)
  rw [((l.orbit_topology g r _ _ bound_iterated).2.2.2.1 _ ((m _ a_le_t_minus_invR_times_J_with_Q.1).1.top_divides_y0 l)).2.2.1]
  exact ⟨perturbation_in_lie_normalizer l h bound_iterated k_leq_R_bound, centralizer_monotone le_sup_right _ (subalgebra_dimension_bound l D.symm a_le_t_minus_invR_times_J_with_Q.1 (difference_in_submodule h fun t ht =>
    ⟨_, (r1 t ht).2.2.1, by rw [S_maps_basis_into_U, add_sub_cancel_left]; rfl⟩))⟩
end theta_series_lie_algebra

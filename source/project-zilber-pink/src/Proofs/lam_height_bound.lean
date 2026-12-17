import Proofs.star_matrix_relations

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.S
open Matrix Complex Filter Topology MvPolynomial
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (E symplectic_family_condition E_relates_diag_y0_diag_y p_adic_lift_bound gamma_decomposition_galois_analytic_approximation group_action_preserves_subset zero_mem_V)
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) {x y : vec_2 D.n ℝ} {f : function_fin_to_complex D} {k m r : ℕ} {S : Set (vec_2 D.n ℝ)} {s : ℂ}

theorem lam (it : analytic_function_axioms) (delta_eq_difference : jet_bundle_axioms) (term_soudpy : schwarz_vanishing_approximation) (witt_trunc_lift : uniform_growth_bound) (pf : is_bounded_degree_poly_eval) (relation_monotone_zero_level : uniform_property) (sp : universal_equivalence_and_implication_subgroup_valuation_equivalence) (un : nilpotent_matrix_statement) : lam_power_invariance_axioms := by
  intro D K k r θ bs σ θ' h
  obtain ⟨e, he, -⟩ := term_soudpy D
  have u : ∀ x d d', shift_le_x K k θ θ' σ x d → shift_le_x K k θ θ' σ x d' → K.lam d ^ k = K.lam d' ^ k := fun x d d' a b =>
    (un D K k r θ bs e d' d θ' he b.2.2 (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm) a.2.2).1
  have J := fun c => (delta_eq_difference D K c).2.2.2.1
  refine fun x d x' d' a b => isPreconnected_connectedComponentIn.induction₂ (fun x x' => ∀ d d', shift_le_x K k θ θ' σ x d →
    shift_le_x K k θ θ' σ x' d' → K.lam d ^ k = K.lam d' ^ k) (fun x hx => ?_) (fun _ y _ _ v _ p q d d' a b =>
      let ⟨c, w⟩ := h y v; (p d c a w).trans (q c d' w b)) (fun _ _ _ _ p d d' a b => (p d' d b a).symm)
    (a.2.1 ▸ d.ok.2.1) (b.2.1 ▸ d'.ok.2.1) d d' a b
  obtain ⟨c, rfl, rfl, delta_x_expansion_sum⟩ := h x hx
  obtain ⟨⟨𝒢, -, g1, g2⟩, -⟩ := witt_trunc_lift D K k r θ bs
  obtain ⟨⟨m, G⟩, eta2_over_eta3_cubed, n⟩ := g2 _ c.ok.1
  choose G' h_main_implication using fun a b => (relation_monotone_zero_level D K _ _ _ c.ok.1 ((pf D K k r θ bs _ c.ok.1 m).2 G (g1 _ eta2_over_eta3_cubed) a b)).1 c rfl
  have t := fun a b => (it D _).2.1 _ hx (J c _ _ _ (h_main_implication a b)).2.1
  have n' : (of (G' · · c.y')).det ≠ 0 := fun z => (map_ne_zero c.σ).2 n (by
    rw [c.σ.map_det, show c.σ.mapMatrix (G c.y) = c.s ^ (k * m) • of (G' · · c.y') from
      Matrix.ext fun a b => (J c _ _ _ (h_main_implication a b)).2.2.1, det_smul, z, mul_zero])
  have matrix_entry_bound_conjTranspose : ContinuousWithinAt (fun x => (of (G' · · x)).det) D.X c.y' := (Continuous.matrix_det continuous_id).continuousAt
    |>.comp_continuousWithinAt (continuousWithinAt_pi.2 fun a => continuousWithinAt_pi.2 fun b => (t a b).1)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (((Ab.chart_tendsto_point K.tochart_data_structure hx).eventually ((matrix_entry_bound_conjTranspose.tendsto.eventually_ne n').and
    (eventually_all.2 fun a => eventually_all.2 fun b => (t a b).2.1))).and (K.op.1.eventually_mem (K.bij.2 _ hx).1))
  have op : growth_bound_structure D (K.pt '' Metric.ball (K.cd c.y') ε) := by
    rintro _ ⟨v, a, rfl⟩
    have b := K.bij.1 v (hε v a).2
    exact ⟨b.1, (Ab.eigenvalue_iff_charpoly_root K.tochart_data_structure b.1).2 (b.2.symm ▸ (Metric.isOpen_ball.eventually_mem a).mono fun w q => ⟨w, q, rfl⟩)⟩
  have m0 : c.y' ∈ K.pt '' Metric.ball (K.cd c.y') ε := ⟨_, Metric.mem_ball_self ε0, (K.bij.2 _ hx).2.1⟩
  refine Eventually.mono (op _ m0).2 fun x' v d d' a b => ?_
  obtain ⟨d'', bound_iterated, -, k_leq_R_bound, card_le_two_pow_T, -, block_matrix_assembly⟩ := (sp D K k r θ bs c θ' m G (fun x => of (G' · · x)) _ (g1 _ eta2_over_eta3_cubed) delta_x_expansion_sum h_main_implication op
    ((convex_ball _ _).isPreconnected.image _ (K.analytic.1.continuousOn.mono fun v a => (hε v a).2)) m0 (fun x v =>
      ⟨fun i => let ⟨d, w⟩ := h x (op x v).1; w.2.1 ▸ (J d _ _ _ (w.2.2 i)).2.1,
        let ⟨w, p, q⟩ := v; q ▸ (hε w p).1.2⟩) x' v).2 d'.y d'.ok.1 (let ⟨w, p, q⟩ := v; q ▸ (hε w p).1.1)
    ⟨d'.s ^ k, pow_ne_zero _ d'.ok.2.2.2.1, funext fun i => b.1 ▸ b.2.1 ▸ (J d' _ _ _ (b.2.2 i)).2.2.1⟩
  exact (u _ _ _ a ⟨rfl, rfl, delta_x_expansion_sum⟩).trans (block_matrix_assembly.symm.trans (u _ _ _ ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ b))

end almost_complex_lattice_automorphic.galois_descent_framework.S

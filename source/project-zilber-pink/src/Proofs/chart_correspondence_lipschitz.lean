import Proofs.monotone_in_bound
import Proofs.ominimal_definability
import Proofs.equiv_positive_definite

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.height_reduction
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix Complex Metric Filter Topology K
open group_action_analytic_solution (chart_data_structure)
open group_action_analytic_solution.analytic_matrix_valued_functions (linear_combination_of_evaluations)
variable {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) {R b : ℕ}

def co_exp_ad_eq_xi (g g' : Matrix (Fin c.N) (Fin c.N) ℂ) (h : g * g' = 1) : chart_data_structure D :=
  have e : ∀ v, g *ᵥ g' *ᵥ v = v := fun v => by rw [mulVec_mulVec, h, one_mulVec]
  have e' : ∀ v, g' *ᵥ g *ᵥ v = v := fun v => by rw [mulVec_mulVec, mul_eq_one_comm.1 h, one_mulVec]
  have o : IsOpen (g.mulVec ⁻¹' c.Ω) := c.op.1.preimage (continuous_const.matrix_mulVec continuous_id)
  have a : AnalyticOnNhd ℝ (fun v => c.pt (g *ᵥ v)) (g.mulVec ⁻¹' c.Ω) := fun v m =>
    AnalyticAt.comp (g := c.pt) (f := g.mulVec) (c.analytic.1 _ m) (linear_combination_of_evaluations (g.mulVecLin.restrictScalars ℝ) v)
  { N := c.N
    B := c.B * g
    Ω := g.mulVec ⁻¹' c.Ω
    pt := fun v => c.pt (g *ᵥ v)
    cd := fun y => g' *ᵥ c.cd y
    op := ⟨o, c.op.2.1.linear_preimage (g.mulVecLin.restrictScalars ℝ),
      ((LinearMap.toContinuousLinearMap g'.mulVecLin).lipschitz.isBounded_image c.op.2.2.1).subset fun v m => ⟨_, m, e' v⟩,
      fun v w k => by
        rw [← mulVec_mulVec, ← mulVec_mulVec] at k
        rw [← e' v, c.op.2.2.2.1 k, e'], by rw [← Matrix.mul_assoc, c.op.2.2.2.2]⟩
    bij := ⟨fun v m => ⟨(c.bij.1 _ m).1, by rw [(c.bij.1 _ m).2, e']⟩, fun y m =>
      ⟨Set.mem_preimage.2 (Set.mem_of_eq_of_mem (e _) (c.bij.2 y m).1), by rw [e, (c.bij.2 y m).2.1], by rw [← mulVec_mulVec, e, (c.bij.2 y m).2.2]⟩⟩
    analytic := ⟨a, (continuous_const.matrix_mulVec continuous_id).comp_continuousOn c.analytic.2⟩
    cr := fun v m => group_action_analytic_solution.analytic_matrix_valued_functions.construct_H_from_e L.lie_algebra_property_instance L.lie_instance (c.B * g) (a v m).differentiableAt (mem_of_superset (o.mem_nhds m) fun x k =>
      ⟨(c.bij.1 _ k).1, by rw [← (c.bij.2 _ (c.bij.1 _ k).1).2.2, (c.bij.1 _ k).2, mulVec_mulVec]⟩)
    jet_implies := fun γ k v m => AnalyticAt.comp (g := g'.mulVec) (linear_combination_of_evaluations g'.mulVecLin _)
      (AnalyticAt.comp (g := fun v => c.cd (multiplicative_action_instance γ (c.pt v))) (f := g.mulVec) (c.jet_implies γ k _ m) (linear_combination_of_evaluations g.mulVecLin v)) }

theorem dim : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1

theorem epsilon_ratio_multiplicative (B : Matrix (Fin D.n) (Fin c.N) ℂ) (h : ∀ y ∈ D.X, ∃ v, B *ᵥ v = D.co D.y₀ y) :
    ∃ g g' : Matrix (Fin c.N) (Fin c.N) ℂ, g * g' = 1 ∧ c.B * g = B := by
  have t : (LinearMap.range B.mulVecLin).comap c.B.mulVecLin = ⊤ := Submodule.eq_top_of_nonempty_interior' _ ⟨_, mem_interior.2
    ⟨c.Ω, fun v m => (h _ (c.bij.1 v m).1).imp fun w e => e.trans ((c.bij.2 _ (c.bij.1 v m).1).2.2.symm.trans
      (congrArg _ (c.bij.1 v m).2)), c.op.1, (c.bij.2 _ group_action_analytic_solution.polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace).1⟩⟩
  choose u hu using fun j => (t.ge (Submodule.mem_top (x := Pi.single j 1)) : ∃ w, B *ᵥ w = c.B *ᵥ Pi.single j 1)
  have e : B * (of u)ᵀ = c.B := Matrix.ext fun i j => (congrFun (hu j) i).trans (by simp)
  have i : IsUnit (of u)ᵀ := mulVec_injective_iff_isUnit.1 fun v w k => c.op.2.2.2.1 (by rw [← e, ← mulVec_mulVec, ← mulVec_mulVec, k])
  rw [isUnit_iff_isUnit_det] at i
  exact ⟨_, _, nonsing_inv_mul _ i, by rw [← e, mul_nonsing_inv_cancel_right _ _ i]⟩

theorem small (h : bounded_integral_element_bounded_integrality D R) : ∃ c : chart_data_structure D, coordinate_integrality ℂ (A 106 R) c.B := by
  obtain ⟨c⟩ := group_action_analytic_chart_data.rho_structure.chart_data_nonempty D
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two h.1
  have : diophantine_approx_class (sc_from_ack_two h.1) D 0 := ⟨h⟩
  have : sc_reaches_class (sc_from_ack_two h.1) c.N 0 := ⟨(dim c).trans h.2.1.1⟩
  obtain ⟨B, m, a⟩ := (cardinality_bound_real (gl_scaling_invariance.tower_one_lower_bound h.1 (j := 100)) (count_in_set (sc_from_ack_two h.1) _ 100)
    (S := fun B : Matrix (Fin D.n) (Fin c.N) ℂ => ∀ y ∈ D.X, ∃ v, B *ᵥ v = D.co D.y₀ y) (bounded_equivalence_monotone (sc_from_ack_two h.1) 100)
    fun y m => ⟨_, (c.bij.2 y m).2.2⟩).1
  obtain ⟨g, g', e, rfl⟩ := epsilon_ratio_multiplicative c B m
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at a
  exact ⟨co_exp_ad_eq_xi c g g' e, fun j => gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence (j := 1) (k := 105) ▸ (holds_free_lattice_evaluation.bounded_field_operations_property_holds.2.2 _ _ (gl_scaling_invariance.tower_one_lower_bound h.1)).2 fun i => a (j.1, j.2.1, i)⟩

def G (v : Fin c.N → ℂ) (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ c.B *ᵥ v = D.co D.y₀ y
variable {c} {v : Fin c.N → ℂ} {y : vec_2 D.n ℝ}
theorem G.to_lex_ordering (h : G c v y) : c.cd y = v := c.op.2.2.2.1 ((c.bij.2 y h.1).2.2.trans h.2.symm)
theorem G.lift_zero_mem (h : G c v y) : v ∈ c.Ω := h.to_lex_ordering ▸ (c.bij.2 y h.1).1
theorem G.scaled_y0 (h : G c v y) : c.pt v = y := h.to_lex_ordering ▸ (c.bij.2 y h.1).2.1
theorem cd_satisfies_correspondence (h : y ∈ D.X) : G c (c.cd y) y := ⟨h, (c.bij.2 y h).2.2⟩
theorem pt_satisfies_correspondence (h : v ∈ c.Ω) : G c v (c.pt v) := by
  have := cd_satisfies_correspondence (c := c) (c.bij.1 v h).1
  rwa [(c.bij.1 v h).2] at this
theorem basis_implies_k_property {s : Sc} {j : ℕ} (h : coordinate_integrality ℂ (s.tower_10_pow_100 j) c.B) : K.algebraic_element ℝ s c.B (j + 1) :=
  ⟨fun y => (K.algebraic_element.of_exists_and_bound (K := ℝ) (z := c.B y.1 y.2.1) (h (y.1, y.2.1, ()))).al y.2.2⟩
section
variable {s : Sc} {j k : ℕ} [class_preserves_equivalence theta_series_sum_theta_series_lie_algebra s] [u : diophantine_approx_class s D j] [K.algebraic_element ℝ s c.B k]
instance dimension_instance : sc_reaches_class s c.N j := ⟨(dim c).trans u.h.2.1.1⟩
theorem g_composition_bounded : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ (p : (Fin c.N → ℂ) × vec_2 D.n ℝ) => G c p.1 p.2) (max j k + 70) :=
  (inferInstance : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ (p : (Fin c.N → ℂ) × vec_2 D.n ℝ) => p.2 ∈ D.X ∧ c.B *ᵥ p.1 = D.co D.y₀ p.2) _).up'
instance cone_membership_divisibility {α : Type} [derivation_basis_structure ℝ α] {f : α → Fin c.N → ℂ} {g : α → vec_2 D.n ℝ} {i l : ℕ} [strong_transcendental_witness ℝ s f i] [strong_transcendental_witness ℝ s g l] :
    class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => G c (f a) (g a)) (max (max j k + 70) (max i l) + 1) := g_composition_bounded.comp₂ (S := fun _ => G c) α f g i l
end

theorem minimizer_stability {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {f : E → E'} {K : Set E} (k : IsCompact K) (a : AnalyticOnNhd ℝ f K) : ∀ᶠ u : ℝ in atTop, ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ u * ‖x - y‖ := by
  obtain ⟨C, h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact k (f := f) fun x m =>
    let ⟨C, t, ht, h⟩ := ((a x m).contDiffAt (n := 1)).exists_lipschitzOnWith
    ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  exact (eventually_ge_atTop (C : ℝ)).mono fun u l x m y m' =>
    (h.norm_sub_le m m').trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))
theorem annihilator_is_zero (D : data_bundle_almost_complex_lattice_automorphic) (t : ℝ) : IsCompact (D.X ∩ closedBall 0 t) :=
  (isCompact_closedBall 0 t).inter_left (L.lie_algebra_property_instance _ D.L _ D.mem).2.2.2.1

variable (c)
theorem origin_point : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖v‖ ≤ u :=
  let ⟨C, h⟩ := c.op.2.2.1.exists_norm_le
  (eventually_ge_atTop C).mono fun _ l v _ m => (h v m.lift_zero_mem).trans l
theorem single_index (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → (∀ w, (1 + t) * ‖w - v‖ < 1 → ∃ x, G c w x) → ‖y‖ ≤ u := by
  have s : (⋂ w ∈ c.Ωᶜ, {v | 1 ≤ (1 + t) * ‖w - v‖}) ⊆ c.Ω := fun v m => by_contra fun n => by
    have : 1 ≤ (1 + t) * ‖v - v‖ := Set.mem_iInter₂.1 m v n
    rw [sub_self, norm_zero, mul_zero] at this
    exact not_lt.2 this one_pos
  obtain ⟨C, h⟩ := (isCompact_of_isClosed_isBounded (isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop))
    (c.op.2.2.1.subset s)).exists_bound_of_continuousOn (c.analytic.1.continuousOn.mono s)
  exact (eventually_ge_atTop C).mono fun u l v y m k => m.scaled_y0 ▸ (h v (Set.mem_iInter₂.2 fun w n => not_lt.1 fun q =>
    (k w q).elim fun _ p => n p.lift_zero_mem)).trans l
theorem e2 (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖y‖ ≤ t → ∀ w, u * ‖w - v‖ ≤ 1 → ∃ x, G c w x ∧ ‖x - y‖ ≤ u * ‖w - v‖ := by
  have k := (annihilator_is_zero D t).image_of_continuousOn (c.analytic.2.mono Set.inter_subset_left)
  obtain ⟨δ, δ0, s⟩ := k.exists_cthickening_subset_open c.op.1 (Set.image_subset_iff.2 fun y m => (c.bij.2 y m.1).1)
  filter_upwards [minimizer_stability k.cthickening (c.analytic.1.mono s), eventually_ge_atTop δ⁻¹] with u h l v y m n w q
  have p : v ∈ c.cd '' (D.X ∩ closedBall 0 t) := ⟨y, ⟨m.1, mem_closedBall_zero_iff.2 n⟩, m.to_lex_ordering⟩
  have p' := mem_cthickening_of_dist_le w v δ _ p (by
    rw [dist_eq_norm, ← inv_mul_le_one₀ δ0]; exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans q)
  exact ⟨_, pt_satisfies_correspondence (s p'), m.scaled_y0 ▸ h w p' v (self_subset_cthickening _ p)⟩
theorem g_inverse_lipschitz (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖y‖ ≤ t → ∀ w x, G c w x → ‖w - v‖ ≤ u * ‖x - y‖ := by
  obtain ⟨F, -, hF⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.left c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  filter_upwards [minimizer_stability (annihilator_is_zero D (t + 1)) (f := fun y => F (D.co D.y₀ y)) fun y m => AnalyticAt.comp (g := F)
    (linear_combination_of_evaluations (F.restrictScalars ℝ) _) (group_action_analytic_solution.analytic_matrix_valued_functions.analytic_at_coe_map L.lie_algebra_property_instance L.lie_instance group_action_analytic_solution.polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace m.1), eventually_ge_atTop (C + C)] with u h l v y m n w x m'
  have k := (norm_sub_le w v).trans ((add_le_add (hC w m'.lift_zero_mem) (hC v m.lift_zero_mem)).trans l)
  rcases le_total ‖x‖ (t + 1) with q | q
  · have := h x ⟨m'.1, mem_closedBall_zero_iff.2 q⟩ y ⟨m.1, mem_closedBall_zero_iff.2 (by linarith)⟩
    rwa [hF _ m.1, hF _ m'.1, m.to_lex_ordering, m'.to_lex_ordering] at this
  · exact k.trans (le_mul_of_one_le_right ((norm_nonneg _).trans k) (by linarith [norm_sub_norm_le x y]))

section
variable {s : Sc} [class_preserves_equivalence theta_series_sum_theta_series_lie_algebra s] [diophantine_approx_class s D 0] [K.algebraic_element ℝ s c.B 1]
theorem zero_linear_map : derivation_eval_structure (s.tower_10_pow_100 99) fun u : ℝ => ∀ v y, G c v y → ‖v‖ ≤ u := predicate_approximation_truncation s 99
theorem D1_lt_d : derivation_eval_structure (s.tower_10_pow_100 99) fun p : ℝ × ℝ => ∀ v y, G c v y → (∀ w, (1 + p.1) * ‖w - v‖ < 1 → ∃ x, G c w x) → ‖y‖ ≤ p.2 := bounded_equivalence_monotone s 99
theorem two_pow_d_le_D : derivation_eval_structure (s.tower_10_pow_100 99) fun p : ℝ × ℝ => ∀ v y, G c v y → ‖y‖ ≤ p.1 → ∀ w, p.2 * ‖w - v‖ ≤ 1 → ∃ x, G c w x ∧ ‖x - y‖ ≤ p.2 * ‖w - v‖ :=
  bounded_equivalence_monotone s 99
theorem option_indexed_height_bound : derivation_eval_structure (s.tower_10_pow_100 99) fun p : ℝ × ℝ => ∀ v y, G c v y → ‖y‖ ≤ p.1 → ∀ w x, G c w x → ‖w - v‖ ≤ p.2 * ‖x - y‖ := bounded_equivalence_monotone s 99
end

theorem prod_pow_units (h : bounded_integral_element_bounded_integrality D R) (a : coordinate_integrality ℂ R c.B) (l : A 100 R ≤ b) : matrix_inverse_data D b c := by
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two h.1
  have : diophantine_approx_class (sc_from_ack_two h.1) D 0 := ⟨h⟩
  have := basis_implies_k_property (s := sc_from_ack_two h.1) (j := 0) a
  have B := gl_scaling_invariance.tower_one_lower_bound h.1 (j := 99)
  have l' : A 1 (A 99 R) ≤ b := gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.trans_le l
  refine ⟨valuation_bound_monotone_in_radius a ((gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl).trans l), fun v ρ r s => ?_, fun y m => ⟨asymptotic_relation_real_one_dim B (zero_linear_map c (s := sc_from_ack_two h.1)) (origin_point c) l' le_rfl _ y (cd_satisfies_correspondence m),
    fun w q => ?_, fun x m' => ?_⟩⟩
  · have height_zero_real := one_pos.trans_le r
    refine asymptotic_relation_real_two_dim B (D1_lt_d c (s := sc_from_ack_two h.1)) (single_index c) (fun t t' u t0 l k v y m n => k v y m fun w q => n w
      ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt q)) l' (sub_nonneg.2 r) (by rw [add_sub_cancel]) v _
      (pt_satisfies_correspondence (s (mem_ball_self (inv_pos.2 height_zero_real)))) fun w q => ⟨_, pt_satisfies_correspondence (s ?_)⟩
    rw [add_sub_cancel] at q
    rwa [mem_ball_iff_norm, ← one_div, lt_div_iff₀' height_zero_real]
  · obtain ⟨x, m', k⟩ := asymptotic_relation_real_two_dim B (two_pow_d_le_D c (s := sc_from_ack_two h.1)) (e2 c) (fun t t' u t0 l k v y m n => k v y m (n.trans l)) l' (norm_nonneg y)
      (u := filter_add_step b y) le_rfl _ y (cd_satisfies_correspondence m) le_rfl w (by rwa [mem_closedBall_iff_norm, ← one_div, le_div_iff₀' tower_positive_diophantine_approximation_and_covering] at q)
    exact ⟨m'.lift_zero_mem, m'.scaled_y0 ▸ k⟩
  · exact asymptotic_relation_real_two_dim B (option_indexed_height_bound c (s := sc_from_ack_two h.1)) (g_inverse_lipschitz c) (fun t t' u t0 l k v y m n => k v y m (n.trans l)) l' (norm_nonneg y)
      (u := filter_add_step b y) le_rfl _ y (cd_satisfies_correspondence m) le_rfl _ x (cd_satisfies_correspondence m')

theorem main_result_11 (h : bounded_integral_element_bounded_integrality D R) (l : A 206 R ≤ b) : chart_existence_and_uniqueness D R b :=
  ⟨(small h).imp fun c a => prod_pow_units c (monotone_in_rank_bound h (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) a (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.trans_le l), fun c a => prod_pow_units c h a ((gl_scaling_invariance.up le_rfl).trans l)⟩
theorem chart_data_nonempty {F : ℕ → ℕ} (g : fast_growing_structure F) : domain_topology_conditions (iterate_99 F) := fun _ R _ h l => main_result_11 h ((infl_bound_via_A g (n := 99) (by omega) R).trans l)

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.height_reduction

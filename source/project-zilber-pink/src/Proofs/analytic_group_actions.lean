import Proofs.zariski_closure_analytic
import Proofs.integer_rational_matrix
import Proofs.norm_ratio_exp_decay_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.transcendental_witness
open Matrix Complex MvPolynomial Filter Topology Metric almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
variable {s : ℕ} {w : algebraic_element s}

lemma exists_finite_indexing {κ : Type} [Fintype κ] (η : κ → ℂ) : ∃ (s : ℕ) (I : Fin s → κ), analytic_set_structure η I := by
  classical
  let P := fun s => ∃ I : Fin s → κ, AlgebraicIndependent ℚ (η ∘ I)
  obtain ⟨I, h⟩ := Nat.findGreatest_spec (P := P) (Fintype.card κ).zero_le ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  refine ⟨_, I, h, fun j => not_not.1 fun c => ?_⟩
  have a : AlgebraicIndependent ℚ (η ∘ fun b => (_root_.finSuccEquiv _ b).elim j I) := by
    convert (AlgebraicIndependent.option_iff.2 ⟨h, c⟩).comp _ (_root_.finSuccEquiv _).injective using 1
    ext b
    simp only [Function.comp_apply]
    cases _root_.finSuccEquiv _ b <;> rfl
  exact (Nat.le_findGreatest (P := P) ((Fintype.card_fin _).symm.trans_le
    (Fintype.card_le_of_injective _ a.injective.of_comp)) ⟨_, a⟩).not_gt (Nat.lt_succ_self _)
lemma analytic_of_summable_series_analytic_sections_and_group_actions {ι : Type} {f : ι → algebraic_element s → ℂ} {u : ι → ℝ} {r : ℝ} (height_zero_real : 0 < r) (hu : Summable u)
    (d : ∀ i, DifferentiableOn ℂ (f i) (ball w r)) (b : ∀ i, ∀ z ∈ ball w r, ‖f i z‖ ≤ u i) :
    AnalyticAt ℂ (fun z => ∑' i, f i z) w :=
  automorphic_forms_lie_algebra.analyticity_from_differentiability.analytic_at_from_scalar_separate_diff height_zero_real (continuousOn_tsum (fun i => (d i).continuousOn) hu b) fun _ hx j =>
    differentiableOn_tsum_of_summable_norm hu (fun i => automorphic_forms_lie_algebra.analyticity_from_differentiability.row_update_single (d i) hx j) isOpen_ball fun i _ ht => b i _ (automorphic_forms_lie_algebra.analyticity_from_differentiability.product_update_split hx ht)
lemma analytic_coefficient_bound_analytic_sections_and_group_actions {κ : Type} [Fintype κ] {β : algebraic_element s → κ → ℂ} (a : AnalyticAt ℂ β w) (i : ℕ) :
    ∃ x : ℝ, 1 ≤ x ∧ ∀ᶠ w' in 𝓝 w, ∀ j, iterated_derivative_norm_bound (constant_direction_field s) i (fun w => β w j) w' x := by
  have : Finite {l : List (Fin s) // l.length ≤ i} := List.finite_length_le (Fin s) i
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : κ × {l : List (Fin s) // l.length ≤ i} => ‖downward_map (constant_direction_field s) q.2.1 (fun w => β w q.1) w‖
  exact ⟨1 + |B|, le_add_of_nonneg_right (abs_nonneg B), (eventually_all.2 fun q : κ × {l : List (Fin s) // l.length ≤ i} =>
    (iterated_analytic_at analyticAt_const (analyticAt_pi_iff.1 a q.1) q.2.1).continuousAt.norm.eventually_le_const
      (((hB q).trans (le_abs_self B)).trans_lt (lt_one_add _))).mono fun _ h j l hl => h (j, ⟨l, hl⟩)⟩

variable {D : data_bundle_almost_complex_lattice_automorphic} {M M' : ℕ} {γ δ : gl_int D.n} {x p : vec_2 D.n ℝ}
lemma set_antitone_in_M (h : M' ∣ M) (g : γ ∈ D.tag_of M) : γ ∈ D.tag_of M' := coprime_with_N_implies_in_set g fun i j => (Int.natCast_dvd_natCast.2 h).trans (unit_in_set_implies_coprime g i j)
lemma computable_list_tail {a : gl_int D.n → ℂ} (M0 : 0 < M') (h : Summable fun γ : D.tag_of M' => a γ) (a1 : a 1 ≠ 0) :
    ∃ M, 0 < M ∧ M' ∣ M ∧ ∑' γ : D.tag_of M, a γ ≠ 0 := by
  have b := (summable_subtype_iff_indicator (f := a) (s := (D.tag_of M' : Set _))).1 h
  obtain ⟨t, ht⟩ := b.tsum_vanishing (ball_mem_nhds 0 (norm_pos_iff.2 a1))
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : t × Fin D.n × Fin D.n => ((q.1.1.1 - 1) q.2.1 q.2.2).natAbs
  refine ⟨M' * (B + 1), by positivity, dvd_mul_right _ _, fun e => ?_⟩
  have := ht (D.tag_of (M' * (B + 1)) \ {1}) (Set.disjoint_left.2 fun γ g c => g.2 (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (unit_in_set_implies_coprime g.1 i j) ((hB (⟨γ, c⟩, i, j)).trans_lt (by rw [Int.natAbs_natCast]; nlinarith))))))
  have e2 := Summable.tsum_union_disjoint (s := {1}) (t := D.tag_of (M' * (B + 1)) \ {1}) Set.disjoint_sdiff_right (b.subtype _) (b.subtype _)
  rw [Set.union_diff_cancel (Set.singleton_subset_iff.2 (one_mem _)), tsum_singleton, Set.indicator_of_mem (one_mem _)] at e2
  have g_inverse_lipschitz : ∑' γ : D.tag_of (M' * (B + 1)), (D.tag_of M' : Set _).indicator a γ = 0 :=
    (tsum_congr fun γ => Set.indicator_of_mem (set_antitone_in_M (dvd_mul_right _ _) γ.2) a).trans e
  rw [mem_ball_zero_iff, eq_neg_of_add_eq_zero_right (e2.symm.trans g_inverse_lipschitz), norm_neg] at this
  exact this.false

variable (c : chart_data_structure D) {z z' : algebraic_element s → algebraic_element c.N}
def lift_vector_action (γ : gl_int D.n) (z : algebraic_element s → algebraic_element c.N) (w : algebraic_element s) : algebraic_element c.N := c.cd (multiplicative_action_instance γ (c.pt (z w)))
open Classical in
def cutoff_function_def (W : Set (vec_2 D.n ℝ)) (F : (algebraic_element s → algebraic_element c.N) → algebraic_element s → ℂ) (z : algebraic_element s → algebraic_element c.N) (w : algebraic_element s) : ℂ :=
  if ∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W then F z w else 0
variable {c}
lemma pt_maps_omega_to_X {v : algebraic_element c.N} (h : v ∈ c.Ω) : c.pt v ∈ D.X := (c.bij.1 v h).1
lemma lifted_action_preserves_omega (g : γ ∈ D.tag_of M) (h : z w ∈ c.Ω) : lift_vector_action c γ z w ∈ c.Ω ∧ c.pt (lift_vector_action c γ z w) = multiplicative_action_instance γ (c.pt (z w)) :=
  ⟨(c.bij.2 _ (scaled_sum_in_lattice g (pt_maps_omega_to_X h))).1, (c.bij.2 _ (scaled_sum_in_lattice g (pt_maps_omega_to_X h))).2.1⟩
lemma lifted_action_analytic (g : γ ∈ D.tag_of M) (h : z w ∈ c.Ω) (a : AnalyticAt ℂ z w) : AnalyticAt ℂ (lift_vector_action c γ z) w :=
  (c.jet_implies γ (covering_condition_weight_decomposition_proximity.gamma_in_level3_implies_L_property g) _ h).comp a
lemma is_lift_unique (complement_mul_mu : strong_lift_property) {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (b : D.Base M θ 𝒯) {c₀ : κ}
    (a : AnalyticAt ℂ z w) (a' : AnalyticAt ℂ z' w) (h : z w ∈ c.Ω) (n : θ (c.pt (z w)) c₀ ≠ 0) (e : z' w = z w)
    (r : ∀ᶠ w' in 𝓝 w, proportional_entries_from θ c₀ (c.pt (z' w')) = proportional_entries_from θ c₀ (c.pt (z w'))) : z' =ᶠ[𝓝 w] z := by
  obtain ⟨ψ, -, k, -⟩ := complement_mul_mu D M κ θ 𝒯 M0 block_matrix_type b c c₀ _ h n
  filter_upwards [r, a.continuousAt.eventually k, a'.continuousAt.eventually (e.symm ▸ k)] with w' matrix_right_inverse matrix_left_inverse unit_shift_lemma
  rw [← unit_shift_lemma, matrix_right_inverse, matrix_left_inverse]
variable {W : Set (vec_2 D.n ℝ)} {F : (algebraic_element s → algebraic_element c.N) → algebraic_element s → ℂ}
lemma function_respects_germ_equality (hF : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w) (e : z =ᶠ[𝓝 w] z') : cutoff_function_def c W F z w = cutoff_function_def c W F z' w := by
  rw [cutoff_function_def, cutoff_function_def, hF _ _ _ e, eventually_congr (e.mono fun w' h => by rw [h])]
lemma sum_invariant_under_group_action (hF : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w) (g : δ ∈ D.tag_of M) (h : ∀ᶠ w' in 𝓝 w, z w' ∈ c.Ω)
    (e : z' =ᶠ[𝓝 w] lift_vector_action c δ z) : ∑' γ : D.tag_of M, cutoff_function_def c W F (lift_vector_action c γ z') w = ∑' γ : D.tag_of M, cutoff_function_def c W F (lift_vector_action c γ z) w := by
  rw [← (Equiv.mulRight (⟨δ, g⟩ : D.tag_of M)).tsum_eq fun γ => cutoff_function_def c W F (lift_vector_action c γ z) w]
  refine tsum_congr fun γ => function_respects_germ_equality hF ((h.and e).mono fun w' k => congrArg c.cd ?_)
  rw [k.2, (lifted_action_preserves_omega g k.1).2, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2]; rfl
lemma differentiable_on_ball {U : nat_le_mul_class D.n} {r : ℝ} (hF : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w)
    (h : ∀ w' ∈ ball w r, AnalyticAt ℂ z w' ∧ z w' ∈ c.Ω) : DifferentiableOn ℂ (cutoff_function_def c (D.shifted_set U p) F z) (ball w r) := by
  by_cases k : ∃ w₁ ∈ ball w r, ∀ᶠ w' in 𝓝 w₁, c.pt (z w') ∈ D.shifted_set U p
  · obtain ⟨w₁, matrix_right_inverse, matrix_left_inverse⟩ := k
    have m : ∀ w' ∈ ball w r, c.pt (z w') ∈ D.shifted_set U p := fun w' hw => ⟨pt_maps_omega_to_X (h w' hw).2,
      (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ =>
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun w' => φ (c.pt (z w') - p))
          (fun w' hw => ((LinearMap.toContinuousLinearMap φ).analyticAt _).comp (((c.analytic.1 _ (h w' hw).2).comp
            (h w' hw).1.restrictScalars).sub analyticAt_const)) (convex_ball w r).isPreconnected matrix_right_inverse
          (matrix_left_inverse.mono fun w' k => (Submodule.mem_dualAnnihilator φ).1 hφ _ k.2) hw⟩
    exact DifferentiableOn.congr (fun w' hw => (hF z w' (h w' hw).1 (h w' hw).2).differentiableAt.differentiableWithinAt)
      fun w' hw => if_pos (mem_of_superset (isOpen_ball.mem_nhds hw) m)
  · exact (differentiableOn_const 0).congr fun w' hw => if_neg fun q => k ⟨w', hw, q⟩

variable {C : D.galois_descent_data_approximation_admissibility} {a : ℕ} {𝒜 : Fin a → sq_matrix D.n ℚ} {c₀ : Fin (C.r M)} {β : algebraic_element s → Fin (C.r M) ⊕ Fin a × Fin (C.r 3) × Fin (C.r 3) → ℂ}
variable (c z 𝒜 c₀ β) in
def morphism_data_spectral_diophantine_framework (w : algebraic_element s) : Prop := ∀ᶠ w' in 𝓝 w, AnalyticAt ℂ z w' ∧ z w' ∈ c.Ω ∧ C.θ M (c.pt (z w')) c₀ ≠ 0 ∧ inv_sq C M 𝒜 c₀ (c.pt (z w')) = β w'
lemma matrix_entry_invariance_under_scaling {α : sq_matrix D.n ℚ} (h : D.matroid_isomorphism D α) (g : δ ∈ D.tag_of 3) (m : x ∈ D.X) (i j : Fin (C.r 3)) :
    proportional_entries_from (C.θ 3) i (map_submodule_by_linear D (int_vec_to_rat δ * α) x) j = proportional_entries_from (C.θ 3) i (map_submodule_by_linear D α x) j := by
  rw [transitivity_of, of_scalar_gamma]
  exact normalize_proportional (theta_proportional_under_action (card_le_two_pow_T C) g (matvec_mem_S h m)) i j
variable (L : filtration_pair M 𝒜)
include L
lemma base_instance_from_chart (C : D.galois_descent_data_approximation_admissibility) : D.Base M (C.θ M) (C.𝒯 M) := (C.base M L.1 (scaled_cardinality L)).1
lemma lift_map_ring_equiv_compat (i : Fin a) : D.matroid_isomorphism D (𝒜 i) := L.2.1.elim fun _ h => (h.2 i).1.1
lemma function_invariant_under_group_action_analytic_sections_and_group_actions (g : γ ∈ D.tag_of M) (m : x ∈ D.X) : inv_sq C M 𝒜 c₀ (multiplicative_action_instance γ x) = inv_sq C M 𝒜 c₀ x := by
  ext (j | ⟨i, j, j'⟩)
  · exact normalize_proportional (theta_proportional_under_action (base_instance_from_chart L C) g m) c₀ j
  obtain ⟨δ, d, e⟩ := L.2.2 i γ g
  rw [← of_scalar_gamma]
  exact (congrArg (proportional_entries_from (C.θ 3) j · j') ((transitivity_of _ _ x).symm.trans (congrArg (map_submodule_by_linear D · x) e))).trans (matrix_entry_invariance_under_scaling (lift_map_ring_equiv_compat L i) d m j j')
lemma morphism_data_spectral_diophantine_framework.map_submodule_by_linear (h : morphism_data_spectral_diophantine_framework c z 𝒜 c₀ β w) (g : γ ∈ D.tag_of M) : morphism_data_spectral_diophantine_framework c (lift_vector_action c γ z) 𝒜 c₀ β w := h.mono fun w' k => by
  rw [(lifted_action_preserves_omega g k.2.1).2, function_invariant_under_group_action_analytic_sections_and_group_actions L g (pt_maps_omega_to_X k.2.1)]
  exact ⟨lifted_action_analytic g k.2.1 k.1, (lifted_action_preserves_omega g k.2.1).1, (nonzero_equivalence (theta_proportional_under_action (base_instance_from_chart L C) g (pt_maps_omega_to_X k.2.1)) c₀).2 k.2.2.1, k.2.2.2⟩
lemma morphism_data_spectral_diophantine_framework.is_lift_unique (complement_mul_mu : strong_lift_property) (h : morphism_data_spectral_diophantine_framework c z 𝒜 c₀ β w) (h' : morphism_data_spectral_diophantine_framework c z' 𝒜 c₀ β w) : ∃ γ ∈ D.tag_of M, z' =ᶠ[𝓝 w] lift_vector_action c γ z := by
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h.self_of_nhds
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := h'.self_of_nhds
  obtain ⟨γ, g, e⟩ := ((base_instance_from_chart L C).sep _ (pt_maps_omega_to_X a2) _ (pt_maps_omega_to_X k_leq_R_bound)).1 (rel_from_commuting_products a3 card_le_two_pow_T fun j => congrFun (block_matrix_assembly.trans a_le_t_minus_invR_times_J_with_Q.symm) (.inl j))
  obtain ⟨d1, d2, d3, -⟩ := (h.map_submodule_by_linear L g).self_of_nhds
  exact ⟨γ, g, transcendental_witness.is_lift_unique complement_mul_mu L.1 (scaled_cardinality L) (base_instance_from_chart L C) d1 bound_iterated d2 d3 ((c.bij.1 _ k_leq_R_bound).2.symm.trans (congrArg c.cd e))
    ((h'.and (h.map_submodule_by_linear L g)).mono fun w' k => funext fun j => congrFun (k.1.2.2.2.trans k.2.2.2.2.symm) (.inl j))⟩
lemma lift (complement_mul_mu : strong_lift_property) (tag_of : subring_containment_property) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) {T} (hT : T ∈ C.𝒯 M) {I} (h : poly_degree_bound_structure (inv_sq C M 𝒜 c₀ p) I β w)
    (n : ∏ i ∈ T, β w (.inl i) ≠ 0) (m : x ∈ D.X) (x0 : C.θ M x c₀ ≠ 0) (e : inv_sq C M 𝒜 c₀ x = β w) :
    ∃ z, morphism_data_spectral_diophantine_framework c z 𝒜 c₀ β w ∧ z w = c.cd x := by
  obtain ⟨v1, v2, -⟩ := c.bij.2 x m
  obtain ⟨ψ, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := complement_mul_mu D M _ _ _ L.1 (scaled_cardinality L) (base_instance_from_chart L C) c c₀ _ v1 (by rwa [v2])
  have e' : β w ∘ .inl = proportional_entries_from (C.θ M) c₀ (c.pt (c.cd x)) := by rw [v2, ← e]; rfl
  have a0 := fun j => analyticAt_pi_iff.1 h.1 (.inl j)
  have a1 : AnalyticAt ℂ (fun w' => β w' ∘ .inl) w := analyticAt_pi_iff.2 a0
  have a2 := matrix_right_inverse.comp_of_eq a1 e'
  have z0 : ψ (β w ∘ .inl) = c.cd x := e' ▸ matrix_left_inverse.self_of_nhds
  refine ⟨fun w' => ψ (β w' ∘ .inl), ?_, z0⟩
  filter_upwards [a2.eventually_analyticAt, a2.continuousAt.eventually (c.op.1.mem_nhds (z0.symm ▸ v1 :)), h.2,
    a1.continuousAt.eventually (e'.symm ▸ unit_shift_lemma :), (Finset.analyticAt_fun_prod T fun j _ => a0 j).continuousAt.eventually_ne n]
    with w' bound_iterated k_leq_R_bound card_le_two_pow_T block_matrix_assembly le_two_pow_T
  obtain ⟨x', m', n', e⟩ := (tag_of D C M a 𝒜 c₀ L p hp p0).1 _ card_le_two_pow_T.1 ⟨T, hT, le_two_pow_T⟩
  have r := (block_matrix_assembly ⟨x', m', n', by rw [← e]; rfl⟩).trans (congrArg (· ∘ Sum.inl) e.symm)
  have shift_two : C.θ M (c.pt (ψ (β w' ∘ .inl))) c₀ ≠ 0 := (div_ne_zero_iff.1 ((congrFun r c₀).trans_ne (div_ne_zero n' n'))).1
  obtain ⟨γ, g, e2⟩ := ((base_instance_from_chart L C).sep _ m' _ (pt_maps_omega_to_X k_leq_R_bound)).1 (rel_from_commuting_products n' shift_two (congrFun r))
  exact ⟨bound_iterated, k_leq_R_bound, shift_two, ((congrArg _ e2).trans (function_invariant_under_group_action_analytic_sections_and_group_actions L g m')).trans e⟩

end almost_complex_lattice_automorphic.Z.transcendental_witness

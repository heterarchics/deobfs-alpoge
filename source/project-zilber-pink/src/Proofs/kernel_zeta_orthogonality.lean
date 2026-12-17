module

public import Proofs.distance_embedding_bound
public import Proofs.independent_convergence_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.inductive_step_and_zeta_orthogonality
open ultrafilter_growth_data cone_framework

variable {R : ultrafilter_growth_data} (W : cone_framework R) {σ : Type} [Fintype σ]

def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then top n t p.2 else 0

theorem kernel_only_eval [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) :=
  W.kernel_single_index_decompose h α (top R.n t)

theorem zeta_in_range_of_kernel {Z : σ → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, kernel_only_eval W h t α⟩

theorem cross_term_vanishes_inductive_step_and_zeta_orthogonality {Z : σ → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z) {α γ : σ} (kernel_nonzero : α ≠ γ) (s t : ℝ≥0) :
    fin_sum_inclusion (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← kernel_only_eval W h s α, ← kernel_only_eval W h t γ, W.kernel_inner_product_formula_indexed_family_kernel h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α <;> simp_all [only]

theorem kernel_pair_top {X Y : indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = W.ζ t X ⊞ W.ζ t Y :=
  W.kernel_pair_decompose_indexed_family_kernel_3 h _

theorem update_pair_linear_comb (X V : indexed_integer_family_abbrev) (β : integer_sequences) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : integer_sequences) • ![X, V] 1) = ![V + β • X, V] := by
  funext j
  fin_cases j <;> simp [add_comm]

private theorem one_is_in_ideal : R.subexponential_growth_ultrafilter_limit_independence 1 := ⟨0, Eventually.of_forall fun i => by simp⟩

theorem pair_in_relation_after_update {X V : indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R ![X, V]) {β : integer_sequences} (hβ : R.subexponential_growth_ultrafilter_limit_independence β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.equidistribution_bound_probabilistic_independence_bounds (V + β • X) z) :
    compatible_family_truncated_gauge_approximation R ![V + β • X, V] := by
  have := h.apply_equiv_x (α := 0) (γ := 1) (by decide) (χ := 1) hβ h0 ⟨z, by simpa [add_comm] using hs⟩
  rwa [update_pair_linear_comb] at this

theorem zeta_sum_invariant_under_update {X V : indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R ![X, V]) {β : integer_sequences} (hβ : R.subexponential_growth_ultrafilter_limit_independence β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.equidistribution_bound_probabilistic_independence_bounds (V + β • X) z) (t : ℝ≥0) :
    (W.ζ t (V + β • X) ⊞ W.ζ t V : W.X) = W.ζ t X ⊞ W.ζ t V := by
  rw [← kernel_pair_top W (pair_in_relation_after_update h hβ h0 hs) t, ← kernel_pair_top W h t, ← update_pair_linear_comb X V β]
  exact W.entropy_update_invariance _ 0 1 β 1 _ (by decide) h.1 h.2 hβ one_is_in_ideal h0
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl

theorem scalar_homogeneity_inductive_step_and_zeta_orthogonality {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (t : ℝ≥0) (z x : W.X) :
    W.to_lex_ordering 𝔭 (t • z) x = t * W.to_lex_ordering 𝔭 z x := by
  simp only [to_lex_ordering, W.b_scales_linearly 𝔭 t z _ h_intro_var_8, normed_lattice_class.inner_smul_right_inner_product_identities_2_3]
  ring

theorem dist_bound_with_shift {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) {x' x'' ω : W.X} (h : fin_sum_inclusion x' ω ≤ fin_sum_inclusion x'' ω)
    {δ : ℝ} (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * δ * p_adic_norm_formula ω + 4 * δ ^ 2 + 8 * W.to_lex_ordering 𝔭 ω x' := by
  nlinarith [W.dist_shift_bound_indexed_family_kernel h_intro_var_8 x' x'' ω h,
    mul_le_mul_of_nonneg_right hδ (dist_nonneg : 0 ≤ p_adic_norm_formula ω),
    pow_le_pow_left₀ dist_nonneg hδ 2]

structure inductive_hypothesis_data_inductive_step_and_zeta_orthogonality (R : ultrafilter_growth_data) (𝔭 : transcendental_witness) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : indexed_integer_family_abbrev) (growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_3 : ℕ → ℝ)
    (β : integer_sequences) : Prop where
  dist_approx : R.equidistribution_bound_probabilistic_independence_bounds X growth_rate_param
  distribution_approx : R.equidistribution_bound_probabilistic_independence_bounds L low_level_map_evaluation_maps_and_complement_decomposition_3
  loc_y : ∀ i, Loc (Y i)
  exp : R.subexponential_growth_ultrafilter_limit_independence β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.disagreement_measure_negligible L (β • X + (𝔭.summand_weight ^ r) • Y)
  below : R.morphism_structure Y fun i => Real.exp (z r i) / R.J i
  tower_one_lower_bound : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (growth_rate_param i) ≤ Real.exp (z 0 i)

variable {𝔭 : transcendental_witness} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : indexed_integer_family_abbrev} {growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_3 : ℕ → ℝ}
  {β : integer_sequences}

theorem inductive_hypothesis_data_inductive_step_and_zeta_orthogonality.unit_avoidance_subset (d : inductive_hypothesis_data_inductive_step_and_zeta_orthogonality R 𝔭 r z X L Y growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_3 β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.dist_approx.1 () i, d.distribution_approx.1 () i, d.loc_y i]

theorem inductive_hypothesis_data_inductive_step_and_zeta_orthogonality.inductive_hyp_preserves_membership (d : inductive_hypothesis_data_inductive_step_and_zeta_orthogonality R 𝔭 r z X L Y growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_3 β) (hV : R.equidistribution_bound_probabilistic_independence_bounds V (z 0))
    (hi : R.joint_independence V ![X, L, Y]) : R.equidistribution_bound_probabilistic_independence_bounds (V + β • X) (z 0) ∧ R.joint_independence (V + β • X) ![X, L, Y] := by
  refine perturbation_preserves_convergence_and_independence hV d.unit_avoidance_subset hi β 0 (bounded_scalar_preserves_relation d.dist_approx.congr_ae_exp ?_)
  filter_upwards [d.tower_one_lower_bound, tendsto_R_J_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
  rw [le_div_iff₀ left_kernel_of_one_minus_eps]
  push_cast at hi ⊢
  linarith

theorem inductive_hypothesis_data_inductive_step_and_zeta_orthogonality.form_preserved_under_V_shift (d : inductive_hypothesis_data_inductive_step_and_zeta_orthogonality R 𝔭 r z X L Y growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_3 β) (V : indexed_integer_family_abbrev) :
    R.disagreement_measure_negligible (V + L) (V + β • X + (𝔭.summand_weight ^ r) • Y) := by
  rw [add_assoc]
  exact add_preserves_equivalence V d.form

theorem inductive_hypothesis_data_inductive_step_and_zeta_orthogonality.inductive_hyp_preserves_membership_extended (d : inductive_hypothesis_data_inductive_step_and_zeta_orthogonality R 𝔭 r z X L Y growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_3 β) (hl : W.step_condition 𝔭 𝔖 r z)
    (hV : R.equidistribution_bound_probabilistic_independence_bounds V (z 0)) (hi : R.joint_independence V ![X, L, Y]) :
    R.equidistribution_bound_probabilistic_independence_bounds (V + β • X + (𝔭.summand_weight ^ r) • Y) (z 0) := by
  obtain ⟨hs, hn⟩ := d.inductive_hyp_preserves_membership hV hi
  refine (perturbation_preserves_convergence_and_independence hs d.unit_avoidance_subset hn (𝔭.summand_weight ^ r) 2 (bounded_scalar_preserves_relation d.below ?_)).1
  filter_upwards [poly_times_exp_bounded (sequence_nonneg_row_update_decay 𝔭) fun α hα => (hl.2 α hα).2,
    tendsto_R_J_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi left_kernel_of_one_minus_eps.le

private theorem loc_closed_under_addition {A B : indexed_integer_family_abbrev} (hA : ∀ i, Loc (A i)) (hB : ∀ i, Loc (B i)) (i : ℕ) :
    Loc ((A + B) i) :=
  ((hA i).pair_height_add (hB i)).comp fun p : ℤ × ℤ => p.1 + p.2

theorem inductive_hypothesis_data_inductive_step_and_zeta_orthogonality.approximate_function (d : inductive_hypothesis_data_inductive_step_and_zeta_orthogonality R 𝔭 r z X L Y growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_3 β) (h_intro_var_8 : 𝔭.base_change_data R) (hc : W.range_isometry_property 𝔭 𝔖)
    (hl : W.step_condition 𝔭 𝔖 r z) (hV : R.equidistribution_bound_probabilistic_independence_bounds V (z 0)) (hi : R.joint_independence V ![X, L, Y]) :
    dist (W.ν 𝔭 (W.ζ r X ⊞ W.ζ r V)) (W.ν 𝔭 (W.ζ r L ⊞ W.ζ r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.total_scale + 8 * r * W.to_lex_ordering 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hs, hn⟩ := d.inductive_hyp_preserves_membership hV hi
  have hS := d.inductive_hyp_preserves_membership_extended W hl hV hi
  have h_approximation_4 : R.equidistribution_bound_probabilistic_independence_bounds (V + (1 : integer_sequences) • L) (z 0) := by
    rw [one_smul]
    exact equivalence_preserves_convergence hS (loc_closed_under_addition (fun i => hV.1 () i) fun i => d.distribution_approx.1 () i)
      (d.form_preserved_under_V_shift V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : integer_sequences) i ≠ 0 := .of_forall fun _ => one_ne_zero
  have hX : compatible_family_truncated_gauge_approximation R ![X, V] := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise (pair_relation_symmetric (joint_convergence_of_independent hV d.unit_avoidance_subset hi 0 d.dist_approx))
  have hL : compatible_family_truncated_gauge_approximation R ![L, V] := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise (pair_relation_symmetric (joint_convergence_of_independent hV d.unit_avoidance_subset hi 1 d.distribution_approx))
  have eA : W.ζ r (V + (1 : integer_sequences) • L) = W.ζ r (V + β • X + (𝔭.summand_weight ^ r) • Y) :=
    W.entropy_local_equivalence_invariance _ _ _ (fun _ => ⟨_, h_approximation_4⟩) (fun _ i => hS.1 () i) fun _ => by
      rw [one_smul]
      exact d.form_preserved_under_V_shift V
  have one_le_I_one := cross_term_vanishes_inductive_step_and_zeta_orthogonality W (pair_in_relation_after_update hX d.exp d.ne hs) (α := 0) (γ := 1) (by decide) r r
  have one_le_two_pow_nat := cross_term_vanishes_inductive_step_and_zeta_orthogonality W (pair_in_relation_after_update hL one_is_in_ideal h1 h_approximation_4) (α := 0) (γ := 1) (by decide) r r
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eA] at one_le_I_one one_le_two_pow_nat
  have key := dist_bound_with_shift W h_intro_var_8 (one_le_I_one.trans one_le_two_pow_nat.symm).le
    (W.orthogonalization_distance_bound_extended h_intro_var_8 hc hl hs d.loc_y (joint_locality_from_independent (fun i => hs.1 () i) d.unit_avoidance_subset hn 2) d.below)
  rw [zeta_sum_invariant_under_update W hX d.exp d.ne hs, ← eA, zeta_sum_invariant_under_update W hL one_is_in_ideal h1 h_approximation_4, W.zeta_norm hV, W.zeta_smul hV r,
    scalar_homogeneity_inductive_step_and_zeta_orthogonality W h_intro_var_8, NNReal.coe_natCast] at key
  rw [W.zeta_smul hV r]
  have hz := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg R.n) W.kappa_pos_2.le)
  exact key.trans_eq (by unfold total_scale; linear_combination (32 * R.n * r + 64 * R.n ^ 2 : ℝ) * hz)

theorem independent_of_V (h_intro_var_8 : 𝔭.base_change_data R) {V' : indexed_integer_family_abbrev} {v} (h : R.indexed_family_independence ![V, X] ![v, growth_rate_param])
    (h' : R.indexed_family_independence ![V', X] ![v, growth_rate_param]) (hs : R.equidistribution_bound_probabilistic_independence_bounds (V + β • X) v) (t : ℝ≥0) :
    W.to_lex_ordering 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.to_lex_ordering 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.action_preserves_membership h.1 h'.1 (h.unique_ultrafilter_limit_independence h')
  have e1 := hg (ρ := Unit) (fun _ _ y => y 0) (fun _ => ⟨v, h.sum_satisfies 0⟩) fun p => top R.n 1 p.2
  have e2 := hg (ρ := Unit) (fun _ i y => y 0 + β i * y 1) (fun _ => ⟨v, hs⟩) fun p => top R.n t p.2
  calc W.to_lex_ordering 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.to_lex_ordering 𝔭 (g • W.ζ 1 V) (g • W.ζ t (V + β • X)) :=
        (congrArg₂ (W.to_lex_ordering 𝔭) e1 e2).symm
    _ = _ := W.inner_map_group_equivariance h_intro_var_8 g _ _

theorem dist_bound_via_family (h_intro_var_8 : 𝔭.base_change_data R) (hc : W.range_isometry_property 𝔭 𝔖) (hX : R.equidistribution_bound_probabilistic_independence_bounds X growth_rate_param) (hL : R.equidistribution_bound_probabilistic_independence_bounds L low_level_map_evaluation_maps_and_complement_decomposition_3)
    (hX' : growth_rate_param ∈ 𝔖) (hL' : low_level_map_evaluation_maps_and_complement_decomposition_3 ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (boolean_component_weight : R.sequence_growth_bounds v) (hv' : v ∈ 𝔖)
    (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.equidistribution_bound_probabilistic_independence_bounds V v → R.joint_independence V ![X, L, Y] →
      dist (W.ν 𝔭 (W.ζ t X ⊞ W.ζ t V)) (W.ν 𝔭 (W.ζ t L ⊞ W.ζ t V)) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := by
    intro α i
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.distance_bound_via_approximation h_intro_var_8 _ _ e (t * √W.total_scale) fun m => ?_
  obtain ⟨C, hC, hind, ring_hom_ext_via_adic_hausdorff⟩ := exists_indep_family_sum_elim l (τ := Fin m) (w := fun _ => v) fun _ => boolean_component_weight
  have variable_in_iterated_poly_has_degree_one := ring_hom_ext_via_adic_hausdorff (ρ := Unit) (fun _ _ y => y 0) (fun _ => growth_rate_param) hX
  have supported_by_K_only := ring_hom_ext_via_adic_hausdorff (ρ := Unit) (fun _ _ y => y 1) (fun _ => low_level_map_evaluation_maps_and_complement_decomposition_3) hL
  have var_in_poly_filtration := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise variable_in_iterated_poly_has_degree_one
  have fL := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise supported_by_K_only
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun k => only R.n t (.inr k), fun k => only R.n t (.inr k), var_in_poly_filtration, fL,
    hc _ _ variable_in_iterated_poly_has_degree_one (Sum.forall.2 ⟨fun _ => hX', fun _ => hv'⟩),
    hc _ _ supported_by_K_only (Sum.forall.2 ⟨fun _ => hL', fun _ => hv'⟩),
    kernel_only_eval W var_in_poly_filtration t _, kernel_only_eval W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [kernel_only_eval W var_in_poly_filtration, kernel_only_eval W fL]
    rfl
  · rw [kernel_only_eval W var_in_poly_filtration]
    exact (W.zeta_norm (hC.sum_satisfies k) t).le
  · dsimp only
    rw [kernel_only_eval W var_in_poly_filtration, kernel_only_eval W var_in_poly_filtration]
    exact cross_term_vanishes_inductive_step_and_zeta_orthogonality W var_in_poly_filtration (by simpa using hk) t t
  · dsimp only
    rw [W.kernel_additive var_in_poly_filtration, W.kernel_additive fL, kernel_only_eval W var_in_poly_filtration, kernel_only_eval W var_in_poly_filtration, kernel_only_eval W fL, kernel_only_eval W fL]
    exact h (C k) (hC.sum_satisfies k) (indep_of_indep_fun (fun i => hC.1 k i) l fun i =>
      (hind i).comp (measurable_pi_apply k) measurable_id)

end entropy_decomposition_determinant.measure_minkowski_constructions.inductive_step_and_zeta_orthogonality

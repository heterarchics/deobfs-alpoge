module

public import Proofs.weight_approximation_bounds
public import Proofs.independence_perturbation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.inductive_step_and_zeta_orthogonality
open ultrafilter_growth_data cone_framework

variable {R : ultrafilter_growth_data} (W : cone_framework R) {σ : Type} [Fintype σ]

def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 := if p.1 = α then top n t p.2 else 0

theorem only_evaluates_to_zeta [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) := W.kernel_single_coordinate_decompose h α (top R.n t)

theorem zeta_in_range_of_kernel {Z : σ → indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, only_evaluates_to_zeta W h t α⟩

theorem zeta_orthogonality_distinct_indices {Z : σ → indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R Z) {α γ : σ} (kernel_nonzero : α ≠ γ) (s t : ℝ≥0) :
    inner_product_form (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← only_evaluates_to_zeta W h, ← only_evaluates_to_zeta W h, W.K_inner_product_formula h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [only, hδ, kernel_nonzero]
  · simp [only, hδ]

theorem kernel_pair_zeta_supremum {X Y : indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = W.ζ t X ⊞ W.ζ t Y := W.kernel_pair_decompose_indexed_family_kernel_2 h _

theorem update_pair_linear_combination (X V : indexed_integer_family_abbrev) (β : integer_sequences) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : integer_sequences) • ![X, V] 1) = ![V + β • X, V] := by
  funext a
  fin_cases a
  · simp [add_comm]
  · simp

theorem relation_preserved_under_beta_perturbation {X V : indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R ![X, V]) {β : integer_sequences} (hβ : R.subexponential_growth_ultrafilter_limit_independence β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.distribution_approximation (V + β • X) z) : good_tuple_structure_truncated_gauge_approximation R ![V + β • X, V] := by
  rw [← update_pair_linear_combination]
  exact h.eval_succ_poly zero_ne_one hβ h0 ⟨z, by simpa [add_comm] using hs⟩

theorem zeta_supremum_invariance_under_beta {X V : indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R ![X, V]) {β : integer_sequences} (hβ : R.subexponential_growth_ultrafilter_limit_independence β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.distribution_approximation (V + β • X) z) (t : ℝ≥0) :
    (W.ζ t (V + β • X) ⊞ W.ζ t V : W.X) = W.ζ t X ⊞ W.ζ t V := by
  rw [← kernel_pair_zeta_supremum W h, ← kernel_pair_zeta_supremum W (relation_preserved_under_beta_perturbation h hβ h0 hs), ← update_pair_linear_combination]
  exact W.K_update_invariance _ 0 1 β 1 _ zero_ne_one h.1 h.2 hβ (const_ultrafilter_limit_independence 1) h0 ⟨z, by simpa [add_comm] using hs⟩
    fun _ => le_rfl

theorem pairing_scalar_homogeneity_inductive_step_and_zeta_orthogonality {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_13 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (t : ℝ≥0) (z x : W.X) : W.to_lex_ordering 𝔭 (t • z) x = t * W.to_lex_ordering 𝔭 z x := by
  rw [to_lex_ordering, to_lex_ordering, W.b_scalar_linearity _ _ _ _ h_intro_var_13, normed_lattice_class.inner_smul_right_inner_product_identities_2_2, mul_sub]

theorem distance_bound_shifted_pair {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_13 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {x' x'' ω : W.X} (h : inner_product_form x' ω ≤ inner_product_form x'' ω) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * δ * norm_from_origin ω + 4 * δ ^ 2 + 8 * W.to_lex_ordering 𝔭 ω x' := by
  refine (W.valuation_distance_inequality h_intro_var_13 x' x'' ω h).trans ?_
  gcongr

structure inductive_step_data_inductive_step_and_zeta_orthogonality (R : ultrafilter_growth_data) (𝔭 : place_type_measure_minkowski_constructions) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : indexed_integer_family_abbrev) (growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_2 : ℕ → ℝ) (β : integer_sequences) : Prop where
  dist_approx : R.distribution_approximation X growth_rate_param
  distribution_approx : R.distribution_approximation L low_level_map_evaluation_maps_and_complement_decomposition_2
  loc_y : ∀ i, Loc (Y i)
  exp : R.subexponential_growth_ultrafilter_limit_independence β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.disagreement_measure_negligible L (β • X + (𝔭.summand_weight ^ r) • Y)
  below : R.equiv_structure Y fun i => Real.exp (z r i) / R.J i
  sigma_tendsto_at_top : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (growth_rate_param i) ≤ Real.exp (z 0 i)

variable {𝔭 : place_type_measure_minkowski_constructions} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : indexed_integer_family_abbrev} {growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_2 : ℕ → ℝ} {β : integer_sequences}

theorem inductive_step_data_inductive_step_and_zeta_orthogonality.implies_loc (d : inductive_step_data_inductive_step_and_zeta_orthogonality R 𝔭 r z X L Y growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_2 β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.dist_approx.1 () i, d.distribution_approx.1 () i, d.loc_y i]

theorem inductive_step_data_inductive_step_and_zeta_orthogonality.perturbed_V_membership_and_bound (d : inductive_step_data_inductive_step_and_zeta_orthogonality R 𝔭 r z X L Y growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_2 β) (hV : R.distribution_approximation V (z 0))
    (hi : R.joint_independence V ![X, L, Y]) : R.distribution_approximation (V + β • X) (z 0) ∧ R.joint_independence (V + β • X) ![X, L, Y] := by
  refine perturbation_preserves_independence hV d.implies_loc hi β 0 (decay_preserved_under_scalar_mult d.dist_approx.interval_index_set ?_)
  filter_upwards [d.sigma_tendsto_at_top, entropy_asymptotic_bounds.J_eventually_positive] with i hi left_kernel_of_one_minus_eps
  rw [le_div_iff₀ left_kernel_of_one_minus_eps]
  push_cast at hi
  linarith

theorem inductive_step_data_inductive_step_and_zeta_orthogonality.form_preserved_under_V_shift (d : inductive_step_data_inductive_step_and_zeta_orthogonality R 𝔭 r z X L Y growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_2 β) (V : indexed_integer_family_abbrev) :
    R.disagreement_measure_negligible (V + L) (V + β • X + (𝔭.summand_weight ^ r) • Y) := by
  rw [add_assoc]
  exact addition_preserves_equivalence V d.form

theorem inductive_step_data_inductive_step_and_zeta_orthogonality.size_sum_bound (d : inductive_step_data_inductive_step_and_zeta_orthogonality R 𝔭 r z X L Y growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_2 β) (hl : W.step_approximation_condition 𝔭 𝔖 r z) (hV : R.distribution_approximation V (z 0))
    (hi : R.joint_independence V ![X, L, Y]) : R.distribution_approximation (V + β • X + (𝔭.summand_weight ^ r) • Y) (z 0) := by
  obtain ⟨hW, hi'⟩ := d.perturbed_V_membership_and_bound hV hi
  refine (perturbation_preserves_independence hW d.implies_loc hi' _ 2 (decay_preserved_under_scalar_mult d.below ?_)).1
  filter_upwards [iterated_exponential_decay_bound (weight_nonneg_row_update_decay 𝔭) fun α hα => (hl.2 α hα).2, entropy_asymptotic_bounds.J_eventually_positive] with i hi left_kernel_of_one_minus_eps
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi left_kernel_of_one_minus_eps.le

theorem inductive_step_data_inductive_step_and_zeta_orthogonality.hensel_derivative_val_one_factorization (d : inductive_step_data_inductive_step_and_zeta_orthogonality R 𝔭 r z X L Y growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_2 β) (h_intro_var_13 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hc : W.range_isometry_property 𝔭 𝔖)
    (hl : W.step_approximation_condition 𝔭 𝔖 r z) (hV : R.distribution_approximation V (z 0)) (hi : R.joint_independence V ![X, L, Y]) :
    dist (W.ν 𝔭 (W.ζ r X ⊞ W.ζ r V)) (W.ν 𝔭 (W.ζ r L ⊞ W.ζ r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.total_scale + 8 * r * W.to_lex_ordering 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hW, hi'⟩ := d.perturbed_V_membership_and_bound hV hi
  have hsum := d.size_sum_bound W hl hV hi
  have h_loc_sum : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).computable_pair_computable_function_closure_5_2 (d.distribution_approx.1 () i)).comp fun c => c.1 + c.2
  have h_approximation : R.distribution_approximation (V + (1 : integer_sequences) • L) (z 0) := by
    rw [one_smul]
    exact equivalence_preserves_independence hsum h_loc_sum (d.form_preserved_under_V_shift V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : integer_sequences) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  have var_in_poly_filtration : good_tuple_structure_truncated_gauge_approximation R ![X, V] := .is_good_family_intro (pair_independence_symmetry (joint_independence_from_marginals hV d.implies_loc hi 0 d.dist_approx))
  have fL : good_tuple_structure_truncated_gauge_approximation R ![L, V] := .is_good_family_intro (pair_independence_symmetry (joint_independence_from_marginals hV d.implies_loc hi 1 d.distribution_approx))
  have h5 := W.dist_bound_with_independence h_intro_var_13 hc hl hW d.loc_y (ratio_expression_property (hW.1 ()) d.implies_loc hi' 2) d.below
  have e : W.ζ r (V + β • X + (𝔭.summand_weight ^ r) • Y) = W.ζ r (V + (1 : integer_sequences) • L) := by
    rw [one_smul]
    exact W.K_equivalence_invariance _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => h_loc_sum) fun _ => (d.form_preserved_under_V_shift V).symm
  rw [e] at h5
  have p₁ : inner_product_form (W.ζ r (V + β • X)) (W.ζ r V) = 0 := zeta_orthogonality_distinct_indices W (relation_preserved_under_beta_perturbation var_in_poly_filtration d.exp d.ne hW) zero_ne_one r r
  have p₂ : inner_product_form (W.ζ r (V + (1 : integer_sequences) • L)) (W.ζ r V) = 0 :=
    zeta_orthogonality_distinct_indices W (relation_preserved_under_beta_perturbation fL (const_ultrafilter_limit_independence 1) h1 h_approximation) zero_ne_one r r
  have h4 := distance_bound_shifted_pair W h_intro_var_13 (p₁.trans p₂.symm).le h5
  rw [zeta_supremum_invariance_under_beta W var_in_poly_filtration d.exp d.ne hW, zeta_supremum_invariance_under_beta W fL (β := 1) (const_ultrafilter_limit_independence 1) h1 h_approximation, W.zeta_norm_formula hV] at h4
  refine h4.trans_eq ?_
  have hz : √W.total_scale ^ 2 = W.total_scale := Real.sq_sqrt (mul_nonneg R.n.cast_nonneg W.kappa_pos_2.le)
  rw [W.zeta_scaling hV r, pairing_scalar_homogeneity_inductive_step_and_zeta_orthogonality W h_intro_var_13, NNReal.coe_natCast]
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz

theorem seminorm_independence_of_V_choice (h_intro_var_13 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {V' : indexed_integer_family_abbrev} {v} (h : R.indexed_family_independence ![V, X] ![v, growth_rate_param]) (h' : R.indexed_family_independence ![V', X] ![v, growth_rate_param])
    (hs : R.distribution_approximation (V + β • X) v) (t : ℝ≥0) :
    W.to_lex_ordering 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.to_lex_ordering 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.inv_2 h.1 h'.1 (h.congr_right_2 h')
  have e₁ : g • W.ζ 1 V = W.ζ 1 V' := hg (fun (_ : Unit) _ x => x 0) (fun _ => ⟨v, h.implies_pointwise 0⟩) _
  have e₂ : g • W.ζ t (V + β • X) = W.ζ t (V' + β • X) :=
    hg (fun (_ : Unit) i x => x 0 + β i * x 1) (fun _ => ⟨v, hs⟩) _
  rw [← e₁, ← e₂, W.smul_invariant_indexed_family_kernel h_intro_var_13]

theorem uniform_distance_bound_via_test_vectors (h_intro_var_13 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hc : W.range_isometry_property 𝔭 𝔖) (hX : R.distribution_approximation X growth_rate_param) (hL : R.distribution_approximation L low_level_map_evaluation_maps_and_complement_decomposition_2)
    (hX' : growth_rate_param ∈ 𝔖) (hL' : low_level_map_evaluation_maps_and_complement_decomposition_2 ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (boolean_component_weight : R.sequence_growth_bounds v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.distribution_approximation V v → R.joint_independence V ![X, L, Y] →
      dist (W.ν 𝔭 (W.ζ t X ⊞ W.ζ t V)) (W.ν 𝔭 (W.ζ t L ⊞ W.ζ t V)) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.distance_bound_via_approximation_data_indexed_family_kernel h_intro_var_13 _ _ e (t * √W.total_scale) fun m => ?_
  obtain ⟨V, hV, hi, h_trans_basis⟩ := exists_independent_family_with_extension_property l (w := fun _ : Fin m => v) fun _ => boolean_component_weight
  have variable_in_iterated_poly_has_degree_one : R.indexed_family_independence (Sum.elim (fun _ : Unit => X) V) _ := h_trans_basis (fun _ _ x => x 0) _ hX
  have supported_by_K_only : R.indexed_family_independence (Sum.elim (fun _ : Unit => L) V) _ := h_trans_basis (fun _ _ x => x 1) _ hL
  have var_in_poly_filtration := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro variable_in_iterated_poly_has_degree_one
  have fL := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro supported_by_K_only
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun l => only R.n t (.inr l), fun l => only R.n t (.inr l), var_in_poly_filtration, fL,
    hc _ _ variable_in_iterated_poly_has_degree_one (by rintro (_ | _) <;> assumption), hc _ _ supported_by_K_only (by rintro (_ | _) <;> assumption),
    only_evaluates_to_zeta W var_in_poly_filtration t _, only_evaluates_to_zeta W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [only_evaluates_to_zeta W var_in_poly_filtration, only_evaluates_to_zeta W fL]
    rfl
  · rw [only_evaluates_to_zeta W var_in_poly_filtration]
    exact (W.zeta_norm_formula (hV.implies_pointwise k) t).le
  · simp only [only_evaluates_to_zeta W var_in_poly_filtration]
    exact zeta_orthogonality_distinct_indices W var_in_poly_filtration (Sum.inr_injective.ne hk) t t
  · rw [W.K_additive var_in_poly_filtration, W.K_additive fL, only_evaluates_to_zeta W var_in_poly_filtration, only_evaluates_to_zeta W var_in_poly_filtration, only_evaluates_to_zeta W fL, only_evaluates_to_zeta W fL]
    exact h (V k) (hV.implies_pointwise k) (indep_fun_implies (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

end entropy_decomposition_determinant.measure_minkowski_constructions.inductive_step_and_zeta_orthogonality

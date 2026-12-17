module

public import Proofs.orthogonal_family_decomposition
public import Proofs.stein_distance_perturbation
public import Proofs.zeta_kernel_orthogonality

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.kernel_distance_bounds
open ultrafilter_growth_data cone_framework inductive_step_and_zeta_orthogonality

variable {R : ultrafilter_growth_data} (W : cone_framework R) {σ : Type} [Fintype σ] (o : Fin R.n)

def single_label_weight [DecidableEq σ] {n : ℕ} (o : Fin n) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then indicator_at_index_measure_minkowski_constructions o t p.2 else 0

theorem kernel_single_label [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (single_label_weight o t α) = W.single_index_element o t (Z α) := W.kernel_single_coordinate_decompose h α (indicator_at_index_measure_minkowski_constructions o t)

theorem cross_label_orthogonality {Z : σ → indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R Z) {α γ : σ} (kernel_nonzero : α ≠ γ) (s t : ℝ≥0) :
    inner_product_form (W.single_index_element o s (Z α)) (W.single_index_element o t (Z γ)) = 0 := by
  classical
  rw [← kernel_single_label W o h, ← kernel_single_label W o h, W.K_inner_product_formula h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [single_label_weight, hδ, kernel_nonzero]
  · simp [single_label_weight, hδ]

theorem kernel_pair_sum {X Y : indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => indicator_at_index_measure_minkowski_constructions o t p.2) = W.single_index_element o t X ⊞ W.single_index_element o t Y := W.kernel_pair_decompose_indexed_family_kernel_2 h _

theorem shift_invariance_pair {X V : indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R ![X, V]) {z} (hs : R.distribution_approximation (V + (1 : integer_sequences) • X) z) (t : ℝ≥0) :
    (W.single_index_element o t (V + (1 : integer_sequences) • X) ⊞ W.single_index_element o t V : W.X) = W.single_index_element o t X ⊞ W.single_index_element o t V := by
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : integer_sequences) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  rw [← kernel_pair_sum W o h, ← kernel_pair_sum W o (relation_preserved_under_beta_perturbation h (β := 1) (const_ultrafilter_limit_independence 1) h1 hs), ← update_pair_linear_combination]
  exact W.K_update_invariance _ 0 1 1 1 _ zero_ne_one h.1 h.2 (const_ultrafilter_limit_independence 1) (const_ultrafilter_limit_independence 1) h1
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl

theorem smul_power_nonnegativity : 0 ≤ W.total_scale := mul_nonneg R.n.cast_nonneg W.kappa_pos.le

variable {𝔭 : place_type_measure_minkowski_constructions} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : indexed_integer_family_abbrev} {growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_2 : ℕ → ℝ}

theorem distance_bound_main_kernel_distance_bounds (d : inductive_step_data_inductive_step_and_zeta_orthogonality R 𝔭 r z X L Y growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_2 1) (h_intro_var_12 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hc : W.range_isometry_property 𝔭 𝔖)
    (hl : W.step_approximation_condition 𝔭 𝔖 r z) (hV : R.distribution_approximation V (z 0)) (hi : R.joint_independence V ![X, L, Y])
    (hcd : W.to_lex_ordering 𝔭 (W.single_index_element o r V) (W.single_index_element o r (V + (1 : integer_sequences) • X)) = 0) :
    dist (W.ν 𝔭 (W.single_index_element o r X ⊞ W.single_index_element o r V)) (W.ν 𝔭 (W.single_index_element o r L ⊞ W.single_index_element o r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.total_scale := by
  obtain ⟨hW, hi'⟩ := d.perturbed_V_membership_and_bound hV hi
  have hsum := d.perturbed_sum_growth_bound W hl hV hi
  have h_loc_sum : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).shifted_pair (d.distribution_approx.1 () i)).comp fun c => c.1 + c.2
  have h_approximation : R.distribution_approximation (V + (1 : integer_sequences) • L) (z 0) := by
    rw [one_smul]
    exact equivalence_preserves_independence hsum h_loc_sum (d.form_preserved_under_V_shift V).symm
  have var_in_poly_filtration : good_tuple_structure_truncated_gauge_approximation R ![X, V] := .is_good_family_intro (pair_independence_symmetry (joint_independence_from_marginals hV d.implies_loc hi 0 d.dist_approx))
  have fL : good_tuple_structure_truncated_gauge_approximation R ![L, V] := .is_good_family_intro (pair_independence_symmetry (joint_independence_from_marginals hV d.implies_loc hi 1 d.distribution_approx))
  have h5 := W.perturbation_distance_bound_refined (o := o) h_intro_var_12 hc hl hW d.loc_y (ratio_expression_property (hW.1 ()) d.implies_loc hi' 2) d.below
  have e : W.single_index_element o r (V + (1 : integer_sequences) • X + (𝔭.summand_weight ^ r) • Y) = W.single_index_element o r (V + (1 : integer_sequences) • L) := by
    rw [one_smul integer_sequences L]
    exact W.K_equivalence_invariance _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => h_loc_sum) fun _ => (d.form_preserved_under_V_shift V).symm
  rw [e] at h5
  have h_rank_bound := h5.trans (show 4 * ((o : ℕ) : ℝ) * √W.total_scale ≤ 4 * R.n * √W.total_scale by gcongr; exact o.2.le)
  have p₁ : inner_product_form (W.single_index_element o r (V + (1 : integer_sequences) • X)) (W.single_index_element o r V) = 0 :=
    cross_label_orthogonality W o (relation_preserved_under_beta_perturbation var_in_poly_filtration d.exp d.ne hW) zero_ne_one r r
  have p₂ : inner_product_form (W.single_index_element o r (V + (1 : integer_sequences) • L)) (W.single_index_element o r V) = 0 :=
    cross_label_orthogonality W o (relation_preserved_under_beta_perturbation fL d.exp d.ne h_approximation) zero_ne_one r r
  have h4 := distance_bound_shifted_pair W h_intro_var_12 (p₁.trans p₂.symm).le h_rank_bound
  rw [shift_invariance_pair W o var_in_poly_filtration hW, shift_invariance_pair W o fL h_approximation, hcd] at h4
  have hn : norm_from_origin (W.single_index_element o r V) ≤ r * √W.total_scale := W.norm_upper_bound_indexed_family_kernel hV r
  have hz : √W.total_scale ^ 2 = W.total_scale := Real.sq_sqrt (smul_power_nonnegativity W)
  refine h4.trans (le_trans (b := 8 * (4 * R.n * √W.total_scale) * (r * √W.total_scale) + 4 * (4 * R.n * √W.total_scale) ^ 2 + 8 * 0)
    (by gcongr) (le_of_eq ?_))
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz

theorem distance_transfer_via_witness (h_intro_var_12 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hc : W.range_isometry_property 𝔭 𝔖) (hX : R.distribution_approximation X growth_rate_param) (hL : R.distribution_approximation L low_level_map_evaluation_maps_and_complement_decomposition_2)
    (hX' : growth_rate_param ∈ 𝔖) (hL' : low_level_map_evaluation_maps_and_complement_decomposition_2 ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (boolean_component_weight : R.sequence_growth_bounds v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.distribution_approximation V v → R.joint_independence V ![X, L, Y] →
      dist (W.ν 𝔭 (W.single_index_element o t X ⊞ W.single_index_element o t V)) (W.ν 𝔭 (W.single_index_element o t L ⊞ W.single_index_element o t V)) ≤ e) :
    dist (W.ν 𝔭 (W.single_index_element o t X)) (W.ν 𝔭 (W.single_index_element o t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.distance_bound_via_approximation_data_indexed_family_kernel h_intro_var_12 _ _ e (t * √W.total_scale) fun m => ?_
  obtain ⟨V, hV, hi, h_trans_basis⟩ := exists_independent_family_with_extension_property l (w := fun _ : Fin m => v) fun _ => boolean_component_weight
  have variable_in_iterated_poly_has_degree_one : R.indexed_family_independence (Sum.elim (fun _ : Unit => X) V) _ := h_trans_basis (fun _ _ x => x 0) _ hX
  have supported_by_K_only : R.indexed_family_independence (Sum.elim (fun _ : Unit => L) V) _ := h_trans_basis (fun _ _ x => x 1) _ hL
  have var_in_poly_filtration := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro variable_in_iterated_poly_has_degree_one
  have fL := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro supported_by_K_only
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, single_label_weight o t (.inl ()), single_label_weight o t (.inl ()),
    fun l => single_label_weight o t (.inr l), fun l => single_label_weight o t (.inr l), var_in_poly_filtration, fL,
    hc _ _ variable_in_iterated_poly_has_degree_one (by rintro (_ | _) <;> assumption), hc _ _ supported_by_K_only (by rintro (_ | _) <;> assumption),
    kernel_single_label W o var_in_poly_filtration t _, kernel_single_label W o fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [kernel_single_label W o var_in_poly_filtration, kernel_single_label W o fL]
    rfl
  · rw [kernel_single_label W o var_in_poly_filtration]
    exact W.norm_upper_bound_indexed_family_kernel (hV.implies_pointwise k) t
  · simp only [kernel_single_label W o var_in_poly_filtration]
    exact cross_label_orthogonality W o var_in_poly_filtration (Sum.inr_injective.ne hk) t t
  · rw [W.K_additive var_in_poly_filtration, W.K_additive fL, kernel_single_label W o var_in_poly_filtration, kernel_single_label W o var_in_poly_filtration, kernel_single_label W o fL, kernel_single_label W o fL]
    exact h (V k) (hV.implies_pointwise k) (indep_fun_implies (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

theorem sequence_membership {z : ℕ → ℝ} (h : tower_data_probabilistic_independence_bounds R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0

theorem filter_shift_construction {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P)
    {z} (hz : tower_data_probabilistic_independence_bounds R 𝔖 z) (hs : R.sequence_growth_bounds z) (r : ℕ) :
    W.step_approximation_condition (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * index_split_def R i := by
  refine ⟨fun α _ => ⟨hz _, add_log_shift_preserves_property hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * index_split_def R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * index_split_def R i) := by
    filter_upwards [ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i left_kernel_of_one_minus_eps
    rw [← exp_log_two_J_sq_P_zero left_kernel_of_one_minus_eps, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i hi hPi left_kernel_of_one_minus_eps
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.shifted_submodule_membership hPi left_kernel_of_one_minus_eps).2.2.2
  calc R.J i * ((place_type_measure_minkowski_constructions.fin P).summand_weight i : ℝ) = R.J i * P i := by simp [place_type_measure_minkowski_constructions.summand_weight]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ left_kernel_of_one_minus_eps two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

theorem exp_growth_lower_bound (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * index_split_def R i) := by
  filter_upwards [ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i left_kernel_of_one_minus_eps
  rw [Real.exp_add, Real.exp_nat_mul, exp_log_two_J_sq_P_zero left_kernel_of_one_minus_eps, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (two_J_sq_P_zero_ge_one left_kernel_of_one_minus_eps) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ left_kernel_of_one_minus_eps two_ne_zero, P_zero_lower_bound left_kernel_of_one_minus_eps]

theorem ultrapower_shifted_sequence_bound {P : ℕ → ℕ} {x} {X₂ : indexed_integer_family_abbrev} (h : R.distribution_approximation X x) (h₂ : R.distribution_approximation X₂ x)
    (hc : R.sub_module_monotone_structure (fun i => P i ^ r) X X₂) :
    inductive_step_data_inductive_step_and_zeta_orthogonality R (.fin P) r (fun α i => x i + (r + 1 - α : ℕ) * index_split_def R i) X X₂ (scaled_difference (fun i => P i ^ r) X X₂) x x 1 := by
  refine ⟨h, h₂, scaled_difference_is_loc _ (h.1 ()) (h₂.1 ()), const_ultrafilter_limit_independence 1, Eventually.of_forall fun _ => one_ne_zero, ?_,
    scaled_difference_dominated_by_N _ h h₂ ?_, ?_⟩
  · have e : (place_type_measure_minkowski_constructions.fin P).summand_weight ^ r = card_le_pow_self fun i => P i ^ r := funext fun i => by simp [place_type_measure_minkowski_constructions.summand_weight]
    rw [one_smul, e]
    exact add_scaled_difference_relation hc
  · filter_upwards [exp_growth_lower_bound (R := R) x (k := r + 1 - r) (by omega), entropy_asymptotic_bounds.J_eventually_positive] with i hi left_kernel_of_one_minus_eps
    rw [le_div_iff₀ left_kernel_of_one_minus_eps]
    linarith
  · filter_upwards [exp_growth_lower_bound (R := R) x (k := r + 1 - 0) (by omega), entropy_asymptotic_bounds.J_eventually_positive] with i hi left_kernel_of_one_minus_eps
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    linarith [mul_pos left_kernel_of_one_minus_eps (Real.exp_pos (x i))]

theorem dist_squared_bound_fin_P {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P) {x}
    (hx : tower_data_probabilistic_independence_bounds R 𝔖 x) {X₂ : indexed_integer_family_abbrev} (h : R.distribution_approximation X x) (h₂ : R.distribution_approximation X₂ x) (r : ℕ)
    (hc : R.sub_module_monotone_structure (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.single_index_element o r X)) (W.ν (.fin P) (W.single_index_element o r X₂)) ^ 2 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.total_scale := by
  have hl := filter_shift_construction W hP hg hx (h.2.1 ()) r
  have d := ultrapower_shifted_sequence_bound h h₂ hc
  have top := hl.1 0 r.zero_le
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.total_scale := by
    have := smul_power_nonnegativity W
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (distance_transfer_via_witness W o (finite_partition_membership hP) hg.1 h h₂ (sequence_membership hx) (sequence_membership hx)
    d.loc_y top.2 top.1 r fun V hV hi => Real.le_sqrt_of_sq_le ?_)
  refine distance_bound_main_kernel_distance_bounds W o d (finite_partition_membership hP) hg.1 hl hV hi ?_
  have base_exp_two_b_pow_b : R.indexed_family_independence ![V, X] _ := joint_independence_from_marginals hV d.implies_loc hi 0 h
  have flat_case_split : good_tuple_structure_truncated_gauge_approximation R ![V + (1 : integer_sequences) • X, V] :=
    relation_preserved_under_beta_perturbation (.is_good_family_intro (pair_independence_symmetry base_exp_two_b_pow_b)) d.exp d.ne (d.perturbed_V_membership_and_bound hV hi).1
  rw [one_smul] at flat_case_split ⊢
  have clean : W.sieve_construction_estimates (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ base_exp_two_b_pow_b (Fin.forall_fin_two.2 ⟨top.1, sequence_membership hx⟩) (by simpa using d.sigma_tendsto_at_top)
  exact clean _ (W.in_range_of_K flat_case_split r 0) _ (W.in_range_of_K flat_case_split r 1)

end entropy_decomposition_determinant.measure_minkowski_constructions.kernel_distance_bounds

module

public import Proofs.indexed_family_kernel_bounds
public import Proofs.stein_inequality_bounds
public import Proofs.kernel_zeta_orthogonality

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.kernel_distance_bounds
open ultrafilter_growth_data cone_framework inductive_step_and_zeta_orthogonality

variable {R : ultrafilter_growth_data} (W : cone_framework R) {σ : Type} [Fintype σ] (o : Fin R.n)

def single_label_weight [DecidableEq σ] {n : ℕ} (o : Fin n) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then character_existence_on_fiber o t p.2 else 0

theorem kernel_single_index_eval [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (single_label_weight o t α) = W.make_X_from_offset o t (Z α) :=
  W.kernel_single_index_decompose h α (character_existence_on_fiber o t)

theorem kernel_distinct_indices_orthogonal {Z : σ → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z) {α γ : σ} (kernel_nonzero : α ≠ γ) (s t : ℝ≥0) :
    fin_sum_inclusion (W.make_X_from_offset o s (Z α)) (W.make_X_from_offset o t (Z γ)) = 0 := by
  classical
  rw [← kernel_single_index_eval W o h s α, ← kernel_single_index_eval W o h t γ, W.kernel_inner_product_formula_indexed_family_kernel h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α <;> simp [single_label_weight, hδ, kernel_nonzero]

theorem kernel_pair_decomposition {X Y : indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => character_existence_on_fiber o t p.2) = W.make_X_from_offset o t X ⊞ W.make_X_from_offset o t Y :=
  W.kernel_pair_decompose_indexed_family_kernel_3 h _

theorem kernel_linear_combination_identity {X V : indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R ![X, V]) {z}
    (hs : R.equidistribution_bound_probabilistic_independence_bounds (V + (1 : integer_sequences) • X) z) (t : ℝ≥0) :
    (W.make_X_from_offset o t (V + (1 : integer_sequences) • X) ⊞ W.make_X_from_offset o t V : W.X) = W.make_X_from_offset o t X ⊞ W.make_X_from_offset o t V := by
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : integer_sequences) i ≠ 0 := .of_forall fun _ => one_ne_zero
  rw [← kernel_pair_decomposition W o h, ← kernel_pair_decomposition W o (pair_in_relation_after_update h (β := 1) (constant_is_subexponential 1) h1 hs),
    ← update_pair_linear_comb]
  exact W.entropy_update_invariance _ 0 1 1 1 _ zero_ne_one h.1 h.2 (constant_is_subexponential 1) (constant_is_subexponential 1) h1
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl

theorem nonneg_variance_bound : 0 ≤ W.total_scale :=
  mul_nonneg (Nat.cast_nonneg _) W.kappa_pos_2.le

variable {𝔭 : transcendental_witness} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : indexed_integer_family_abbrev} {growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_3 : ℕ → ℝ}

theorem dist_squared_upper_bound (d : inductive_hypothesis_data_inductive_step_and_zeta_orthogonality R 𝔭 r z X L Y growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_3 1) (h_intro_var_8 : 𝔭.base_change_data R) (hc : W.range_isometry_property 𝔭 𝔖)
    (hl : W.step_condition 𝔭 𝔖 r z) (hV : R.equidistribution_bound_probabilistic_independence_bounds V (z 0)) (hi : R.joint_independence V ![X, L, Y])
    (hcd : W.to_lex_ordering 𝔭 (W.make_X_from_offset o r V) (W.make_X_from_offset o r (V + (1 : integer_sequences) • X)) = 0) :
    dist (W.ν 𝔭 (W.make_X_from_offset o r X ⊞ W.make_X_from_offset o r V)) (W.ν 𝔭 (W.make_X_from_offset o r L ⊞ W.make_X_from_offset o r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.total_scale := by
  obtain ⟨hW, hi'⟩ := d.inductive_hyp_preserves_membership hV hi
  have hsum := d.inductive_hyp_preserves_membership_extended W hl hV hi
  have h_loc_sum : ∀ i, Loc ((V + L) i) := fun i =>
    ((hV.1 () i).pair_height_add (d.distribution_approx.1 () i)).comp fun c => c.1 + c.2
  have h_approximation_4 : R.equidistribution_bound_probabilistic_independence_bounds (V + (1 : integer_sequences) • L) (z 0) := by
    rw [one_smul]
    exact equivalence_preserves_convergence hsum h_loc_sum (d.form_preserved_under_V_shift V).symm
  have var_in_poly_filtration : compatible_family_truncated_gauge_approximation R ![X, V] := .locally_orthogonal_of_pointwise (pair_relation_symmetric (joint_convergence_of_independent hV d.unit_avoidance_subset hi 0 d.dist_approx))
  have fL : compatible_family_truncated_gauge_approximation R ![L, V] := .locally_orthogonal_of_pointwise (pair_relation_symmetric (joint_convergence_of_independent hV d.unit_avoidance_subset hi 1 d.distribution_approx))
  have hloc := W.dist_bound_local_perturbation (o := o) h_intro_var_8 hc hl hW d.loc_y
    (joint_locality_from_independent (hW.1 ()) d.unit_avoidance_subset hi' 2) d.below
  have e : W.make_X_from_offset o r (V + (1 : integer_sequences) • X + (𝔭.summand_weight ^ r) • Y) = W.make_X_from_offset o r (V + L) :=
    W.entropy_local_equivalence_invariance _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => h_loc_sum) fun _ => (d.form_preserved_under_V_shift V).symm
  rw [e, ← one_smul integer_sequences L] at hloc
  have key := dist_bound_with_shift W h_intro_var_8
    ((kernel_distinct_indices_orthogonal W o (pair_in_relation_after_update var_in_poly_filtration d.exp d.ne hW) zero_ne_one r r).trans
    (kernel_distinct_indices_orthogonal W o (pair_in_relation_after_update fL (β := 1) (constant_is_subexponential 1) (.of_forall fun _ => one_ne_zero) h_approximation_4)
      zero_ne_one r r).symm).le hloc
  dsimp at key
  rw [kernel_linear_combination_identity W o var_in_poly_filtration hW, kernel_linear_combination_identity W o fL h_approximation_4, hcd, mul_zero, add_zero] at key
  have hN := W.bound_indexed_family_kernel (o := o) hV r
  rw [NNReal.coe_natCast] at hN
  have ho : ((o : ℕ) : ℝ) ≤ R.n := by exact_mod_cast o.2.le
  have hs : √W.total_scale ^ 2 = W.total_scale := Real.sq_sqrt (nonneg_variance_bound W)
  refine key.trans ?_
  calc _ ≤ 8 * (4 * (o : ℕ) * √W.total_scale) * (r * √W.total_scale) + 4 * (4 * (o : ℕ) * √W.total_scale) ^ 2 := by
        gcongr
    _ = (32 * (o : ℕ) * r + 64 * ((o : ℕ) : ℝ) ^ 2) * W.total_scale := by
        linear_combination (32 * ((o : ℕ) : ℝ) * r + 64 * ((o : ℕ) : ℝ) ^ 2) * hs
    _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) (nonneg_variance_bound W)

theorem uniform_dist_bound_implies_pointwise (h_intro_var_8 : 𝔭.base_change_data R) (hc : W.range_isometry_property 𝔭 𝔖) (hX : R.equidistribution_bound_probabilistic_independence_bounds X growth_rate_param)
    (hL : R.equidistribution_bound_probabilistic_independence_bounds L low_level_map_evaluation_maps_and_complement_decomposition_3) (hX' : growth_rate_param ∈ 𝔖) (hL' : low_level_map_evaluation_maps_and_complement_decomposition_3 ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v}
    (boolean_component_weight : R.sequence_growth_bounds v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.equidistribution_bound_probabilistic_independence_bounds V v → R.joint_independence V ![X, L, Y] →
      dist (W.ν 𝔭 (W.make_X_from_offset o t X ⊞ W.make_X_from_offset o t V)) (W.ν 𝔭 (W.make_X_from_offset o t L ⊞ W.make_X_from_offset o t V)) ≤ e) :
    dist (W.ν 𝔭 (W.make_X_from_offset o t X)) (W.ν 𝔭 (W.make_X_from_offset o t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.distance_bound_via_approximation h_intro_var_8 _ _ e (t * √W.total_scale) fun m => ?_
  obtain ⟨V, hV, hi, h_trans_basis⟩ := exists_indep_family_sum_elim l (w := fun _ : Fin m => v) fun _ => boolean_component_weight
  have variable_in_iterated_poly_has_degree_one : R.indexed_family_independence (Sum.elim (fun _ : Unit => X) V) _ := h_trans_basis (fun _ _ x => x 0) _ hX
  have supported_by_K_only : R.indexed_family_independence (Sum.elim (fun _ : Unit => L) V) _ := h_trans_basis (fun _ _ x => x 1) _ hL
  have var_in_poly_filtration := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise variable_in_iterated_poly_has_degree_one
  have fL := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise supported_by_K_only
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, single_label_weight o t (.inl ()), single_label_weight o t (.inl ()),
    fun k => single_label_weight o t (.inr k), fun k => single_label_weight o t (.inr k), var_in_poly_filtration, fL,
    hc _ _ variable_in_iterated_poly_has_degree_one (by rintro (_ | _) <;> assumption), hc _ _ supported_by_K_only (by rintro (_ | _) <;> assumption),
    kernel_single_index_eval W o var_in_poly_filtration t _, kernel_single_index_eval W o fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_,
    fun k => ?_⟩
  · simp only [kernel_single_index_eval W o var_in_poly_filtration, kernel_single_index_eval W o fL]
    rfl
  · rw [kernel_single_index_eval W o var_in_poly_filtration]
    exact W.bound_indexed_family_kernel (hV.sum_satisfies k) t
  · simp only [kernel_single_index_eval W o var_in_poly_filtration]
    exact kernel_distinct_indices_orthogonal W o var_in_poly_filtration (Sum.inr_injective.ne hk) t t
  · simp only [W.kernel_additive var_in_poly_filtration, W.kernel_additive fL, kernel_single_index_eval W o var_in_poly_filtration, kernel_single_index_eval W o fL]
    exact h (V k) (hV.sum_satisfies k) (indep_of_indep_fun (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

theorem sequence_in_set_kernel_distance_bounds {z : ℕ → ℝ} (h : flat_sequence R 𝔖 z) : z ∈ 𝔖 := by
  simpa using h 0

theorem construct_z_sequence {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta i)
    (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P) {z} (hz : flat_sequence R 𝔖 z) (hs : R.sequence_growth_bounds z) (r : ℕ) :
    W.step_condition (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * enumerate_inl_index R i := by
  refine ⟨fun α _ => ⟨hz _, add_multiple_of hs _⟩, fun α hα => ?_⟩
  have e : ∀ i, 1 ≤ R.J i → Real.exp (z i + (r + 1 - α : ℕ) * enumerate_inl_index R i) =
      2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * enumerate_inl_index R i) := fun i left_kernel_of_one_minus_eps => by
    rw [← exp_of_identity left_kernel_of_one_minus_eps, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) ?_, ?_⟩
  · filter_upwards [tendsto_R_J_atTop.eventually_ge_atTop 1] with i left_kernel_of_one_minus_eps
    exact (e i left_kernel_of_one_minus_eps).ge
  · filter_upwards [hP, tendsto_R_J_atTop.eventually_ge_atTop 1] with i hPi left_kernel_of_one_minus_eps
    have hm : ((transcendental_witness.fin P).summand_weight i : ℝ) = P i := by simp [transcendental_witness.summand_weight]
    have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.shifted_submodule_membership hPi left_kernel_of_one_minus_eps).2.2.2
    rw [e i left_kernel_of_one_minus_eps, hm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hJ2 : R.J i ≤ R.J i ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hle (zero_le_one.trans left_kernel_of_one_minus_eps),
      mul_le_mul_of_nonneg_right hJ2 (Nat.cast_nonneg (α := ℝ) (R.P₀ i))]

theorem exp_lower_bound_indexed_family_kernel (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * enumerate_inl_index R i) := by
  filter_upwards [tendsto_R_J_atTop.eventually_ge_atTop 1] with i left_kernel_of_one_minus_eps
  have h2 : 2 * R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i := by
    nlinarith [mul_le_mul_of_nonneg_left (P0_lower_bound left_kernel_of_one_minus_eps) (sq_nonneg (R.J i))]
  rw [Real.exp_add, Real.exp_nat_mul, exp_of_identity left_kernel_of_one_minus_eps, mul_comm (Real.exp _)]
  gcongr
  exact h2.trans (le_self_pow₀ (two_J_sq_P0_lower_bound left_kernel_of_one_minus_eps) (by omega))

theorem multiset_construction_from_pair {P : ℕ → ℕ} {x} {X₂ : indexed_integer_family_abbrev} (h : R.equidistribution_bound_probabilistic_independence_bounds X x)
    (h₂ : R.equidistribution_bound_probabilistic_independence_bounds X₂ x) (hc : R.SubmoduleRelation (fun i => P i ^ r) X X₂) :
    inductive_hypothesis_data_inductive_step_and_zeta_orthogonality R (.fin P) r (fun α i => x i + (r + 1 - α : ℕ) * enumerate_inl_index R i) X X₂
      (ratio_in_torus (fun i => P i ^ r) X X₂) x x 1 := by
  refine ⟨h, h₂, locality_of_difference_construction _ (h.1 ()) (h₂.1 ()), constant_is_subexponential 1, .of_forall fun _ => one_ne_zero,
    ?_, difference_norm_bound _ h h₂ ?_, ?_⟩
  · rw [one_smul]
    convert shift_relation_preservation hc using 3
    funext i
    simp [transcendental_witness.summand_weight]
  · filter_upwards [exp_lower_bound_indexed_family_kernel (R := R) x (k := r + 1 - r) (by omega),
      tendsto_R_J_atTop.eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
    rw [le_div_iff₀ (by linarith)]
    linarith
  · filter_upwards [exp_lower_bound_indexed_family_kernel (R := R) x (k := r + 1 - 0) (by omega),
      tendsto_R_J_atTop.eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
    have := mul_pos (show 0 < R.J i by linarith) (Real.exp_pos (x i))
    simp only [Pi.one_apply, Int.cast_one, abs_one, mul_one]
    linarith

theorem dist_squared_bound_from_pair {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta i)
    (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P) {x} (hx : flat_sequence R 𝔖 x) {X₂ : indexed_integer_family_abbrev} (h : R.equidistribution_bound_probabilistic_independence_bounds X x)
    (h₂ : R.equidistribution_bound_probabilistic_independence_bounds X₂ x) (r : ℕ) (hc : R.SubmoduleRelation (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.make_X_from_offset o r X)) (W.ν (.fin P) (W.make_X_from_offset o r X₂)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.total_scale := by
  have hl := construct_z_sequence W hP hg hx (h.2.1 ()) r
  have d := multiset_construction_from_pair (P := P) (r := r) h h₂ hc
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.total_scale := mul_nonneg (by positivity) (nonneg_variance_bound W)
  obtain ⟨norm_nonneg_z, h_bounded_dependence_4⟩ := hl.1 0 r.zero_le
  refine (Real.le_sqrt dist_nonneg h0).1 <| uniform_dist_bound_implies_pointwise W o (fin_seq_membership hP) hg.1 h h₂
    (sequence_in_set_kernel_distance_bounds hx) (sequence_in_set_kernel_distance_bounds hx) d.loc_y h_bounded_dependence_4 norm_nonneg_z r fun V hV hi => Real.le_sqrt_of_sq_le ?_
  have base_exp_two_b_pow_b : R.indexed_family_independence ![V, X] _ := joint_convergence_of_independent hV d.unit_avoidance_subset hi 0 h
  have height_bind_le : compatible_family_truncated_gauge_approximation R ![V + (1 : integer_sequences) • X, V] :=
    pair_in_relation_after_update (.locally_orthogonal_of_pointwise (pair_relation_symmetric base_exp_two_b_pow_b)) d.exp d.ne (d.inductive_hyp_preserves_membership hV hi).1
  rw [one_smul] at height_bind_le
  have clean := hg.2.1 _ _ base_exp_two_b_pow_b (Fin.forall_fin_two.2 ⟨norm_nonneg_z, sequence_in_set_kernel_distance_bounds hx⟩)
    (d.tower_one_lower_bound.mono fun i hi => by simpa using hi)
  refine dist_squared_upper_bound W o d (fin_seq_membership hP) hg.1 hl hV hi ?_
  rw [one_smul]
  exact clean _ (W.in_range_K (o := o) height_bind_le r 0) _ (W.in_range_K (o := o) height_bind_le r 1)
end entropy_decomposition_determinant.measure_minkowski_constructions.kernel_distance_bounds

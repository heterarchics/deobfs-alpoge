module

public import Proofs.weight_approximation_bounds
import Proofs.zeta_kernel_orthogonality

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open ultrafilter_growth_data inductive_step_and_zeta_orthogonality

private theorem nonneg_measure_minkowski_constructions_2 (n r : ℕ) : 0 ≤ sqrt_expression_nr n r := Real.sqrt_nonneg _

private theorem squared_identity_measure_minkowski_constructions_2 (n : ℕ) {r : ℕ} (hr : 0 < r) : (sqrt_expression_nr n r * r) ^ 2 = 32 * n * r + 64 * n ^ 2 := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_pow, sqrt_expression_nr, Real.sq_sqrt (by positivity)]
  field_simp

private theorem le_measure_minkowski_constructions_2 (n r : ℕ) : sqrt_expression_nr n r ≤ scaled_sqrt_expression n r := by
  have h0 := nonneg_measure_minkowski_constructions_2 n r
  have h : sqrt_expression_nr n r ≤ √(8 * sqrt_expression_nr n r + 4 * sqrt_expression_nr n r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [scaled_sqrt_expression]
  linarith

namespace cone_framework
variable {R : ultrafilter_growth_data} (W : cone_framework R)

private theorem smul_power_in_submonoid_closure_nonneg : 0 ≤ W.total_scale := mul_nonneg R.n.cast_nonneg W.kappa_pos.le

theorem stein_distance_bound {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖) {r z} (hl : W.chain_condition_indexed_family_kernel 𝔭 𝔖 r z) {X L Y V : indexed_integer_family_abbrev}
    {growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_2} (hX : R.distribution_approximation X growth_rate_param) (hL : R.distribution_approximation L low_level_map_evaluation_maps_and_complement_decomposition_2) (hX' : growth_rate_param ∈ 𝔖) (hL' : low_level_map_evaluation_maps_and_complement_decomposition_2 ∈ 𝔖) (hY : ∀ i, Loc (Y i))
    {β : integer_sequences} (hβ : R.subexponential_growth_ultrafilter_limit_independence β) (beta_ne_zero : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (h_measure_bound_3 : R.disagreement_measure_negligible L (β • X + (𝔭.summand_weight ^ r) • Y)) (hb : R.equiv_structure Y fun i => Real.exp (z r i) / R.J i)
    (h_det_norm_lower_bound : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (growth_rate_param i) ≤ Real.exp (z 0 i))
    (hV : R.distribution_approximation V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y i ω)) well_typed_assignment) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.total_scale + 8 * r * W.to_lex_ordering 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have d : inductive_step_data_inductive_step_and_zeta_orthogonality R 𝔭 r z X L Y growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_2 β := ⟨hX, hL, hY, hβ, beta_ne_zero, h_measure_bound_3, hb, h_det_norm_lower_bound⟩
  have hi' : R.joint_independence V ![X, L, Y] := indep_fun_implies (hV.1 ()) d.implies_loc fun i => by
    convert (hi i).comp (ψ := fun c : ℤ × ℤ × ℤ => ![c.1, c.2.1, c.2.2]) measurable_id Measurable.of_discrete using 1
    · rfl
    · funext ω α
      fin_cases α <;> rfl
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.total_scale + 8 * r * W.to_lex_ordering 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
    have := W.smul_power_in_submonoid_closure_nonneg
    have := W.nonneg_indexed_family_kernel h_intro_var_4 (W.ζ 1 V) (W.ζ r (V + β • X))
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (uniform_distance_bound_via_test_vectors W h_intro_var_4 hc hX hL hX' hL' hY (hV.2.1 ()) (hl.1 0 r.zero_le).1 r
    fun V' hV' hi'' => Real.le_sqrt_of_sq_le ?_)
  rw [← seminorm_independence_of_V_choice W h_intro_var_4 (X := X) (joint_independence_from_marginals hV d.implies_loc hi' 0 hX) (joint_independence_from_marginals hV' d.implies_loc hi'' 0 hX)
    (d.perturbed_V_membership_and_bound hV hi').1]
  exact d.succ_construction W h_intro_var_4 hc hl hV' hi''

def tower_data_probabilistic_independence_bounds (R : ultrafilter_growth_data) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem tower_data_probabilistic_independence_bounds.mem_2 {𝔖} {z : ℕ → ℝ} (h : tower_data_probabilistic_independence_bounds R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0

private theorem perturbation_bound_indexed_family_kernel {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P)
    {z} (hz : tower_data_probabilistic_independence_bounds R 𝔖 z) (hs : R.sequence_growth_bounds z) (r : ℕ) :
    W.chain_condition_indexed_family_kernel (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * index_split_def R i := by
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

private theorem exp_growth_bound_indexed_family_kernel (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * index_split_def R i) := by
  filter_upwards [ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i left_kernel_of_one_minus_eps
  rw [Real.exp_add, Real.exp_nat_mul, exp_log_two_J_sq_P_zero left_kernel_of_one_minus_eps, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (two_J_sq_P_zero_ge_one left_kernel_of_one_minus_eps) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ left_kernel_of_one_minus_eps two_ne_zero, P_zero_lower_bound left_kernel_of_one_minus_eps]

theorem dist_single_bound_indexed_family_kernel {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P) {z}
    (hz : tower_data_probabilistic_independence_bounds R 𝔖 z) {X X₂ : indexed_integer_family_abbrev} (h : R.distribution_approximation X z) (h₂ : R.distribution_approximation X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.sub_module_monotone_structure (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ sqrt_expression_nr R.n r * r * √W.total_scale := by
  have hl := W.perturbation_bound_indexed_family_kernel hP hg hz (h.2.1 ()) r
  set Q : ℕ → ℕ := fun i => P i ^ r
  have box_nat := scaled_difference_is_loc Q (h.1 ()) (h₂.1 ())
  have l : ∀ α i, Loc (![X, X₂, scaled_difference Q X X₂] α i) := fun α i => by
    fin_cases α
    exacts [h.1 () i, h₂.1 () i, box_nat i]
  obtain ⟨V, hV, hi⟩ := exists_independent_single_family l (hl.1 0 r.zero_le).2
  have h_det_norm_lower_bound : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z i) ≤ Real.exp (z i + (r + 1 - 0 : ℕ) * index_split_def R i) := by
    filter_upwards [exp_growth_bound_indexed_family_kernel (R := R) z (k := r + 1 - 0) (by omega), entropy_asymptotic_bounds.J_eventually_positive] with i hi left_kernel_of_one_minus_eps
    linarith [mul_pos left_kernel_of_one_minus_eps (Real.exp_pos (z i))]
  have d : inductive_step_data_inductive_step_and_zeta_orthogonality R (.fin P) r (fun α i => z i + (r + 1 - α : ℕ) * index_split_def R i) X X₂ (scaled_difference Q X X₂) z z 1 := by
    refine ⟨h, h₂, box_nat, const_ultrafilter_limit_independence 1, Eventually.of_forall fun _ => one_ne_zero, ?_, scaled_difference_dominated_by_N Q h h₂ ?_, ?_⟩
    · have e : (place_type_measure_minkowski_constructions.fin P).summand_weight ^ r = card_le_pow_self Q := funext fun i => by simp [place_type_measure_minkowski_constructions.summand_weight, Q]
      rw [one_smul, e]
      exact add_scaled_difference_relation hc
    · filter_upwards [exp_growth_bound_indexed_family_kernel (R := R) z (k := r + 1 - r) (by omega), entropy_asymptotic_bounds.J_eventually_positive] with i hi left_kernel_of_one_minus_eps
      rw [le_div_iff₀ left_kernel_of_one_minus_eps]
      linarith
    · simpa using h_det_norm_lower_bound
  have reduction_coordinate_height_dichotomy := W.stein_distance_bound (finite_partition_membership hP) hg.1 hl h h₂ hz.mem_2 hz.mem_2 box_nat d.exp d.ne d.form d.below d.lam_ge_100 hV fun i =>
    (hi i).comp (ψ := fun x : Fin 3 → ℤ => (x 0, x 1, x 2)) measurable_id Measurable.of_discrete
  have hi' : R.joint_independence V ![X, X₂, scaled_difference Q X X₂] := indep_fun_implies (hV.1 ()) l hi
  have base_exp_two_b_pow_b : R.indexed_family_independence ![V, X] _ := joint_independence_from_marginals hV l hi' 0 h
  have flat_case_split : good_tuple_structure_truncated_gauge_approximation R ![V + (1 : integer_sequences) • X, V] :=
    relation_preserved_under_beta_perturbation (.is_good_family_intro (pair_independence_symmetry base_exp_two_b_pow_b)) d.exp d.ne (d.perturbed_V_membership_and_bound hV hi').1
  rw [one_smul] at flat_case_split reduction_coordinate_height_dichotomy
  have clean : W.sieve_construction_estimates (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ base_exp_two_b_pow_b (Fin.forall_fin_two.2 ⟨(hl.1 0 r.zero_le).1, hz.mem_2⟩) h_det_norm_lower_bound
  have hcd : W.to_lex_ordering (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := clean _ (zeta_in_range_of_kernel W flat_case_split r 0) _ (zeta_in_range_of_kernel W flat_case_split 1 1)
  rw [hcd, mul_zero, add_zero, ← squared_identity_measure_minkowski_constructions_2 R.n hr, ← Real.sq_sqrt W.smul_power_in_submonoid_closure_nonneg, ← mul_pow] at reduction_coordinate_height_dichotomy
  exact (pow_le_pow_iff_left₀ dist_nonneg
    (mul_nonneg (mul_nonneg (nonneg_measure_minkowski_constructions_2 _ _) r.cast_nonneg) (Real.sqrt_nonneg _)) two_ne_zero).1 reduction_coordinate_height_dichotomy

private theorem dist_sum_one_side_bound {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P) {x y}
    (hx : tower_data_probabilistic_independence_bounds R 𝔖 x) (hy : tower_data_probabilistic_independence_bounds R 𝔖 y) {X X' Y : indexed_integer_family_abbrev} (h : R.indexed_family_independence ![X, Y] ![x, y])
    (h' : R.indexed_family_independence ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.sub_module_monotone_structure (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * sqrt_expression_nr R.n r + 4 * sqrt_expression_nr R.n r ^ 2) * r * √W.total_scale := by
  have flat_case_split := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro h
  have p : inner_product_form (W.ζ r X) (W.ζ r Y) = 0 := zeta_orthogonality_distinct_indices W flat_case_split zero_ne_one r r
  have p' : inner_product_form (W.ζ r X') (W.ζ r Y) = 0 := zeta_orthogonality_distinct_indices W (.is_good_family_intro h') zero_ne_one r r
  have hcd : W.to_lex_ordering (.fin P) (W.ζ r Y) (W.ζ r X) = 0 :=
    hg.1 _ _ h (Fin.forall_fin_two.2 ⟨hx.mem_2, hy.mem_2⟩) _ (zeta_in_range_of_kernel W flat_case_split r 0) _ (zeta_in_range_of_kernel W flat_case_split r 1)
  have h4 := distance_bound_shifted_pair W (finite_partition_membership hP) (p.trans p'.symm).le (W.dist_single_bound_indexed_family_kernel hP hg hx (h.implies_pointwise 0) (h'.implies_pointwise 0) hr hc)
  rw [hcd, show norm_from_origin (W.ζ r Y) = _ from W.zeta_norm_formula (h.implies_pointwise 1) r, NNReal.coe_natCast] at h4
  have h0 := nonneg_measure_minkowski_constructions_2 R.n r
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h4.trans_eq ?_)
  rw [mul_assoc √_, mul_pow √_, Real.sq_sqrt (by positivity)]
  ring

private theorem dist_sum_both_sides_bound {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P) {x y}
    (hx : tower_data_probabilistic_independence_bounds R 𝔖 x) (hy : tower_data_probabilistic_independence_bounds R 𝔖 y) {X Y X₂ Y₂ : indexed_integer_family_abbrev} (h : R.indexed_family_independence ![X, Y] ![x, y])
    (h₂ : R.indexed_family_independence ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.sub_module_monotone_structure (fun i => P i ^ r) X X₂)
    (hY : R.sub_module_monotone_structure (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ scaled_sqrt_expression R.n r * r * √W.total_scale := by
  obtain ⟨X₃, c₁, c₂, e₁, e₂⟩ := coupled_approximation_existence h h₂ _ (eventually_pow_le_exp_bound hP (h.2.1 0) r) hX
  have s₁ := W.dist_sum_one_side_bound hP hg hx hy h c₁ hr e₁
  have s₂ := W.dist_sum_one_side_bound hP hg hy hx (pair_independence_symmetry c₁) (pair_independence_symmetry c₂) hr hY
  have s₃ := W.dist_sum_one_side_bound hP hg hx hy c₂ h₂ hr e₂
  rw [normed_lattice_class.add2_comm (W.ζ r Y), normed_lattice_class.add2_comm (W.ζ r Y₂)] at s₂
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three s₁ s₂ s₃).trans_eq ?_)
  rw [scaled_sqrt_expression]
  ring

theorem dist_fintype_sum_bound {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, tower_data_probabilistic_independence_bounds R 𝔖 (z α) ∧ 0 < R.S_bound (z α))
    {Z Z₂ : σ → indexed_integer_family_abbrev} (h : R.indexed_family_independence Z z) (h₂ : R.indexed_family_independence Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.sub_module_monotone_structure (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ scaled_sqrt_expression R.n r * r * √W.total_scale := by
  have scale : ∀ {Z : σ → indexed_integer_family_abbrev}, good_tuple_structure_truncated_gauge_approximation R Z →
      (r : ℝ≥0) • W.K Z (fun p => top R.n 1 p.2) = W.K Z fun p => top R.n r p.2 := fun morphism_evaluation_at_points => by
    rw [← W.K_smul morphism_evaluation_at_points]
    exact congrArg (W.K _) (funext fun p => by simp [top])
  have flat_case_split := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro h
  have is_good_family := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro h₂
  rw [scale flat_case_split, scale is_good_family]
  have hcases : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2 := by omega
  rcases hcases with hk | hk | hk
  · have := Fintype.card_eq_zero_iff.1 hk
    rw [Subsingleton.elim Z₂ Z, dist_self]
    exact mul_nonneg (mul_nonneg ((nonneg_measure_minkowski_constructions_2 _ _).trans (le_measure_minkowski_constructions_2 _ _)) r.cast_nonneg) (Real.sqrt_nonneg _)
  · let e : Unit ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    rw [← W.K_equiv_invariant flat_case_split e, ← W.K_equiv_invariant is_good_family e]
    refine (W.dist_single_bound_indexed_family_kernel hP hg (hz (e ())).1 (h.implies_pointwise _) (h₂.implies_pointwise _) hr (hc _)).trans ?_
    gcongr
    exact le_measure_minkowski_constructions_2 _ _
  · let e : Fin 2 ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    have pair : ∀ {β : Type} (f : σ → β), f ∘ e = ![f (e 0), f (e 1)] := fun f =>
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have c : R.indexed_family_independence (Z ∘ e) (z ∘ e) := h.comp e.toEmbedding
    have c₂ : R.indexed_family_independence (Z₂ ∘ e) (z ∘ e) := h₂.comp e.toEmbedding
    rw [← W.K_equiv_invariant flat_case_split e, ← W.K_equiv_invariant is_good_family e]
    rw [pair, pair] at c c₂
    rw [pair, pair, kernel_pair_zeta_supremum W (.is_good_family_intro c), kernel_pair_zeta_supremum W (.is_good_family_intro c₂)]
    exact W.dist_sum_both_sides_bound hP hg (hz _).1 (hz _).1 c c₂ hr (hc _) (hc _)
end cone_framework
theorem error_tends_to_zero (n : ℕ) : Tendsto (scaled_sqrt_expression n) atTop (𝓝 0) := by
  have inner : Tendsto (fun r : ℕ => (32 * n / r + 64 * n ^ 2 / r ^ 2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (32 * n : ℝ)).add
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have h : Tendsto (sqrt_expression_nr n) atTop (𝓝 0) := by
    unfold sqrt_expression_nr
    simpa using inner.sqrt
  unfold scaled_sqrt_expression
  simpa using ((h.const_mul 8).add ((h.pow 2).const_mul 4)).sqrt.const_mul 3

end entropy_decomposition_determinant.measure_minkowski_constructions

module

public import Proofs.cone_subtype_instance
import Proofs.tail_sum_minkowski
import Proofs.step_function_lipschitz_2
import Proofs.shear_update_norm_bounds
import Proofs.asymptotic_quadratic_bound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space shear_update_and_product_bounds
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
structure schmidt_decomposition_data {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → indexed_integer_family_abbrev) (α γ : σ)
    (w : σ × Fin R.n → ℝ≥0) (k : ℕ) (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → ideal_saturation_main_theorems
  weight_at_most_one : ∀ v, N v = 0 → g v = 1
  disagreement_negligible : ∀ v δ, R.disagreement_measure_negligible (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : integer_sequences) • Z γ) δ)
  epsilon_M : ℕ → S.A.M.F
  rep : S.structure_lt_m epsilon_M (S.is_rat_trunc a (S.K Z w)).1
  ht : S.ht epsilon_M ≤ S.D (S.K Z w)
  E : ℕ → matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family S.A k
  parameterized_level_map : ∀ i v, (E i).parameterized_level_map v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • epsilon_M i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3 : ∀ i, (E i).H = H

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem nonvanishing_shift_exists (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) :
    ∃ g : ideal_saturation_main_theorems, (u = 0 → g = 1) ∧
      ∀ δ, R.disagreement_measure_negligible (g • Z δ) (Function.update Z α (Z α + (fun _ => u : integer_sequences) • Z γ) δ) := by
  have hb : ∃ C : ℝ, R.morphism_structure (fun i ω => u * Z γ i ω) fun i => C * Real.exp (z α i) / R.J i := by
    refine ⟨|(u : ℝ)|, ultrafilter_growth_data.negligible_vs_inverse_J.mono' (one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies γ).congr_ae_exp
      (.of_forall fun _ => measureReal_nonneg) ?_⟩
    filter_upwards [hz, R.hU (R.left_kernel_of_one_minus_eps.eventually_gt_atTop 0)] with i hi left_kernel_of_one_minus_eps
    refine measureReal_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq, Int.cast_mul, abs_mul] at hω
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ hω) (abs_nonneg (u : ℝ))
    rw [le_div_iff₀ left_kernel_of_one_minus_eps, mul_assoc]
    gcongr
    rwa [← Real.exp_log left_kernel_of_one_minus_eps, ← Real.exp_add, Real.exp_le_exp]
  obtain ⟨indexed_family_indep, joint_condition_transfer⟩ := ultrafilter_growth_data.update_preserves_independence_ultrafilter_limit_independence_3 one_point_weighted_sum_probabilistic_independence_bounds α (fun _ x => u * x γ)
    (fun _ x y h => congrArg (u * ·) (h γ kernel_nonzero.symm)) hb
  obtain ⟨g, hg⟩ := ultrafilter_growth_data.exists_smul_equiv one_point_weighted_sum_probabilistic_independence_bounds.1 indexed_family_indep.1 joint_condition_transfer
  refine ⟨if u = 0 then 1 else g, fun h => if_pos h, fun δ => ?_⟩
  split_ifs with h
  · subst h
    convert ultrafilter_growth_data.disagreement_measure_negligible.identity_2 (Z δ) using 2 <;> funext i ω <;> by_cases hδ : δ = α <;> simp [hδ]
  · exact hg δ
theorem nonempty_schmidt_data (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w)
    (hN : Function.Injective N) (a) : Nonempty (S.schmidt_decomposition_data Z α γ w k N a) := by
  choose g weight_at_most_one disagreement_negligible using fun v => nonvanishing_shift_exists one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero hz (N v)
  let H := Finset.univ.sup fun v => matrix_max_abs_entry (negated_fin_embedding (N v))
  obtain ⟨y, rep, least⟩ := S.D_achieved_by_witness (S.K Z w)
  obtain ⟨epsilon_M, aeval_support_subset_expansion, le, -, scaled_ker_projection⟩ := rep.is_rat_trunc a
  exact ⟨{ g, weight_at_most_one, disagreement_negligible, epsilon_M, rep := aeval_support_subset_expansion, ht := le.trans_eq least
           E := fun i =>
             { g := fun v => matrix_map_int_to_ring ℚ (negated_fin_embedding (N v))
               det := fun v => by simp [matrix_map_int_to_ring, Matrix.det_fin_two]
               reduced_matrix_construction := fun v v' boolean_component_weight e => boolean_component_weight (hN (by simp [matrix_map_int_to_ring] at e; exact_mod_cast e.symm))
               z := fun v => g v i • epsilon_M i
               R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
               int := fun v => asymptotic_bounds_and_scaling.group_action_preserves_bounded (scaled_ker_projection i) _
               parameterized_level_map := fun v => negated_fin_embedding (N v)
               cast := fun _ => rfl
               one := fun _ => by simp [Matrix.det_fin_two]
               fin := fun v => (aeval_support_subset_expansion.1.fin i).map_submodule_by_linear _
               H
               bound := fun v => Finset.le_sup (f := fun v => matrix_max_abs_entry (negated_fin_embedding (N v)))
                 (Finset.mem_univ v) }
           parameterized_level_map := fun _ _ => rfl, z := fun _ _ => rfl, range := fun _ _ => rfl
           H, H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3 := fun _ => rfl }⟩
namespace schmidt_decomposition_data
variable {S} (F : S.schmidt_decomposition_data Z α γ w k N a)

private theorem section_z_component_membership (v : Fin k) :
    S.structure_lt_m (fun i => (F.E i).z v) (F.g v • S.is_rat_trunc a (S.K Z w)).1 := by
  have e : (fun i => (F.E i).z v) = fun i => F.g v i • F.epsilon_M i := funext fun i => F.z i v
  rw [e]
  exact (F.rep.map_submodule_by_linear (F.g v)).1
private theorem select_by_onepoint : admissible_sequence_structure S F.E N F.H (k * (2 * a + 1)) where
  parameterized_level_map := F.parameterized_level_map
  adm v := (F.section_z_component_membership v).1
  range := by
    filter_upwards [shear_update_and_product_bounds.val_le_p_mul_val S (2 * a)] with i hi
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, F.range, Fin.sum_const, smul_eq_mul]
    push_cast at hi ⊢
    nlinarith [hi, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3 := F.H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3
private theorem section_target_membership (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) {E} (hE : R.zmod_equidistribution_main Z E) (v : Fin k) :
    S.approximable_by_witness (F.g v • S.K Z w) (update_single_index_shear_update_and_product_bounds S E α γ w (N v)) := by
  rw [S.entropy_scalar_mul_commutes Z (F.g v) w fun δ => ⟨_, one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies δ⟩]
  exact S.K_operator_matches_zeta (fun δ => ⟨_, (one_point_weighted_sum_probabilistic_independence_bounds.smul (F.g v)).sum_satisfies δ⟩)
    ((update_preserves_relation_shear_update_and_product_bounds_3 hE kernel_nonzero (N v)).exchangeability_eq_in_distribution fun δ => (F.disagreement_negligible v δ).symm) w
private theorem sum_tendsto_scaled_by_lambda {f : Fin k → ℕ × Nat.Primes → ℝ} {c : ℝ}
    (h : ∀ v, Tendsto (fun p => f v p / S.lam p.1) R.density_zero_filter_primes (𝓝 c)) :
    Tendsto (fun p => (∑ v, f v p) / S.lam p.1) R.density_zero_filter_primes (𝓝 (k * c)) := by
  simpa only [Finset.sum_div, Fin.sum_const, nsmul_eq_mul] using
    tendsto_finset_sum Finset.univ fun v _ => h v
private theorem distance_sum_tendsto_limit (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) {E} (hE : R.zmod_equidistribution_main Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.field_map p.2 ((F.E p.1).z v)) (update_single_index_shear_update_and_product_bounds S E α γ w (N v) p)) /
      S.lam p.1) R.density_zero_filter_primes (𝓝 (k * dist (S.K Z w) (S.is_rat_trunc a (S.K Z w)))) := by
  refine sum_tendsto_scaled_by_lambda fun v => ?_
  rw [dist_comm, ← cone_framework.smul_preserves_dist S.choose_bounded_ideal_data (F.g v)]
  exact (S.implies_witness_weighted_valuation (F.section_z_component_membership v)).lift_distance_convergence (F.section_target_membership one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero hE v)
private theorem sum_tendsto_limit : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, normed_smul_metric_space.p_adic_norm_formula (S.A.field_map p.2 ((F.E p.1).z v))) / S.lam p.1) R.density_zero_filter_primes
      (𝓝 (k * p_adic_norm_formula (S.is_rat_trunc a (S.K Z w)))) := by
  refine sum_tendsto_scaled_by_lambda fun v => ?_
  have e := cone_framework.smul_preserves_dist S.choose_bounded_ideal_data (F.g v) (S.is_rat_trunc a (S.K Z w)) 0
  rw [cone_framework.smul_zero_eq_zero_indexed_family_kernel_3] at e
  simpa only [e] using (S.implies_witness_weighted_valuation (F.section_z_component_membership v)).tendsto_norm_smul_seq
end schmidt_decomposition_data

theorem main_diophantine_approximation_result_witness_weighted_valuation (hn : 0 < R.n) (F : S.schmidt_decomposition_data Z α γ w k N a)
    (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : integer_sequences) (h₁ : R.subexponential_growth_ultrafilter_limit_independence s₁)
    (h₂ : R.subexponential_growth_ultrafilter_limit_independence s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ low_level_map_evaluation_maps_and_complement_decomposition_3, R.equidistribution_bound_probabilistic_independence_bounds (s₂ • Z α + s₁ • Z γ) low_level_map_evaluation_maps_and_complement_decomposition_3) :
    let z₀ := S.K Z w
    let drop_prefix_x := dist z₀ (S.is_rat_trunc a z₀)
    let m := lift_sum_formula R.n S.κ (fun j => w (α, j)) - lift_sum_formula R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.structure_lt_m y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).box_sum_over_finite_set (imag_det_def (s₁ i, s₂ i)) ∧
        matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (F.E i).is_real_vector) ∧
      k * p_adic_norm_formula z₀ ^ 2 - m - k * drop_prefix_x * p_adic_norm_formula z₀ ≤ p_adic_norm_formula x * p_adic_norm_formula z₀ ∧ p_adic_norm_formula x ≤ k * p_adic_norm_formula z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤
        drop_prefix_x + √(2 * m / k) := by
  intro z₀ drop_prefix_x m
  have unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 := hs.mono fun _ hi => hi.1
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.v_mod_p_reduction one_point_weighted_sum_probabilistic_independence_bounds.1 one_point_weighted_sum_probabilistic_independence_bounds.rel_implies_rel
  have h_k_exists_3 := hE.apply_equiv_x kernel_nonzero (χ := s₁) h₂ unit
  have sizes : ∀ δ, ∃ h_distribution_approximation, R.equidistribution_bound_probabilistic_independence_bounds (Function.update Z α (s₂ • Z α + s₁ • Z γ) δ) h_distribution_approximation :=
    fun δ => by by_cases hδ : δ = α <;> simp [hδ, hL, Exists.intro _ (one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies δ)]
  have hzs := S.K_operator_matches_zeta sizes h_k_exists_3 w
  have eq_norm_x : p_adic_norm_formula (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = p_adic_norm_formula z₀ := by
    refine tendsto_nhds_unique hzs.tendsto_norm_smul_seq
      ((S.K_operator_matches_zeta (fun δ => ⟨_, one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies δ⟩) hE w).tendsto_norm_smul_seq.congr' ?_)
    filter_upwards [S.property_row_ops_weighted_comb, hE.1, h_k_exists_3.1] with p zeta equiv_extension_preserves_injectivity point
    rw [evaluation_norm_equality zeta equiv_extension_preserves_injectivity point w]
  obtain ⟨x, y, rep, joint_condition_transfer⟩ := F.select_by_onepoint.endo_factors_through_coeff h₁ h₂ hs
  have red := F.select_by_onepoint.truncated_composition_in_kernel hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep
    (joint_condition_transfer.mono fun _ hi => hi.1)
  have round_gamma_bounds := shear_update_and_product_bounds.divisibility_lift_existence hk red hzs ((lipschitz_bound_for_combined S hN _ _ s₁ s₂).mono fun _ hp => hp.1)
    (F.distance_sum_tendsto_limit one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero hE)
    (((ultraproduct_tendsto S _).sub (ultraproduct_tendsto S _)).congr fun p => (sub_div _ _ _).symm)
    (supremum_squared_upper_bound S w hE kernel_nonzero hN h₂ unit) (quadratic_form_inequality_shear_update_and_product_bounds S w hn hE kernel_nonzero hN hw h₂ unit)
  rw [eq_norm_x] at round_gamma_bounds
  refine ⟨x, y, rep, joint_condition_transfer, round_gamma_bounds.1.trans ((le_abs_self _).trans
    ((normed_lattice_class.inner_le_norm_mul_norm_normed_cone_structure_3 x _).trans_eq (by rw [eq_norm_x]))), ?_, round_gamma_bounds.2⟩
  refine (le_of_tendsto_of_tendsto red.tendsto_norm_smul_seq F.sum_tendsto_limit
    ((lipschitz_bound_for_combined S hN _ 0 s₁ s₂).mono fun p hp =>
      div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (S.truncation_op_monotone a _) (Nat.cast_nonneg k))
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions

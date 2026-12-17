module

public import Proofs.cone_subtype_instance
import Proofs.tail_sum_weight
import Proofs.evaluation_lipschitz_scaling
import Proofs.shear_update_product_bounds
import Proofs.asymptotic_shear_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space shear_update_and_product_bounds
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
structure siegel_lemma_data_witness_weighted_valuation {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → indexed_integer_family_abbrev) (α γ : σ) (w : σ × Fin R.n → ℝ≥0) (k : ℕ)
    (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → ideal_saturation_main_theorems
  weight_at_most_one : ∀ v, N v = 0 → g v = 1
  disagreement_negligible : ∀ v δ, R.disagreement_measure_negligible (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : integer_sequences) • Z γ) δ)
  shifted_argument : ℕ → S.A.M.F
  rep : S.homogeneous_eval_membership_relation shifted_argument (S.truncate_step a (S.K Z w)).1
  ht : S.ht shifted_argument ≤ S.D (S.K Z w)
  E : ℕ → adelic_structure.bounded_matrix_family S.A k
  degree_shifted_map : ∀ i v, (E i).degree_shifted_map v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • shifted_argument i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  H_eq_via_subtype : ∀ i, (E i).H = H

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
  {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem exists_subset_norm_bound (morphism_evaluation_at_points : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) : ∃ g : ideal_saturation_main_theorems, (u = 0 → g = 1) ∧
      ∀ δ, R.disagreement_measure_negligible (g • Z δ) (Function.update Z α (Z α + (fun _ => u : integer_sequences) • Z γ) δ) := by
  by_cases hu : u = 0
  · refine ⟨1, fun _ => rfl, fun δ => ?_⟩
    have T_r_determine_point : Z α + (fun _ => u : integer_sequences) • Z γ = Z α := by
      funext i ω
      simp [hu]
    rw [T_r_determine_point, Function.update_eq_self, one_smul]
    exact .Le_refl _
  · have small : R.equiv_structure (fun i ω => u * Z γ i ω) fun i => |(u : ℝ)| * Real.exp (z α i) / R.J i := by
      refine (morphism_evaluation_at_points.implies_pointwise γ).fin_le_prefix.mono' (.of_forall fun _ => measureReal_nonneg) ?_
      filter_upwards [hz, ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
      refine measureReal_mono fun ω (hω : _ < _) => lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_
      · rwa [le_div_iff₀ left_kernel_of_one_minus_eps, ← Real.exp_log left_kernel_of_one_minus_eps, ← Real.exp_add, Real.exp_le_exp]
      · rwa [Int.cast_mul, abs_mul, mul_div_assoc, mul_lt_mul_iff_right₀ (abs_pos.2 (Int.cast_ne_zero.2 hu))] at hω
    obtain ⟨indexed_family_indep, law⟩ := ultrafilter_growth_data.update_preserves_independence_ultrafilter_limit_independence_2 morphism_evaluation_at_points α (fun _ x => u * x γ)
      (fun _ _ _ h => congrArg (u * ·) (h γ kernel_nonzero.symm)) ⟨_, small⟩
    obtain ⟨g, hg⟩ := ultrafilter_growth_data.equal_in_law_implies_scalar_witness morphism_evaluation_at_points.1 indexed_family_indep.1 law
    exact ⟨g, fun h => absurd h hu, hg⟩

theorem siegel_lemma_nonempty (morphism_evaluation_at_points : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w) (hN : Function.Injective N) (a) :
    Nonempty (S.siegel_lemma_data_witness_weighted_valuation Z α γ w k N a) := by
  choose g weight_at_most_one disagreement_negligible using fun v => exists_subset_norm_bound morphism_evaluation_at_points kernel_nonzero hz (N v)
  obtain ⟨y, rep, least⟩ := S.depth_achieved_by_height (S.K Z w)
  obtain ⟨shifted_argument, aeval_support_subset_expansion, height, -, approximation_step_frobenius_approximation_convergence⟩ := rep.truncate_step a
  let D : ℕ → matrix_step_filtration_foundations.bounded_degree_polynomial_system S.A.M k := fun i =>
    { g := fun v => matrix_map_int_to_ring ℚ (pair_index_to_nat (N v))
      det := fun v => by simp [matrix_map_int_to_ring, Matrix.det_fin_two]
      reduced_matrix_construction := fun v v' h => by simpa [matrix_map_int_to_ring] using hN.ne h.symm
      z := fun v => g v i • shifted_argument i
      R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
      int := fun v => asymptotic_bounds_and_scaling.group_action_preserves_predicate (approximation_step_frobenius_approximation_convergence i) (g v i) }
  let E : ℕ → adelic_structure.bounded_matrix_family S.A k := fun i =>
    { D i with
      degree_shifted_map := fun v => pair_index_to_nat (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => (aeval_support_subset_expansion.1.fin i).to_mv_poly_unit (g v i)
      H := Finset.univ.sup fun v => matrix_max_abs_entry (pair_index_to_nat (N v))
      bound := fun v => Finset.le_sup (f := fun v => matrix_max_abs_entry (pair_index_to_nat (N v))) (Finset.mem_univ v) }
  exact ⟨⟨g, weight_at_most_one, disagreement_negligible, shifted_argument, aeval_support_subset_expansion, height.trans_eq least, E, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, _,
    fun _ => rfl⟩⟩

namespace siegel_lemma_data_witness_weighted_valuation
variable {S} (F : S.siegel_lemma_data_witness_weighted_valuation Z α γ w k N a)

private theorem siegel_data_rep_property (v : Fin k) : S.homogeneous_eval_membership_relation (fun i => (F.E i).z v) (F.g v • S.truncate_step a (S.K Z w)).1 := by
  simp only [F.z]
  exact (F.rep.to_mv_poly_unit (F.g v)).1

private theorem pair_from_finset : admissible_sequence_structure S F.E N F.H (k * (2 * a + 1)) where
  degree_shifted_map := F.degree_shifted_map
  adm v := (F.siegel_data_rep_property v).1
  range := (ceil_lam_upper_bound S (2 * a)).mono fun i hi => by
    simp only [matrix_step_filtration_foundations.bounded_degree_polynomial_system.total_rank_sum, F.range, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_assoc (k : ℝ)] at hi ⊢
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)
  H_eq_via_subtype := F.H_eq_via_subtype

private theorem siegel_data_range_property (morphism_evaluation_at_points : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) {E} (hE : R.zmod_equidistribution_main Z E) (v : Fin k) :
    S.GoodValuationFamily (F.g v • S.K Z w) (update_single_index_shear_update_and_product_bounds S E α γ w (N v)) := by
  rw [S.K_scalar_compatibility Z _ w fun δ => ⟨_, morphism_evaluation_at_points.implies_pointwise δ⟩]
  exact S.K_satisfies (fun δ => ⟨_, (morphism_evaluation_at_points.smul (F.g v)).implies_pointwise δ⟩)
    ((update_preserves_relation_shear_update_and_product_bounds_2 hE kernel_nonzero (N v)).exchange_pair_eq fun δ => (F.disagreement_negligible v δ).symm) w

private theorem tendsto_dist_sum_div_lambda (morphism_evaluation_at_points : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) {E} (hE : R.zmod_equidistribution_main Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.res_functorial_map p.2 ((F.E p.1).z v)) (update_single_index_shear_update_and_product_bounds S E α γ w (N v) p)) / S.lam p.1) R.density_zero_filter_primes
      (𝓝 (k * dist (S.K Z w) (S.truncate_step a (S.K Z w)))) := by
  have iterated_kernel_is_subring : ∀ v, Tendsto (fun p => dist (S.A.res_functorial_map p.2 ((F.E p.1).z v)) (update_single_index_shear_update_and_product_bounds S E α γ w (N v) p) / S.lam p.1)
      R.density_zero_filter_primes (𝓝 (dist (S.K Z w) (S.truncate_step a (S.K Z w)))) := fun v =>
    ((S.subtype_structure_instance.smul_isometry_indexed_family_kernel (F.g v) _ _).trans (dist_comm _ _)) ▸
      (homogeneous_poly_eval_approximation (F.siegel_data_rep_property v)).distance_tendsto (F.siegel_data_range_property morphism_evaluation_at_points kernel_nonzero hE v)
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => iterated_kernel_is_subring v

private theorem tendsto_sum_val_div_lambda : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, normed_smul_metric_space.norm_from_origin (S.A.res_functorial_map p.2 ((F.E p.1).z v))) / S.lam p.1) R.density_zero_filter_primes (𝓝 (k * norm_from_origin (S.truncate_step a (S.K Z w)))) := by
  have iterated_kernel_is_subring : ∀ v, Tendsto (fun p : ℕ × Nat.Primes => normed_smul_metric_space.norm_from_origin (S.A.res_functorial_map p.2 ((F.E p.1).z v)) / S.lam p.1)
      R.density_zero_filter_primes (𝓝 (norm_from_origin (S.truncate_step a (S.K Z w)))) := fun v => by
    rw [norm_from_origin, ← S.subtype_structure_instance.smul_isometry_indexed_family_kernel (F.g v), S.subtype_structure_instance.smul_zero_eq_zero_indexed_family_kernel_2]
    exact (homogeneous_poly_eval_approximation (F.siegel_data_rep_property v)).tendsto_evaluation_at_limit
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => iterated_kernel_is_subring v
end siegel_lemma_data_witness_weighted_valuation

theorem main_existence_theorem_witness_weighted_valuation_3 (hn : 0 < R.n) (F : S.siegel_lemma_data_witness_weighted_valuation Z α γ w k N a)
    (morphism_evaluation_at_points : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : integer_sequences) (h₁ : R.subexponential_growth_ultrafilter_limit_independence s₁) (h₂ : R.subexponential_growth_ultrafilter_limit_independence s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ low_level_map_evaluation_maps_and_complement_decomposition_2, R.distribution_approximation (s₂ • Z α + s₁ • Z γ) low_level_map_evaluation_maps_and_complement_decomposition_2) :
    let z₀ := S.K Z w
    let drop_prefix_x := dist z₀ (S.truncate_step a z₀)
    let m := top_val R.n S.κ (fun j => w (α, j)) - top_val R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.homogeneous_eval_membership_relation y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ef (conditional_product (s₁ i, s₂ i)) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (F.E i).total_rank_sum) ∧
      k * norm_from_origin z₀ ^ 2 - m - k * drop_prefix_x * norm_from_origin z₀ ≤ norm_from_origin x * norm_from_origin z₀ ∧ norm_from_origin x ≤ k * norm_from_origin z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤ drop_prefix_x + √(2 * m / k) := by
  intro z₀ drop_prefix_x m
  have unit := hs.mono fun _ hi => hi.1
  have fg_implies_finite_span := cone_framework.good_tuple_structure_truncated_gauge_approximation.is_good_family_intro morphism_evaluation_at_points
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.existence_of_exchange_pair morphism_evaluation_at_points.1 fg_implies_finite_span.2
  obtain ⟨x, y, rep, fibre⟩ := F.pair_from_finset.admissible_sequence_has_limit h₁ h₂ hs
  have hx := F.pair_from_finset.valuation_reduced_set hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep (fibre.mono fun _ hi => hi.1)
  have hz : S.GoodValuationFamily _ (update_linear_combination S E α γ w s₁ s₂) := S.K_satisfies (fg_implies_finite_span.upper_unipotent_3x3 kernel_nonzero h₂ unit hL).1 (hE.upper_unipotent_3x3 kernel_nonzero h₂ unit) w
  have norm : norm_from_origin (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = norm_from_origin z₀ := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, normed_lattice_class.rep_norm_squared, normed_lattice_class.rep_norm_squared]
    exact (S.subtype_structure_instance.K_inner_product_formula (fg_implies_finite_span.upper_unipotent_3x3 kernel_nonzero h₂ unit hL) w w).trans (S.subtype_structure_instance.K_inner_product_formula fg_implies_finite_span w w).symm
  have realized_L_lipschitz := product_lipschitz_bound S hN (fun v p => S.A.res_functorial_map p.2 ((F.E p.1).z v)) (fun v => update_single_index_shear_update_and_product_bounds S E α γ w (N v)) s₁ s₂
  obtain ⟨lower, of_target⟩ := entropy_class_open_set_extension hk hx hz (realized_L_lipschitz.mono fun _ hp => hp.1) (F.tendsto_dist_sum_div_lambda morphism_evaluation_at_points kernel_nonzero hE)
    (by simpa only [← sub_div] using (rank_tendsto_limit S fun j => w (α, j)).sub (rank_tendsto_limit S fun j => w (γ, j)))
    (matroid_distance_bounds S w hE kernel_nonzero hN h₂ unit) (product_inner_product_lower_bound S w hn hE kernel_nonzero hN hw h₂ unit)
  refine ⟨x, y, rep, fibre, ?_, ?_, of_target⟩
  · rw [← norm]
    exact lower.trans (le_of_abs_le (normed_lattice_class.inner_le_norm_mul_norm_normed_cone_structure_2 _ _))
  · refine le_trans (le_of_tendsto_of_tendsto hx.tendsto_evaluation_at_limit F.tendsto_sum_val_div_lambda (realized_L_lipschitz.mono fun p hp => ?_))
      (mul_le_mul_of_nonneg_left (S.flow_decreases_measure a z₀) (Nat.cast_nonneg k))
    exact div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _)
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions

module
public import Proofs.approximate_discriminant_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M)

theorem continuous_energy_function_cone_energy_and_norm_expansion : Continuous fun x : M.F => p_adic_norm_formula x := by
  unfold p_adic_norm_formula
  exact continuous_id.dist continuous_const

theorem energy_limit_approximation (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {y : OnePoint (ZMod p) → M.F}
    (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hd : ∀ v, measurable_bdd_above_on_Ico p (d v)) (hc : ∀ v, measurable_bdd_above_on_Ico p (c v))
    (seminorm_vanishes_on_j matrix_map_K_to_C : ℕ → OnePoint (ZMod p) → ℝ → ℝ≥0) (hdk : ∀ k v, measurable_bdd_above_on_Ico p (seminorm_vanishes_on_j k v)) (h_pair_elim : ∀ k v, measurable_bdd_above_on_Ico p (matrix_map_K_to_C k v))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (he1 : ∀ k, e k ≤ 1)
    (happ : ∀ k v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(seminorm_vanishes_on_j k v μ : ℝ) - d v μ| ≤ e k ∧ |(matrix_map_K_to_C k v μ : ℝ) - c v μ| ≤ e k)
    (hk : ∀ k, p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => (linear_combination_of_evaluations B (seminorm_vanishes_on_j k v) v ⊞₂ V B (matrix_map_K_to_C k v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, cone_energy_form N (seminorm_vanishes_on_j k) (matrix_map_K_to_C k) μ ∂B.m + p_adic_norm_formula (fibonacci_map_zmod_p p N y s) ^ 2) :
    p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => (linear_combination_of_evaluations B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, cone_energy_form N d c μ ∂B.m + p_adic_norm_formula (fibonacci_map_zmod_p p N y s) ^ 2 := by
  have h_diag_neq_p : (1 : ℝ) ∈ Set.Ico 1 (p : ℝ) := ⟨le_rfl, by exact_mod_cast (Fact.out : p.Prime).one_lt⟩
  have he0 : ∀ k, 0 ≤ e k := fun k => (abs_nonneg _).trans (happ k OnePoint.infty 1 h_diag_neq_p).1
  set m := √(B.m.real Set.univ)
  have hdist : ∀ k, dist (fibonacci_map_zmod_p p N (fun v => (linear_combination_of_evaluations B (seminorm_vanishes_on_j k v) v ⊞₂ V B (matrix_map_K_to_C k v)) ⊞₂ y v) s)
      (fibonacci_map_zmod_p p N (fun v => (linear_combination_of_evaluations B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ≤ N.card * (3 * (e k * m)) := by
    intro k
    refine (lipschitz_orthogonal_lift_decomposition N s).trans ?_
    calc ∑ v ∈ N, dist ((linear_combination_of_evaluations B (seminorm_vanishes_on_j k v) v ⊞₂ V B (matrix_map_K_to_C k v)) ⊞₂ y v) ((linear_combination_of_evaluations B (d v) v ⊞₂ V B (c v)) ⊞₂ y v)
        ≤ ∑ _v ∈ N, 3 * (e k * m) := Finset.sum_le_sum fun v _ => by
          refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
          rw [dist_self, add_zero]
          refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
          have h1 := distance_upper_bound_orthogonal_lift_decomposition B (hdk k v) (hd v) (one_point_embedding_nonzero v) (he0 k) fun μ hμ => (happ k v μ hμ).1
          have h2 := dist_bound_via_f_zero B (h_pair_elim k v) (hc v) (he0 k) fun μ hμ => (happ k v μ hμ).2
          change dist (B.F (seminorm_vanishes_on_j k v) (one_point_to_finsupp v)) (B.F (d v) (one_point_to_finsupp v)) + dist (V B (matrix_map_K_to_C k v)) (V B (c v)) ≤ _
          linarith
      _ = N.card * (3 * (e k * m)) := by simp
  have hL : Tendsto (fun k => p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => (linear_combination_of_evaluations B (seminorm_vanishes_on_j k v) v ⊞₂ V B (matrix_map_K_to_C k v)) ⊞₂ y v) s) ^ 2) atTop
      (𝓝 (p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => (linear_combination_of_evaluations B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2)) := by
    have hb : Tendsto (fun k => (N.card : ℝ) * (3 * (e k * m))) atTop (𝓝 0) := by
      simpa using ((he.mul_const m).const_mul 3).const_mul (N.card : ℝ)
    have ht := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k => dist_nonneg) hdist hb)
    exact ((continuous_energy_function_cone_energy_and_norm_expansion.tendsto _).comp ht).pow 2
  choose diophantine_approx_class h_norm_bound_14 using fun v => (hd v).2
  choose centralizing_element h_divisibility_3 using fun v => (hc v).2
  set D := ∑ v ∈ N, (diophantine_approx_class v : ℝ)
  set C := ∑ v ∈ N, (centralizing_element v : ℝ)
  have hI : Tendsto (fun k => ∫ μ, cone_energy_form N (seminorm_vanishes_on_j k) (matrix_map_K_to_C k) μ ∂B.m) atTop
      (𝓝 (∫ μ, cone_energy_form N d c μ ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => 2 * (N.card * ((D + 1) / 2 + (C + 1))) ^ 2 + (N.card * (D + 1)) ^ 2 / 2)
      (fun k => (cone_energy_measurable N (fun v => (hdk k v).1) fun v => (h_pair_elim k v).1).aestronglyMeasurable)
      (integrable_const _) (fun k => ?_) ?_
    · filter_upwards [measure_ae_in_interval B.measure_complement_ico_zero] with μ hμ
      rw [Real.norm_of_nonneg (cone_energy_nonneg _ _ _ _)]
      refine cone_energy_upper_bound hμ (fun v boolean_component_weight => ?_) (fun v boolean_component_weight => ?_)
      · have h1 := le_abs_self ((seminorm_vanishes_on_j k v μ : ℝ) - d v μ)
        have h2 : (d v μ : ℝ) ≤ diophantine_approx_class v := by exact_mod_cast h_norm_bound_14 v ⟨μ, hμ, rfl⟩
        have h3 : (diophantine_approx_class v : ℝ) ≤ D :=
          Finset.single_le_sum (f := fun v => (diophantine_approx_class v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) boolean_component_weight
        linarith [(happ k v μ hμ).1, he1 k]
      · have h1 := le_abs_self ((matrix_map_K_to_C k v μ : ℝ) - c v μ)
        have h2 : (c v μ : ℝ) ≤ centralizing_element v := by exact_mod_cast h_divisibility_3 v ⟨μ, hμ, rfl⟩
        have h3 : (centralizing_element v : ℝ) ≤ C :=
          Finset.single_le_sum (f := fun v => (centralizing_element v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) boolean_component_weight
        linarith [(happ k v μ hμ).2, he1 k]
    · filter_upwards [measure_ae_in_interval B.measure_complement_ico_zero] with μ hμ
      have hx : Tendsto (fun k => fun v => seminorm_vanishes_on_j k v μ) atTop (𝓝 fun v => d v μ) := tendsto_pi_nhds.2 fun v => by
        rw [← NNReal.tendsto_coe]
        exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact (happ k v μ hμ).1) he)
      have hz : Tendsto (fun k => fun v => matrix_map_K_to_C k v μ) atTop (𝓝 fun v => c v μ) := tendsto_pi_nhds.2 fun v => by
        rw [← NNReal.tendsto_coe]
        exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact (happ k v μ hμ).2) he)
      have hs : Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) =>
          (limiting_density N (fun v => q.1 v / μ.toNNReal) : ℝ) :=
        (cone_weight_continuity N).comp (continuous_pi fun v => ((continuous_apply v).comp continuous_fst).div_const _)
      have hg : Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) =>
          2 * (∑ v ∈ N, ((q.1 v : ℝ) / 2 + q.2 v)) ^ 2 +
            ((μ.toNNReal : ℝ) * (limiting_density N (fun v => q.1 v / μ.toNNReal) : ℝ)) ^ 2 / 2 :=
        (continuous_const.mul ((continuous_finset_sum _ fun v _ =>
          ((NNReal.continuous_coe.comp ((continuous_apply v).comp continuous_fst)).div_const 2).add
            (NNReal.continuous_coe.comp ((continuous_apply v).comp continuous_snd))).pow 2)).add
          (((continuous_const.mul hs).pow 2).div_const 2)
      have := (hg.tendsto _).comp (hx.prodMk_nhds hz)
      unfold cone_energy_form
      simp only [NNReal.coe_mul]
      exact this
  exact tendsto_nhds_unique hL ((hI.add_const (p_adic_norm_formula (fibonacci_map_zmod_p p N y s) ^ 2)).congr fun k => (hk k).symm)

theorem energy_identity_exact (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, measurable_bdd_above_on_Ico p (d v)) (hc : ∀ v, measurable_bdd_above_on_Ico p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, measurable_bdd_above_on_Ico p γ → transcendence_setup_transcendence_approximation_main B γ (y v)) (s : OnePoint (ZMod p)) :
    p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => (linear_combination_of_evaluations B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, cone_energy_form N d c μ ∂B.m + p_adic_norm_formula (fibonacci_map_zmod_p p N y s) ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hδ : ∀ k : ℕ, (0 : ℝ≥0) < (((k : ℝ≥0) + 1) * p)⁻¹ := fun k => by
    have : (0 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  choose seminorm_vanishes_on_j matrix_map_K_to_C hdk h_pair_elim happ hk using fun k : ℕ => field_large_sieve_bound_2 B N s hy d c hd hc (hδ k)
  have h_div_le_2 : ∀ k : ℕ, (((((k : ℝ≥0) + 1) * p)⁻¹ : ℝ≥0) : ℝ) * p = 1 / ((k : ℝ) + 1) := fun k => by
    push_cast
    field_simp
  refine energy_limit_approximation B N s d c hd hc seminorm_vanishes_on_j matrix_map_K_to_C hdk h_pair_elim (fun k => 1 / ((k : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k => ?_) (fun k v μ hμ => ?_) hk
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · rw [← h_div_le_2 k]
    exact happ k v μ hμ

end additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion

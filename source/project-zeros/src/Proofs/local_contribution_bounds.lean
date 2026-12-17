module
public import Proofs.cone_bound_integrals
public import Proofs.cone_evaluation_embedding
public import Proofs.cone_energy_form

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.local_contribution_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity

variable {p : ℕ} [Fact p.Prime] {r : ℕ}

def measurable_bounded_def (f : ℝ → ℝ≥0) : Prop := Measurable f ∧ ∃ B : ℝ≥0, ∀ μ, f μ ≤ B

theorem square_sum_inequality (x d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (x + d) ^ 2 ≤ (1 + ε) * x ^ 2 + (1 + ε⁻¹) * d ^ 2 := by
  have h1 : ε⁻¹ * (ε * x - d) ^ 2 = ε * x ^ 2 - 2 * x * d + ε⁻¹ * d ^ 2 := by
    field_simp
    ring
  have h2 := mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg (ε * x - d))
  nlinarith

def local_contribution_def (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (i : Fin (r + 1))
    (μ : ℝ) : ℝ :=
  ((μ.toNNReal * limiting_density N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) * cone_evaluation_bounds.density_x r i +
    ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2)

omit [Fact p.Prime] in
theorem bound_equals_integral_of_squares [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    bound p r N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)) 0 =
      ∫ μ in open_interval_one_to_p p, ∑ i, local_contribution_def (r := r) N ω c i μ ^ 2 ∂inverse_measure_on_Ico p := by
  simp only [bound, local_contribution_def, additive_combinatorics_sieve.Cone.cone_scaled_sum, additive_combinatorics_sieve.Cone.truncate_at_j, Nat.zero_lt_one, ite_true]

theorem lipschitz_local_contribution_bounds (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ → ℝ≥0) {μ : ℝ}
    (hμ : 0 < μ) :
    |((μ.toNNReal * limiting_density N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) -
        ((μ.toNNReal * limiting_density N (fun v => ω' v μ / μ.toNNReal) : ℝ≥0) : ℝ)| ≤
      ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ| := by
  have h1 := density_lipschitz N (fun v => ω v μ / μ.toNNReal) (fun v => ω' v μ / μ.toNNReal)
  simp only [NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ hμ.le] at h1 ⊢
  rw [← mul_sub, abs_mul, abs_of_pos hμ]
  calc _ ≤ μ * ∑ v ∈ N, |(ω v μ : ℝ) / μ - ω' v μ / μ| := mul_le_mul_of_nonneg_left h1 hμ.le
    _ = ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← sub_div, abs_div, abs_of_pos hμ]
      field_simp

theorem root_of_unity_bound (i : Fin (r + 1)) : |cone_evaluation_bounds.density_x r i| ≤ (r : ℝ) / 2 := by
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.is_lt
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [cone_evaluation_bounds.density_x]
  rw [abs_le]
  constructor <;> linarith

theorem local_contribution_upper_bound_local_contribution_bounds (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (N : Finset (OnePoint (ZMod p)))
    {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0} {weight_bound_2 centralizer_extension : OnePoint (ZMod p) → ℝ≥0} (hω : ∀ v μ, ω v μ ≤ weight_bound_2 v)
    (hc : ∀ v μ, c v μ ≤ centralizer_extension v) (i : Fin (r + 1)) {μ : ℝ} (hμ : μ ∈ open_interval_one_to_p p) :
    |local_contribution_def (r := r) N ω c i μ| ≤
      ((p : ℝ) * limiting_density N (fun _ => 0) + ∑ v ∈ N, (weight_bound_2 v : ℝ)) * r + ∑ v ∈ N, ((centralizer_extension v : ℝ) + r * weight_bound_2 v) := by
  rw [hW.1 p] at hμ
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  have hg := lipschitz_local_contribution_bounds N ω (fun _ _ => 0) hμ0
  simp only [zero_div, NNReal.coe_zero, sub_zero, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le,
    NNReal.abs_eq] at hg
  have hg' : ((μ.toNNReal * limiting_density N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤
      (p : ℝ) * limiting_density N (fun _ => 0) + ∑ v ∈ N, (weight_bound_2 v : ℝ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
    have h1 := (abs_le.1 hg).2
    have h2 : μ * (limiting_density N (fun _ => 0) : ℝ) ≤ p * limiting_density N (fun _ => 0) :=
      mul_le_mul_of_nonneg_right hμ.2.le (NNReal.coe_nonneg _)
    have h3 : ∑ v ∈ N, (ω v μ : ℝ) ≤ ∑ v ∈ N, (weight_bound_2 v : ℝ) :=
      Finset.sum_le_sum fun v _ => by exact_mod_cast hω v μ
    linarith
  have hS0 : 0 ≤ ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) := by positivity
  have hS : ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) ≤ ∑ v ∈ N, ((centralizer_extension v : ℝ) + r * weight_bound_2 v) :=
    Finset.sum_le_sum fun v _ => by
      have h1 : (c v μ : ℝ) ≤ centralizer_extension v := by exact_mod_cast hc v μ
      have h2 : (ω v μ : ℝ) ≤ weight_bound_2 v := by exact_mod_cast hω v μ
      have h3 : (0 : ℝ) ≤ ω v μ := NNReal.coe_nonneg _
      have h4 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
  have h_preservation_2 := root_of_unity_bound i
  have hr : (r : ℝ) / 2 ≤ r := by have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; linarith
  unfold local_contribution_def
  calc _ ≤ |((μ.toNNReal * limiting_density N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) * cone_evaluation_bounds.density_x r i| +
        |∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, NNReal.abs_eq, abs_of_nonneg hS0]
      exact add_le_add (mul_le_mul hg' (h_preservation_2.trans hr) (abs_nonneg _) (by positivity)) hS

omit [Fact p.Prime] in
theorem local_contribution_measurable [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hω : ∀ v, Measurable (ω v)) (hc : ∀ v, Measurable (c v)) (i : Fin (r + 1)) :
    Measurable (local_contribution_def (r := r) N ω c i) := by
  have hd : Measurable fun μ : ℝ => (limiting_density N (fun v => ω v μ / μ.toNNReal) : ℝ) :=
    (additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion.cone_weight_continuity N).measurable.comp
      (measurable_pi_iff.mpr fun v => (hω v).div measurable_real_toNNReal)
  unfold local_contribution_def
  simp only [NNReal.coe_mul]
  exact ((measurable_real_toNNReal.coe_nnreal_real.mul hd).mul_const _).add
    (Finset.measurable_sum _ fun v _ =>
      (hc v).coe_nnreal_real.add ((measurable_const.mul (hω v).coe_nnreal_real).div_const _))

omit [Fact p.Prime] in
theorem bounded_measurable_implies_integrable_on (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ μ ∈ open_interval_one_to_p p, |f μ| ≤ C) : IntegrableOn f (open_interval_one_to_p p) (inverse_measure_on_Ico p) := by
  have : IsFiniteMeasure (inverse_measure_on_Ico p) := entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.cone_measure_is_finite
  refine Measure.integrableOn_of_bounded (measure_ne_top _ _) hf.aestronglyMeasurable (M := C) ?_
  exact ae_restrict_of_forall_mem (by rw [hW.1 p]; exact measurableSet_Ioo) fun μ hμ => by
    rw [Real.norm_eq_abs]
    exact hC μ hμ

omit [Fact p.Prime] in
theorem integrable_on_squared_difference_local_contribution_bounds (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {X Y : ℝ → ℝ≥0} (hX : measurable_bounded_def X) (hY : measurable_bounded_def Y) :
    IntegrableOn (fun μ => ((X μ : ℝ) - Y μ) ^ 2) (open_interval_one_to_p p) (inverse_measure_on_Ico p) := by
  obtain ⟨hXm, inductive_hypothesis_statement_inductive_bound_existence, hBX⟩ := hX
  obtain ⟨eval_option_bound, sl3_matrix_instance, h_sl3_instance⟩ := hY
  refine bounded_measurable_implies_integrable_on hW ((hXm.coe_nnreal_real.sub eval_option_bound.coe_nnreal_real).pow_const 2)
    (C := ((inductive_hypothesis_statement_inductive_bound_existence : ℝ) + sl3_matrix_instance) ^ 2) fun μ _ => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have h1 : (X μ : ℝ) ≤ inductive_hypothesis_statement_inductive_bound_existence := by exact_mod_cast hBX μ
  have h2 : (Y μ : ℝ) ≤ sl3_matrix_instance := by exact_mod_cast h_sl3_instance μ
  have h3 : (0 : ℝ) ≤ X μ := NNReal.coe_nonneg _
  have h4 : (0 : ℝ) ≤ Y μ := NNReal.coe_nonneg _
  exact sq_le_sq' (by linarith) (by linarith)

theorem integrable_on_sum_squares (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (N : Finset (OnePoint (ZMod p)))
    {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0} (hω : ∀ v, measurable_bounded_def (ω v)) (hc : ∀ v, measurable_bounded_def (c v)) :
    IntegrableOn (fun μ => ∑ i, local_contribution_def (r := r) N ω c i μ ^ 2) (open_interval_one_to_p p) (inverse_measure_on_Ico p) := by
  choose weight_bound_2 h_nonneg_pow using fun v => (hω v).2
  choose centralizer_extension hBc using fun v => (hc v).2
  have h : ∀ i, IntegrableOn (fun μ => local_contribution_def (r := r) N ω c i μ ^ 2) (open_interval_one_to_p p) (inverse_measure_on_Ico p) := fun i =>
    bounded_measurable_implies_integrable_on hW ((local_contribution_measurable N (fun v => (hω v).1) (fun v => (hc v).1) i).pow_const 2)
      fun μ hμ => by
        have h1 := local_contribution_upper_bound_local_contribution_bounds hW N h_nonneg_pow hBc i hμ
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  exact (integrable_finsetSum _ fun i _ => h i : Integrable _ ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)))

omit [Fact p.Prime] in
theorem integral_squared_difference_equals_cone_form [Fact p.Prime] (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (X Y : ℝ → ℝ≥0) :
    ∫ μ in open_interval_one_to_p p, ((X μ : ℝ) - Y μ) ^ 2 ∂inverse_measure_on_Ico p =
      additive_combinatorics_sieve.Cone.defect_log p 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 X) (additive_combinatorics_sieve.Cone.truncate_at_j 1 Y) := by
  have hs : MeasurableSet (open_interval_one_to_p p) := by rw [hW.1 p]; exact measurableSet_Ioo
  simp only [additive_combinatorics_sieve.Cone.defect_log, Finset.sum_range_one, additive_combinatorics_sieve.Cone.truncate_at_j, Nat.zero_lt_one, ite_true, l2_distance_squared]
  rw [← integral_indicator hs]
  congr 1
  funext μ
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator]
  split_ifs <;> simp

theorem pointwise_squared_difference_bound (N : Finset (OnePoint (ZMod p))) (ω c ω' c' : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (i : Fin (r + 1)) {μ : ℝ} (hμ : 0 < μ) :
    (local_contribution_def (r := r) N ω' c' i μ - local_contribution_def (r := r) N ω c i μ) ^ 2 ≤
      ((r : ℝ) + 1) ^ 2 * (2 * N.card) *
        ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) := by
  have hg := lipschitz_local_contribution_bounds N ω' ω hμ
  have h_preservation_2 := root_of_unity_bound i
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  set A := ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ|
  set C := ∑ v ∈ N, |(c v μ : ℝ) - c' v μ|
  have h_poly_coeff_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have valuation_compat_3 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hgA : |((μ.toNNReal * limiting_density N (fun v => ω' v μ / μ.toNNReal) : ℝ≥0) : ℝ) -
      ((μ.toNNReal * limiting_density N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ)| ≤ A := by
    refine hg.trans (le_of_eq (Finset.sum_congr rfl fun v _ => abs_sub_comm _ _))
  have hS : |∑ v ∈ N, (((c' v μ : ℝ) + r * (ω' v μ : ℝ) / 2) - ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2))| ≤
      C + r / 2 * A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have e : ((c' v μ : ℝ) + r * (ω' v μ : ℝ) / 2) - ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) =
        -((c v μ : ℝ) - c' v μ) + -(r / 2 * ((ω v μ : ℝ) - ω' v μ)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r / 2)]
  have hD : |local_contribution_def (r := r) N ω' c' i μ - local_contribution_def (r := r) N ω c i μ| ≤ ((r : ℝ) + 1) * (A + C) := by
    unfold local_contribution_def
    rw [show ∀ a b x y : ℝ, (a * cone_evaluation_bounds.density_x r i + x) - (b * cone_evaluation_bounds.density_x r i + y) = (a - b) * cone_evaluation_bounds.density_x r i + (x - y) by
      intros; ring, ← Finset.sum_sub_distrib]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 := mul_le_mul hgA h_preservation_2 (abs_nonneg _) h_poly_coeff_nonneg
    nlinarith
  have hsq : (A + C) ^ 2 ≤ N.card * ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) ^ 2 := by
    rw [show A + C = ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) from
      (Finset.sum_add_distrib).symm]
    exact sq_sum_le_card_mul_sum_sq
  have h2 : ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) ^ 2 ≤
      2 * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := sq_nonneg (|(ω v μ : ℝ) - ω' v μ| - |(c v μ : ℝ) - c' v μ|)
    rw [← sq_abs ((ω v μ : ℝ) - ω' v μ), ← sq_abs ((c v μ : ℝ) - c' v μ)]
    nlinarith
  have local_cont_diff_congruence_2 : (local_contribution_def (r := r) N ω' c' i μ - local_contribution_def (r := r) N ω c i μ) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 * (A + C) ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hN : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  calc _ ≤ ((r : ℝ) + 1) ^ 2 * (A + C) ^ 2 := local_cont_diff_congruence_2
    _ ≤ ((r : ℝ) + 1) ^ 2 * (N.card * (2 * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2))) :=
      mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left h2 hN)) (by positivity)
    _ = _ := by ring

theorem bound_perturbation_inequality (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (N : Finset (OnePoint (ZMod p)))
    {ω c ω' c' : OnePoint (ZMod p) → ℝ → ℝ≥0} (hω : ∀ v, measurable_bounded_def (ω v)) (hc : ∀ v, measurable_bounded_def (c v))
    (h_omega_ge_half : ∀ v, measurable_bounded_def (ω' v)) (hc' : ∀ v, measurable_bounded_def (c' v)) {δ : ℝ}
    (hdω : ∀ v, additive_combinatorics_sieve.Cone.defect_log p 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω' v)) ≤ δ)
    (hdc : ∀ v, additive_combinatorics_sieve.Cone.defect_log p 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c' v)) ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    bound p r N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω' v)) (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (c' v)) 0 ≤
      (1 + ε) * bound p r N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)) 0 +
        (1 + ε⁻¹) * (4 * ((r : ℝ) + 1) ^ 3 * (N.card : ℝ) ^ 2 * δ) := by
  have hs : MeasurableSet (open_interval_one_to_p p) := by rw [hW.1 p]; exact measurableSet_Ioo
  rw [bound_equals_integral_of_squares, bound_equals_integral_of_squares]
  set M : ℝ := ((r : ℝ) + 1) ^ 3 * (2 * N.card) with hM
  have omega1_relation : 0 ≤ M := by positivity
  have hQi : ∀ v ∈ N, IntegrableOn (fun μ => ((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2)
      (open_interval_one_to_p p) (inverse_measure_on_Ico p) := fun v _ => (integrable_on_squared_difference_local_contribution_bounds hW (hω v) (h_omega_ge_half v)).add (integrable_on_squared_difference_local_contribution_bounds hW (hc v) (hc' v))
  have hQ : IntegrableOn (fun μ => ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2))
      (open_interval_one_to_p p) (inverse_measure_on_Ico p) := (integrable_finsetSum _ hQi : Integrable _ ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)))
  have hH := integrable_on_sum_squares (r := r) hW N hω hc
  have existence_special_eigenvector : ∀ μ ∈ open_interval_one_to_p p, ∑ i, local_contribution_def (r := r) N ω' c' i μ ^ 2 ≤
      (1 + ε) * ∑ i, local_contribution_def (r := r) N ω c i μ ^ 2 +
        (1 + ε⁻¹) * (M * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2)) := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := by rw [hW.1 p] at hμ; linarith [hμ.1]
    have h_epsilon_eq_inv : 0 ≤ 1 + ε⁻¹ := by positivity
    calc ∑ i, local_contribution_def (r := r) N ω' c' i μ ^ 2
        = ∑ i, (local_contribution_def (r := r) N ω c i μ + (local_contribution_def (r := r) N ω' c' i μ - local_contribution_def (r := r) N ω c i μ)) ^ 2 := by
          simp only [add_sub_cancel]
      _ ≤ ∑ i, ((1 + ε) * local_contribution_def (r := r) N ω c i μ ^ 2 +
            (1 + ε⁻¹) * (local_contribution_def (r := r) N ω' c' i μ - local_contribution_def (r := r) N ω c i μ) ^ 2) :=
          Finset.sum_le_sum fun i _ => square_sum_inequality _ _ hε
      _ = (1 + ε) * ∑ i, local_contribution_def (r := r) N ω c i μ ^ 2 +
            (1 + ε⁻¹) * ∑ i, (local_contribution_def (r := r) N ω' c' i μ - local_contribution_def (r := r) N ω c i μ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h_epsilon_eq_inv)
          calc _ ≤ ∑ _i : Fin (r + 1), ((r : ℝ) + 1) ^ 2 * (2 * N.card) *
                ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) :=
                Finset.sum_le_sum fun i _ => pointwise_squared_difference_bound N ω c ω' c' i hμ0
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM]
                push_cast
                ring
  have h_apply_3 := integrable_on_sum_squares (r := r) hW N h_omega_ge_half hc'
  have hA : IntegrableOn (fun μ => (1 + ε) * ∑ i, local_contribution_def (r := r) N ω c i μ ^ 2) (open_interval_one_to_p p) (inverse_measure_on_Ico p) :=
    Integrable.const_mul hH (1 + ε)
  have hB : IntegrableOn (fun μ => (1 + ε⁻¹) * (M * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 +
      ((c v μ : ℝ) - c' v μ) ^ 2))) (open_interval_one_to_p p) (inverse_measure_on_Ico p) :=
    Integrable.const_mul (Integrable.const_mul hQ M) (1 + ε⁻¹)
  have hint := setIntegral_mono_on h_apply_3 (Integrable.add hA hB) hs existence_special_eigenvector
  simp only [Pi.add_apply] at hint
  rw [integral_add hA hB, integral_const_mul, integral_const_mul, integral_const_mul] at hint
  have hIQ : ∫ μ in open_interval_one_to_p p, ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) ∂inverse_measure_on_Ico p ≤
      N.card * (2 * δ) := by
    rw [integral_finsetSum _ hQi]
    calc _ ≤ ∑ _v ∈ N, 2 * δ := Finset.sum_le_sum fun v _ => by
          rw [integral_add (integrable_on_squared_difference_local_contribution_bounds hW (hω v) (h_omega_ge_half v)) (integrable_on_squared_difference_local_contribution_bounds hW (hc v) (hc' v)),
            integral_squared_difference_equals_cone_form hW, integral_squared_difference_equals_cone_form hW]
          linarith [hdω v, hdc v]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_epsilon_eq_inv : 0 ≤ 1 + ε⁻¹ := by positivity
  refine hint.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hIQ omega1_relation) h_epsilon_eq_inv)).trans (le_of_eq ?_))
  rw [hM]
  ring

end spectral_character_approximation.local_contribution_bounds

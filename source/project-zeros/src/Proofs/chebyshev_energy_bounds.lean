module
public import Proofs.tensor_solution_construction
public import Proofs.odd_approximation_bounds
public import Proofs.chebyshev_energy_correction
public import Proofs.cone_measurable_lipschitz
public import Proofs.inverse_measure_finiteness

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.chebyshev_energy_correction_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem sum_of_chebyshev_nodes_zero (r : ℕ) : ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i = 0 := by
  have key : ∀ m : ℕ, (∑ i ∈ Finset.range m, (i : ℝ)) * 2 = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  have h2 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ)) (r + 1)
  unfold cone_evaluation_bounds.density_x
  rw [Finset.sum_sub_distrib, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 := key (r + 1)
  push_cast at h3 ⊢
  linear_combination (-1 / 2 : ℝ) * h3

theorem chebyshev_node_bound (i : Fin (r + 1)) : |cone_evaluation_bounds.density_x r i| ≤ r / 2 := by
  unfold cone_evaluation_bounds.density_x
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

theorem sum_of_squares_bound_chebyshev_energy_correction_bounds (r : ℕ) : ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i ^ 2 ≤ (r + 1) * r ^ 2 := by
  have h : ∀ i : Fin (r + 1), cone_evaluation_bounds.density_x r i ^ 2 ≤ (r : ℝ) ^ 2 := by
    intro i
    have hi := chebyshev_node_bound i
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [abs_le] at hi
    nlinarith [mul_nonneg (sub_nonneg.2 hi.2) (by linarith [hi.1] : (0 : ℝ) ≤ r / 2 + cone_evaluation_bounds.density_x r i)]
  calc ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i ^ 2 ≤ ∑ _i : Fin (r + 1), (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (r + 1) * r ^ 2 := by simp

theorem linear_shift_sum_of_squares (x A : ℝ) :
    ∑ i : Fin (r + 1), (x * cone_evaluation_bounds.density_x r i + A) ^ 2 =
      (r + 1) * A ^ 2 + x ^ 2 * ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i ^ 2 := by
  have e : ∀ i : Fin (r + 1), (x * cone_evaluation_bounds.density_x r i + A) ^ 2 =
      x ^ 2 * cone_evaluation_bounds.density_x r i ^ 2 + 2 * x * A * cone_evaluation_bounds.density_x r i + A ^ 2 := fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_of_chebyshev_nodes_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem nonneg_chebyshev_energy_correction_bounds_2 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ correction_term_lattice_approximation_constructions a b j μ := le_max_left _ _

theorem upper_bound_chebyshev_energy_correction_bounds_2 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : correction_term_lattice_approximation_constructions a b j μ ≤ 3 * a * b j μ := by
  unfold correction_term_lattice_approximation_constructions
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

theorem cone_function_bound (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (a : ℝ≥0)
    (b : ℕ → ℝ → ℝ≥0) (j : ℕ) {μ : ℝ} (hμ : μ ∈ open_interval_one_to_p p) (hab : 0.76 * ((a : ℝ) * b j μ) ≤ μ) :
    (additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun _ => a • b) j μ : ℝ) ≤ max 1 (correction_term_lattice_approximation_constructions a b j μ) := by
  have hμ' : 1 < μ ∧ μ < (p : ℝ) := by simpa [open_interval_one_to_p, Set.mem_Ioo] using hμ
  have hμ0 : 0 < μ := by linarith [hμ'.1]
  have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
  have height_of_finite_family_nonneg : 0 ≤ (a : ℝ) * b j μ := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have ht : (a : ℝ) * b j μ ≤ 2 * μ := by norm_num at hab; linarith
  have hx : (((a • b) j μ / μ.toNNReal : ℝ≥0) : ℝ) = (a : ℝ) * b j μ / μ := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  have h3 : 3 * ((((a • b) j μ / μ.toNNReal : ℝ≥0)) : ℝ) ≤ 2 * p := by
    rw [hx]
    have : (a : ℝ) * b j μ / μ ≤ 2 := by rw [div_le_iff₀ hμ0]; linarith
    linarith
  obtain ⟨e, he, hd⟩ := odd_approximation_bound hp hN h3
  have hg : (additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun _ => a • b) j μ : ℝ) =
      μ * (limit_delta_constant_weight N ((a • b) j μ / μ.toNNReal) : ℝ) := by
    show ((μ.toNNReal * limit_delta_constant_weight N ((a • b) j μ / μ.toNNReal) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  rw [hg]
  rw [hx] at hd
  have hmul : μ * |(a : ℝ) * b j μ / μ - e| = |(a : ℝ) * b j μ - e * μ| := by
    have h := abs_mul μ ((a : ℝ) * b j μ / μ - e)
    rw [abs_of_pos hμ0] at h
    rw [← h]
    congr 1
    field_simp
  have hle := mul_le_mul_of_nonneg_left hd hμ0.le
  rw [mul_max_of_nonneg _ _ hμ0.le] at hle
  refine hle.trans (max_le ?_ ?_)
  · refine le_max_of_le_left ?_
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith [hμ'.2]
  · have exp_nilpotent_intertiner : μ * (1 - 3 * |(a : ℝ) * b j μ / μ - e|) = μ - 3 * |(a : ℝ) * b j μ - e * μ| := by
      rw [← hmul]; ring
    rw [exp_nilpotent_intertiner]
    obtain ⟨k, rfl⟩ := he
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine le_max_of_le_right ?_
      unfold correction_term_lattice_approximation_constructions
      refine le_max_of_le_right ?_
      push_cast
      rcases le_total ((a : ℝ) * b j μ) μ with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
    · refine le_max_of_le_left ?_
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have habs : ((2 * k + 1 : ℕ) : ℝ) * μ - (a : ℝ) * b j μ ≤ |(a : ℝ) * b j μ - ((2 * k + 1 : ℕ) : ℝ) * μ| := by
        rw [abs_sub_comm]; exact le_abs_self _
      push_cast at habs ⊢
      nlinarith [mul_le_mul_of_nonneg_right hk' hμ0.le]

theorem sum_squares_cone_vs_linear (hp : 7 ≤ p) (L : tensor_parameter_structure p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (hhi : ∀ j μ, μ ∉ large_mu_set L.a → L.b j μ = 0 ∧ L.c j μ = 0) (j : ℕ) {μ : ℝ} (hμ : μ ∈ open_interval_one_to_p p) :
    ∑ i : Fin (r + 1), ((additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun _ => L.a • L.b) j μ : ℝ) * cone_evaluation_bounds.density_x r i +
        ∑ v ∈ N, (((L.a • L.c) j μ : ℝ) + r * ((L.a • L.b) j μ : ℝ) / 2)) ^ 2 ≤
      ∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 + ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i ^ 2 := by
  have hμ' : 1 < μ ∧ μ < (p : ℝ) := by simpa [open_interval_one_to_p, Set.mem_Ioo] using hμ
  have hμ0 : 0 < μ := by linarith [hμ'.1]
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hc0 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
  have b_zero_eq : (0 : ℝ) ≤ L.b j μ := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hS0 : 0 ≤ ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA : ∑ v ∈ N, (((L.a • L.c) j μ : ℝ) + r * ((L.a • L.b) j μ : ℝ) / 2) =
      3 * L.a * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    push_cast
    ring
  rw [hA, linear_shift_sum_of_squares]
  have hg0 : (0 : ℝ) ≤ additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun _ => L.a • L.b) j μ := NNReal.coe_nonneg _
  have height_bound_with_discriminant_height_and_lattice_definitions := nonneg_chebyshev_energy_correction_bounds_2 (L.a : ℝ) L.b j μ
  have third_component := upper_bound_chebyshev_energy_correction_bounds_2 ha L.b j μ
  by_cases hh : μ ∈ large_mu_set (L.a : ℝ)
  · have h_total_degree : 0.76 * (L.a : ℝ) ≤ μ := hh
    have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.b_le_one j μ
    have sieve_nonzero_cond := cone_function_bound hp hN L.a L.b j hμ (by nlinarith [mul_le_mul_of_nonneg_left hb1 ha])
    have hk : ∀ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) =
        correction_term_lattice_approximation_constructions L.a L.b j μ * cone_evaluation_bounds.density_x r i + 3 * L.a * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
      intro i
      simp only [tensor_entry_construction, Set.indicator_of_mem hh]
      have hi := chebyshev_node_bound (r := r) i
      rw [abs_le] at hi
      rw [Real.coe_toNNReal]
      · ring
      · nlinarith [mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions (by linarith [hi.1] : (0 : ℝ) ≤ cone_evaluation_bounds.density_x r i + r / 2),
          mul_nonneg (sub_nonneg.2 third_component) (by linarith : (0 : ℝ) ≤ r / 2), mul_nonneg ha hc0]
    simp only [hk]
    rw [linear_shift_sum_of_squares]
    have hg2 : (additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun _ => L.a • L.b) j μ : ℝ) ^ 2 ≤ correction_term_lattice_approximation_constructions L.a L.b j μ ^ 2 + 1 := by
      rcases le_max_iff.1 sieve_nonzero_cond with h1 | h1
      · nlinarith
      · nlinarith [mul_le_mul h1 h1 hg0 (hg0.trans h1)]
    nlinarith [mul_le_mul_of_nonneg_right hg2 hS0]
  · obtain ⟨hb, hc⟩ := hhi j μ hh
    have sieve_nonzero_cond := cone_function_bound hp hN L.a L.b j hμ (by rw [hb]; simp; linarith)
    have g_le_poly_bound : correction_term_lattice_approximation_constructions L.a L.b j μ = 0 := le_antisymm (by rw [hb] at third_component; simpa using third_component) height_bound_with_discriminant_height_and_lattice_definitions
    rw [g_le_poly_bound] at sieve_nonzero_cond
    have hg1 : (additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun _ => L.a • L.b) j μ : ℝ) ≤ 1 := by
      simpa using sieve_nonzero_cond
    have hG : 0 ≤ ∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hb, hc]
    simp only [NNReal.coe_zero, mul_zero, zero_div, add_zero, ne_eq]
    nlinarith [mul_le_mul_of_nonneg_right (show (additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun _ => L.a • L.b) j μ : ℝ) ^ 2 ≤ 1 by nlinarith) hS0]

theorem range_sum_cone_bound (hp : 7 ≤ p) (L : tensor_parameter_structure p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (hhi : ∀ j μ, μ ∉ large_mu_set L.a → L.b j μ = 0 ∧ L.c j μ = 0) :
    ∑ j ∈ Finset.range n, cone_integral_bound_cone_evaluation_bounds_3 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      cone_pairing_sum p n (tensor_entry_construction r L.a L.b L.c) (tensor_entry_construction r L.a L.b L.c) + log_bound_expression_lattice_approximation_constructions p r n := by
  haveI : IsFiniteMeasure (inverse_measure_on_Ico p) := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure
  have complex_structure_sq : MeasurableSet (open_interval_one_to_p p) := by unfold open_interval_one_to_p; exact measurableSet_Ioo
  have hS0 : 0 ≤ ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h_s_le_bound := sum_of_squares_bound_chebyshev_energy_correction_bounds r
  have nonvanishing_log_representation : (inverse_measure_on_Ico p).real (open_interval_one_to_p p) ≤ Real.log p := by
    rw [← additive_combinatorics_sieve.frobenius_energy_measure.entropy_real_part]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
  have h_log_nonneg_59 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have chebyshev_energy_bound := transformed_lattice_is_chebyshev_energy_correction_bounds_2 (r := r) L
  have hint : ∀ (i : Fin (r + 1)) (j : ℕ),
      Integrable (fun μ => (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2) ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) := by
    intro i j
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := chebyshev_energy_bound i
    refine Integrable.mono' (integrable_const ((B : ℝ) ^ 2))
      (((hm j).coe_nnreal_real.pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hB j μ)) 2
  have h_mem_ideal_4 : ∀ j : ℕ, Integrable (fun μ => ∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2)
      ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) := fun j => integrable_finset_sum _ fun i _ => hint i j
  have gram_det_result : cone_pairing_sum p n (tensor_entry_construction r L.a L.b L.c) (tensor_entry_construction r L.a L.b L.c) = ∑ j ∈ Finset.range n,
      ∫ μ in open_interval_one_to_p p, ∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p := by
    unfold cone_pairing_sum additive_combinatorics_sieve.Cone.cross_sum_p_adic
    simp only [additive_combinatorics_sieve.Cone.cone_functional_analysis.bilinear_form_integral_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ fun i _ => hint i j]
  have h_sum_bound_3 : log_bound_expression_lattice_approximation_constructions p r n = ∑ j ∈ Finset.range n, ((r : ℝ) + 1) * r ^ 2 * Real.log p := by
    simp only [log_bound_expression_lattice_approximation_constructions, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [gram_det_result, h_sum_bound_3, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold cone_integral_bound_cone_evaluation_bounds_3
  have top_val_eq : (inverse_measure_on_Ico p).real (open_interval_one_to_p p) * ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i ^ 2 ≤
      ((r : ℝ) + 1) * r ^ 2 * Real.log p := by
    have := mul_le_mul nonvanishing_log_representation h_s_le_bound hS0 h_log_nonneg_59
    linarith
  calc _ ≤ ∫ μ in open_interval_one_to_p p, (∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i ^ 2) ∂inverse_measure_on_Ico p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => ?_)
          ((h_mem_ideal_4 j).add (integrable_const _)) ?_
        · exact Finset.sum_nonneg fun i _ => sq_nonneg _
        · exact ae_restrict_of_forall_mem complex_structure_sq fun μ hμ => sum_squares_cone_vs_linear hp L hN hhi j hμ
    _ = ∫ μ in open_interval_one_to_p p, ∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p +
          (inverse_measure_on_Ico p).real (open_interval_one_to_p p) * ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i ^ 2 := by
        rw [integral_add (h_mem_ideal_4 j) (integrable_const _), setIntegral_const, smul_eq_mul]
    _ ≤ _ := by linarith

end spectral_character_approximation.lattice_approximation_constructions.chebyshev_energy_correction_bounds

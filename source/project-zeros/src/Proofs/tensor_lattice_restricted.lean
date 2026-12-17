module
public import Proofs.cone_defect_measurable
public import Proofs.cone_approximation_bounds_3
public import Proofs.cone_eval_mod_p
public import Proofs.chebyshev_energy_correction
public import Proofs.gaussian_factor_summation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.cone_scaled_decomposition

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

def scaled_min_plus_add_def (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) : mono_data r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * min (a * b j μ) μ.toNNReal + a * c j μ

def scaled_difference_def (r : ℕ) (a : ℝ≥0) (b : ℕ → ℝ → ℝ≥0) : mono_data r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a * b j μ - μ.toNNReal)

theorem scalar_mul_decomposition (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) :
    a • weight_function_linear r b c = scaled_min_plus_add_def r a b c + scaled_difference_def r a b := by
  funext i j μ
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, weight_function_linear, scaled_min_plus_add_def, scaled_difference_def]
  have h : min (a * b j μ) μ.toNNReal + (a * b j μ - μ.toNNReal) = a * b j μ := by
    rcases le_total (a * b j μ) μ.toNNReal with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  calc a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ)
      = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a * b j μ) + a * c j μ := by ring
    _ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (min (a * b j μ) μ.toNNReal + (a * b j μ - μ.toNNReal)) + a * c j μ := by
        rw [h]
    _ = _ := by ring

theorem scaled_min_plus_add_property (L : tensor_parameter_structure p n) : all_satisfy_predicate n (scaled_min_plus_add_def r L.a L.b L.c) := by
  intro i
  obtain ⟨main_result_assembled_ultrametric_germ_davenport, ⟨q_expansion_image_ball, h_extra_bound_3⟩, hba, hbz⟩ := L.valuation_growth_b
  obtain ⟨preservation, ⟨centralizer_extension, hBc⟩, hca, hcz⟩ := L.truncated_sequence_prop
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * q_expansion_image_ball) + L.a * centralizer_extension, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ : ℝ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * min (L.a * L.b m μ) μ.toNNReal + L.a * L.c m μ
    exact (measurable_const.mul ((measurable_const.mul (main_result_assembled_ultrametric_germ_davenport m)).min measurable_real_toNNReal)).add
      (measurable_const.mul (preservation m))
  · exact add_le_add (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (h_extra_bound_3 m μ) (by positivity))) (by positivity))
      (mul_le_mul_of_nonneg_left (hBc m μ) (by positivity))
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min (mul_le_mul_of_nonneg_left (hba m μ) (by positivity))
      le_rfl) (by positivity)) (mul_le_mul_of_nonneg_left (hca m μ) (by positivity))
  · have corollary_Q := hbz m (L.valuation_le_n.trans hm)
    have hc0 := hcz m (L.valuation_le_n.trans hm)
    have hz : ∀ x : ℝ≥0, min 0 x = 0 := fun x => min_eq_left zero_le
    funext μ
    simp [scaled_min_plus_add_def, corollary_Q, hc0, hz]

theorem scaled_difference_property (L : tensor_parameter_structure p n) : all_satisfy_predicate n (scaled_difference_def r L.a L.b) := by
  intro i
  obtain ⟨main_result_assembled_ultrametric_germ_davenport, ⟨q_expansion_image_ball, h_extra_bound_3⟩, hba, hbz⟩ := L.valuation_growth_b
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * q_expansion_image_ball), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ : ℝ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * L.b m μ - μ.toNNReal)
    exact measurable_const.mul ((measurable_const.mul (main_result_assembled_ultrametric_germ_davenport m)).sub measurable_real_toNNReal)
  · exact mul_le_mul_of_nonneg_left (tsub_le_self.trans (mul_le_mul_of_nonneg_left (h_extra_bound_3 m μ) (by positivity)))
      (by positivity)
  · exact mul_le_mul_of_nonneg_left (tsub_le_tsub_right (mul_le_mul_of_nonneg_left (hba m μ) (by positivity)) _)
      (by positivity)
  · have corollary_Q := hbz m (L.valuation_le_n.trans hm)
    funext μ
    simp [scaled_difference_def, corollary_Q]

theorem scaled_min_plus_add_property_p (L : tensor_parameter_structure p n) : modulus_growth_condition_sieve_constructions p (scaled_min_plus_add_def r L.a L.b L.c) := by
  intro i j μ _
  simp only [scaled_min_plus_add_def]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  have h' : ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) ≤ ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) :=
    Nat.cast_le.2 h
  exact add_le_add (mul_le_mul_of_nonneg_right h' (by positivity)) le_rfl

theorem restricted_element_exists (L : tensor_parameter_structure p n) : modulus_growth_condition_sieve_constructions p (scaled_difference_def r L.a L.b) := by
  intro i j μ _
  simp only [scaled_difference_def]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by positivity)

theorem restricted_element_succ_bound (L : tensor_parameter_structure p n) (i : Fin r) (l : ℕ) (μ : ℝ) :
    scaled_min_plus_add_def r L.a L.b L.c i.castSucc l μ ≤ scaled_min_plus_add_def r L.a L.b L.c i.succ l μ + μ.toNNReal := by
  simp only [scaled_min_plus_add_def]
  have h : r - ((i.castSucc : Fin (r + 1)) : ℕ) = r - ((i.succ : Fin (r + 1)) : ℕ) + 1 := by
    show r - (i : ℕ) = r - ((i : ℕ) + 1) + 1
    have := i.2
    omega
  rw [h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hm : min (L.a * L.b l μ) μ.toNNReal ≤ μ.toNNReal := min_le_right _ _
  calc _ = ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * min (L.a * L.b l μ) μ.toNNReal + L.a * L.c l μ +
        min (L.a * L.b l μ) μ.toNNReal := by ring
    _ ≤ _ := add_le_add le_rfl hm
omit [Fact p.Prime] in
private theorem measure_ae_mu_in_Ico : ∀ᵐ μ ∂(inverse_measure_on_Ico p), μ ∈ Set.Ico (1 : ℝ) p := by
  unfold inverse_measure_on_Ico
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

private theorem integrable_product_bounded_cone_scaled_decomposition {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ B) (hgB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ B) :
    Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ)) (inverse_measure_on_Ico p) := by
  obtain ⟨cross_coefficient_bilinear_form, hBf⟩ := hfB
  obtain ⟨derivation_wronskian_galois_invariance, hBg⟩ := hgB
  have coeff_lift_surjective : Measurable (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) := hf.indicator additive_combinatorics_sieve.Cone.cone_set_is_measurable
  have entropy_bound_m : Measurable (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) := hg.indicator additive_combinatorics_sieve.Cone.cone_set_is_measurable
  refine Integrable.of_bound (coeff_lift_surjective.coe_nnreal_real.mul entropy_bound_m.coe_nnreal_real).aestronglyMeasurable
    ((cross_coefficient_bilinear_form : ℝ) * derivation_wronskian_galois_invariance) ?_
  filter_upwards [measure_ae_mu_in_Ico (p := p)] with μ hμ
  have h1 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ ≤ cross_coefficient_bilinear_form := by
    unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
    exact (Set.indicator_le_self _ _ μ).trans (hBf μ hμ)
  have h2 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ ≤ derivation_wronskian_galois_invariance := by
    unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
    exact (Set.indicator_le_self _ _ μ).trans (hBg μ hμ)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' h1 h2

private theorem sum_cotangent_zero (r : ℕ) : ∑ i : Fin (r + 1), spectral_character_approximation.cone_evaluation_bounds.density_x r i = 0 := by
  have h2 : (∑ i : Fin (r + 1), ((i : ℕ) : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [spectral_character_approximation.cone_evaluation_bounds.density_x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  linarith

private theorem cotangent_antisymmetry (i : Fin (r + 1)) : spectral_character_approximation.cone_evaluation_bounds.density_x r (Fin.rev i) = -spectral_character_approximation.cone_evaluation_bounds.density_x r i := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
  have e : r + 1 - ((i : ℕ) + 1) = r - (i : ℕ) := by omega
  simp only [spectral_character_approximation.cone_evaluation_bounds.density_x, Fin.val_rev, e, Nat.cast_sub hi]
  ring
theorem main_energy_identity (L : tensor_parameter_structure p n) :
    3 * (cone_pairing_sum p n (scaled_min_plus_add_def r L.a L.b L.c) (tensor_entry_construction r L.a L.b L.c) +
      cone_pairing_sum_reversed p n (scaled_difference_def r L.a L.b) (tensor_entry_construction r L.a L.b L.c)) - weighted_cone_sum_cone_evaluation_bounds_3 p n (tensor_entry_construction r L.a L.b L.c) =
      cone_pairing_sum p n (tensor_entry_construction r L.a L.b L.c) (tensor_entry_construction r L.a L.b L.c) := by
  have h_stabilizes_eventually : all_satisfy_predicate n (scaled_min_plus_add_def r L.a L.b L.c) := scaled_min_plus_add_property L
  have fderiv_input : all_satisfy_predicate n (scaled_difference_def r L.a L.b) := scaled_difference_property L
  have h_bound_product : all_satisfy_predicate n (tensor_entry_construction r L.a L.b L.c) := chebyshev_energy_correction_bounds.transformed_lattice_is_chebyshev_energy_correction_bounds_2 L
  set Y := scaled_min_plus_add_def r L.a L.b L.c with hY
  set X := scaled_difference_def r L.a L.b with hX
  set K := tensor_entry_construction r L.a L.b L.c with hK
  have counting_indicator_finite : ∀ {T : mono_data r}, all_satisfy_predicate n T → ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, T i j μ ≤ B :=
    fun hT i j => by
      obtain ⟨-, ⟨B, hB⟩, -, -⟩ := hT i
      exact ⟨B, fun μ _ => hB j μ⟩
  have h_measurable_9 : ∀ {T : mono_data r}, all_satisfy_predicate n T → ∀ i j, Measurable (T i j) := fun hT i j => (hT i).1 j
  have equiv_gamma_in_lie_algebra : Measurable fun μ : ℝ => μ.toNNReal := measurable_real_toNNReal
  have h_spec_map_eq : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, (fun μ : ℝ => μ.toNNReal) μ ≤ B :=
    ⟨(p : ℝ).toNNReal, fun μ hμ => Real.toNNReal_le_toNNReal hμ.2.le⟩
  have full_sum_bounds_and_degree_inequality : ∀ i j, Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (Y i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ)) (inverse_measure_on_Ico p) :=
    fun i j => integrable_product_bounded_cone_scaled_decomposition (h_measurable_9 h_stabilizes_eventually i j) (h_measurable_9 h_bound_product i j) (counting_indicator_finite h_stabilizes_eventually i j) (counting_indicator_finite h_bound_product i j)
  have doubled_fin : ∀ i j, Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (X i j) μ : ℝ) *
      (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K (Fin.rev i) j) μ : ℝ)) (inverse_measure_on_Ico p) :=
    fun i j => integrable_product_bounded_cone_scaled_decomposition (h_measurable_9 fderiv_input i j) (h_measurable_9 h_bound_product _ j) (counting_indicator_finite fderiv_input i j) (counting_indicator_finite h_bound_product _ j)
  have index_type_sum_torus_fourier_theta_series : ∀ i j, Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) *
      (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (inverse_measure_on_Ico p) :=
    fun i j => integrable_product_bounded_cone_scaled_decomposition (h_measurable_9 h_bound_product i j) equiv_gamma_in_lie_algebra (counting_indicator_finite h_bound_product i j) h_spec_map_eq
  have rational_zmult_zero : ∀ i j, Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ)) (inverse_measure_on_Ico p) :=
    fun i j => integrable_product_bounded_cone_scaled_decomposition (h_measurable_9 h_bound_product i j) (h_measurable_9 h_bound_product i j) (counting_indicator_finite h_bound_product i j) (counting_indicator_finite h_bound_product i j)
  have existence_special_eigenvector : ∀ j μ, ∑ i : Fin (r + 1), (3 * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (Y i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ)) +
      3 * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (X i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K (Fin.rev i) j) μ : ℝ)) -
      2 * (spectral_character_approximation.cone_evaluation_bounds.density_x r i * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) =
      ∑ i : Fin (r + 1), (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) := by
    intro j μ
    by_cases hm : μ ∈ open_interval_one_to_p p
    swap
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hm]
    simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hm]
    by_cases hh : μ ∈ large_mu_set (L.a : ℝ)
    swap
    · have h0 : ∀ i, K i j μ = 0 := fun i => by
        simp only [hK, tensor_entry_construction]
        exact Set.indicator_of_notMem hh _
      simp [h0]
    have ha' : (0 : ℝ) < L.a := NNReal.coe_pos.2 L.a_pos
    have h_valuation_eq_2 : (0.76 : ℝ) * L.a ≤ μ := hh
    have hμ0 : 0 ≤ μ := by linarith
    have hB0 : (0 : ℝ) ≤ L.b j μ := NNReal.coe_nonneg _
    have valuation_compat_3 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
    obtain ⟨m, h_half_dim⟩ : ∃ m : ℝ, m = min ((L.a : ℝ) * (L.b j μ : ℝ)) μ := ⟨_, rfl⟩
    obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = max ((L.a : ℝ) * (L.b j μ : ℝ) - μ) 0 := ⟨_, rfl⟩
    obtain ⟨g, hgd⟩ : ∃ g : ℝ, g = correction_term_lattice_approximation_constructions (L.a : ℝ) L.b j μ := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + (r : ℝ) * (L.b j μ : ℝ) / 2) := ⟨_, rfl⟩
    have hg' : g = max 0 (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) := by rw [hgd, h_half_dim]; rfl
    have h_deriv_on_ratfunc : m + x = (L.a : ℝ) * (L.b j μ : ℝ) := by
      rw [h_half_dim, hxd]
      rcases le_total ((L.a : ℝ) * (L.b j μ : ℝ)) μ with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    have hgg : g * (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) = g ^ 2 := by
      rw [hg']
      rcases le_total (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) 0 with h | h
      · rw [max_eq_left h]; ring
      · rw [max_eq_right h]; ring
    have hg0 : 0 ≤ g := by rw [hg']; exact le_max_left _ _
    have h_valuation_bound : g ≤ 3 * (L.a : ℝ) * (L.b j μ : ℝ) := by
      rw [hg']
      refine max_le (by positivity) ?_
      have : m ≤ (L.a : ℝ) * (L.b j μ : ℝ) := by rw [h_half_dim]; exact min_le_left _ _
      linarith
    have hρ : ∀ i : Fin (r + 1), -((r : ℝ) / 2) ≤ spectral_character_approximation.cone_evaluation_bounds.density_x r i ∧ spectral_character_approximation.cone_evaluation_bounds.density_x r i ≤ (r : ℝ) / 2 := fun i => by
      have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
      have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [spectral_character_approximation.cone_evaluation_bounds.density_x]
      constructor <;> linarith
    have h_box_count_ineq : ∀ i, (K i j μ : ℝ) = A + g * spectral_character_approximation.cone_evaluation_bounds.density_x r i := fun i => by
      have e : K i j μ = (A + g * spectral_character_approximation.cone_evaluation_bounds.density_x r i).toNNReal := by
        rw [hA, hgd]
        simp only [hK, tensor_entry_construction]
        exact Set.indicator_of_mem hh _
      obtain ⟨h1, -⟩ := hρ i
      rw [e, Real.coe_toNNReal]
      rw [hA]
      nlinarith [mul_nonneg (sub_nonneg.2 h_valuation_bound) (show (0 : ℝ) ≤ (r : ℝ) / 2 by positivity),
        mul_nonneg hg0 (show 0 ≤ spectral_character_approximation.cone_evaluation_bounds.density_x r i + (r : ℝ) / 2 by linarith), mul_nonneg ha'.le valuation_compat_3]
    have h_aeval_eq_y : ∀ i : Fin (r + 1), (Y i j μ : ℝ) = ((r : ℝ) / 2 + spectral_character_approximation.cone_evaluation_bounds.density_x r i) * m + (L.a : ℝ) * L.c j μ :=
      fun i => by
        have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
        simp only [hY, scaled_min_plus_add_def, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_min,
          Real.coe_toNNReal _ hμ0, Nat.cast_sub hi, ← h_half_dim, spectral_character_approximation.cone_evaluation_bounds.density_x]
        ring
    have maps_to_approx : ∀ i : Fin (r + 1), (X i j μ : ℝ) = ((r : ℝ) / 2 + spectral_character_approximation.cone_evaluation_bounds.density_x r i) * x := fun i => by
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
      simp only [hX, scaled_difference_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub_def,
        Real.coe_toNNReal _ hμ0, Nat.cast_sub hi, ← hxd, spectral_character_approximation.cone_evaluation_bounds.density_x]
      ring
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (g := fun i => (3 * m * A + 3 * ((r : ℝ) / 2 * m + (L.a : ℝ) * L.c j μ) * g +
        3 * x * A - 3 * ((r : ℝ) / 2) * x * g - 2 * μ * A - 2 * A * g) * spectral_character_approximation.cone_evaluation_bounds.density_x r i) (fun i _ => by
        rw [h_aeval_eq_y i, maps_to_approx i, h_box_count_ineq i, h_box_count_ineq (Fin.rev i), cotangent_antisymmetry, Real.coe_toNNReal _ hμ0]
        linear_combination (3 * ((r : ℝ) / 2) * A - 3 * g * spectral_character_approximation.cone_evaluation_bounds.density_x r i ^ 2) * h_deriv_on_ratfunc +
          spectral_character_approximation.cone_evaluation_bounds.density_x r i ^ 2 * hgg - A * hA),
      ← Finset.mul_sum, sum_cotangent_zero, mul_zero]
  have hL : 3 * (cone_pairing_sum p n Y K + cone_pairing_sum_reversed p n X K) - weighted_cone_sum_cone_evaluation_bounds_3 p n K = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (3 * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (Y i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ)) +
      3 * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (X i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K (Fin.rev i) j) μ : ℝ)) -
      2 * (spectral_character_approximation.cone_evaluation_bounds.density_x r i * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂inverse_measure_on_Ico p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1),
        (3 * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (Y i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ)) +
        3 * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (X i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K (Fin.rev i) j) μ : ℝ)) -
        2 * (spectral_character_approximation.cone_evaluation_bounds.density_x r i * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂inverse_measure_on_Ico p =
        ∑ i : Fin (r + 1), (3 * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (Y i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j)) +
          3 * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (X i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K (Fin.rev i) j)) -
          2 * (spectral_character_approximation.cone_evaluation_bounds.density_x r i * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ : ℝ => μ.toNNReal))) := fun j => by
      have hI : ∀ i, Integrable (fun μ => 3 * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (Y i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ)) +
          3 * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (X i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K (Fin.rev i) j) μ : ℝ))) (inverse_measure_on_Ico p) :=
        fun i => ((full_sum_bounds_and_degree_inequality i j).const_mul 3).add ((doubled_fin i j).const_mul 3)
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub (hI i) (((index_type_sum_torus_fourier_theta_series i j).const_mul (spectral_character_approximation.cone_evaluation_bounds.density_x r i)).const_mul 2),
          integral_add ((full_sum_bounds_and_degree_inequality i j).const_mul 3) ((doubled_fin i j).const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      · intro i _
        exact (hI i).sub (((index_type_sum_torus_fourier_theta_series i j).const_mul (spectral_character_approximation.cone_evaluation_bounds.density_x r i)).const_mul 2)
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    unfold cone_pairing_sum_reversed cone_pairing_sum weighted_cone_sum_cone_evaluation_bounds_3 additive_combinatorics_sieve.Cone.cross_sum_p_adic
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add, Function.comp_apply]
  have hR : cone_pairing_sum p n K K = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) ∂inverse_measure_on_Ico p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1), (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) ∂inverse_measure_on_Ico p =
        ∑ i : Fin (r + 1), inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j)) := fun j => by
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact rational_zmult_zero i j
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ => existence_special_eigenvector j μ)
private theorem zero_cone_scaled_decomposition {Γ : Type} (Y : product_finite_type → Γ) : stabilizer_of_coloring Y (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]

theorem main_variance_inequality_cone_scaled_decomposition (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : tensor_parameter_structure p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → option_int_type)
    (hℓ : ∀ v, (ℓ v).mk_word p = v) {Δ : Type} {Z' : product_finite_type → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, stabilizer_of_coloring Z' (y v)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (h_sets_eq : Indep Z Z') (s : option_int_type) :
    norm_from_origin (cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s) ^ 2 ≤
      inner_product_form (convolution_mixture S L r N ℓ y Z s) (cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s) := by
  classical
  have h_stabilizes_eventually : all_satisfy_predicate n (scaled_min_plus_add_def r L.a L.b L.c) := scaled_min_plus_add_property L
  have fderiv_input : all_satisfy_predicate n (scaled_difference_def r L.a L.b) := scaled_difference_property L
  have h_bound_product : all_satisfy_predicate n (tensor_entry_construction r L.a L.b L.c) := chebyshev_energy_correction_bounds.transformed_lattice_is_chebyshev_energy_correction_bounds_2 L
  have mem_range_fn : nondecreasing_with_shifted_j p (tensor_entry_construction r L.a L.b L.c) := chebyshev_energy_correction_bounds.transformed_lattice_is_chebyshev_energy_correction_bounds_3 L
  obtain ⟨u, hud⟩ : ∃ u : OnePoint (ZMod p) → W.M.F, u = fun v => if v ∈ N then y v else 0 := ⟨_, rfl⟩
  have hu : ∀ v, exists_coloring_stabilizer_probabilistic_independence_bounds_3 (u v) := by
    intro v
    rw [hud]
    dsimp only
    split_ifs with boolean_component_weight
    · exact (hy v boolean_component_weight).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer h_sets_eq.2.1
    · exact ⟨∅, zero_cone_scaled_decomposition _⟩
  have key := spectral_character_approximation.cone_evaluation_bounds.sum_lower_bound_approximation_cone_evaluation_bounds_3 S hW hn one_point_weighted_sum_probabilistic_independence_bounds h_bound_product mem_range_fn N (fun _ => scaled_min_plus_add_def r L.a L.b L.c)
    (fun _ => scaled_difference_def r L.a L.b) (fun _ => h_stabilizes_eventually) (fun _ => fderiv_input) (fun _ => restricted_element_exists L)
    (fun _ i l μ _ _ => restricted_element_succ_bound L i l μ) ℓ ℓ hℓ hℓ (fun _ _ => scaled_min_plus_add_property_p L) u hu s
  simp only [Finset.sum_const, hN, nsmul_eq_mul, Nat.cast_ofNat] at key
  have almost_every : fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S n (scaled_min_plus_add_def r L.a L.b L.c) Z (ℓ v) ⊞₂ cone_family_by_option_int S n (scaled_difference_def r L.a L.b) Z (ℓ v) ⊞₂
      u v) (s.mk_word p) = convolution_mixture S L r N ℓ y Z s := by
    unfold convolution_mixture
    apply lipschitz_homomorphism_fiber_function.sum_congr_fun
    intro v boolean_component_weight
    rw [scalar_mul_decomposition, cone_eval_additive S h_stabilizes_eventually fderiv_input one_point_weighted_sum_probabilistic_independence_bounds]
    simp only [hud, if_pos boolean_component_weight]
  have hn2 : norm_from_origin (cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s) ^ 2 = cone_pairing_sum p n (tensor_entry_construction r L.a L.b L.c) (tensor_entry_construction r L.a L.b L.c) := by
    rw [← spectral_character_approximation.cone_evaluation_bounds.cross_eval_same_residue S h_bound_product h_bound_product one_point_weighted_sum_probabilistic_independence_bounds s]
    unfold inner_product_form
    rw [dist_self]
    ring
  rw [hn2, ← main_energy_identity L, ← almost_every]
  exact key

end spectral_character_approximation.lattice_approximation_constructions.cone_scaled_decomposition

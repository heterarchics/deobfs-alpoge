module
public import Proofs.binomial_cone_transform
public import Proofs.gamma_bound_majorant
public import Proofs.measure_partition_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.measure_partition_bounds

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

def normalized_coefficient (a : mono_data r) (μ : ℝ) : Fin (r + 1) → ℕ → ℝ≥0 := fun i j => a i j μ / μ.toNNReal

set_option maxHeartbeats 800000 in
theorem field_large_sieve_bound_2 (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {J : Type} [Fintype J] (a : J → mono_data r)
    (ha : ∀ j, all_satisfy_predicate n (a j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ) (μ : ι → ℝ),
      (∀ k, IsOpen (U k) ∧ U k ⊆ open_interval_one_to_p p ∧ ∃ lam : ℝ≥0, valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace (U k)) lam) ∧ Pairwise (Function.onFun Disjoint U) ∧
      (∀ k, ∃ lo : ℝ, 0 < lo ∧ U k ⊆ Set.Icc lo ((1 + δ) * lo)) ∧ (∀ k, μ k ∈ U k) ∧
      ∀ j, ∑ i, additive_combinatorics_sieve.Cone.defect_log p n (a j i) (∑ k, scalar_multiple_of_set_sequence (normalized_coefficient (a j) (μ k)) (U k) i) ≤ δ := by
  classical
  have support_interval_eq : open_interval_one_to_p p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h_support_measurable : MeasurableSet (open_interval_one_to_p p) := by rw [support_interval_eq]; exact measurableSet_Ioo
  have hb : ∀ q : J × Fin (r + 1), ∃ B : ℝ≥0, ∀ m μ, a q.1 q.2 m μ ≤ B := fun q => (ha q.1 q.2).2.1
  choose matrix_entrywise_norm_bound_p_adic_valuation_galois_2 h_b_ne_zero using hb
  set B : ℝ≥0 := ∑ q, matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q with b_def
  have hB : ∀ j i m μ, a j i m μ ≤ B := fun j i m μ =>
    (h_b_ne_zero (j, i) m μ).trans (Finset.single_le_sum (fun q _ => zero_le) (Finset.mem_univ (j, i)))
  set C : ℝ := (B : ℝ) * (1 + p) with hC
  set ε0 : ℝ := δ / ((r + 1) * n + 1) with h_epsilon_def
  have hε0 : 0 < ε0 := by positivity
  set h_radius_3 : ℝ := min (1 / p) (ε0 / (2 * p ^ 2)) with h_delta_def_2
  have epsilon_minus_one_mem : 0 < h_radius_3 := lt_min (by positivity) (by positivity)
  set h : ℝ := δ / 3 with h_sum_eq_7
  have hh : 0 < h := by positivity
  let g : Option (J × Fin (r + 1) × Fin n) → ℝ → ℝ := fun o μ =>
    o.elim (μ / h) fun t => (a t.1 t.2.1 t.2.2 μ : ℝ) / μ / h_radius_3
  have hgm : ∀ o, Measurable (g o) := by
    intro o
    cases o with
    | none => exact measurable_id.div_const _
    | some t => exact (((ha t.1 t.2.1).1 t.2.2).coe_nnreal_real.div measurable_id).div_const _
  have hgb : ∀ o, ∃ B' : ℝ, ∀ μ ∈ open_interval_one_to_p p, |g o μ| ≤ B' := by
    intro o
    cases o with
    | none =>
      refine ⟨p / h, fun μ hμ => ?_⟩
      rw [support_interval_eq] at hμ
      change |μ / h| ≤ p / h
      rw [abs_of_pos (div_pos (by linarith [hμ.1]) hh)]
      exact div_le_div_of_nonneg_right hμ.2.le hh.le
    | some t =>
      refine ⟨B / h_radius_3, fun μ hμ => ?_⟩
      rw [support_interval_eq] at hμ
      change |(a t.1 t.2.1 t.2.2 μ : ℝ) / μ / h_radius_3| ≤ B / h_radius_3
      have h0 : 0 ≤ (a t.1 t.2.1 t.2.2 μ : ℝ) / μ / h_radius_3 :=
        div_nonneg (div_nonneg (NNReal.coe_nonneg _) (by linarith [hμ.1])) epsilon_minus_one_mem.le
      rw [abs_of_nonneg h0]
      refine div_le_div_of_nonneg_right ?_ epsilon_minus_one_mem.le
      exact (div_le_self (NNReal.coe_nonneg _) hμ.1.le).trans (NNReal.coe_le_coe.2 (hB _ _ _ _))
  obtain ⟨h_coeff_2, _, V, h_finite_dim_sub, deriv_norm_bound, hVU, hfl⟩ := measurable_partition_integer_valued h_support_measurable g hgm hgb
  choose generator_map_basis_enumeration_generator_decomposition hzf using hfl
  set h_eps_prop : ℝ := ε0 / (2 * (C ^ 2 + 1) * (Fintype.card h_coeff_2 + 1)) with delta_def_2
  have hε2 : 0 < h_eps_prop := by positivity
  have h_mem_nhds_2 : ∀ σ, V σ ⊆ open_interval_one_to_p p := fun σ => hVU ▸ Set.subset_iUnion V σ
  have hK : ∀ σ, ∃ K ⊆ V σ, IsCompact K ∧ volume (V σ \ K) < ENNReal.ofReal h_eps_prop := by
    intro σ
    refine (h_finite_dim_sub σ).exists_isCompact_sdiff_lt ?_ (by simpa using hε2)
    refine ne_top_of_le_ne_top (b := volume (Set.Ioo 1 (p : ℝ))) ?_
      (measure_mono ((h_mem_nhds_2 σ).trans support_interval_eq.le))
    simp [Real.volume_Ioo]
  choose K hKV hKc h_algebra_map using hK
  have h_compact_covering : Pairwise (Function.onFun Disjoint K) := fun σ τ kernel_nonzero_2 => (deriv_norm_bound kernel_nonzero_2).mono (hKV σ) (hKV τ)
  obtain ⟨Wo, h_is_open_w, zero_le_w_mul_d⟩ := pairwise_disjoint_compact_open_expansion K hKc h_compact_covering
  let ι := {σ : h_coeff_2 // (K σ).Nonempty}
  let closure_under_ops_2 : ι → ℝ := fun k => k.2.some
  let U : ι → Set ℝ := fun k =>
    Wo k.1 ∩ open_interval_one_to_p p ∩ Set.Ioo (h * (generator_map_basis_enumeration_generator_decomposition none k.1 - 1)) (h * (generator_map_basis_enumeration_generator_decomposition none k.1 + 2))
  have param_in_u : ∀ (σ : h_coeff_2) (μ : ℝ) (hμ : μ ∈ K σ), μ ∈ U ⟨σ, ⟨μ, hμ⟩⟩ := by
    intro σ μ hμ
    have hV := hKV σ hμ
    have hfl := hzf none σ μ hV
    have h1 := Int.floor_le (μ / h)
    have h2 := Int.lt_floor_add_one (μ / h)
    change ⌊μ / h⌋ = _ at hfl
    rw [hfl] at h1 h2
    have e1 : h * generator_map_basis_enumeration_generator_decomposition none σ ≤ μ := by rw [le_div_iff₀ hh] at h1; linarith
    have e2 : μ < h * (generator_map_basis_enumeration_generator_decomposition none σ + 1) := by rw [div_lt_iff₀ hh] at h2; linarith
    exact ⟨⟨((h_is_open_w σ).2 hμ), h_mem_nhds_2 σ hV⟩, by nlinarith, by nlinarith⟩
  have mem_u_all_k : ∀ k, closure_under_ops_2 k ∈ U k := fun k => param_in_u k.1 _ k.2.some_mem
  have hUI : ∀ k, U k ⊆ Set.Ioo 1 (p : ℝ) := fun k μ hμ => support_interval_eq ▸ hμ.1.2
  have pairwise_disjoint_x : Pairwise (Function.onFun Disjoint U) := by
    intro k l exists_compatible_beta
    have : k.1 ≠ l.1 := fun e => exists_compatible_beta (Subtype.ext e)
    exact (zero_le_w_mul_d this).mono (fun μ hμ => hμ.1.1) (fun μ hμ => hμ.1.1)
  have h_nonvanishing_5 : ∀ j i m k, normalized_coefficient (a j) (closure_under_ops_2 k) i m ≤ B := by
    intro j i m k
    have h1 : 1 < closure_under_ops_2 k := (hUI k (mem_u_all_k k)).1
    have h_coeff_eq_5 : (1 : ℝ≥0) ≤ (closure_under_ops_2 k).toNNReal := by simpa using Real.toNNReal_le_toNNReal h1.le
    exact (div_le_self zero_le h_coeff_eq_5).trans (hB _ _ _ _)

  refine ⟨ι, inferInstance, U, closure_under_ops_2, fun k => ?_, pairwise_disjoint_x, fun k => ?_, mem_u_all_k, fun j => ?_⟩
  · have hUo : IsOpen (U k) := ((h_is_open_w k.1).1.inter (by rw [support_interval_eq]; exact isOpen_Ioo)).inter isOpen_Ioo
    have h_subset_support : U k ⊆ open_interval_one_to_p p := fun μ hμ => hμ.1.2
    exact ⟨hUo, h_subset_support, (p : ℝ).toNNReal,
      ⟨integrable_indicator_set hUo.measurableSet h_subset_support, cone_measure_le_p (hUI k), indicator_positive_on_open_subset hUo ⟨closure_under_ops_2 k, mem_u_all_k k⟩ (hUI k)⟩⟩
  · refine ⟨max (h * (generator_map_basis_enumeration_generator_decomposition none k.1 - 1)) 1, by positivity, fun μ hμ => ⟨?_, ?_⟩⟩
    · exact max_le hμ.2.1.le (hUI k hμ).1.le
    · have hm1 : (1 : ℝ) ≤ max (h * (generator_map_basis_enumeration_generator_decomposition none k.1 - 1)) 1 := le_max_right _ _
      have exponential_inverse_for_level_two : h * (generator_map_basis_enumeration_generator_decomposition none k.1 - 1) ≤ max (h * (generator_map_basis_enumeration_generator_decomposition none k.1 - 1)) 1 := le_max_left _ _
      have m_ge_three := mul_le_mul_of_nonneg_left hm1 hδ.le
      have d_pow_ineq := hμ.2.2
      nlinarith
  · have hG : ∀ i m μ, (∑ k, scalar_multiple_of_set_sequence (normalized_coefficient (a j) (closure_under_ops_2 k)) (U k) i) m μ =
        ∑ k, normalized_coefficient (a j) (closure_under_ops_2 k) i m * combined_subspace (U k) μ := by
      intro i m μ
      simp only [Finset.sum_apply, scalar_multiple_of_set_sequence, Pi.smul_apply, smul_eq_mul]
    let Z : Set ℝ := open_interval_one_to_p p \ ⋃ σ, K σ
    have digit_weighted_surjective : MeasurableSet Z := h_support_measurable.diff (MeasurableSet.iUnion fun σ => (hKc σ).isClosed.measurableSet)
    have hfin := measure_is_finite_measure_partition_bounds (p := p)
    have h_le_to_nat : (inverse_measure_on_Ico p).real Z ≤ ε0 / (2 * (C ^ 2 + 1)) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      have hsub : Z ∩ Set.Ico 1 (p : ℝ) ⊆ ⋃ σ, V σ \ K σ := by
        intro μ hμ
        have h_is_integral_13 : μ ∈ ⋃ σ, V σ := hVU ▸ hμ.1.1
        obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 h_is_integral_13
        exact Set.mem_iUnion.2 ⟨σ, hσ, fun hK => hμ.1.2 (Set.mem_iUnion.2 ⟨σ, hK⟩)⟩
      calc inverse_measure_on_Ico p Z ≤ volume (Z ∩ Set.Ico 1 (p : ℝ)) := measure_bound_on_interval_measure_partition_bounds Z digit_weighted_surjective
        _ ≤ volume (⋃ σ, V σ \ K σ) := measure_mono hsub
        _ ≤ ∑ σ, volume (V σ \ K σ) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _σ : h_coeff_2, ENNReal.ofReal h_eps_prop := Finset.sum_le_sum fun σ _ => (h_algebra_map σ).le
        _ = ENNReal.ofReal (Fintype.card h_coeff_2 * h_eps_prop) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (ε0 / (2 * (C ^ 2 + 1))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : ((Fintype.card h_coeff_2 : ℝ) + 1) * h_eps_prop = ε0 / (2 * (C ^ 2 + 1)) := by
            rw [delta_def_2]; field_simp
          nlinarith

    have log_height_bound : ∀ (i : Fin (r + 1)) (m : ℕ), m < n →
        l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a j i m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((∑ k, scalar_multiple_of_set_sequence (normalized_coefficient (a j) (closure_under_ops_2 k)) (U k) i) m)) ≤ ε0 := by
      intro i m hm
      have existence_special_eigenvector : ∀ μ, ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a j i m) μ : ℝ) - additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((∑ k, scalar_multiple_of_set_sequence (normalized_coefficient (a j) (closure_under_ops_2 k)) (U k) i) m) μ) ^ 2
          ≤ (p * h_radius_3) ^ 2 + C ^ 2 * Z.indicator 1 μ := by
        intro μ
        by_cases complex_structure_sq : μ ∈ open_interval_one_to_p p
        swap
        · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem complex_structure_sq, NNReal.coe_zero, sub_zero]
          have : 0 ≤ C ^ 2 * Z.indicator 1 μ :=
            mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          nlinarith [sq_nonneg ((p : ℝ) * h_radius_3)]
        simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem complex_structure_sq]
        rw [hG]
        have hμ1 : 1 < μ := (support_interval_eq ▸ complex_structure_sq).1
        have hμp : μ < p := (support_interval_eq ▸ complex_structure_sq).2
        by_cases exists_sigma_mem : ∃ σ, μ ∈ K σ
        · obtain ⟨σ, hσ⟩ := exists_sigma_mem
          have one_point_weighted_sum_probabilistic_independence_bounds : μ ∉ Z := fun hz => hz.2 (Set.mem_iUnion.2 ⟨σ, hσ⟩)
          rw [Set.indicator_of_notMem one_point_weighted_sum_probabilistic_independence_bounds, mul_zero, add_zero]
          let k : ι := ⟨σ, μ, hσ⟩
          rw [sum_indicator_at_member pairwise_disjoint_x _ (param_in_u σ μ hσ : μ ∈ U k)]
          have mem_support_sum : closure_under_ops_2 k ∈ K σ := k.2.some_mem
          have from_membership : 1 < closure_under_ops_2 k := (hUI k (mem_u_all_k k)).1
          have e1 := hzf (some (j, i, ⟨m, hm⟩)) σ μ (hKV σ hσ)
          have e2 := hzf (some (j, i, ⟨m, hm⟩)) σ (closure_under_ops_2 k) (hKV σ mem_support_sum)
          have hlt := Int.abs_sub_lt_one_of_floor_eq_floor (e1.trans e2.symm)
          change |(a j i m μ : ℝ) / μ / h_radius_3 - (a j i m (closure_under_ops_2 k) : ℝ) / (closure_under_ops_2 k) / h_radius_3| < 1 at hlt
          rw [← sub_div, abs_div, abs_of_pos epsilon_minus_one_mem, div_lt_one epsilon_minus_one_mem] at hlt
          have hc : ((normalized_coefficient (a j) (closure_under_ops_2 k) i m * μ.toNNReal : ℝ≥0) : ℝ) = (a j i m (closure_under_ops_2 k) : ℝ) / closure_under_ops_2 k * μ := by
            simp only [normalized_coefficient, NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ closure_under_ops_2 k),
              Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
          rw [hc]
          have habs : |(a j i m μ : ℝ) - (a j i m (closure_under_ops_2 k) : ℝ) / closure_under_ops_2 k * μ| ≤ p * h_radius_3 := by
            have : (a j i m μ : ℝ) - (a j i m (closure_under_ops_2 k) : ℝ) / closure_under_ops_2 k * μ =
                ((a j i m μ : ℝ) / μ - (a j i m (closure_under_ops_2 k) : ℝ) / closure_under_ops_2 k) * μ := by
              rw [sub_mul, div_mul_cancel₀ _ (by linarith : μ ≠ 0)]
            rw [this, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < μ)]
            nlinarith [abs_nonneg ((a j i m μ : ℝ) / μ - (a j i m (closure_under_ops_2 k) : ℝ) / closure_under_ops_2 k)]
          calc _ = |(a j i m μ : ℝ) - (a j i m (closure_under_ops_2 k) : ℝ) / closure_under_ops_2 k * μ| ^ 2 := (sq_abs _).symm
            _ ≤ (p * h_radius_3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        · have one_point_weighted_sum_probabilistic_independence_bounds : μ ∈ Z := ⟨complex_structure_sq, fun hu => exists_sigma_mem (Set.mem_iUnion.1 hu)⟩
          rw [Set.indicator_of_mem one_point_weighted_sum_probabilistic_independence_bounds, Pi.one_apply, mul_one]
          have h_dim_bound_6 : (∑ k, normalized_coefficient (a j) (closure_under_ops_2 k) i m * combined_subspace (U k) μ) ≤ B * (p : ℝ).toNNReal := by
            by_cases hU : ∃ k, μ ∈ U k
            · obtain ⟨k, hk⟩ := hU
              rw [sum_indicator_at_member pairwise_disjoint_x _ hk]
              exact mul_le_mul' (h_nonvanishing_5 j i m k) (Real.toNNReal_le_toNNReal (hUI k hk).2.le)
            · rw [sum_indicator_outside_all _ fun k hk => hU ⟨k, hk⟩]
              exact zero_le
          have h_extra_36 : ((∑ k, normalized_coefficient (a j) (closure_under_ops_2 k) i m * combined_subspace (U k) μ : ℝ≥0) : ℝ) ≤ B * p := by
            have := NNReal.coe_le_coe.2 h_dim_bound_6
            rwa [NNReal.coe_mul, Real.coe_toNNReal _ hp0.le] at this
          have h_min_spec := NNReal.coe_nonneg (∑ k, normalized_coefficient (a j) (closure_under_ops_2 k) i m * combined_subspace (U k) μ)
          have hA := NNReal.coe_le_coe.2 (hB j i m μ)
          have h_poly_coeff_nonneg := NNReal.coe_nonneg (a j i m μ)
          have hB0 := NNReal.coe_nonneg B
          have hsq : ((a j i m μ : ℝ) - (∑ k, normalized_coefficient (a j) (closure_under_ops_2 k) i m * combined_subspace (U k) μ : ℝ≥0)) ^ 2 ≤ C ^ 2 := by
            refine sq_le_sq' ?_ ?_ <;> rw [hC] <;> nlinarith
          nlinarith [sq_nonneg ((p : ℝ) * h_radius_3)]
      have bound_le_inv_p : h_radius_3 ≤ 1 / p := min_le_left _ _
      have h_le_eps_bound : h_radius_3 ≤ ε0 / (2 * p ^ 2) := min_le_right _ _
      have hu1 : (p : ℝ) * h_radius_3 ≤ 1 := by
        calc (p : ℝ) * h_radius_3 ≤ p * (1 / p) := mul_le_mul_of_nonneg_left bound_le_inv_p hp0.le
          _ = 1 := by field_simp
      have hu2 : (p : ℝ) * h_radius_3 ≤ ε0 / (2 * p) := by
        calc (p : ℝ) * h_radius_3 ≤ p * (ε0 / (2 * p ^ 2)) := mul_le_mul_of_nonneg_left h_le_eps_bound hp0.le
          _ = ε0 / (2 * p) := by field_simp
      have hu0 : 0 ≤ (p : ℝ) * h_radius_3 := by positivity
      have hL := measure_total_mass_bound (p := p)
      have l_pos : 0 ≤ (inverse_measure_on_Ico p).real Set.univ := measureReal_nonneg
      have h_z_nonneg : 0 ≤ (inverse_measure_on_Ico p).real Z := measureReal_nonneg
      have hi1 : Integrable (fun μ => C ^ 2 * Z.indicator (1 : ℝ → ℝ) μ) (inverse_measure_on_Ico p) :=
        ((integrable_const (1 : ℝ)).indicator digit_weighted_surjective).const_mul _
      have hint : Integrable (fun μ => (p * h_radius_3) ^ 2 + C ^ 2 * Z.indicator (1 : ℝ → ℝ) μ) (inverse_measure_on_Ico p) :=
        (integrable_const _).add hi1
      unfold l2_distance_squared
      calc _ ≤ ∫ μ, ((p * h_radius_3) ^ 2 + C ^ 2 * Z.indicator 1 μ) ∂inverse_measure_on_Ico p :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
              (Filter.Eventually.of_forall existence_special_eigenvector)
        _ = (p * h_radius_3) ^ 2 * (inverse_measure_on_Ico p).real Set.univ + C ^ 2 * (inverse_measure_on_Ico p).real Z := by
          rw [integral_add (integrable_const _) hi1,
            integral_const, integral_const_mul, integral_indicator_one digit_weighted_surjective, smul_eq_mul]
          ring
        _ ≤ ε0 / 2 + ε0 / 2 := by
          refine add_le_add ?_ ?_
          · have s1 : (p * h_radius_3) ^ 2 * (inverse_measure_on_Ico p).real Set.univ ≤ (p * h_radius_3) * p := by
              nlinarith [mul_le_mul_of_nonneg_left hL hu0, mul_nonneg hu0 l_pos]
            have s2 : (p * h_radius_3) * p ≤ ε0 / (2 * p) * p := mul_le_mul_of_nonneg_right hu2 hp0.le
            have main_theorem_chain_2_main_implication_chains : ε0 / (2 * p) * p = ε0 / 2 := by field_simp
            linarith
          · have s1 : C ^ 2 * (inverse_measure_on_Ico p).real Z ≤ (C ^ 2 + 1) * (inverse_measure_on_Ico p).real Z := by nlinarith
            have s2 := mul_le_mul_of_nonneg_left h_le_to_nat (by positivity : (0 : ℝ) ≤ C ^    2 + 1)
            have main_theorem_chain_2_main_implication_chains : (C ^ 2 + 1) * (ε0 / (2 * (C ^ 2 + 1))) = ε0 / 2 := by field_simp
            linarith
        _ = ε0 := by ring
    calc ∑ i, additive_combinatorics_sieve.Cone.defect_log p n (a j i) (∑ k, scalar_multiple_of_set_sequence (normalized_coefficient (a j) (closure_under_ops_2 k)) (U k) i)
        ≤ ∑ _i : Fin (r + 1), ∑ _m ∈ Finset.range n, ε0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [additive_combinatorics_sieve.Cone.defect_log]
          exact Finset.sum_le_sum fun m hm => log_height_bound i m (Finset.mem_range.1 hm)
      _ = ((r : ℝ) + 1) * n * ε0 := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ δ := by
          have hden : (0 : ℝ) < ((r : ℝ) + 1) * n + 1 := by positivity
          have e : (((r : ℝ) + 1) * n + 1) * ε0 = δ := by rw [h_epsilon_def]; exact mul_div_cancel₀ δ hden.ne'
          nlinarith

theorem normalized_coefficient_satisfies_bound {a : mono_data r} (ha : all_satisfy_predicate n a) (μ : ℝ) : antitone_finitely_supported n (normalized_coefficient a μ) := by
  refine ⟨fun i => antitone_nat_of_succ_le fun j => ?_, fun i j hj => ?_⟩
  · exact div_le_div_of_nonneg_right ((ha i).2.2.1 j μ) zero_le
  · simp only [normalized_coefficient, (ha i).2.2.2 j hj, Pi.zero_apply, zero_div]

end spectral_character_approximation.cone_evaluation_bounds

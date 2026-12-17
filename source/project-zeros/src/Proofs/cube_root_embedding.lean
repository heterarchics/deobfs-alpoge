module
public import Proofs.three_point_sieve
public import Proofs.cone_evaluation_sieve
public import Proofs.coprime_polynomial_discrepancy
public import Proofs.cone_set_integrability
public import Proofs.spectrum_truncation
public import Proofs.p_adic_grid_measure
public import Proofs.add_circle_log_map

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.orthogonal_cone_family

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}

theorem cube_root_embedding_injective : Function.Injective fun v : Fin 3 => option_int_type.mk_word p (Q_to_B v) := by
  intro i j h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  fin_cases i <;> fin_cases j <;> simp [option_int_type.mk_word, Q_to_B] at h ⊢
  all_goals first | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)

theorem left_inverse_of_cube_root (v : Fin 3) : three_point_index p (option_int_type.mk_word p (Q_to_B v)) = v := by
  have hinj := cube_root_embedding_injective (p := p)
  unfold three_point_index
  split_ifs with h0 h1
  · exact (hinj h0).symm
  · exact (hinj h1).symm
  · fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl

theorem sum_reindex_by_cube_root {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    ∑ x ∈ three_point_set_sieve_constructions p, f (three_point_index p x) = ∑ v, f v := by
  classical
  unfold three_point_set_sieve_constructions
  rw [Finset.sum_image (fun a _ b _ h => cube_root_embedding_injective h)]
  exact Finset.sum_congr rfl fun v _ => by rw [left_inverse_of_cube_root]

theorem cube_root_set_cardinality : (three_point_set_sieve_constructions p).card = 3 := by
  classical
  unfold three_point_set_sieve_constructions
  rw [Finset.card_image_of_injective _ cube_root_embedding_injective]
  simp

theorem roundtrip_cube_root_on_set {x : OnePoint (ZMod p)} (hx : x ∈ three_point_set_sieve_constructions p) : option_int_type.mk_word p (Q_to_B (three_point_index p x)) = x := by
  classical
  unfold three_point_set_sieve_constructions at hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  rw [left_inverse_of_cube_root]

def one_point_zmod_to_int (p : ℕ) (x : OnePoint (ZMod p)) : option_int_type :=
  open Classical in
  if x ∈ three_point_set_sieve_constructions p then Q_to_B (three_point_index p x) else Option.map (fun k : ZMod p => ((k.val : ℕ) : ℤ)) x

theorem one_point_zmod_roundtrip (x : OnePoint (ZMod p)) : option_int_type.mk_word p (one_point_zmod_to_int p x) = x := by
  classical
  unfold one_point_zmod_to_int
  split_ifs with hx
  · exact roundtrip_cube_root_on_set hx
  · cases x with
    | infty => rfl
    | coe k =>
      show ((((k.val : ℕ) : ℤ) : ZMod p) : OnePoint (ZMod p)) = (k : OnePoint (ZMod p))
      simp

theorem cone_indicator_membership {J : Set ℝ} (left_kernel_of_one_minus_eps : MeasurableSet J) (t : ℝ≥0) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • additive_combinatorics_sieve.Cone.truncate_at_j n (J.indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun m => ?_, ⟨t, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [additive_combinatorics_sieve.Cone.truncate_at_j, Pi.smul_def]
    split_ifs
    · exact (measurable_const.indicator left_kernel_of_one_minus_eps).const_smul t
    · simpa using measurable_const
  · simp only [Pi.smul_apply, additive_combinatorics_sieve.Cone.truncate_at_j, smul_eq_mul]
    split_ifs
    · by_cases h : μ ∈ J <;> simp [Set.indicator, h]
    · simp
  · simp only [Pi.smul_apply, additive_combinatorics_sieve.Cone.truncate_at_j, smul_eq_mul]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd (by omega) ‹¬ m < n› | simp
  · funext μ
    simp [additive_combinatorics_sieve.Cone.truncate_at_j, show ¬ m < n by omega]

theorem cone_base_case : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem cone_scaled_sum_decomposition (γ : ℝ → ℝ≥0) (s t : ℝ≥0) :
    additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (s • additive_combinatorics_sieve.Cone.truncate_at_j n γ) (t • additive_combinatorics_sieve.Cone.truncate_at_j n γ) =
      n * ((s : ℝ) * t * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p γ) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p γ)) := by
  unfold additive_combinatorics_sieve.Cone.cross_sum_p_adic
  rw [Finset.sum_congr rfl (g := fun _ => (s : ℝ) * t * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p γ) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p γ)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  intro i hi
  have hi' : i < n := Finset.mem_range.1 hi
  simp only [Pi.smul_apply, additive_combinatorics_sieve.Cone.truncate_at_j, if_pos hi', inner_product_module_map_teichmuller, ← integral_const_mul]
  congr 1
  funext μ
  by_cases h : μ ∈ open_interval_one_to_p p <;> simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, h] <;> ring

theorem fin_sum_descending (r : ℕ) : ∑ i : Fin (r + 1), (((r - (i : ℕ) : ℕ) : ℝ)) = r * (r + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (((r - i : ℕ) : ℝ))) (r + 1), ← Nat.cast_sum]
  have h1 : ∑ j ∈ Finset.range (r + 1), (r - j) = ∑ j ∈ Finset.range (r + 1), j := by
    have := Finset.sum_range_reflect (fun j => j) (r + 1)
    simpa using this
  have h2 := Finset.sum_range_id_mul_two (r + 1)
  rw [h1]
  have h3 : ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℝ) * 2 = (r + 1) * r := by
    exact_mod_cast h2
  linarith

theorem sum_E_formula (r : ℕ) : ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i = 0 := by
  unfold cone_evaluation_bounds.density_x
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
  have h2 := Finset.sum_range_id_mul_two (r + 1)
  have h3 : ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℝ) * 2 = (r + 1) * r := by
    exact_mod_cast h2
  push_cast at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem submodule_rank_difference_square_bound (r : ℕ) (i : Fin (r + 1)) : cone_evaluation_bounds.density_x r i ^ 2 ≤ (r : ℝ) ^ 2 := by
  unfold cone_evaluation_bounds.density_x
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  nlinarith

theorem weight_nonneg_sum_two : (∀ v, 0 ≤ complement_weight v ∧ complement_weight v ≤ 1) ∧ ∑ v, complement_weight v = 2 := by
  refine ⟨fun v => ?_, ?_⟩
  · fin_cases v <;> simp [complement_weight, A] <;> norm_num
  · simp [complement_weight, A, Fin.sum_univ_three]; norm_num

theorem integral_of_opaque_function_equals_log_p : (inverse_measure_on_Ico p).real Set.univ = Real.log p := by
  have h1 : (inverse_measure_on_Ico p).real Set.univ = ((inverse_measure_on_Ico p).map Real.log).real Set.univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply Real.measurable_log MeasurableSet.univ,
      Set.preimage_univ]
  rw [h1, embedding_homomorphism_construction.log_pushforward_of_Ico, measureReal_restrict_apply_univ, Real.volume_real_Ico]
  have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  simp [max_eq_left this]

theorem integral_gamma_squared_eq_bilinear_form (γ : ℝ → ℝ≥0) :
    ∫ μ in open_interval_one_to_p p, (γ μ : ℝ) * γ μ ∂inverse_measure_on_Ico p = inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p γ) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p γ) := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_indicator additive_combinatorics_sieve.Cone.cone_set_is_measurable]
  congr 1
  funext μ
  by_cases h : μ ∈ open_interval_one_to_p p <;> simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, h]

theorem cone_indicator_bound_orthogonal_cone_family (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) {tag_of : ℝ≥0} {J : Set ℝ} (left_kernel_of_one_minus_eps : MeasurableSet J)
    (h_smooth_perturbation : J ⊆ Set.Ici (2 * (tag_of : ℝ)) ∩ open_interval_one_to_p p) {j : ℕ} (hj : j < n) :
    cone_integral_bound_cone_evaluation_bounds_3 p r (three_point_set_sieve_constructions p)
        (fun x => (tag_of * (complement_weight (three_point_index p x)).toNNReal) • additive_combinatorics_sieve.Cone.truncate_at_j n (J.indicator fun _ => (1 : ℝ≥0)))
        (fun _ => 0) j ≤
      (r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * tag_of) ^ 2 *
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (J.indicator fun _ => (1 : ℝ≥0))) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (J.indicator fun _ => (1 : ℝ≥0))) := by
  classical
  set γ : ℝ → ℝ≥0 := J.indicator fun _ => (1 : ℝ≥0) with hγ
  set ω : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun x => (tag_of * (complement_weight (three_point_index p x)).toNNReal) • additive_combinatorics_sieve.Cone.truncate_at_j n γ with h_omega_def
  have := orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.cone_measure_is_finite (p := p)
  have h_card_sum_2 : Measurable γ := measurable_const.indicator left_kernel_of_one_minus_eps
  have gamma_indicator : ∀ μ, (γ μ : ℝ) = if μ ∈ J then 1 else 0 := fun μ => by
    by_cases h : μ ∈ J <;> simp [hγ, h]
  have hω : ∀ v μ, (ω v j μ : ℝ) = tag_of * complement_weight (three_point_index p v) * γ μ := fun v μ => by
    simp [h_omega_def, additive_combinatorics_sieve.Cone.truncate_at_j, hj, Real.coe_toNNReal _ (weight_nonneg_sum_two.1 _).1]
  have hS : ∀ μ, ∑ v ∈ three_point_set_sieve_constructions p, (ω v j μ : ℝ) = 2 * tag_of * γ μ := fun μ => by
    simp_rw [hω]
    rw [sum_reindex_by_cube_root (fun k => (tag_of : ℝ) * complement_weight k * γ μ), ← Finset.sum_mul, ← Finset.mul_sum, weight_nonneg_sum_two.2]
    ring
  have hK : ∀ μ, ∑ v ∈ three_point_set_sieve_constructions p, ((((fun _ => (0 : ℕ → ℝ → ℝ≥0)) v j μ : ℝ≥0) : ℝ) + r * (ω v j μ : ℝ) / 2) =
      r * tag_of * γ μ := fun μ => by
    simp only [Pi.zero_apply, NNReal.coe_zero, zero_add]
    rw [← Finset.sum_div, ← Finset.mul_sum, hS]
    ring
  have hg : ∀ μ ∈ open_interval_one_to_p p, (additive_combinatorics_sieve.Cone.cone_scaled_sum (three_point_set_sieve_constructions p) ω j μ : ℝ) ≤ 1 := fun μ hμ' => by
    have hμ := additive_combinatorics_sieve.Cone.spectrum_member_strict_bounds hW hμ'
    have hμ0 : 0 < μ := lt_trans one_pos hμ.1
    have hsum : ∑ v ∈ three_point_set_sieve_constructions p, ω v j μ / μ.toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [← Finset.sum_div, hS, Real.coe_toNNReal _ hμ0.le, gamma_indicator]
      split_ifs with h
      · rw [div_le_one hμ0]
        have := (h_smooth_perturbation h).1
        simp only [Set.mem_Ici] at this
        linarith
      · simp
    have distance_triangle_ineq : ∀ v ∈ three_point_set_sieve_constructions p, 2 * (ω v j μ / μ.toNNReal) ≤ ∑ u ∈ three_point_set_sieve_constructions p, ω u j μ / μ.toNNReal := by
      intro v _
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [← Finset.sum_div, hS, hω, Real.coe_toNNReal _ hμ0.le]
      have h1 := (weight_nonneg_sum_two.2 ▸ weight_nonneg_sum_two).1 (three_point_index p v)
      have h_diag_bound : (0 : ℝ) ≤ γ μ := NNReal.coe_nonneg _
      have h_last_bound_3 : (0 : ℝ) ≤ tag_of := NNReal.coe_nonneg _
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hμ0.le
      nlinarith [mul_nonneg h_last_bound_3 h_diag_bound, h1.1, h1.2]
    have hd := normalized_discrepancy_leq_one_over_p hp cube_root_set_cardinality hsum distance_triangle_ineq
    unfold additive_combinatorics_sieve.Cone.cone_scaled_sum
    push_cast
    rw [Real.coe_toNNReal _ hμ0.le]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc μ * (limiting_density (three_point_set_sieve_constructions p) fun v => ω v j μ / μ.toNNReal : ℝ) ≤ μ * (1 / p) :=
          mul_le_mul_of_nonneg_left hd hμ0.le
      _ ≤ 1 := by rw [mul_one_div, div_le_one hp0]; exact hμ.2.le
  unfold cone_integral_bound_cone_evaluation_bounds_3
  have h_integral_2 : Integrable (fun μ => (γ μ : ℝ) * γ μ) (inverse_measure_on_Ico p |>.restrict (open_interval_one_to_p p)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun μ => ?_)
    · exact ((measurable_coe_nnreal_real.comp h_card_sum_2).mul (measurable_coe_nnreal_real.comp h_card_sum_2)).aestronglyMeasurable
    · rw [gamma_indicator]; split_ifs <;> simp
  have hint : Integrable (fun μ => ((r : ℝ) + 1) * r ^ 2 + (r + 1) * ((r : ℝ) * tag_of) ^ 2 * ((γ μ : ℝ) * γ μ))
      (inverse_measure_on_Ico p |>.restrict (open_interval_one_to_p p)) :=
    (integrable_const _).add (h_integral_2.const_mul _)
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun μ => Finset.sum_nonneg fun i _ => sq_nonneg _) hint
    (ae_restrict_of_forall_mem additive_combinatorics_sieve.Cone.cone_set_is_measurable fun μ hμ => ?_)) ?_
  · simp only
    rw [hK μ]
    have hg0 : (0 : ℝ) ≤ additive_combinatorics_sieve.Cone.cone_scaled_sum (three_point_set_sieve_constructions p) ω j μ := NNReal.coe_nonneg _
    have hg1 := hg μ hμ
    set g : ℝ := (additive_combinatorics_sieve.Cone.cone_scaled_sum (three_point_set_sieve_constructions p) ω j μ : ℝ)
    have exp_nilpotent_intertiner : ∀ i : Fin (r + 1), (g * cone_evaluation_bounds.density_x r i + r * tag_of * γ μ) ^ 2 =
        g ^ 2 * cone_evaluation_bounds.density_x r i ^ 2 + 2 * g * (r * tag_of * γ μ) * cone_evaluation_bounds.density_x r i + (r * tag_of * γ μ) ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => exp_nilpotent_intertiner i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_E_formula, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have norm_inv_two_real_le_one : ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i ^ 2 ≤ (r + 1) * r ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun i _ => submodule_rank_difference_square_bound r i) ?_
      simp
    have hg2 : g ^ 2 ≤ 1 := by nlinarith
    have h_sum_nonneg_12 : 0 ≤ ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    push_cast
    nlinarith [mul_le_mul hg2 norm_inv_two_real_le_one h_sum_nonneg_12 zero_le_one]
  · rw [integral_add (integrable_const _) (h_integral_2.const_mul _),
      integral_const, integral_const_mul, integral_gamma_squared_eq_bilinear_form, smul_eq_mul, measureReal_restrict_apply_univ]
    have hm : (inverse_measure_on_Ico p).real (open_interval_one_to_p p) ≤ Real.log p :=
      integral_of_opaque_function_equals_log_p (p := p) ▸ measureReal_mono (Set.subset_univ _)
    have hc : (0 : ℝ) ≤ (r + 1) * r ^ 2 := by positivity
    nlinarith

end spectral_character_approximation.orthogonal_cone_family

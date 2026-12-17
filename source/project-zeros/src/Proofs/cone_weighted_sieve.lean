module

public import Proofs.cone_integral_square_bound
public import Proofs.cone_eval_mod_p
public import Proofs.cone_measurable_lipschitz

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.cone_weighted_sums

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

open Classical in
theorem three_elements_card (hp : 3 < p) :
    ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p))).card = 3 := by
  have key : ∀ k l : ℕ, k < p → l < p → k ≠ l → (k : ZMod p) ≠ (l : ZMod p) := by
    intro k l hk hl exists_compatible_beta h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at h
    exact exists_compatible_beta h
  have h12 : (1 : ZMod p) ≠ 2 := by exact_mod_cast key 1 2 (by omega) (by omega) (by omega)
  have h13 : (1 : ZMod p) ≠ 3 := by exact_mod_cast key 1 3 (by omega) (by omega) (by omega)
  have h23 : (2 : ZMod p) ≠ 3 := by exact_mod_cast key 2 3 (by omega) (by omega) (by omega)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

theorem weighted_index_bounds {r : ℕ} {a : ℝ≥0} (ha : 0 < a) {μ : ℝ} (h1 : (a : ℝ) ≤ μ) (h2 : μ ≤ 1.4 * a)
    (i : Fin (r + 1)) :
    0 ≤ (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i ∧
      (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i ≤ r := by
  have ha' : (0 : ℝ) < a := ha
  have h2' : 5 * μ ≤ 7 * (a : ℝ) := by norm_num at h2; linarith
  have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have height_of_finite_family_nonneg : 0 ≤ 1 - 2 * μ / (3 * a) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have height_eq_one_when_in_ring : 1 - 2 * μ / (3 * a) ≤ 1 := by
    have : 0 ≤ 2 * μ / (3 * a) := div_nonneg (by linarith) (by positivity)
    linarith
  set t := 1 - 2 * μ / (3 * a)
  unfold spectral_character_approximation.cone_evaluation_bounds.density_x
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 height_eq_one_when_in_ring) hr0, mul_nonneg height_of_finite_family_nonneg (sub_nonneg.2 hi)]
  · nlinarith [mul_nonneg (sub_nonneg.2 height_eq_one_when_in_ring) hr0, mul_nonneg height_of_finite_family_nonneg kernel_preservation_bounded_height_polynomials_and_eigenform_exi]

theorem scaled_combination_property {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b)
    (hc : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ open_interval_one_to_p p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (modular_forms_units_bounds : mono_data r)
    (remainder_containment : ∀ i j μ, modular_forms_units_bounds i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i).toNNReal * b j μ) :
    all_satisfy_predicate n ((3 * a) • modular_forms_units_bounds) := by
  intro i
  have hX : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i).toNNReal := by
    fun_prop
  obtain ⟨centralizer_extension, hBc⟩ := hc.2.1
  refine ⟨fun m => ?_, ⟨3 * a * (centralizer_extension + r), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have e : ((3 * a) • modular_forms_units_bounds) i m =
        fun μ => 3 * a * (c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i).toNNReal * b m μ) := by
      funext μ; simp [remainder_containment]
    rw [e]
    exact ((hc.1 m).add (hX.mul (hb.1 m))).const_mul _
  · simp only [Pi.smul_apply, smul_eq_mul, remainder_containment]
    gcongr
    · exact hBc m μ
    · rcases hb01 m μ with h0 | h1
      · simp [h0]
      · obtain ⟨-, hμ1, d_pow_ineq⟩ := hbs m μ (by rw [h1]; exact one_ne_zero)
        obtain ⟨hx0, hxr⟩ := weighted_index_bounds ha hμ1 d_pow_ineq i
        rw [h1, mul_one, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0]
        simpa using hxr
  · simp only [Pi.smul_apply, smul_eq_mul, remainder_containment]
    gcongr
    · exact hc.2.2.1 m μ
    · exact hb.2.2.1 m μ
  · funext μ
    simp [remainder_containment, hc.2.2.2 m hm, hb.2.2.2 m hm]

open Classical in
theorem cone_weighted_sum_identity (hp : 3 < p) {r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0}
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ open_interval_one_to_p p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (modular_forms_units_bounds : mono_data r)
    (remainder_containment : ∀ i j μ, modular_forms_units_bounds i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i).toNNReal * b j μ)
    (j : ℕ) (μ : ℝ) :
    ∑ i : Fin (r + 1), ((additive_combinatorics_sieve.Cone.cone_scaled_sum
        ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p)))
        (fun _ => a • b) j μ : ℝ) * density_x r i +
      ∑ v ∈ ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p))),
        (((a • c) j μ : ℝ≥0) + r * ((a • b) j μ : ℝ≥0) / 2 : ℝ)) ^ 2 =
      ∑ i : Fin (r + 1), ((((3 * a) • modular_forms_units_bounds) i j μ : ℝ≥0) : ℝ) ^ 2 := by
  set N : Finset (OnePoint (ZMod p)) :=
    {OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} with hN
  have hcard : N.card = 3 := three_elements_card hp
  have ha' : (0 : ℝ) < a := ha
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, hcard]
  rcases hb01 j μ with h0 | h1
  · have hle := additive_combinatorics_sieve.Cone.cone_functional_analysis.cone_aggregate_sum_bound (N := N) (fun _ => a • b) j μ
    have hg : (additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun _ => a • b) j μ : ℝ) = 0 := by
      refine le_antisymm ?_ (NNReal.coe_nonneg _)
      simpa [h0] using hle
    rw [hg]
    simp [remainder_containment, h0]
    ring
  · obtain ⟨-, hμ1, d_pow_ineq⟩ := hbs j μ (by rw [h1]; exact one_ne_zero)
    have hμ0 : 0 < μ := lt_of_lt_of_le ha' hμ1
    have h2' : 5 * μ ≤ 7 * (a : ℝ) := by norm_num at d_pow_ineq; linarith
    have hq : ((a / μ.toNNReal : ℝ≥0) : ℝ) = a / μ := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le]
    have fiber_product_construction : additive_combinatorics_sieve.frobenius_energy_measure.weight_defect N (fun _ => a / μ.toNNReal) = 3 * a / μ - 2 := by
      unfold additive_combinatorics_sieve.frobenius_energy_measure.weight_defect
      rw [Finset.sum_const, hcard, hq, min_eq_left ((div_le_one hμ0).2 hμ1)]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    have hpos : 0 < additive_combinatorics_sieve.frobenius_energy_measure.weight_defect N (fun _ => a / μ.toNNReal) := by
      rw [fiber_product_construction, sub_pos, lt_div_iff₀ hμ0]; linarith
    have e : additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun _ => a • b) j μ = μ.toNNReal * limiting_density N (fun _ => a / μ.toNNReal) := by
      simp only [additive_combinatorics_sieve.Cone.cone_scaled_sum, Pi.smul_apply, smul_eq_mul, h1, mul_one]
    have hg : (additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun _ => a • b) j μ : ℝ) = 3 * a - 2 * μ := by
      rw [e, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le, (additive_combinatorics_sieve.frobenius_energy_measure.positive_defect_implies_characterization N _ hpos).1, fiber_product_construction]
      field_simp
    obtain ⟨hx0, -⟩ := weighted_index_bounds ha hμ1 d_pow_ineq i
    rw [hg]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_add, remainder_containment, h1, mul_one,
      Real.coe_toNNReal _ hx0, nsmul_eq_mul, Nat.cast_ofNat, NNReal.coe_one, NNReal.coe_ofNat]
    congr 1
    field_simp
    ring

open Classical in
theorem sieve_upper_bound_cone_weighted_sums (S : zeta_measure_structure D) {n r : ℕ} (hp : 3 < p) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b) (hc : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n c)
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ open_interval_one_to_p p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (modular_forms_units_bounds : mono_data r)
    (remainder_containment : ∀ i j μ, modular_forms_units_bounds i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i).toNNReal * b j μ)
    (s : ℤ) :
    ∑ j ∈ Finset.range n, cone_integral_bound_cone_evaluation_bounds_3 p r {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
        (fun _ => a • b) (fun _ => a • c) j ≤ norm_from_origin (cone_with_integer_shift S n ((3 * a) • modular_forms_units_bounds) Z s) ^ 2 := by
  have hT : all_satisfy_predicate n ((3 * a) • modular_forms_units_bounds) := scaled_combination_property ha hb hc hb01 hbs modular_forms_units_bounds remainder_containment
  have hip := cross_eval_same_residue S hT hT one_point_weighted_sum_probabilistic_independence_bounds (some s)
  have hx : inner_product_form (cone_family_by_option_int S n ((3 * a) • modular_forms_units_bounds) Z (some s)) (cone_family_by_option_int S n ((3 * a) • modular_forms_units_bounds) Z (some s)) =
      norm_from_origin (cone_with_integer_shift S n ((3 * a) • modular_forms_units_bounds) Z s) ^ 2 := by
    simp [inner_product_form, cone_family_by_option_int]
  rw [← hx, hip, cone_pairing_sum]
  simp only [additive_combinatorics_sieve.Cone.cross_sum_p_adic, additive_combinatorics_sieve.Cone.cone_functional_analysis.bilinear_form_integral_sq]
  rw [Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [← integral_finset_sum]
  · refine setIntegral_congr_fun additive_combinatorics_sieve.Cone.cone_functional_analysis.cone_set_measurable fun μ _ => ?_
    exact cone_weighted_sum_identity hp ha hb01 hbs modular_forms_units_bounds remainder_containment j μ
  · intro i _
    obtain ⟨B, hB⟩ := (hT i).2.1
    refine additive_combinatorics_sieve.Cone.cone_functional_analysis.dominated_integrability
      (((hT i).1 j).coe_nnreal_real.pow_const 2) ((B : ℝ) ^ 2) fun μ _ => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hB j μ)) 2

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.cone_weighted_sums

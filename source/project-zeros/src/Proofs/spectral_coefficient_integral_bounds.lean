module

public import Proofs.truncated_weight_matrix
public import Proofs.cone_measurable_lipschitz
public import Proofs.inverse_measure_finiteness

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

namespace spectral_coefficient_integral_bounds

theorem coeff_sum_zero_spectral_coefficient_integral_bounds (r : ℕ) : ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i = 0 := by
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

theorem coeff_abs_bound {r : ℕ} (i : Fin (r + 1)) : |cone_evaluation_bounds.density_x r i| ≤ r / 2 := by
  unfold cone_evaluation_bounds.density_x
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith


theorem inner_product_integral_identity (f g : ℝ → ℝ≥0) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) = ∫ μ in open_interval_one_to_p p, (f μ : ℝ) * g μ ∂inverse_measure_on_Ico p := by
  unfold inner_product_module_map_teichmuller additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
  rw [← integral_indicator additive_combinatorics_sieve.Cone.cone_functional_analysis.cone_set_measurable]
  congr 1
  funext μ
  by_cases h : μ ∈ open_interval_one_to_p p
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem cone_sum_squares_decomposition {ι : Type} (s : Finset ι) (ρ : ι → ℝ) (hρ : ∑ i ∈ s, ρ i = 0) {A a g M D : ℝ} (hg : 0 ≤ g)
    (h_vec_mul_zero : g = 0 ∨ g ≤ 2 * M - 3 * a - D) :
    ∑ i ∈ s, (A + g * ρ i) ^ 2 ≤
      ∑ i ∈ s, (A + g * ρ i) * (A - 3 * a * ρ i + 2 * ρ i * M) - D * ∑ i ∈ s, ρ i * (A + g * ρ i) := by
  have hS : 0 ≤ ∑ i ∈ s, ρ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key : ∑ i ∈ s, (A + g * ρ i) * (A - 3 * a * ρ i + 2 * ρ i * M) - D * ∑ i ∈ s, ρ i * (A + g * ρ i) -
      ∑ i ∈ s, (A + g * ρ i) ^ 2 = (2 * M - 3 * a - D - g) * (A * ∑ i ∈ s, ρ i + g * ∑ i ∈ s, ρ i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hρ, mul_zero, zero_add] at key
  rcases h_vec_mul_zero with h0 | hle
  · subst h0
    simp only [zero_mul, add_zero] at key ⊢
    nlinarith [key]
  · have : 0 ≤ (2 * M - 3 * a - D - g) * (g * ∑ i ∈ s, ρ i ^ 2) :=
      mul_nonneg (by linarith) (mul_nonneg hg hS)
    linarith

theorem double_sum_factorization_spectral_coefficient_integral_bounds {ι κ : Type} (N : Finset κ) (s : Finset ι) (Y covering_property_fast_growing_bounds_algebraic : κ → ι → ℝ) (K : ι → ℝ) :
    ∑ v ∈ N, (∑ i ∈ s, Y v i * K i + ∑ i ∈ s, covering_property_fast_growing_bounds_algebraic v i * K i) = ∑ i ∈ s, K i * ∑ v ∈ N, (Y v i + covering_property_fast_growing_bounds_algebraic v i) := by
  calc ∑ v ∈ N, (∑ i ∈ s, Y v i * K i + ∑ i ∈ s, covering_property_fast_growing_bounds_algebraic v i * K i)
      = ∑ v ∈ N, ∑ i ∈ s, (Y v i + covering_property_fast_growing_bounds_algebraic v i) * K i := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ i ∈ s, ∑ v ∈ N, (Y v i + covering_property_fast_growing_bounds_algebraic v i) * K i := Finset.sum_comm
    _ = ∑ i ∈ s, K i * ∑ v ∈ N, (Y v i + covering_property_fast_growing_bounds_algebraic v i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring

theorem min_subtraction_inequality {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) (e c : ℕ) :
    min a (e * μ) - c * μ ≤ min a (((e - c : ℕ) : ℝ) * μ) := by
  rcases le_total c e with hce | hce
  · rw [Nat.cast_sub hce]
    rcases le_total a ((e - c) * μ) with h | h
    · rw [min_eq_left h]
      have := min_le_left a (e * μ)
      have : 0 ≤ (c : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) hμ
      linarith
    · rw [min_eq_right h]
      have := min_le_right a (e * μ)
      nlinarith
  · rw [Nat.sub_eq_zero_of_le hce, Nat.cast_zero, zero_mul, min_eq_right ha]
    have h1 := min_le_right a (e * μ)
    have h2 : (e : ℝ) * μ ≤ c * μ := mul_le_mul_of_nonneg_right (by exact_mod_cast hce) hμ
    linarith

theorem spectral_sum_bound_spectral_coefficient_integral_bounds (L : tensor_parameter_structure p n) {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B) {r : ℕ} {e : ℕ} (he : Odd e)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) (c : OnePoint (ZMod p) → ℕ) (δ : ℕ)
    (delta_witness : ∑ v ∈ N, c v + δ ≤ (3 * e - 1) / 2) (j : ℕ) {μ : ℝ} (hμ : μ ∈ open_interval_one_to_p p) :
    ∑ i : Fin (r + 1), (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 ≤
      ∑ v ∈ N, (∑ i : Fin (r + 1), (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) *
            (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) +
          ∑ i : Fin (r + 1), (weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ) *
            (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ)) -
        δ * ∑ i : Fin (r + 1), 2 * density_x r i * ((indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) * μ) := by
  have hμ1 : 1 < μ := by
    have : μ ∈ Set.Ioo (1 : ℝ) p := hμ
    exact this.1
  have hμ0 : 0 < μ := by linarith
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  by_cases hU : μ ∈ exceptional_mu_set L.a B e ∧ j < L.integral_closure_level_bounds
  · obtain ⟨mul_u_le_mul_mu, hj⟩ := hU
    have h_dep : μ ∈ B := mul_u_le_mul_mu.1.1
    have h_fourth_component_5 : μ ∉ large_mu_set L.a := mul_u_le_mul_mu.1.2
    have h_analytic_at_5 : |(L.a : ℝ) - e * μ| < μ / 3 := mul_u_le_mul_mu.2
    have h_valuation_eq_2 : μ < 0.76 * L.a := by
      have : ¬ (0.76 * (L.a : ℝ) ≤ μ) := h_fourth_component_5
      linarith
    have hb : (L.b j μ : ℝ) = 1 := by
      rw [hB.2 j μ h_fourth_component_5, if_pos ⟨hj, h_dep⟩]
      rfl
    set A : ℝ := 3 * L.a * ((L.c j μ : ℝ) + r / 2) with norm_origin_def
    set g : ℝ := defect_function L.a e μ with g_defect_fn
    have hg0 : 0 ≤ g := le_max_left _ _
    have h_disjoint_mem : g ≤ μ := by
      refine max_le hμ0.le ?_
      have := abs_nonneg ((L.a : ℝ) - e * μ)
      linarith
    have hc0 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have exists_compatible_beta : ∀ i : Fin (r + 1), (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) = A + g * density_x r i := by
      intro i
      simp only [indicator_weighted_function, Set.indicator_of_mem mul_u_le_mul_mu, if_pos hj]
      rw [Real.coe_toNNReal]
      have hi := (abs_le.1 (coeff_abs_bound (r := r) i))
      have h1 : -(g * (r / 2)) ≤ g * density_x r i := by nlinarith
      have h2 : g * (r / 2) ≤ L.a * (r / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : (0 : ℝ) ≤ 3 * L.a * L.c j μ := by positivity
      nlinarith
    have hm : ∀ v, (truncated_scaled_indicator L.a (exceptional_mu_set L.a B e) (e - c v) μ : ℝ) = min (L.a : ℝ) (((e - c v : ℕ) : ℝ) * μ) := by
      intro v
      simp only [truncated_scaled_indicator, Set.indicator_of_mem mul_u_le_mul_mu]
      rw [Real.coe_toNNReal]
      exact le_min ha (mul_nonneg (Nat.cast_nonneg _) hμ0.le)
    have remainder_bound : ∀ v, truncated_scaled_indicator L.a (exceptional_mu_set L.a B e) (e - c v) μ ≤ L.a := by
      intro v
      rw [← NNReal.coe_le_coe, hm v]
      exact min_le_left _ _
    set m : OnePoint (ZMod p) → ℝ := fun v => min (L.a : ℝ) (((e - c v : ℕ) : ℝ) * μ) with m_def_2
    have hy : ∀ v (i : Fin (r + 1)), (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) = (r - i : ℝ) * m v := by
      intro v i
      simp only [weight_matrix_lower, NNReal.coe_mul, NNReal.coe_natCast, hm v, hb, mul_one]
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 i.2)]
    have hy0 : ∀ v (i : Fin (r + 1)), (weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ) =
        (i : ℝ) * (L.a - m v) + L.a * L.c j μ := by
      intro v i
      simp only [weight_matrix_upper, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub (remainder_bound v), hm v, hb,
        mul_one, Fin.val_rev]
      have : r - (r + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by have := i.2; omega
      rw [this]
    have h_forall_alg : ∀ i : Fin (r + 1), ∑ v ∈ N, ((weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) +
        (weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ)) =
          A - 3 * L.a * density_x r i + 2 * density_x r i * ∑ v ∈ N, m v := by
      intro i
      simp only [hy, hy0]
      have e1 : ∀ v ∈ N, (r - i : ℝ) * m v + ((i : ℝ) * (L.a - m v) + L.a * L.c j μ) =
          (r - 2 * i : ℝ) * m v + ((i : ℝ) * L.a + L.a * L.c j μ) := fun v _ => by ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hN, nsmul_eq_mul]
      simp only [norm_origin_def, cone_evaluation_bounds.density_x]
      push_cast
      ring
    rw [double_sum_factorization_spectral_coefficient_integral_bounds]
    simp only [h_forall_alg, exists_compatible_beta]
    have hδ : (δ : ℝ) * ∑ i : Fin (r + 1), 2 * density_x r i * ((A + g * density_x r i) * μ) =
        (2 * δ * μ) * ∑ i : Fin (r + 1), density_x r i * (A + g * density_x r i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hδ]
    have hρ : ∑ i : Fin (r + 1), density_x r i = 0 := coeff_sum_zero_spectral_coefficient_integral_bounds r
    have hsq : ∀ i : Fin (r + 1), (A + g * density_x r i) * (A - 3 * L.a * density_x r i + 2 * density_x r i * ∑ v ∈ N, m v) =
        (A + g * density_x r i) * (A - 3 * L.a * density_x r i + 2 * density_x r i * ∑ v ∈ N, m v) := fun i => rfl
    refine spectral_coefficient_integral_bounds.cone_sum_squares_decomposition Finset.univ (density_x r) hρ hg0 ?_
    by_cases hpos : μ - 3 * |(L.a : ℝ) - e * μ| ≤ 0
    · left
      exact max_eq_left hpos
    · right
      push_neg at hpos
      have h_estimate : g = μ - 3 * |(L.a : ℝ) - e * μ| := max_eq_right hpos.le
      have hM : 3 * min (L.a : ℝ) (e * μ) - μ * ∑ v ∈ N, (c v : ℝ) ≤ ∑ v ∈ N, m v := by
        have h1 : ∑ v ∈ N, (min (L.a : ℝ) (e * μ) - c v * μ) ≤ ∑ v ∈ N, m v :=
          Finset.sum_le_sum fun v _ => min_subtraction_inequality ha hμ0.le e (c v)
        rw [Finset.sum_sub_distrib, Finset.sum_const, hN, nsmul_eq_mul, ← Finset.sum_mul] at h1
        push_cast at h1
        linarith
      have sum_c_delta_bound : 2 * ((∑ v ∈ N, (c v : ℝ)) + δ) ≤ 3 * e - 1 := by
        have h1 : 2 * (∑ v ∈ N, c v + δ) ≤ 3 * e - 1 :=
          le_trans (Nat.mul_le_mul_left 2 delta_witness) (Nat.mul_div_le (3 * e - 1) 2)
        have he1 : 1 ≤ 3 * e := by obtain ⟨k, hk⟩ := he; omega
        have h2 : ((2 * (∑ v ∈ N, c v + δ) : ℕ) : ℝ) ≤ ((3 * e - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast [Nat.cast_sub he1] at h2
        linarith
      have exists_orthogonal_nilpotent_element : 2 * min (L.a : ℝ) (e * μ) = L.a + e * μ - |(L.a : ℝ) - e * μ| := by
        rcases le_total (L.a : ℝ) (e * μ) with h | h
        · rw [min_eq_left h, abs_of_nonpos (by linarith)]
          ring
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]
          ring
      nlinarith
  · have hz : ∀ i : Fin (r + 1), (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) = 0 := by
      intro i
      simp only [indicator_weighted_function]
      by_cases h1 : μ ∈ exceptional_mu_set L.a B e
      · rw [Set.indicator_of_mem h1, if_neg (fun hj => hU ⟨h1, hj⟩)]
        rfl
      · rw [Set.indicator_of_notMem h1]
        rfl
    simp [hz]

theorem product_integrability_spectral_coefficient_integral_bounds {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {galois_orbit_finiteness_2 analytic_group_data : ℝ}
    (hCf : ∀ μ ∈ open_interval_one_to_p p, (f μ : ℝ) ≤ galois_orbit_finiteness_2) (strong_kernel_prop : ∀ μ ∈ open_interval_one_to_p p, (g μ : ℝ) ≤ analytic_group_data) :
    Integrable (fun μ => (f μ : ℝ) * g μ) ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) :=
  additive_combinatorics_sieve.Cone.cone_functional_analysis.dominated_integrability (hf.coe_nnreal_real.mul hg.coe_nnreal_real) (galois_orbit_finiteness_2 * analytic_group_data)
    fun μ hμ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact mul_le_mul (hCf μ hμ) (strong_kernel_prop μ hμ) (NNReal.coe_nonneg _) (le_trans (NNReal.coe_nonneg _) (hCf μ hμ))

theorem bilinear_form_integral_expansion {r : ℕ} (a b : mono_data r) (ha : ∀ i j, Measurable (a i j)) (hb : ∀ i j, Measurable (b i j))
    (degree_upper_bound_2 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ open_interval_one_to_p p, (a i j μ : ℝ) ≤ C) (range_bdd_above : ∀ i j, ∃ C : ℝ, ∀ μ ∈ open_interval_one_to_p p, (b i j μ : ℝ) ≤ C) :
    cone_pairing_sum p n a b = ∑ j ∈ Finset.range n, ∫ μ in open_interval_one_to_p p, ∑ i : Fin (r + 1), (a i j μ : ℝ) * b i j μ ∂inverse_measure_on_Ico p := by
  unfold cone_pairing_sum additive_combinatorics_sieve.Cone.cross_sum_p_adic
  simp only [inner_product_integral_identity]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun i _ => ?_]
  obtain ⟨kernel_zero_submodule, one_transfer⟩ := degree_upper_bound_2 i j
  obtain ⟨Cb, h_cb_bound⟩ := range_bdd_above i j
  exact product_integrability_spectral_coefficient_integral_bounds (ha i j) (hb i j) one_transfer h_cb_bound

theorem measurable_set_transform {a : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) : MeasurableSet (exceptional_mu_set a B e) := by
  unfold exceptional_mu_set large_mu_set
  refine (hB.diff (measurableSet_le measurable_const measurable_id)).inter ?_
  exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem spectral_coefficient_measurable (L : tensor_parameter_structure p n) {B : Set ℝ} (hB : MeasurableSet B) (r e : ℕ) (i : Fin (r + 1)) (j : ℕ) :
    Measurable (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j) := by
  have hc := L.truncated_sequence_prop.1 j
  unfold indicator_weighted_function
  refine Measurable.indicator ?_ (measurable_set_transform hB e)
  by_cases hj : j < L.integral_closure_level_bounds
  · simp only [if_pos hj]
    unfold defect_function
    fun_prop
  · simp only [if_neg hj]
    exact measurable_const

theorem spectral_coefficient_bounded (L : tensor_parameter_structure p n) {B : Set ℝ} (r e : ℕ) (i : Fin (r + 1)) (j : ℕ) :
    ∃ C : ℝ, ∀ μ ∈ open_interval_one_to_p p, (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ≤ C := by
  obtain ⟨-, ⟨centralizer_extension, hBc⟩, -, -⟩ := L.truncated_sequence_prop
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  refine ⟨3 * L.a * (centralizer_extension + r / 2) + p * (r / 2), fun μ hμ => ?_⟩
  have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
  have hr : (0 : ℝ) ≤ r / 2 := by positivity
  have hB0 : (0 : ℝ) ≤ centralizer_extension := NNReal.coe_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have valuation_compat_3 : 0 ≤ 3 * (L.a : ℝ) * (centralizer_extension + r / 2) + p * (r / 2) := by positivity
  unfold indicator_weighted_function
  by_cases hU : μ ∈ exceptional_mu_set L.a B e
  · rw [Set.indicator_of_mem hU]
    by_cases hj : j < L.integral_closure_level_bounds
    · rw [if_pos hj, Real.coe_toNNReal']
      refine max_le ?_ valuation_compat_3
      have hc : (L.c j μ : ℝ) ≤ centralizer_extension := by exact_mod_cast hBc j μ
      have hg0 : 0 ≤ defect_function L.a e μ := le_max_left _ _
      have h_disjoint_mem : defect_function L.a e μ ≤ p := by
        refine max_le hp0 ?_
        have := abs_nonneg ((L.a : ℝ) - e * μ)
        linarith [hμ'.2]
      have hρ := (abs_le.1 (coeff_abs_bound (r := r) i)).2
      have h1 : defect_function L.a e μ * density_x r i ≤ p * (r / 2) := by
        calc defect_function L.a e μ * density_x r i ≤ defect_function L.a e μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
          _ ≤ p * (r / 2) := mul_le_mul_of_nonneg_right h_disjoint_mem hr
      have h2 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) ≤ 3 * L.a * (centralizer_extension + r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · rw [if_neg hj]
      exact valuation_compat_3
  · rw [Set.indicator_of_notMem hU]
    exact valuation_compat_3

end spectral_coefficient_integral_bounds

end spectral_character_approximation.lattice_approximation_constructions

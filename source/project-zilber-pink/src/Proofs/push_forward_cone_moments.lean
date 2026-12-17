module
public import Proofs.push_forward_weight_energy
public import Proofs.cone_defect_estimates
public import Proofs.inverse_measure_finiteness

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.frobenius_energy_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def push_forward_indicator (A : ι → ℕ → ℝ → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i, if x i = v then A i m μ else 0

private theorem push_forward_congruence {N : Finset (OnePoint (ZMod p))} {ω ω' : OnePoint (ZMod p) → ℝ≥0}
    (h : ∀ v ∈ N, ω v = ω' v) : limiting_density N ω = limiting_density N ω' := by
  have hl := density_lipschitz N ω ω'
  have h0 : ∑ v ∈ N, |(ω v : ℝ) - ω' v| = 0 := Finset.sum_eq_zero fun v boolean_component_weight => by simp [h v boolean_component_weight]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

private theorem cone_weight_continuity (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => limiting_density N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  calc |(limiting_density N ω : ℝ) - limiting_density N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := density_lipschitz N ω ω'
    _ ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = (N.card : ℝ≥0) * dist ω ω' := by simp

private theorem cone_aggregate_measurable (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) : Measurable fun μ => additive_combinatorics_sieve.Cone.cone_scaled_sum N g m μ := by
  unfold additive_combinatorics_sieve.Cone.cone_scaled_sum
  exact measurable_real_toNNReal.mul ((cone_weight_continuity N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hg v).div measurable_real_toNNReal))

private theorem measurable_sum_difference (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) : Measurable fun μ => additive_combinatorics_sieve.Cone.cone_defect_term N g m μ := by
  unfold additive_combinatorics_sieve.Cone.cone_defect_term
  refine measurable_real_toNNReal.comp ((Finset.measurable_sum _ fun v _ => ?_).sub
    (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((hg v).coe_nnreal_real.min measurable_id)).sub (hg v).coe_nnreal_real

private theorem push_forward_divides_by_scalar (d : ι → ℝ≥0) (c : ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    push (fun i => d i / c) x = fun v => (∑ i, if x i = v then d i else 0) / c := by
  funext v
  simp only [push, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem cone_variance_identity (d : ι → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (x : ι → OnePoint (ZMod p)) :
    (additive_combinatorics_sieve.Cone.cone_scaled_sum (image_finset x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) ^ 2 -
        (additive_combinatorics_sieve.Cone.cone_defect_term (image_finset x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) ^ 2 =
      μ ^ 2 * energy_minus_max_def (fun i => d i / μ.toNNReal) x := by
  have w_is_integral : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
  have h1 : (additive_combinatorics_sieve.Cone.cone_scaled_sum (image_finset x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) =
      μ * limiting_density (image_finset x) (push (fun i => d i / μ.toNNReal) x) := by
    simp only [additive_combinatorics_sieve.Cone.cone_scaled_sum, push_forward_divides_by_scalar, NNReal.coe_mul, w_is_integral]
  have h2 : (additive_combinatorics_sieve.Cone.cone_defect_term (image_finset x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) =
      μ * max (weight_defect (image_finset x) (push (fun i => d i / μ.toNNReal) x)) 0 := by
    simp only [additive_combinatorics_sieve.Cone.cone_defect_term, weight_defect, push_forward_divides_by_scalar, NNReal.coe_div, w_is_integral, Real.coe_toNNReal']
    rw [mul_max_of_nonneg _ _ hμ.le, mul_zero, mul_sub, Finset.mul_sum]
    congr 2
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_sub, ← mul_assoc, mul_comm μ 2, mul_assoc, mul_comm μ (min _ _), min_mul_of_nonneg _ _ hμ.le,
        div_mul_cancel₀ _ hμ.ne', one_mul, mul_div_cancel₀ _ hμ.ne']
    · ring
  rw [h1, h2, energy_minus_max_def]
  ring

private theorem push_forward_sums_to_total (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    ∑ v ∈ image_finset x, push w x v = ∑ i, w i := by
  simp only [push]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp [image_finset]

private theorem variance_upper_bound_frobenius_energy_measure (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : energy_minus_max_def w x ≤ (∑ i, (w i : ℝ)) ^ 2 := by
  have hD : (limiting_density (image_finset x) (push w x) : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := density_upper_bound_probabilistic_independence_bounds (image_finset x) (push w x)
    rw [push_forward_sums_to_total] at h
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ limiting_density (image_finset x) (push w x) := NNReal.coe_nonneg _
  unfold energy_minus_max_def
  nlinarith [sq_nonneg (max (weight_defect (image_finset x) (push w x)) 0)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

theorem injective_coloring_variance_bound (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (h_delta_bound_3 : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (d : ι → ℝ≥0) {μ t l : ℝ} (hμ : 1 ≤ μ)
    (hμp : μ < p) (hd : ∀ i, (d i : ℝ) ≤ t) (hl : ∑ i, (d i : ℝ) ≤ l) (ring_equiv_mul_div_identity : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          ((additive_combinatorics_sieve.Cone.cone_scaled_sum (image_finset fun j => cls j (τ j))
              (fun v _ _ => ∑ i, if cls i (τ i) = v then d i else 0) 0 μ : ℝ) ^ 2 -
            (additive_combinatorics_sieve.Cone.cone_defect_term (image_finset fun j => cls j (τ j))
              (fun v _ _ => ∑ i, if cls i (τ i) = v then d i else 0) 0 μ : ℝ) ^ 2) else 0) ≤
      t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
  have hμ0 : 0 < μ := by linarith
  have w_is_integral : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
  set w : ι → ℝ≥0 := fun i => d i / μ.toNNReal with hw
  have hwc : ∀ i, (w i : ℝ) = d i / μ := fun i => by simp [hw, w_is_integral]
  have hsum : ∑ i, (w i : ℝ) = (∑ i, (d i : ℝ)) / μ := by simp only [hwc, Finset.sum_div]
  have hS0 : 0 ≤ ∑ i, (d i : ℝ) := Finset.sum_nonneg fun i _ => (d i).2
  have ha : ∀ i, (w i : ℝ) ≤ t / μ := fun i => by rw [hwc]; exact div_le_div_of_nonneg_right (hd i) hμ0.le
  have sym_implies : ∑ i, (w i : ℝ) ≤ 2 * p := by
    rw [hsum]; exact (div_le_self hS0 hμ).trans (hl.trans ring_equiv_mul_div_identity)
  have h_sieve_weight_2 := expected_energy_upper_bound_frobenius_energy_measure w cls π hπ hρ ha sym_implies
  have hk : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) ^ 2 + 2) := by positivity
  calc _ ≤ ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (μ ^ 2 * energy_minus_max_def w fun j => cls j (τ j)) := by
        refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun j _ => (π j (τ j)).2)
        rw [cone_variance_identity d hμ0]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (sq_nonneg _) (invariant_nonneg w _)
    _ = μ ^ 2 * ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * energy_minus_max_def w fun j => cls j (τ j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
    _ ≤ μ ^ 2 * ((t / μ) ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
          ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left h_sieve_weight_2 (sq_nonneg _)
    _ = t ^ 2 + (μ / p) ^ 2 * (Fintype.card ι : ℝ) ^ 2 +
          ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (d i : ℝ)) ^ 2 := by
        rw [hsum]; field_simp
    _ ≤ t ^ 2 + 1 * (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
        have hp0 : (0 : ℝ) < p := by linarith
        have h1 : (μ / p) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (by positivity)]
          exact pow_le_pow_left₀ hμ0.le hμp.le 2
        have h2 : (∑ i, (d i : ℝ)) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hS0 hl 2
        gcongr
    _ = _ := by ring

theorem cone_discrepancy_bound (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (h_delta_bound_3 : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (n : ℕ) (A C : ι → ℕ → ℝ → ℝ≥0)
    (hA : ∀ i m, Measurable (A i m)) (hC : ∀ i m, Measurable (C i m)) (complex_structure_sq : ∀ μ ∈ support_interval p, 1 ≤ μ ∧ μ < p)
    {t l : ℝ} (hd : ∀ i m, ∀ μ ∈ support_interval p, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ t)
    (hl : ∀ m, ∀ μ ∈ support_interval p, ∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ l) (ring_equiv_mul_div_identity : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          additive_combinatorics_sieve.Cone.cone_integral_difference p n (image_finset fun j => cls j (τ j)) (push_forward_indicator A fun j => cls j (τ j))
            (push_forward_indicator C fun j => cls j (τ j)) else 0) ≤
      (1 / 2) * n * Real.log p * (t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2) := by
  have support_measurable : MeasurableSet (support_interval p) := (show MeasurableSet (support_interval p) from measurableSet_Ioo)
  have hfin : IsFiniteMeasure (inverse_measure_on_Ico p) := is_finite_measure_frobenius_energy_measure
  set K := t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 with hK
  set F : ℕ → (ι → OnePoint (ZMod p)) → ℝ → ℝ := fun m x μ =>
    (additive_combinatorics_sieve.Cone.cone_scaled_sum (image_finset x) (push_forward_indicator A x - push_forward_indicator C x) m μ : ℝ) ^ 2 -
      (additive_combinatorics_sieve.Cone.cone_defect_term (image_finset x) (push_forward_indicator A x - push_forward_indicator C x) m μ : ℝ) ^ 2 with h_theta_zero_linear
  have h_ce_upper : ∀ x, additive_combinatorics_sieve.Cone.cone_integral_difference p n (image_finset x) (push_forward_indicator A x) (push_forward_indicator C x) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in support_interval p, F m x μ ∂inverse_measure_on_Ico p := fun x => rfl
  have hsub : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ, ∀ v ∈ image_finset x,
      (push_forward_indicator A x - push_forward_indicator C x) v m μ = ∑ i, if x i = v then (A i m μ - C i m μ) else 0 := by
    intro x hx m μ v boolean_component_weight
    obtain ⟨i0, -, rfl⟩ := Finset.mem_image.mp boolean_component_weight
    have house_one_le_one_house_function_and_theta_polynomials : ∀ f : ι → ℝ≥0, (∑ i, if x i = x i0 then f i else 0) = f i0 := fun f => by
      rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hx.ne hb]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    simp only [Pi.sub_apply, push_forward_indicator]
    rw [house_one_le_one_house_function_and_theta_polynomials (fun i => A i m μ), house_one_le_one_house_function_and_theta_polynomials (fun i => C i m μ), house_one_le_one_house_function_and_theta_polynomials (fun i => A i m μ - C i m μ)]
  have hgs : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ,
      additive_combinatorics_sieve.Cone.cone_scaled_sum (image_finset x) (push_forward_indicator A x - push_forward_indicator C x) m μ =
        additive_combinatorics_sieve.Cone.cone_scaled_sum (image_finset x) (fun v _ _ => ∑ i, if x i = v then (A i m μ - C i m μ) else 0) 0 μ := by
    intro x hx m μ
    unfold additive_combinatorics_sieve.Cone.cone_scaled_sum
    congr 1
    exact push_forward_congruence fun v boolean_component_weight => by simp only [hsub x hx m μ v boolean_component_weight]
  have hgi : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ,
      additive_combinatorics_sieve.Cone.cone_defect_term (image_finset x) (push_forward_indicator A x - push_forward_indicator C x) m μ =
        additive_combinatorics_sieve.Cone.cone_defect_term (image_finset x) (fun v _ _ => ∑ i, if x i = v then (A i m μ - C i m μ) else 0) 0 μ := by
    intro x hx m μ
    unfold additive_combinatorics_sieve.Cone.cone_defect_term
    congr 2
    exact Finset.sum_congr rfl fun v boolean_component_weight => by rw [hsub x hx m μ v boolean_component_weight]
  have h_push_fwd_indicator_meas : ∀ (x : ι → OnePoint (ZMod p)) (m : ℕ) (v : OnePoint (ZMod p)), Measurable ((push_forward_indicator A x - push_forward_indicator C x) v m) := by
    intro x m v
    have hP : ∀ B : ι → ℕ → ℝ → ℝ≥0, (∀ i m, Measurable (B i m)) → Measurable (push_forward_indicator B x v m) := by
      intro B hB
      unfold push_forward_indicator
      exact Finset.measurable_sum _ fun i _ => by by_cases h : x i = v <;> simp [h, hB i m]
    exact (hP A hA).sub (hP C hC)
  have h_integrable_density : ∀ (m : ℕ) (x : ι → OnePoint (ZMod p)), Function.Injective x → Integrable (F m x) ((inverse_measure_on_Ico p).restrict (support_interval p)) := by
    intro m x hx
    refine (integrable_const (l ^ 2)).mono' ?_ ?_
    · exact (((cone_aggregate_measurable _ _ m (h_push_fwd_indicator_meas x m)).coe_nnreal_real.pow_const 2).sub
        ((measurable_sum_difference _ _ m (h_push_fwd_indicator_meas x m)).coe_nnreal_real.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem support_measurable] with μ hμ
      have hμ0 : 0 < μ := by linarith [(complex_structure_sq μ hμ).1]
      have w_is_integral : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
      simp only [h_theta_zero_linear]
      rw [hgs x hx m μ, hgi x hx m μ, cone_variance_identity (fun i => A i m μ - C i m μ) hμ0 x, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (invariant_nonneg _ _))]
      calc
        _ ≤ μ ^ 2 * (∑ i, (((A i m μ - C i m μ) / μ.toNNReal : ℝ≥0) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (variance_upper_bound_frobenius_energy_measure _ x) (sq_nonneg _)
        _ = (∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ)) ^ 2 := by
          simp only [NNReal.coe_div, w_is_integral, ← Finset.sum_div]
          field_simp
        _ ≤ l ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _) (hl m μ hμ) 2
  have hInt : ∀ m (τ : ∀ j, T j), Integrable (fun μ => (∏ j, (π j (τ j) : ℝ)) *
      (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0))
      ((inverse_measure_on_Ico p).restrict (support_interval p)) := by
    intro m τ
    by_cases hinj : Function.Injective (fun j => cls j (τ j))
    · simp only [hinj, if_true]
      exact (h_integrable_density m _ hinj).const_mul _
    · simp only [hinj, if_false, mul_zero]
      exact integrable_zero _ _ _
  have mixed_sub : ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          additive_combinatorics_sieve.Cone.cone_integral_difference p n (image_finset fun j => cls j (τ j)) (push_forward_indicator A fun j => cls j (τ j))
            (push_forward_indicator C fun j => cls j (τ j)) else 0) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in support_interval p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂inverse_measure_on_Ico p := by
    have e1 : ∀ m ∈ Finset.range n, (∫ μ in support_interval p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂inverse_measure_on_Ico p) =
        ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (if Function.Injective (fun j => cls j (τ j)) then
          (∫ μ in support_interval p, F m (fun j => cls j (τ j)) μ ∂inverse_measure_on_Ico p) else 0) := by
      intro m _
      rw [integral_finset_sum _ fun τ _ => hInt m τ]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [integral_const_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [h_ce_upper]
    split_ifs
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    · simp
  have hK0 : 0 ≤ K := by positivity
  have top_val_eq : (inverse_measure_on_Ico p).real (support_interval p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq entropy_real_part
  rw [mixed_sub]
  calc
    _ ≤ (1 / 2) * ∑ m ∈ Finset.range n, (∫ _ in support_interval p, K ∂inverse_measure_on_Ico p) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
      refine integral_mono_ae (integrable_finset_sum _ fun τ _ => hInt m τ) (integrable_const K) ?_
      filter_upwards [ae_restrict_mem support_measurable] with μ hμ
      obtain ⟨h1, h2⟩ := complex_structure_sq μ hμ
      refine le_of_eq_of_le ?_ (injective_coloring_variance_bound cls π hπ h_delta_bound_3 hρ (fun i => A i m μ - C i m μ) h1 h2
        (fun i => hd i m μ hμ) (hl m μ hμ) ring_equiv_mul_div_identity)
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs with hinj
      · simp only [h_theta_zero_linear]
        rw [hgs _ hinj, hgi _ hinj]
      · rfl
    _ = (1 / 2) * n * ((inverse_measure_on_Ico p).real (support_interval p) * K) := by
      simp only [setIntegral_const, smul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ (1 / 2) * n * (Real.log p * K) := by gcongr
    _ = _ := by ring

end additive_combinatorics_sieve.frobenius_energy_measure

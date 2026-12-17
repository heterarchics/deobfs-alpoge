module
public import Proofs.additive_sieve_approximation
public import Proofs.weighted_indicator_sieve
public import Proofs.weighted_integral_cone

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
namespace weighted_indicator_integral

def weighted_indicator_sum_weighted_indicator_integral (g : Parameters) (u : ℕ → ℝ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range g.K, u i * (g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ

theorem sequence_sets_disjoint (g : Parameters) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.scaled_indicator i) (g.scaled_indicator j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((i + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) := by
      have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.h_eta_pos_3.le)) g.beta_pos_x.le
    simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((j + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) := by
      have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.h_eta_pos_3.le)) g.beta_pos_x.le
    simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hi hj
    linarith [hj.2, hi.1]

theorem indicator_product_eq (g : Parameters) (i j : ℕ) (μ : ℝ) :
    (g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ * (g.scaled_indicator j).indicator (1 : ℝ → ℝ) μ =
      if i = j then (g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ else 0 := by
  split_ifs with h
  · subst h
    by_cases h1 : μ ∈ g.scaled_indicator i <;> simp [h1]
  · have hd := sequence_sets_disjoint g h
    by_cases h1 : μ ∈ g.scaled_indicator i
    · have h2 : μ ∉ g.scaled_indicator j := Set.disjoint_left.mp hd h1
      simp [h1, h2]
    · simp [h1]

theorem weighted_sum_multiplicative (g : Parameters) (u v : ℕ → ℝ) (μ : ℝ) :
    weighted_indicator_sum_weighted_indicator_integral g u μ * weighted_indicator_sum_weighted_indicator_integral g v μ = weighted_indicator_sum_weighted_indicator_integral g (fun i => u i * v i) μ := by
  unfold weighted_indicator_sum_weighted_indicator_integral
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : ∀ j ∈ Finset.range g.K, u i * (g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ *
      (v j * (g.scaled_indicator j).indicator (1 : ℝ → ℝ) μ) =
      if i = j then u i * v i * (g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ else 0 := by
    intro j _
    have := indicator_product_eq g i j μ
    split_ifs with h
    · subst h
      simp only [ite_true] at this
      calc u i * (g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ * (v i * (g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ)
          = u i * v i * ((g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ * (g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = u i * v i * (g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ := by rw [this]
    · simp only [h, ite_false] at this
      calc u i * (g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ * (v j * (g.scaled_indicator j).indicator (1 : ℝ → ℝ) μ)
          = u i * v j * ((g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ * (g.scaled_indicator j).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_congr rfl this]
  simp [Finset.sum_ite_eq, hi]


theorem beta_exp_positive_weighted_indicator_integral (g : Parameters) (i : ℕ) : 0 < g.β * Real.exp ((i : ℝ) * g.η) :=
  mul_pos g.beta_pos_x (Real.exp_pos _)

theorem beta_exp_monotone_weighted_indicator_integral (g : Parameters) (i : ℕ) :
    g.β * Real.exp ((i : ℝ) * g.η) ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [g.h_eta_pos_3])) g.beta_pos_x.le

theorem indicator_div_rewrite (g : Parameters) (i : ℕ) :
    (fun μ : ℝ => (g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ / μ) = (g.scaled_indicator i).indicator (fun μ => μ⁻¹) := by
  ext μ
  by_cases h : μ ∈ g.scaled_indicator i <;> simp [h]

theorem inverse_integrable_on_set (g : Parameters) (i : ℕ) : IntegrableOn (fun μ : ℝ => μ⁻¹) (g.scaled_indicator i) := by
  have hlo := beta_exp_positive_weighted_indicator_integral g i
  have hc : ContinuousOn (fun μ : ℝ => μ⁻¹)
      (Set.Icc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η))) := by
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hlo hx.1)
  have := hc.integrableOn_Icc (μ := volume)
  refine this.mono_set ?_
  intro x hx
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hx
  exact ⟨hx.1.le, hx.2⟩

theorem indicator_div_integrable_on_positive_reals (g : Parameters) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
  rw [indicator_div_rewrite]
  exact ((inverse_integrable_on_set g i).integrable_indicator measurableSet_Ioc).integrableOn

theorem indicator_integral_equals_eta (g : Parameters) (i : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ / μ = g.η := by
  have hlo := beta_exp_positive_weighted_indicator_integral g i
  have hle := beta_exp_monotone_weighted_indicator_integral g i
  have hsub : Set.Ioi (0 : ℝ) ∩ g.scaled_indicator i = g.scaled_indicator i := by
    apply Set.inter_eq_right.mpr
    intro x hx
    simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hx
    exact lt_trans hlo hx.1
  have hm : MeasurableSet (g.scaled_indicator i) := by unfold Parameters.scaled_indicator; exact measurableSet_Ioc
  rw [indicator_div_rewrite, setIntegral_indicator hm, hsub]
  have ht : g.scaled_indicator i = Set.Ioc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η)) := by
    simp [Parameters.scaled_indicator]
  rw [ht, ← intervalIntegral.integral_of_le hle, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hle)]
  rw [mul_div_mul_left _ _ g.beta_pos_x.ne', ← Real.exp_sub, Real.log_exp]
  ring

theorem weighted_sum_integral_formula_weighted_indicator_integral (g : Parameters) (u : ℕ → ℝ) :
    ∫ μ in Set.Ioi (0 : ℝ), weighted_indicator_sum_weighted_indicator_integral g u μ / μ = g.η * ∑ i ∈ Finset.range g.K, u i := by
  have h1 : (fun μ => weighted_indicator_sum_weighted_indicator_integral g u μ / μ) =
      fun μ => ∑ i ∈ Finset.range g.K, u i * ((g.scaled_indicator i).indicator (1 : ℝ → ℝ) μ / μ) := by
    ext μ
    simp only [weighted_indicator_sum_weighted_indicator_integral, Finset.sum_div, mul_div_assoc]
  rw [h1, integral_finsetSum]
  · simp_rw [integral_const_mul, indicator_integral_equals_eta]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact (indicator_div_integrable_on_positive_reals g i).const_mul _


theorem nnreal_indicator_coeq (s : Set ℝ) (μ : ℝ) :
    ((s.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = s.indicator (1 : ℝ → ℝ) μ := by
  by_cases h : μ ∈ s <;> simp [h]

theorem g_function_indicator_form {g : Parameters} (S : CoefficientData g) (m : ℕ) (μ : ℝ) :
    ((S.iterative_join m μ : ℝ≥0) : ℝ) = weighted_indicator_sum_weighted_indicator_integral g (fun i => if m < S.f i then (S.φ i : ℝ) else 0) μ := by
  unfold CoefficientData.iterative_join weighted_indicator_sum_weighted_indicator_integral
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · push_cast; congr 1
  · simp

theorem adjusted_value_as_weighted_sum (g : Parameters) (S : CoefficientData g) (hi s : ℝ) (P : ℕ) (matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ) (k m : ℕ) (μ : ℝ) :
    ((weighted_indicator_sum_additive_combinatorics_sieve g S hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function k m μ : ℝ≥0) : ℝ) =
      weighted_indicator_sum_weighted_indicator_integral g (fun i => (((((S.f i - (m + k) : ℕ) : ℝ) * coefficient_threshold_function g S hi s P i / matrix_entrywise_analytic_analytic_matrix_implicit_function).toNNReal : ℝ≥0) : ℝ))
        μ := by
  unfold weighted_indicator_sum_additive_combinatorics_sieve weighted_indicator_sum_weighted_indicator_integral
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

theorem iterated_sum_expansion {g : Parameters} (S S' : CoefficientData g) (hi s : ℝ) (P : ℕ) (matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ) (k n : ℕ) :
    weighted_integral_sum_additive_combinatorics_sieve n S.iterative_join (weighted_indicator_sum_additive_combinatorics_sieve g S' hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K, (if m < S.f i then (S.φ i : ℝ) else 0) *
        (((((S'.f i - (m + k) : ℕ) : ℝ) * coefficient_threshold_function g S' hi s P i / matrix_entrywise_analytic_analytic_matrix_implicit_function).toNNReal : ℝ≥0) : ℝ) := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [g_function_indicator_form, adjusted_value_as_weighted_sum, weighted_sum_multiplicative]
  exact weighted_sum_integral_formula_weighted_indicator_integral g _

theorem val_eq_M_val (g : Parameters) (S' : CoefficientData g) (hi s : ℝ) (P : ℕ) (matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ) (k n : ℕ) :
    single_weight_integral_sum n (weighted_indicator_sum_additive_combinatorics_sieve g S' hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K,
        (((((S'.f i - (m + k) : ℕ) : ℝ) * coefficient_threshold_function g S' hi s P i / matrix_entrywise_analytic_analytic_matrix_implicit_function).toNNReal : ℝ≥0) : ℝ) := by
  unfold single_weight_integral_sum
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [adjusted_value_as_weighted_sum]
  exact weighted_sum_integral_formula_weighted_indicator_integral g _

theorem sum_phi_f_identity (φ : ℝ) (f n : ℕ) (hf : f ≤ n) (hφ : 2 ≤ f → φ = 1) :
    ∑ m ∈ Finset.range n, ((if m < f then φ else 0) * ((f - (m + 0) : ℕ) : ℝ) - ((f - (m + 1) : ℕ) : ℝ)) =
      φ * f := by
  rcases Nat.lt_or_ge f 2 with h | h
  · interval_cases f
    · simp
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        have : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
        simp [show ¬ b < 1 by omega, show 1 - b = 0 by omega]
      · intro h0
        exfalso; exact h0 (Finset.mem_range.mpr (by omega))
  · rw [hφ h, one_mul]
    have : ∀ m ∈ Finset.range n, ((if m < f then (1 : ℝ) else 0) * ((f - (m + 0) : ℕ) : ℝ) -
        ((f - (m + 1) : ℕ) : ℝ)) = if m < f then 1 else 0 := by
      intro m _
      split_ifs with hm
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      · simp [show f - m = 0 by omega, show f - (m + 1) = 0 by omega]
    rw [Finset.sum_congr rfl this, Finset.sum_boole]
    congr 1
    rw [show (Finset.range n).filter (fun m => m < f) = Finset.range f by
      ext m; simp; omega]
    simp


theorem coefficient_threshold_nonneg {g : Parameters} (S : CoefficientData g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ coefficient_threshold_function g S hi s P i := by
  unfold coefficient_threshold_function
  split_ifs
  · exact le_min (beta_exp_positive_weighted_indicator_integral g i).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

theorem expansion_weighted_indicator_integral {g : Parameters} (S : CoefficientData g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    g.η * (coefficient_threshold_function g S hi s P i * ((S.φ i : ℝ) * S.f i)) =
      if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s else 0 := by
  unfold coefficient_threshold_function
  by_cases hφ : S.φ i = 0
  · simp [hφ]
  by_cases hf : S.f i = 0
  · simp [hf, min_eq_left hs]
  by_cases hl : 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)
  · rw [if_pos ⟨hφ, hf, hl⟩, if_pos hl]
    have h_finrank_nonneg : (0 : ℝ) < S.f i := by exact_mod_cast Nat.pos_of_ne_zero hf
    have : (S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) =
        min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s := by
      rw [mul_min_of_nonneg _ _ h_finrank_nonneg.le, mul_div_cancel₀ _ h_finrank_nonneg.ne']
    calc g.η * (min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) * ((S.φ i : ℝ) * S.f i))
        = g.η * S.φ i * ((S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i)) := by ring
      _ = _ := by rw [this]
  · rw [if_neg (fun h => hl h.2.2), if_neg hl]
    simp

theorem integral_sum_formula {g : Parameters} (S : CoefficientData g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P : ℕ) {matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ} (h_key_result_3 : 0 < matrix_entrywise_analytic_analytic_matrix_implicit_function) (n : ℕ)
    (hf : ∀ i, S.f i ≤ n) :
    S.power_param hi s P = matrix_entrywise_analytic_analytic_matrix_implicit_function * (weighted_integral_sum_additive_combinatorics_sieve n S.iterative_join (weighted_indicator_sum_additive_combinatorics_sieve g S hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function 0) -
      single_weight_integral_sum n (weighted_indicator_sum_additive_combinatorics_sieve g S hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function 1)) := by
  rw [iterated_sum_expansion, val_eq_M_val]
  have hnn : ∀ (k m i : ℕ), (((((S.f i - (m + k) : ℕ) : ℝ) * coefficient_threshold_function g S hi s P i / matrix_entrywise_analytic_analytic_matrix_implicit_function).toNNReal : ℝ≥0) : ℝ) =
      ((S.f i - (m + k) : ℕ) : ℝ) * coefficient_threshold_function g S hi s P i / matrix_entrywise_analytic_analytic_matrix_implicit_function := by
    intro k m i
    exact Real.coe_toNNReal _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (coefficient_threshold_nonneg S hi hs P i))
      h_key_result_3.le)
  simp_rw [hnn]
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold CoefficientData.power_param
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← expansion_weighted_indicator_integral S hi hs P i, ← sum_phi_f_identity (S.φ i : ℝ) (S.f i) n (hf i)
    (fun h => by rw [S.φ_one i h]; simp)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

end weighted_indicator_integral
end additive_combinatorics_sieve

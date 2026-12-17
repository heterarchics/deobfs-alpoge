import Mathlib
import Proofs.weighted_norm_convergence
import Proofs.weighted_norm_multilinear

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.B.weierstrass_contraction_decomposition

open scoped NNReal ENNReal Topology
open Filter ideal_geometry_conjectures.B

noncomputable section

section Basic

variable {σ : Type} [Fintype σ]

theorem weight_mult_additive (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp only [wt, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

theorem wt_const_ne_zero (ρ : σ → ℝ≥0) (hρ : positive_weight ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hρ i).ne')

theorem wt_ne_top_weighted_norm_multilinear_series (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top)

theorem coeff_norm_weight_bound (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β ≤ weighted_norm_sum ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) β

theorem weight_neg_eq_weierstrass_contraction_decomposition (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : weighted_norm_sum ρ (-f) = weighted_norm_sum ρ f := by
  simp only [weighted_norm_sum, map_neg, nnnorm_neg]

theorem weight_sum_triangle (witness_exists_5 : norm_is_seminorm) {ι : Type} (s : Finset ι) (ρ : σ → ℝ≥0)
    (F : ι → MvPowerSeries σ ℂ) : weighted_norm_sum ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, weighted_norm_sum ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weighted_norm_zero_power_series_weighted_norm_framework]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((witness_exists_5 σ ρ _ _ 0).1).trans (add_le_add le_rfl ih)

end Basic

section Div

variable {σ J : Type} [Fintype σ] [Fintype J]

open Classical in
def if_then_pick (α : J → σ →₀ ℕ) (β : σ →₀ ℕ) : Option J :=
  if h : ∃ j, α j ≤ β then some (Classical.choose h) else none

theorem find_min_index_spec (α : J → σ →₀ ℕ) {β : σ →₀ ℕ} {j : J} (h : if_then_pick α β = some j) : α j ≤ β := by
  unfold if_then_pick at h
  split_ifs at h with hh
  · rw [← Option.some.inj h]
    exact Classical.choose_spec hh

theorem find_min_index_none_spec (α : J → σ →₀ ℕ) {β : σ →₀ ℕ} (h : if_then_pick α β = none) (j : J) : ¬ α j ≤ β := by
  intro hj
  unfold if_then_pick at h
  rw [dif_pos ⟨j, hj⟩] at h
  exact Option.some_ne_none _ h

open Classical in
def state_machine_mono (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun γ => if if_then_pick α (γ + α j) = some j then MvPowerSeries.coeff (γ + α j) f else 0

open Classical in
def reduction_structure_residue_map_module_structure (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => if if_then_pick α β = none then MvPowerSeries.coeff β f else 0

open Classical in
theorem shifted_component_coeff (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff γ (state_machine_mono α j f) =
      if if_then_pick α (γ + α j) = some j then MvPowerSeries.coeff (γ + α j) f else 0 := rfl

open Classical in
theorem remainder_component_coeff (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (reduction_structure_residue_map_module_structure α f) = if if_then_pick α β = none then MvPowerSeries.coeff β f else 0 := rfl

open Classical in
theorem shifted_component_times_monomial_coeff (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (state_machine_mono α j f * MvPowerSeries.monomial (α j) 1) =
      if if_then_pick α β = some j then MvPowerSeries.coeff β f else 0 := by
  rw [MvPowerSeries.coeff_mul_monomial, mul_one]
  by_cases hle : α j ≤ β
  · rw [if_pos hle, shifted_component_coeff, tsub_add_cancel_of_le hle]
  · rw [if_neg hle]
    by_cases hs : if_then_pick α β = some j
    · exact absurd (find_min_index_spec α hs) hle
    · rw [if_neg hs]

theorem graded_decompose_map (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    f = ∑ j, state_machine_mono α j f * MvPowerSeries.monomial (α j) 1 + reduction_structure_residue_map_module_structure α f := by
  ext β
  rw [map_add, map_sum]
  simp only [shifted_component_times_monomial_coeff, remainder_component_coeff]
  cases h : if_then_pick α β with
  | none => simp
  | some ring_int_embedding =>
    rw [Finset.sum_eq_single ring_int_embedding (fun j _ hj => if_neg (fun e => hj (Option.some.inj e).symm))
      (fun h => absurd (Finset.mem_univ ring_int_embedding) h), if_pos rfl, if_neg (Option.some_ne_none ring_int_embedding),
      add_zero]

open Classical in
theorem weighted_norm_shifted_component (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) :
    weighted_norm_sum ρ (state_machine_mono α j f) * wt ρ (α j) =
      ∑' β, if if_then_pick α β = some j then (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β else 0 := by
  have hinj : Function.Injective (fun γ : σ →₀ ℕ => γ + α j) := add_left_injective (α j)
  have hsupp : Function.support (fun β => if if_then_pick α β = some j then
      (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β else 0) ⊆
      Set.range (fun γ : σ →₀ ℕ => γ + α j) := by
    intro β hβ
    rw [Function.mem_support] at hβ
    by_cases hs : if_then_pick α β = some j
    · exact ⟨β - α j, tsub_add_cancel_of_le (find_min_index_spec α hs)⟩
    · exact absurd (if_neg hs) hβ
  unfold weighted_norm_sum
  rw [← ENNReal.tsum_mul_right, ← hinj.tsum_eq hsupp]
  congr 1
  funext γ
  rw [shifted_component_coeff]
  by_cases hs : if_then_pick α (γ + α j) = some j
  · rw [if_pos hs, if_pos hs, weight_mult_additive, mul_assoc]
  · rw [if_neg hs, if_neg hs]
    simp

theorem weighted_norm_decomposition_bound (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    ∑ j, weighted_norm_sum ρ (state_machine_mono α j f) * wt ρ (α j) ≤ weighted_norm_sum ρ f := by
  simp only [weighted_norm_shifted_component]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  unfold weighted_norm_sum
  refine ENNReal.tsum_le_tsum fun β => ?_
  cases h : if_then_pick α β with
  | none => simp
  | some ring_int_embedding =>
    rw [Finset.sum_eq_single ring_int_embedding (fun j _ hj => if_neg (fun e => hj (Option.some.inj e).symm))
      (fun h => absurd (Finset.mem_univ ring_int_embedding) h), if_pos rfl]

def construction_data_foundations (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  ∑ j, state_machine_mono α j f * u j

theorem contracted_sum_norm_bound (witness_exists_5 : norm_is_seminorm) (h1b : norm_is_submultiplicative) (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ)
    (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, weighted_norm_sum ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) : weighted_norm_sum ρ (construction_data_foundations α u f) ≤ weighted_norm_sum ρ f / 2 := by
  unfold construction_data_foundations
  calc weighted_norm_sum ρ (∑ j, state_machine_mono α j f * u j) ≤ ∑ j, weighted_norm_sum ρ (state_machine_mono α j f * u j) := weight_sum_triangle witness_exists_5 _ _ _
    _ ≤ ∑ j, weighted_norm_sum ρ (state_machine_mono α j f) * (wt ρ (α j) / 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (h1b σ ρ _ _).trans (by gcongr; exact hu j)
    _ = (∑ j, weighted_norm_sum ρ (state_machine_mono α j f) * wt ρ (α j)) / 2 := by
        simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ ≤ weighted_norm_sum ρ f / 2 := ENNReal.div_le_div_right (weighted_norm_decomposition_bound ρ α f) 2

noncomputable def iterate_system (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    ℕ → MvPowerSeries σ ℂ
  | 0 => f
  | n + 1 => -construction_data_foundations α u (iterate_system α u f n)

theorem iterative_contraction_zero (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    iterate_system α u f 0 = f := rfl

theorem iterative_contraction_succ (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) (n : ℕ) :
    iterate_system α u f (n + 1) = -construction_data_foundations α u (iterate_system α u f n) := rfl

theorem iterate_norm_bound_weierstrass_contraction_decomposition (witness_exists_5 : norm_is_seminorm) (h1b : norm_is_submultiplicative) (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ)
    (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, weighted_norm_sum ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) (n : ℕ) : weighted_norm_sum ρ (iterate_system α u f n) ≤ 2⁻¹ ^ n * weighted_norm_sum ρ f := by
  induction n with
  | zero => rw [iterative_contraction_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [iterative_contraction_succ, weight_neg_eq_weierstrass_contraction_decomposition]
    calc weighted_norm_sum ρ (construction_data_foundations α u (iterate_system α u f n)) ≤ weighted_norm_sum ρ (iterate_system α u f n) / 2 :=
          contracted_sum_norm_bound witness_exists_5 h1b ρ α u hu _
      _ ≤ (2⁻¹ ^ n * weighted_norm_sum ρ f) / 2 := ENNReal.div_le_div_right ih 2
      _ = 2⁻¹ ^ (n + 1) * weighted_norm_sum ρ f := by rw [pow_succ, div_eq_mul_inv]; ring

theorem iterate_coeff_summable (witness_exists_5 : norm_is_seminorm) (h1b : norm_is_submultiplicative) (ρ : σ → ℝ≥0) (hρ : positive_weight ρ)
    (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, weighted_norm_sum ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) (hf : weighted_norm_sum ρ f < ⊤) (β : σ →₀ ℕ) :
    Summable (fun i => MvPowerSeries.coeff β (iterate_system α u f i)) := by
  have hb : ∀ i, (‖MvPowerSeries.coeff β (iterate_system α u f i)‖₊ : ℝ≥0∞) ≤
      2⁻¹ ^ i * (weighted_norm_sum ρ f * (wt ρ β)⁻¹) := by
    intro i
    rw [← mul_assoc, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (wt_const_ne_zero ρ hρ β)) (Or.inl (wt_ne_top_weighted_norm_multilinear_series ρ β))]
    exact (coeff_norm_weight_bound ρ _ β).trans (iterate_norm_bound_weierstrass_contraction_decomposition witness_exists_5 h1b ρ α u hu f i)
  have hs : ∑' i, (‖MvPowerSeries.coeff β (iterate_system α u f i)‖₊ : ℝ≥0∞) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top hf.ne (ENNReal.inv_ne_top.mpr (wt_const_ne_zero ρ hρ β)))
  exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.mp hs)

theorem summable_ite {ι : Type} (p : Prop) [Decidable p] (c : ι → ℂ) (hc : Summable c) :
    Summable (fun i => if p then c i else 0) := by
  by_cases hp : p
  · simpa [hp] using hc
  · simp [hp]

def tsum_power_series (G : ℕ → MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => ∑' i, MvPowerSeries.coeff β (G i)

theorem tsum_power_series_coeff (G : ℕ → MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (tsum_power_series G) = ∑' i, MvPowerSeries.coeff β (G i) := rfl

theorem tsum_power_series_norm_le (ρ : σ → ℝ≥0) (G : ℕ → MvPowerSeries σ ℂ) :
    weighted_norm_sum ρ (tsum_power_series G) ≤ ∑' i, weighted_norm_sum ρ (G i) := by
  unfold weighted_norm_sum
  calc ∑' β, (‖MvPowerSeries.coeff β (tsum_power_series G)‖₊ : ℝ≥0∞) * wt ρ β
      ≤ ∑' β, ∑' i, (‖MvPowerSeries.coeff β (G i)‖₊ : ℝ≥0∞) * wt ρ β := by
        refine ENNReal.tsum_le_tsum fun β => ?_
        rw [ENNReal.tsum_mul_right, tsum_power_series_coeff]
        gcongr
        exact enorm_tsum_le_tsum_enorm (f := fun i => MvPowerSeries.coeff β (G i))
    _ = _ := ENNReal.tsum_comm

theorem tsum_mul_coeff (G : ℕ → MvPowerSeries σ ℂ) (v : MvPowerSeries σ ℂ)
    (hG : ∀ γ, Summable (fun i => MvPowerSeries.coeff γ (G i))) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (tsum_power_series G * v) = ∑' i, MvPowerSeries.coeff β (G i * v) := by
  classical
  simp only [MvPowerSeries.coeff_mul, tsum_power_series_coeff]
  have hs : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal β, Summable (fun i =>
      MvPowerSeries.coeff p.1 (G i) * MvPowerSeries.coeff p.2 v) :=
    fun p _ => Summable.mul_right _ (hG p.1)
  rw [Summable.tsum_finsetSum hs]
  exact Finset.sum_congr rfl fun p _ => tsum_mul_right.symm

theorem tsum_monomial_coeff (G : ℕ → MvPowerSeries σ ℂ) (a : σ →₀ ℕ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (tsum_power_series G * MvPowerSeries.monomial a 1) =
      ∑' i, MvPowerSeries.coeff β (G i * MvPowerSeries.monomial a 1) := by
  by_cases h : a ≤ β
  · simp only [MvPowerSeries.coeff_mul_monomial, h, if_true, mul_one, tsum_power_series_coeff]
  · simp only [MvPowerSeries.coeff_mul_monomial, h, if_false, tsum_zero]

end Div

theorem weierstrass_prelim (witness_exists_5 : norm_is_seminorm) (h1b : norm_is_submultiplicative) : galois_sum_bound_prop := by
  intro σ J _ _ ρ hρ α u hu f hf
  classical
  have sc : ∀ γ, Summable (fun i => MvPowerSeries.coeff γ (iterate_system α u f i)) :=
    fun γ => iterate_coeff_summable witness_exists_5 h1b ρ hρ α u hu f hf γ
  have sQ : ∀ j γ, Summable (fun i => MvPowerSeries.coeff γ (state_machine_mono α j (iterate_system α u f i))) := by
    intro j γ
    simp only [shifted_component_coeff]
    exact summable_ite _ _ (sc _)
  refine ⟨fun j => tsum_power_series (fun i => state_machine_mono α j (iterate_system α u f i)), tsum_power_series (fun i => reduction_structure_residue_map_module_structure α (iterate_system α u f i)), ?_, ?_, ?_⟩
  · ext β
    obtain ⟨A, hA⟩ : ∃ A : ℕ → J → ℂ, A = fun i j =>
        MvPowerSeries.coeff β (state_machine_mono α j (iterate_system α u f i) * MvPowerSeries.monomial (α j) 1) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℕ → J → ℂ, B = fun i j =>
        MvPowerSeries.coeff β (state_machine_mono α j (iterate_system α u f i) * u j) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R : ℕ → ℂ, R = fun i => MvPowerSeries.coeff β (reduction_structure_residue_map_module_structure α (iterate_system α u f i)) :=
      ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun i => MvPowerSeries.coeff β (iterate_system α u f i) := ⟨_, rfl⟩
    have e1 : ∀ i, c i = ∑ j, A i j + R i := by
      intro i
      have := congrArg (MvPowerSeries.coeff β) (graded_decompose_map α (iterate_system α u f i))
      rw [map_add, map_sum] at this
      simpa only [hA, hR, hc] using this
    have e2 : ∀ i, c (i + 1) = - ∑ j, B i j := by
      intro i
      rw [hc, hB]
      show MvPowerSeries.coeff β (iterate_system α u f (i + 1)) = _
      rw [iterative_contraction_succ, construction_data_foundations, map_neg, map_sum]
    have sc_from_ack_two : ∀ j, Summable (fun i => A i j) := by
      intro j
      simp only [hA, shifted_component_times_monomial_coeff]
      exact summable_ite _ _ (sc β)
    have filter_bilinear_form_step : ∀ j, Summable (fun i => B i j) := by
      intro j
      simp only [hB, MvPowerSeries.coeff_mul]
      exact summable_sum fun p _ => Summable.mul_right _ (sQ j p.1)
    have norm_at_infty : Summable R := by
      simp only [hR, remainder_component_coeff]
      exact summable_ite _ _ (sc β)
    have gaussian_sum : Summable c := by rw [hc]; exact sc β
    have coeff_tsum_eq : ∀ j, MvPowerSeries.coeff β (tsum_power_series (fun i => state_machine_mono α j (iterate_system α u f i)) *
        MvPowerSeries.monomial (α j) 1) = ∑' i, A i j := by
      intro j
      rw [hA]
      exact tsum_monomial_coeff _ _ β
    have h_diag_eq_pow : ∀ j, MvPowerSeries.coeff β (tsum_power_series (fun i => state_machine_mono α j (iterate_system α u f i)) * u j) =
        ∑' i, B i j := by
      intro j
      rw [hB]
      exact tsum_mul_coeff _ (u j) (sQ j) β
    have h_size_bound_6 : MvPowerSeries.coeff β (tsum_power_series (fun i => reduction_structure_residue_map_module_structure α (iterate_system α u f i))) = ∑' i, R i := by
      rw [hR, tsum_power_series_coeff]
    have rational_in_zmultiples_implies_zero : MvPowerSeries.coeff β f = c 0 := by simp only [hc, iterative_contraction_zero]
    rw [map_add, map_sum, rational_in_zmultiples_implies_zero, h_size_bound_6]
    simp only [mul_add, map_add, coeff_tsum_eq, h_diag_eq_pow]
    have sum_swap_2 : ∑ j, ∑' i, A i j = ∑' i, ∑ j, A i j :=
      (Summable.tsum_finsetSum fun j _ => sc_from_ack_two j).symm
    have h_sum_mult_log : ∑ j, ∑' i, B i j = ∑' i, ∑ j, B i j :=
      (Summable.tsum_finsetSum fun j _ => filter_bilinear_form_step j).symm
    have hBc : ∑' i, ∑ j, B i j = - ∑' i, c (i + 1) := by
      rw [← tsum_neg]
      congr 1
      funext i
      rw [e2 i, neg_neg]
    have h_coeff_bounded_2 : ∑' i, ∑ j, A i j + ∑' i, R i = ∑' i, c i := by
      rw [← Summable.tsum_add (summable_sum fun j _ => sc_from_ack_two j) norm_at_infty]
      congr 1
      funext i
      rw [e1 i]
    rw [Finset.sum_add_distrib, sum_swap_2, h_sum_mult_log, hBc, add_right_comm, h_coeff_bounded_2, gaussian_sum.tsum_eq_zero_add]
    ring
  · calc ∑ j, weighted_norm_sum ρ (tsum_power_series (fun i => state_machine_mono α j (iterate_system α u f i))) * wt ρ (α j)
        ≤ ∑ j, (∑' i, weighted_norm_sum ρ (state_machine_mono α j (iterate_system α u f i))) * wt ρ (α j) :=
          Finset.sum_le_sum fun j _ => by gcongr; exact tsum_power_series_norm_le ρ _
      _ = ∑' i, ∑ j, weighted_norm_sum ρ (state_machine_mono α j (iterate_system α u f i)) * wt ρ (α j) := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          exact Finset.sum_congr rfl fun j _ => ENNReal.tsum_mul_right.symm
      _ ≤ ∑' i, weighted_norm_sum ρ (iterate_system α u f i) :=
          ENNReal.tsum_le_tsum fun i => weighted_norm_decomposition_bound ρ α (iterate_system α u f i)
      _ ≤ ∑' i, 2⁻¹ ^ i * weighted_norm_sum ρ f :=
          ENNReal.tsum_le_tsum fun i => iterate_norm_bound_weierstrass_contraction_decomposition witness_exists_5 h1b ρ α u hu f i
      _ = 2 * weighted_norm_sum ρ f := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  · intro β hβ j hj
    apply hβ
    have hs : if_then_pick α β ≠ none := fun h => find_min_index_none_spec α h j hj
    rw [tsum_power_series_coeff]
    simp only [remainder_component_coeff, hs, if_false, tsum_zero]

section Weights

variable {σ : Type} [Fintype σ]

theorem prod_min_one_le_rho (ρ : σ → ℝ≥0) (i : σ) : ∏ k, min 1 (ρ k) ≤ ρ i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  calc min 1 (ρ i) * ∏ k ∈ Finset.univ.erase i, min 1 (ρ k) ≤ min 1 (ρ i) * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun _ _ => min_le_left _ _
    _ ≤ ρ i := by rw [mul_one]; exact min_le_right _ _

theorem prod_min_one_pos (ρ : σ → ℝ≥0) (hρ : positive_weight ρ) : 0 < ∏ k, min 1 (ρ k) :=
  Finset.prod_pos fun k _ => lt_min one_pos (hρ k)

theorem prod_min_one_le_one (ρ : σ → ℝ≥0) : ∏ k, min 1 (ρ k) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => zero_le) fun k _ => min_le_left _ _

theorem weighted_prod_ineq (ω : σ → ℕ) (hω : ∀ i, 0 < ω i) (c t : ℝ≥0) (hc : c ≤ 1) (ht : t ≤ 1)
    (ρ : σ → ℝ≥0) (h_rho_lower_bound : ∀ i, c ≤ ρ i) (α : σ →₀ ℕ) (n : ℕ) (hn : n ≤ ∑ i, ω i * α i) :
    ∏ i, ((c * t) ^ ω i) ^ α i ≤ t ^ n * ∏ i, ρ i ^ α i := by
  have h1 : ∏ i, ((c * t) ^ ω i) ^ α i = (∏ i, c ^ (ω i * α i)) * t ^ (∑ i, ω i * α i) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_pow]
  rw [h1, mul_comm (t ^ n)]
  refine mul_le_mul' (Finset.prod_le_prod₀ (fun i _ => zero_le) fun i _ => ?_)
    (pow_le_pow_of_le_one (zero_le) ht hn)
  calc c ^ (ω i * α i) ≤ c ^ α i :=
        pow_le_pow_of_le_one (zero_le) hc (Nat.le_mul_of_pos_left _ (hω i))
    _ ≤ ρ i ^ α i := pow_le_pow_left₀ (zero_le) (h_rho_lower_bound i) _

end Weights

theorem weierstrass_condition_two_holds : leading_monomial_dominance := by
  intro σ _ ω hω g α₀ hg h1 add_order_eq_n_2
  obtain ⟨ρ, hρ, hM⟩ := hg
  obtain ⟨c, h_c_def⟩ : ∃ c : ℝ≥0, c = ∏ k, min 1 (ρ k) := ⟨_, rfl⟩
  have hc0 : 0 < c := h_c_def ▸ prod_min_one_pos ρ hρ
  have hc1 : c ≤ 1 := h_c_def ▸ prod_min_one_le_one ρ
  have h_rho_lower_bound : ∀ i, c ≤ ρ i := fun i => h_c_def ▸ prod_min_one_le_rho ρ i
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ∑ i, ω i * α₀ i := ⟨_, rfl⟩
  obtain ⟨M, norm_sum_eq_m⟩ : ∃ M : ℝ≥0, weighted_norm_sum ρ g = M := ⟨_, (ENNReal.coe_toNNReal hM.ne).symm⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, m = min 1 (c ^ d / (2 * (M + 1))) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min one_pos (div_pos (pow_pos hc0 d) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hc0 hm0)] with θ hθ
  obtain ⟨_, h_theta_le_bound⟩ := hθ
  obtain ⟨t, h_t_def_2⟩ : ∃ t : ℝ≥0, t = θ / c := ⟨_, rfl⟩
  have h_theta_eq_2 : θ = c * t := by rw [h_t_def_2]; field_simp
  have flat_subproperty_from_valuation_separation : t < m := by
    rw [h_t_def_2, div_lt_iff₀ hc0, mul_comm]
    exact h_theta_le_bound
  have h_t_le_one : t ≤ 1 := flat_subproperty_from_valuation_separation.le.trans (hm ▸ min_le_left _ _)
  have htm : t ≤ c ^ d / (2 * (M + 1)) := flat_subproperty_from_valuation_separation.le.trans (hm ▸ min_le_right _ _)
  have h_tm_bound : t * M ≤ c ^ d / 2 := by
    calc t * M ≤ t * (M + 1) := by gcongr; exact le_self_add
      _ ≤ (c ^ d / (2 * (M + 1))) * (M + 1) := by gcongr
      _ = c ^ d / 2 := by field_simp
  have hN : t ^ (d + 1) * M ≤ (c * t) ^ d / 2 := by
    calc t ^ (d + 1) * M = t ^ d * (t * M) := by ring
      _ ≤ t ^ d * (c ^ d / 2) := by gcongr
      _ = (c * t) ^ d / 2 := by rw [mul_pow]; ring
  have wt_eq_prod_formula : ∀ α : σ →₀ ℕ, wt (fun i => θ ^ ω i) α = ((∏ i, ((c * t) ^ ω i) ^ α i : ℝ≥0) : ℝ≥0∞) := by
    intro α
    unfold wt
    rw [h_theta_eq_2]
    push_cast
    rfl
  have log_height_bound_2 : ∀ α, (‖MvPowerSeries.coeff α (g - MvPowerSeries.monomial α₀ 1)‖₊ : ℝ≥0∞) *
      wt (fun i => θ ^ ω i) α ≤
      ((t ^ (d + 1) : ℝ≥0) : ℝ≥0∞) * ((‖MvPowerSeries.coeff α g‖₊ : ℝ≥0∞) * wt ρ α) := by
    intro α
    classical
    by_cases hα : α = α₀
    · subst hα
      simp [h1]
    · rw [map_sub, MvPowerSeries.coeff_monomial_ne hα, sub_zero]
      by_cases hg0 : MvPowerSeries.coeff α g = 0
      · simp [hg0]
      · have hn : d + 1 ≤ ∑ i, ω i * α i := hd ▸ add_order_eq_n_2 α hα hg0
        have hk := weighted_prod_ineq ω hω c t hc1 h_t_le_one ρ h_rho_lower_bound α (d + 1) hn
        rw [mul_left_comm]
        gcongr
        rw [wt_eq_prod_formula]
        unfold wt
        exact_mod_cast hk
  have hw0 : wt (fun i => θ ^ ω i) α₀ = (((c * t) ^ d : ℝ≥0) : ℝ≥0∞) := by
    rw [wt_eq_prod_formula, hd, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm
  calc weighted_norm_sum (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1)
      ≤ ∑' α, ((t ^ (d + 1) : ℝ≥0) : ℝ≥0∞) * ((‖MvPowerSeries.coeff α g‖₊ : ℝ≥0∞) * wt ρ α) :=
        ENNReal.tsum_le_tsum log_height_bound_2
    _ = ((t ^ (d + 1) * M : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_left]
        change _ * weighted_norm_sum ρ g = _
        rw [norm_sum_eq_m]
        push_cast
        rfl
    _ ≤ (((c * t) ^ d / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hN
    _ = wt (fun i => θ ^ ω i) α₀ / 2 := by
        rw [hw0, ENNReal.coe_div two_ne_zero]
        rfl

theorem weierstrass_main (witness_exists_5 : norm_is_seminorm) (cover_refinement_2 : span_membership_from_ode) (h4 : galois_sum_bound_prop) (leading_monomial_dom : leading_monomial_dominance) : division_by_prepared_polynomial := by
  intro Y _ P μ hP ideal_restriction_norm_bound hμ f hf
  classical
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = MvPowerSeries.coeff (Finsupp.single none μ) P := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Option Y →₀ ℕ, α₀ = Finsupp.single none μ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : MvPowerSeries (Option Y) ℂ, g = p⁻¹ • P := ⟨_, rfl⟩
  obtain ⟨ω, h_omega_def_3⟩ : ∃ ω : Option Y → ℕ, ω = fun o => Option.elim o 1 (fun _ => μ + 1) :=
    ⟨_, rfl⟩
  have hp0 : p ≠ 0 := hp ▸ hμ
  have hω : ∀ i, 0 < ω i := by
    intro i
    cases i <;> simp [h_omega_def_3]
  have integral_g_j : g ∈ everywhere_convergent (Option Y) := by
    obtain ⟨ρ, hρ, h⟩ := hP
    refine ⟨ρ, hρ, ?_⟩
    rw [hg, ((witness_exists_5 (Option Y) ρ P P p⁻¹).2.1)]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top h
  have hg1 : MvPowerSeries.coeff α₀ g = 1 := by
    rw [hg, map_smul, smul_eq_mul, hα₀, ← hp]
    exact inv_mul_cancel₀ hp0
  have h_orthogonal_nilpotent : ω none = 1 := by rw [h_omega_def_3]; rfl
  have omega_bound : ∀ y, ω (some y) = μ + 1 := by intro y; rw [h_omega_def_3]; rfl
  have add_order_eq_n_2 : ∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 →
      ∑ i, ω i * α₀ i < ∑ i, ω i * α i := by
    intro α kernel_nonzero hα
    have hPα : MvPowerSeries.coeff α P ≠ 0 := by
      intro h
      apply hα
      rw [hg, map_smul, h, smul_zero]
    rw [Fintype.sum_option, Fintype.sum_option, h_orthogonal_nilpotent]
    simp only [omega_bound, hα₀, Finsupp.single_eq_same, Finsupp.single_apply, reduceCtorEq, if_false,
      mul_zero, Finset.sum_const_zero, add_zero, one_mul]
    by_contra hle
    rw [not_lt] at hle
    have hy : ∀ y, α (some y) = 0 := by
      intro y
      by_contra hy0
      have : μ + 1 ≤ ∑ y, (μ + 1) * α (some y) :=
        le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hy0))
          (Finset.single_le_sum (f := fun y => (μ + 1) * α (some y))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
      omega
    have h_alpha_single : α = Finsupp.single none (α none) := by
      ext o
      cases o with
      | none => simp
      | some y => simp [hy y]
    have hne' : α none ≠ μ := by
      intro h
      apply kernel_nonzero
      rw [h_alpha_single, h, hα₀]
    have hlt : α none < μ := by omega
    exact hPα (by rw [h_alpha_single]; exact ideal_restriction_norm_bound _ hlt)
  obtain ⟨h_decomp_23, h_factorization_2, h_third_component_7⟩ := hf
  have h_prod_min_pos := prod_min_one_pos h_decomp_23 h_factorization_2
  have aeval_homogeneous_scaling_independence_valuation := leading_monomial_dom (Option Y) ω hω g α₀ integral_g_j hg1 add_order_eq_n_2
  have h_eventually_in_u : ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0), θ ∈ Set.Ioo 0 (min 1 (∏ k, min 1 (h_decomp_23 k))) :=
    Ioo_mem_nhdsGT (lt_min one_pos h_prod_min_pos)
  obtain ⟨θ, h_theta_2, h_siegel_exists, h_continuous_theta⟩ := (aeval_homogeneous_scaling_independence_valuation.and h_eventually_in_u).exists
  have rho_pos : positive_weight (fun i => θ ^ ω i) := fun i => pow_pos h_siegel_exists _
  have h_theta_bound_3 : ∀ i, θ ^ ω i ≤ h_decomp_23 i := by
    intro i
    calc θ ^ ω i ≤ θ := pow_le_of_le_one (zero_le) (h_continuous_theta.le.trans (min_le_left _ _))
          (hω i).ne'
      _ ≤ ∏ k, min 1 (h_decomp_23 k) := h_continuous_theta.le.trans (min_le_right _ _)
      _ ≤ h_decomp_23 i := prod_min_one_le_rho h_decomp_23 i
  have hfB : f ∈ convergent_at_weight (fun i => θ ^ ω i) :=
    lt_of_le_of_lt (cover_refinement_2 (Option Y) _ h_decomp_23 h_theta_bound_3 f) h_third_component_7
  obtain ⟨h, r, hfe, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hsupp⟩ := h4 (Option Y) Unit (fun i => θ ^ ω i) rho_pos (fun _ => α₀)
    (fun _ => g - MvPowerSeries.monomial α₀ 1) (fun _ => h_theta_2) f hfB
  refine ⟨p⁻¹ • h (), ?_, ?_⟩
  · refine ⟨fun i => θ ^ ω i, rho_pos, ?_⟩
    rw [((witness_exists_5 (Option Y) _ (h ()) (h ()) p⁻¹).2.1)]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    have hb1 : weighted_norm_sum (fun i => θ ^ ω i) (h ()) * wt (fun i => θ ^ ω i) α₀ ≤
        2 * weighted_norm_sum (fun i => θ ^ ω i) f := by
      simpa using homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have hb2 : weighted_norm_sum (fun i => θ ^ ω i) (h ()) * wt (fun i => θ ^ ω i) α₀ < ⊤ :=
      lt_of_le_of_lt hb1 (ENNReal.mul_lt_top (by norm_num) hfB)
    exact ENNReal.lt_top_of_mul_ne_top_left hb2.ne (wt_const_ne_zero _ rho_pos α₀)
  · intro α hα
    have hr : f - p⁻¹ • h () * P = r := by
      have e : f = h () * g + r := by
        rw [hfe]
        simp
      rw [e, hg, mul_smul_comm, smul_mul_assoc]
      abel
    rw [hr]
    by_contra kernel_nonzero
    exact hsupp α kernel_nonzero () (by rw [hα₀]; exact Finsupp.single_le_iff.mpr hα)

theorem weierstrass_prelim_decomposition_holds : galois_sum_bound_prop :=
  weierstrass_prelim ideal_geometry_conjectures.B.weighted_norm_multilinear_series.weighted_norm_is_seminorm ideal_geometry_conjectures.B.weighted_norm_multilinear_series.weighted_norm_is_submultiplicative

theorem division_by_prepared_polynomial_trivially_holds : division_by_prepared_polynomial :=
  weierstrass_main ideal_geometry_conjectures.B.weighted_norm_multilinear_series.weighted_norm_is_seminorm ideal_geometry_conjectures.B.weighted_norm_multilinear_series.weighted_norm_monotone_in_weights weierstrass_prelim_decomposition_holds weierstrass_condition_two_holds

end

end ideal_geometry_conjectures.B.weierstrass_contraction_decomposition

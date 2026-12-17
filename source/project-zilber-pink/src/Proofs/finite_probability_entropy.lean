module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace holomorphic_function
variable {Ω α β : Type*} [Fintype Ω]
open Classical in
def probability_x (p : Ω → Prop) : ℝ := (Finset.univ.filter p).card / Fintype.card Ω
open Classical in
def H (Y : Ω → α) : ℝ := ∑ a ∈ Finset.univ.image Y, Real.negMulLog (probability_x fun ω => Y ω = a)
def conditional_entropy_finite_probability_entropy (Y : Ω → α) (Z : Ω → β) : ℝ := H (fun ω => (Y ω, Z ω)) - H Z

section iterated_exp_properties_hold

private theorem probability_eq_filter_card_over_total (p : Ω → Prop) [DecidablePred p] :
    probability_x p = (Finset.univ.filter p).card / Fintype.card Ω := by
  unfold probability_x; congr

private theorem filter_measure_nonneg (p : Ω → Prop) : 0 ≤ probability_x p := by
  unfold probability_x; positivity

private theorem probability_le_one_finite_probability_entropy_4 (p : Ω → Prop) : probability_x p ≤ 1 := by
  unfold probability_x
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _)

private theorem density_monotone_equidistribution_zeta_properties_3 {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : probability_x p ≤ probability_x q := by
  classical
  rw [probability_eq_filter_card_over_total, probability_eq_filter_card_over_total]
  gcongr
  exact h _

private theorem prob_positive_if_holds {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < probability_x p := by
  classical
  rw [probability_eq_filter_card_over_total]
  apply div_pos
  · exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [h]⟩
  · exact_mod_cast Fintype.card_pos_iff.2 ⟨ω⟩

private theorem fiber_card_positive (Y : Ω → α) (ω : Ω) : 0 < probability_x fun ω' => Y ω' = Y ω :=
  prob_positive_if_holds (rfl : Y ω = Y ω)

private theorem probability_complement_eq_one_minus [Nonempty Ω] (p : Ω → Prop) : probability_x (fun ω => ¬ p ω) = 1 - probability_x p := by
  classical
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [probability_eq_filter_card_over_total, probability_eq_filter_card_over_total, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc, ← Nat.cast_add,
    add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

private theorem loc_expectation_finite_sum {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (p : Ω → Prop) :
    probability_x (fun ω' => p (e ω')) = probability_x p := by
  classical
  rw [probability_eq_filter_card_over_total, probability_eq_filter_card_over_total, Fintype.card_congr e, ← Finset.sum_boole, ← Finset.sum_boole]
  rw [Equiv.sum_comp e (fun ω => if p ω then (1 : ℝ) else 0)]

private theorem comp_integral_value (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, probability_x (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := Y)
    (fun ω _ => hs ω) (fun ω => g (Y ω)), Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [probability_eq_filter_card_over_total, Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul]
  ring

private theorem avg_indicator_decomposition (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = probability_x p * x + probability_x (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, probability_eq_filter_card_over_total, probability_eq_filter_card_over_total (fun ω => ¬ p ω),
    nsmul_eq_mul, nsmul_eq_mul]
  ring

private theorem mass_const [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private theorem avg_monotone {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω := by
  gcongr with ω
  exact h ω

private theorem prob_sum_le_one (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, probability_x (fun ω => Y ω = a) ≤ 1 := by
  have h := comp_integral_value Y (fun _ => (1 : ℝ)) hs
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← h]
  exact div_le_one_of_le₀ le_rfl (Nat.cast_nonneg _)

private theorem entropy_formula_finite_probability_entropy_3 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (probability_x fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [comp_integral_value Y (fun a => -Real.log (probability_x fun ω' => Y ω' = a))
    (fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)), H]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog]
  ring

private theorem entropy_empty_zero_finite_probability_entropy_3 [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [H]

private theorem entropy_deterministic_map {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := by
  rw [entropy_formula_finite_probability_entropy_3, entropy_formula_finite_probability_entropy_3]
  apply avg_monotone
  intro ω
  exact neg_le_neg (Real.log_le_log (fiber_card_positive Z ω) (density_monotone_equidistribution_zeta_properties_3 fun ω' h_omega_ge_half => h ω' ω h_omega_ge_half))

private theorem entropy_bound_by_cross_entropy (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  classical
  have ht : ∀ ω, Y ω ∈ Finset.univ.image Y :=
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [comp_integral_value Y (fun a => -Real.log (q a)) ht, H]
  have key : ∀ a ∈ Finset.univ.image Y, Real.negMulLog (probability_x fun ω => Y ω = a) +
      ((probability_x fun ω => Y ω = a) - q a) ≤ (probability_x fun ω => Y ω = a) * -Real.log (q a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    have hp := fiber_card_positive Y ω
    have hl := Real.log_le_sub_one_of_pos (div_pos (hq ω) hp)
    rw [Real.log_div (hq ω).ne' hp.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hp.le
    have he : (probability_x fun ω' => Y ω' = Y ω) * (q (Y ω) / (probability_x fun ω' => Y ω' = Y ω) - 1) =
        q (Y ω) - probability_x fun ω' => Y ω' = Y ω := by field_simp
    simp only [Real.negMulLog]
    linarith
  have hsum : ∑ a ∈ Finset.univ.image Y, q a ≤ ∑ a ∈ Finset.univ.image Y,
      probability_x fun ω => Y ω = a := by
    rcases isEmpty_or_nonempty Ω with sym_implies | sym_implies
    · simp
    have h := comp_integral_value Y (fun _ => (1 : ℝ)) ht
    have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_self hc] at h
    rw [← h]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a ha _ => h0 a ha) h1
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    exact hs ω
  have h2 := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2
  linarith

private theorem mutual_info_bound_by_cross (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ)
    (hr : ∀ ω, 0 < r (Y ω) (Z ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a b, 0 ≤ r a b)
    (h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1) :
    conditional_entropy_finite_probability_entropy Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ ω, Z ω ∈ Finset.univ.image Z :=
    fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  have hw : ∑ x ∈ s ×ˢ Finset.univ.image Z, (probability_x fun ω => Z ω = x.2) * r x.1 x.2 ≤ 1 := by
    rw [Finset.sum_product_right]
    calc ∑ b ∈ Finset.univ.image Z, ∑ a ∈ s, (probability_x fun ω => Z ω = b) * r a b
        = ∑ b ∈ Finset.univ.image Z, (probability_x fun ω => Z ω = b) * ∑ a ∈ s, r a b := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ b ∈ Finset.univ.image Z, probability_x fun ω => Z ω = b :=
          Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (filter_measure_nonneg _) (h1 b)
      _ ≤ 1 := prob_sum_le_one Z one_point_weighted_sum_probabilistic_independence_bounds
  have hg := entropy_bound_by_cross_entropy (fun ω => (Y ω, Z ω)) (fun x => (probability_x fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (fiber_card_positive Z ω) (hr ω)) (s ×ˢ Finset.univ.image Z)
    (fun ω => Finset.mem_product.2 ⟨hs ω, one_point_weighted_sum_probabilistic_independence_bounds ω⟩) (fun x _ => mul_nonneg (filter_measure_nonneg _) (h0 _ _)) hw
  have e : ∀ ω, -Real.log ((probability_x fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (probability_x fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (fiber_card_positive Z ω).ne' (hr ω).ne']
    ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, add_div, ← entropy_formula_finite_probability_entropy_3 Z] at hg
  unfold conditional_entropy_finite_probability_entropy
  linarith

private theorem mutual_info_fano_bound_finite_probability_entropy_3 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) :
    conditional_entropy_finite_probability_entropy Y Z ≤ Real.binEntropy (probability_x fun ω => Y ω ≠ f (Z ω)) +
      (probability_x fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with sym_implies | sym_implies
  · simp [conditional_entropy_finite_probability_entropy, entropy_empty_zero_finite_probability_entropy_3, probability_x]
  have omega_singleton : Ω := sym_implies.some
  set ε := probability_x fun ω => Y ω ≠ f (Z ω) with hε
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs omega_singleton⟩
  have hε0 : 0 ≤ ε := filter_measure_nonneg _
  have epsilon_minus_one_mem : ε ≤ 1 := probability_le_one_finite_probability_entropy_4 _
  have hn : probability_x (fun ω => ¬ Y ω = f (Z ω)) = ε := rfl
  have h_theta_param : probability_x (fun ω => Y ω = f (Z ω)) = 1 - ε := by
    have := probability_complement_eq_one_minus (fun ω => Y ω = f (Z ω))
    rw [hn] at this
    linarith
  have hq : 0 ≤ ε / s.card := div_nonneg hε0 eval2_homogeneous_scaling_compatible_embedding_lifting.le
  let r : α → β → ℝ := fun a b => if a = f b then 1 - ε else ε / s.card
  have hr : ∀ ω, 0 < r (Y ω) (Z ω) := by
    intro ω
    by_cases h : Y ω = f (Z ω)
    · simp only [r, h, ↓reduceIte]
      have := prob_positive_if_holds (p := fun ω => Y ω = f (Z ω)) h
      linarith
    · simp only [r, h, ↓reduceIte]
      exact div_pos (prob_positive_if_holds (p := fun ω => Y ω ≠ f (Z ω)) h) eval2_homogeneous_scaling_compatible_embedding_lifting
  have h0 : ∀ a b, 0 ≤ r a b := by
    intro a b
    simp only [r]
    split_ifs <;> linarith
  have h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1 := by
    intro b
    calc ∑ a ∈ s, r a b ≤ ∑ a ∈ s, ((if a = f b then 1 - ε else 0) + ε / s.card) :=
          Finset.sum_le_sum fun a _ => by simp only [r]; split_ifs <;> linarith
      _ = (if f b ∈ s then 1 - ε else 0) + ε := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel₀ _ eval2_homogeneous_scaling_compatible_embedding_lifting.ne']
      _ ≤ 1 := by split_ifs <;> linarith
  have hm := mutual_info_bound_by_cross Y Z r hr s hs h0 h1
  have e : ∀ ω, -Real.log (r (Y ω) (Z ω)) =
      if Y ω = f (Z ω) then -Real.log (1 - ε) else -Real.log (ε / s.card) := by
    intro ω
    simp only [r]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun ω _ => e ω, avg_indicator_decomposition (fun ω => Y ω = f (Z ω)), h_theta_param, hn] at hm
  refine hm.trans (le_of_eq ?_)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  by_cases hz : ε = 0
  · simp [hz]
  · rw [Real.log_div hz eval2_homogeneous_scaling_compatible_embedding_lifting.ne']
    ring

private theorem entropy_log_card_bound_finite_probability_entropy_3 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with sym_implies | sym_implies
  · rw [entropy_empty_zero_finite_probability_entropy_3]
    exact Real.log_natCast_nonneg _
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs sym_implies.some⟩
  have h := entropy_bound_by_cross_entropy Y (fun _ => 1 / (s.card : ℝ)) (fun _ => by positivity) s hs
    (fun _ _ => by positivity)
    (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel eval2_homogeneous_scaling_compatible_embedding_lifting.ne']))
  rwa [mass_const, one_div, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end iterated_exp_properties_hold

theorem mutual_info_le_entropy_finite_probability_entropy_3 (Y : Ω → α) (Z : Ω → β) : conditional_entropy_finite_probability_entropy Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y :=
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  have h := mutual_info_bound_by_cross Y Z (fun a _ => probability_x fun ω => Y ω = a) (fun ω => fiber_card_positive Y ω) _ hY
    (fun _ _ => filter_measure_nonneg _) (fun _ => prob_sum_le_one Y hY)
  rwa [← entropy_formula_finite_probability_entropy_3 Y] at h
theorem mutual_info_fano_fintype [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    conditional_entropy_finite_probability_entropy Y Z ≤ Real.binEntropy (probability_x fun ω => Y ω ≠ f (Z ω)) +
      (probability_x fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) := by
  have h := mutual_info_fano_bound_finite_probability_entropy_3 Y Z f Finset.univ fun _ => Finset.mem_univ _
  rwa [Finset.card_univ] at h
variable {γ : Type*}
theorem density_nonneg_equidistribution_zeta_properties_3 (p : Ω → Prop) : 0 ≤ probability_x p := filter_measure_nonneg p
theorem probability_at_most_one (p : Ω → Prop) : probability_x p ≤ 1 := probability_le_one_finite_probability_entropy_4 p
theorem entropy_nonneg_of_random_variable (Y : Ω → α) : 0 ≤ H Y := by
  unfold H
  exact Finset.sum_nonneg fun _ _ => Real.negMulLog_nonneg (filter_measure_nonneg _) (probability_le_one_finite_probability_entropy_4 _)
theorem entropy_monotone_under_factor_finite_probability_entropy {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := entropy_deterministic_map h
theorem entropy_eq_under_bijection {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (entropy_deterministic_map fun ω ω' => (h ω ω').1) (entropy_deterministic_map fun ω ω' => (h ω ω').2)
theorem entropy_invariant_under_equiv_finite_probability_entropy_3 {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  rw [entropy_formula_finite_probability_entropy_3, entropy_formula_finite_probability_entropy_3, Fintype.card_congr e, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  exact congrArg (fun t => -Real.log t) (loc_expectation_finite_sum e fun x => Y x = Y (e ω))
theorem entropy_upper_bound_log_card [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) := by
  have h := entropy_log_card_bound_finite_probability_entropy_3 Y (s := Finset.univ) fun _ => Finset.mem_univ _
  rwa [Finset.card_univ] at h
theorem entropy_as_expected_log_probability (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (probability_x fun ω' => Y ω' = Y ω)) / Fintype.card Ω := entropy_formula_finite_probability_entropy_3 Y
theorem entropy_eq_log_card_uniform [Fintype α] [Nonempty Ω] {Y : Ω → α}
    (h : ∀ a, probability_x (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [entropy_formula_finite_probability_entropy_3]
  simp_rw [h, one_div, Real.log_inv, neg_neg]
  exact mass_const _
theorem entropy_pair_subadditivity (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have h := mutual_info_le_entropy_finite_probability_entropy_3 Y Z
  unfold conditional_entropy_finite_probability_entropy at h
  linarith
theorem entropy_pair_additivity_independent {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, probability_x (fun ω => Y ω = a ∧ Z ω = b) =
    probability_x (fun ω => Y ω = a) * probability_x fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [entropy_formula_finite_probability_entropy_3, entropy_formula_finite_probability_entropy_3 Y, entropy_formula_finite_probability_entropy_3 Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  have e : (probability_x fun ω' => (Y ω', Z ω') = (Y ω, Z ω)) =
      (probability_x fun ω' => Y ω' = Y ω) * probability_x fun ω' => Z ω' = Z ω := by
    rw [← h]
    simp only [Prod.mk.injEq]
  rw [e, Real.log_mul (fiber_card_positive Y ω).ne' (fiber_card_positive Z ω).ne']
  ring
theorem fano_inequality (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    conditional_entropy_finite_probability_entropy Y Z ≤ Real.binEntropy (probability_x fun ω => Y ω ≠ f (Z ω)) +
      (probability_x fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := mutual_info_fano_bound_finite_probability_entropy_3 Y Z f s hs
end holomorphic_function

end entropy_decomposition_determinant

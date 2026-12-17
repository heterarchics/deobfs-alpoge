module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace gl_index_type
variable {Ω α β : Type*} [Fintype Ω]
open Classical in
def probability_x (p : Ω → Prop) : ℝ := (Finset.univ.filter p).card / Fintype.card Ω
open Classical in
def H (Y : Ω → α) : ℝ := ∑ a ∈ Finset.univ.image Y, Real.negMulLog (probability_x fun ω => Y ω = a)
def conditional_entropy_finite_probability_entropy (Y : Ω → α) (Z : Ω → β) : ℝ := H (fun ω => (Y ω, Z ω)) - H Z

section collective_hypotheses_height_bound_implications

private theorem probability_nonneg_finite_probability_entropy_2 (p : Ω → Prop) : 0 ≤ probability_x p := by
  unfold probability_x; positivity

private theorem prob_mono_modular_update_probability {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : probability_x p ≤ probability_x q := by
  classical
  unfold probability_x
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun ω hω => ?_)) (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω

private theorem probability_le_one_finite_probability_entropy_2 (p : Ω → Prop) : probability_x p ≤ 1 := by
  unfold probability_x
  exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_le_univ _)) (Nat.cast_nonneg _)

private theorem card_omega_pos (ω : Ω) : (0 : ℝ) < Fintype.card Ω :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩)

private theorem card_pos_of_mem {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < probability_x p := by
  unfold probability_x
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, ?_⟩)) (card_omega_pos ω)
  simpa using h

private theorem card_fiber_pos (Y : Ω → α) (ω : Ω) : 0 < probability_x fun ω' => Y ω' = Y ω :=
  card_pos_of_mem (ω := ω) rfl

private theorem probability_complement [Nonempty Ω] (p : Ω → Prop) : probability_x (fun ω => ¬ p ω) = 1 - probability_x p := by
  classical
  have hN := (card_omega_pos (Classical.arbitrary Ω)).ne'
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) p
  rw [Finset.card_univ] at h
  unfold probability_x
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN, ← h, Nat.cast_add, add_comm]
  congr

private theorem probability_fiber_decomposition (Y : Ω → α) (p : Ω → Prop) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, probability_x (fun ω => Y ω = a ∧ p ω) = probability_x p := by
  classical
  unfold probability_x
  rw [← Finset.sum_div, Finset.card_eq_sum_card_fiberwise (f := Y) (t := s) fun ω _ => hs ω, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  ext ω
  simp [and_comm]

private theorem fiber_probabilities_sum_le_one (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, probability_x (fun ω => Y ω = a) ≤ 1 := by
  have h := probability_fiber_decomposition Y (fun _ => True) hs
  simp only [and_true] at h
  exact h ▸ probability_le_one_finite_probability_entropy_2 _

private theorem expectation_via_fibers (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, probability_x (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, probability_x, div_mul_eq_mul_div]

private theorem expectation_of_ite (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = probability_x p * x + probability_x (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, add_div, probability_x, probability_x,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr

private theorem mass_const [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hN := (card_omega_pos (Classical.arbitrary Ω)).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]

private theorem average_monotone {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

private theorem entropy_formula_finite_probability_entropy_2 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (probability_x fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [expectation_via_fibers Y (fun a => -Real.log (probability_x fun ω' => Y ω' = a)) (s := Finset.univ.image Y)
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω), H]
  refine Finset.sum_congr (by congr) fun a _ => ?_
  rw [Real.negMulLog, neg_mul, mul_neg]

private theorem entropy_empty_zero_finite_probability_entropy_2 [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [entropy_formula_finite_probability_entropy_2]

private theorem mutual_info_empty_zero [IsEmpty Ω] (Y : Ω → α) (Z : Ω → β) : conditional_entropy_finite_probability_entropy Y Z = 0 := by
  simp [conditional_entropy_finite_probability_entropy, entropy_empty_zero_finite_probability_entropy_2]

private theorem entropy_monotone_deterministic_map {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z := by
  rw [entropy_formula_finite_probability_entropy_2, entropy_formula_finite_probability_entropy_2]
  exact average_monotone fun ω => neg_le_neg (Real.log_le_log (card_fiber_pos Z ω) (prob_mono_modular_update_probability fun ω' => h ω' ω))

private theorem entropy_upper_bound_by_distribution (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s)
    (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  rcases isEmpty_or_nonempty Ω with sym_implies | sym_implies
  · simp [entropy_empty_zero_finite_probability_entropy_2]
  have existence_special_eigenvector : ∀ ω, -Real.log (probability_x fun ω' => Y ω' = Y ω) ≤
      -Real.log (q (Y ω)) + q (Y ω) / (probability_x fun ω' => Y ω' = Y ω) - 1 := fun ω => by
    have h := Real.log_le_sub_one_of_pos (div_pos (hq ω) (card_fiber_pos Y ω))
    rw [Real.log_div (hq ω).ne' (card_fiber_pos Y ω).ne'] at h
    linarith
  have h_ratio_in_oval : (∑ ω, q (Y ω) / probability_x fun ω' => Y ω' = Y ω) / Fintype.card Ω ≤ 1 := by
    rw [expectation_via_fibers Y (fun a => q a / probability_x fun ω' => Y ω' = a) hs]
    refine le_trans (Finset.sum_le_sum fun a ha => ?_) h1
    rw [mul_div_assoc', mul_comm, mul_div_assoc]
    exact mul_le_of_le_one_right (h0 a ha) (div_self_le_one _)
  have h := average_monotone existence_special_eigenvector
  rw [← entropy_formula_finite_probability_entropy_2, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_div, add_div, mass_const] at h
  linarith

private theorem mutual_info_upper_bound (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ) (hr : ∀ ω, 0 < r (Y ω) (Z ω))
    (s : β → Finset α) (hs : ∀ ω, Y ω ∈ s (Z ω)) (h0 : ∀ a b, 0 ≤ r a b) (h1 : ∀ b, ∑ a ∈ s b, r a b ≤ 1) :
    conditional_entropy_finite_probability_entropy Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have morphism_evaluation_at_points : ∀ ω, Z ω ∈ Finset.univ.image Z := fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  let e : (Σ _ : β, α) ↪ α × β := ⟨fun x => (x.2, x.1), by rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨⟩; rfl⟩
  have h := entropy_upper_bound_by_distribution (fun ω => (Y ω, Z ω)) (fun x => probability_x (fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (card_fiber_pos Z ω) (hr ω)) (((Finset.univ.image Z).sigma s).map e)
    (fun ω => Finset.mem_map.2 ⟨⟨Z ω, Y ω⟩, Finset.mem_sigma.2 ⟨morphism_evaluation_at_points ω, hs ω⟩, rfl⟩)
    (fun x _ => mul_nonneg (probability_nonneg_finite_probability_entropy_2 _) (h0 _ _)) (by
      rw [Finset.sum_map, Finset.sum_sigma]
      refine le_trans (Finset.sum_le_sum fun b _ => ?_) (fiber_probabilities_sum_le_one Z morphism_evaluation_at_points)
      change ∑ a ∈ s b, probability_x (fun ω => Z ω = b) * r a b ≤ _
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (probability_nonneg_finite_probability_entropy_2 _) (h1 b))
  have hsplit : ∀ ω, -Real.log (probability_x (fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (probability_x fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (card_fiber_pos Z ω).ne' (hr ω).ne', neg_add]
  simp only [hsplit] at h
  rw [Finset.sum_add_distrib, add_div, ← entropy_formula_finite_probability_entropy_2] at h
  rw [conditional_entropy_finite_probability_entropy]
  linarith

private theorem mutual_info_fano_bound_finite_probability_entropy_2 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    conditional_entropy_finite_probability_entropy Y Z ≤ Real.binEntropy (probability_x fun ω => Y ω ≠ f (Z ω)) +
      (probability_x fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with sym_implies | sym_implies
  · simp [mutual_info_empty_zero, probability_x]
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  set ε := probability_x fun ω => Y ω ≠ f (Z ω) with hε
  have hε0 : 0 ≤ ε := probability_nonneg_finite_probability_entropy_2 _
  have epsilon_minus_one_mem : ε ≤ 1 := probability_le_one_finite_probability_entropy_2 _
  have hright : probability_x (fun ω => ¬ Y ω ≠ f (Z ω)) = 1 - ε := probability_complement _
  have h := mutual_info_upper_bound Y Z (fun a b => if a ≠ f b then ε / s.card else 1 - ε)
    (fun ω => by
      split_ifs with hω
      · exact div_pos (card_pos_of_mem (ω := ω) hω) hk
      · exact hright ▸ card_pos_of_mem (ω := ω) hω)
    (fun _ => s) hs (fun a b => by split_ifs; exacts [div_nonneg hε0 hk.le, sub_nonneg.2 epsilon_minus_one_mem])
    (fun b => by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have h_filter_card_le : ((s.filter fun a => a ≠ f b).card : ℝ) ≤ s.card :=
        Nat.cast_le.2 (Finset.card_filter_le _ _)
      have h_filter_card_le_one : ((s.filter fun a => ¬ a ≠ f b).card : ℝ) ≤ 1 := by
        refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun a ha a' ha' => ?_)
        rw [not_not.1 (Finset.mem_filter.1 ha).2, not_not.1 (Finset.mem_filter.1 ha').2]
      have h₁ := mul_le_mul_of_nonneg_right h_filter_card_le (div_nonneg hε0 hk.le)
      have h₂ := mul_le_mul_of_nonneg_right h_filter_card_le_one (sub_nonneg.2 epsilon_minus_one_mem)
      rw [mul_div_cancel₀ _ hk.ne'] at h₁
      linarith)
  simp only [apply_ite fun x => -Real.log x] at h
  rw [expectation_of_ite, hright, ← hε] at h
  have nonvanishing_log_representation : ε * -Real.log (ε / s.card) = ε * -Real.log ε + ε * Real.log s.card := by
    rcases hε0.eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.log_div h0.ne' hk.ne']; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

private theorem entropy_log_card_bound_finite_probability_entropy_2 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) : H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with sym_implies | sym_implies
  · simpa only [entropy_empty_zero_finite_probability_entropy_2] using Real.log_natCast_nonneg s.card
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  have h := entropy_upper_bound_by_distribution Y (fun _ => (s.card : ℝ)⁻¹) (fun _ => inv_pos.2 hk) s hs (fun _ _ => (inv_pos.2 hk).le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
  rwa [mass_const, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end collective_hypotheses_height_bound_implications

theorem mutual_info_le_entropy_finite_probability_entropy_2 (Y : Ω → α) (Z : Ω → β) : conditional_entropy_finite_probability_entropy Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y := fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [entropy_formula_finite_probability_entropy_2]
  exact mutual_info_upper_bound Y Z (fun a _ => probability_x fun ω => Y ω = a) (card_fiber_pos Y) (fun _ => Finset.univ.image Y) hY
    (fun _ _ => probability_nonneg_finite_probability_entropy_2 _) fun _ => fiber_probabilities_sum_le_one Y hY
theorem mutual_info_fano_bound_fintype [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    conditional_entropy_finite_probability_entropy Y Z ≤ Real.binEntropy (probability_x fun ω => Y ω ≠ f (Z ω)) +
      (probability_x fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) :=
  mutual_info_fano_bound_finite_probability_entropy_2 Y Z f Finset.univ fun _ => Finset.mem_univ _
variable {γ : Type*}
theorem density_nonneg_equidistribution_zeta_properties_2 (p : Ω → Prop) : 0 ≤ probability_x p := probability_nonneg_finite_probability_entropy_2 p
theorem measure_le_one (p : Ω → Prop) : probability_x p ≤ 1 := probability_le_one_finite_probability_entropy_2 p
theorem entropy_nonnegativity_finite_probability_entropy (Y : Ω → α) : 0 ≤ H Y := by
  rw [entropy_formula_finite_probability_entropy_2]
  exact div_nonneg (Finset.sum_nonneg fun ω _ => neg_nonneg.2 (Real.log_nonpos (density_nonneg_equidistribution_zeta_properties_2 _) (measure_le_one _)))
    (Nat.cast_nonneg _)
theorem entropy_le_of_deterministic_map {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z :=
  entropy_monotone_deterministic_map h
theorem entropy_eq_of_bijection_on_fibers {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (entropy_le_of_deterministic_map fun ω ω' => (h ω ω').1) (entropy_le_of_deterministic_map fun ω ω' => (h ω ω').2)
theorem entropy_invariant_under_equiv_finite_probability_entropy_2 {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  classical
  have hpr : ∀ p : Ω → Prop, probability_x (fun ω' => p (e ω')) = probability_x p := fun p => by
    unfold probability_x
    rw [Fintype.card_congr e]
    congr 2
    exact Finset.card_equiv e fun ω' => by simp
  rw [entropy_formula_finite_probability_entropy_2, entropy_formula_finite_probability_entropy_2, Fintype.card_congr e, ← e.sum_comp]
  congr 1
  exact Finset.sum_congr rfl fun ω' _ => by rw [← hpr fun ω => Y ω = Y (e ω')]; rfl
theorem entropy_bounded_by_log_card [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) :=
  entropy_log_card_bound_finite_probability_entropy_2 Y fun _ => Finset.mem_univ _
theorem entropy_as_expected_log_probability (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (probability_x fun ω' => Y ω' = Y ω)) / Fintype.card Ω := entropy_formula_finite_probability_entropy_2 Y
theorem entropy_of_uniform_equals_log_card [Fintype α] [Nonempty Ω] {Y : Ω → α} (h : ∀ a, probability_x (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [entropy_formula_finite_probability_entropy_2]
  simp only [h, one_div, Real.log_inv, neg_neg]
  exact mass_const _
theorem entropy_subadditivity_joint (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have := mutual_info_le_entropy_finite_probability_entropy_2 Y Z
  rw [conditional_entropy_finite_probability_entropy] at this; linarith
theorem entropy_of_pair_additivity_independent {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, probability_x (fun ω => Y ω = a ∧ Z ω = b) =
    probability_x (fun ω => Y ω = a) * probability_x fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [entropy_formula_finite_probability_entropy_2, entropy_formula_finite_probability_entropy_2 Y, entropy_formula_finite_probability_entropy_2 Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  rw [h, Real.log_mul (card_fiber_pos Y ω).ne' (card_fiber_pos Z ω).ne', neg_add]
theorem fano_inequality (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    conditional_entropy_finite_probability_entropy Y Z ≤ Real.binEntropy (probability_x fun ω => Y ω ≠ f (Z ω)) +
      (probability_x fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := mutual_info_fano_bound_finite_probability_entropy_2 Y Z f s hs
end gl_index_type

end entropy_decomposition_determinant

import Proofs.number_field_root_counting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.compatible_valuation_family_structure
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem main_implication_chain_main_implication_chains_2 : box_properties → fiber_nonvanishing_and_roots → valuation_integrality_spectral := by
  intro box_properties_2 box_to_fiber L _ m O₁ O₂ approximable_set_matroid_filtration_valuation c₁ c₂ total_coeff_degree h
  have swap_flag := fun G : L[X][X] => box_properties_2 L m m 0 0 G 0
  have c₁' := (swap_flag O₁).2.2.2.2.2.2.2.2.2.1 _ c₁
  have flip : ∀ O : L[X][X], transcendental_extension_class_derivation_conductor_valuation m O → ∀ x y, x ∈ cone_set (swap O) y ↔ y ∈ cone_set O x := fun O c x y => by
    rw [(box_to_fiber L m _ y ((swap_flag O).2.2.2.2.2.2.2.2.2.1 _ c)).2.2, (box_to_fiber L m _ x c).2.2, ← (swap_flag O).2.2.2.2.2.2.1 (x, y)]
    rfl
  set n := bivariate_nat_degree O₁ * bivariate_swap_nat_degree O₂ with hn
  let c : L → ℕ := fun x' => ∑ v ∈ approximable_set_matroid_filtration_valuation, ∑ y ∈ cone_set O₁ v, if x' ∈ cone_set (swap O₂) y then 1 else 0
  have sub : ∀ v ∈ approximable_set_matroid_filtration_valuation, ∀ y ∈ cone_set O₁ v, (approximable_set_matroid_filtration_valuation.filter fun x' => x' ∈ cone_set (swap O₂) y) = cone_set (swap O₂) y := by
    intro v fatou_component y hy
    ext x'
    exact ⟨fun h' => (mem_filter.1 h').2, fun h' => mem_filter.2 ⟨(h v fatou_component).2 x' ⟨y, hy, h'⟩, h'⟩⟩
  have total : ∑ x' ∈ approximable_set_matroid_filtration_valuation, c x' = ∑ h_existence_witness ∈ approximable_set_matroid_filtration_valuation, n := by
    rw [sum_comm]
    refine sum_congr rfl fun v fatou_component => ?_
    rw [sum_comm, hn, ← (h v fatou_component).1.1, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    rw [← card_filter, sub v fatou_component y hy, (h v fatou_component).1.2 y hy]
  have le : ∀ x' ∈ approximable_set_matroid_filtration_valuation, c x' ≤ n := by
    intro x' _
    have e : c x' = ∑ v ∈ approximable_set_matroid_filtration_valuation, ∑ y ∈ cone_set O₂ x', if v ∈ cone_set (swap O₁) y then 1 else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← card_filter, ← card_filter]
      congr 1
      ext y
      simp only [mem_filter, flip O₁ c₁, flip O₂ c₂, and_comm]
    rw [e, sum_comm]
    calc _ ≤ ∑ _y ∈ cone_set O₂ x', bivariate_swap_nat_degree O₁ := sum_le_sum fun y _ => by
          rw [← card_filter, ← (swap_flag O₁).2.2.2.2.2.2.2.2.1]
          exact (card_le_card fun v fatou_component => (mem_filter.1 fatou_component).2).trans (box_to_fiber L m _ y c₁').2.1
      _ ≤ bivariate_swap_nat_degree O₁ * bivariate_nat_degree O₂ := by
          rw [sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (box_to_fiber L m _ x' c₂).2.1
      _ ≤ n := total_coeff_degree
  have eq := (sum_eq_sum_iff_of_le le).1 total
  unfold weighted_root_sum
  rw [sum_sub_distrib, sub_eq_zero, ← hn]
  calc ∑ v ∈ approximable_set_matroid_filtration_valuation, (n : L) * v = ∑ x' ∈ approximable_set_matroid_filtration_valuation, ∑ v ∈ approximable_set_matroid_filtration_valuation, ∑ y ∈ cone_set O₁ v, if x' ∈ cone_set (swap O₂) y then x' else 0 := by
        refine sum_congr rfl fun x' hx' => ?_
        rw [← eq x' hx']
        simp only [c, Nat.cast_sum, sum_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun v fatou_component => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y hy => ?_
        rw [← sum_filter, sub v fatou_component y hy]

theorem nonzero_weight_existence_main_implication_chains_2 : galois_descent_iterated_bounds := by
  intro L _ _ O₁ O₂ approximable_set_matroid_filtration_valuation kernel_nonzero h
  obtain ⟨φ⟩ : Nonempty (L →+* ℂ) := inferInstance
  obtain ⟨v, fatou_component, hmax⟩ := exists_max_image approximable_set_matroid_filtration_valuation (fun v => Complex.normSq (φ v)) kernel_nonzero
  refine ⟨v, fatou_component, fun h0 => ?_⟩
  obtain ⟨full, ⟨v', ⟨y', hy', hv'⟩, hne'⟩, closed⟩ := h v fatou_component
  have e : ∑ y ∈ cone_set O₁ v, ∑ x' ∈ cone_set (swap O₂) y, (v - x') = 0 := by
    refine Eq.trans ?_ h0
    have : ∀ y ∈ cone_set O₁ v, ∑ x' ∈ cone_set (swap O₂) y, (v - x') = (bivariate_swap_nat_degree O₂ : L) * v - ∑ x' ∈ cone_set (swap O₂) y, x' :=
      fun y hy => by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, full.2 y hy]
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, full.1, weighted_root_sum, Nat.cast_mul, mul_assoc]
  let t : L →+ ℝ := Complex.reAddGroupHom.comp ((AddMonoidHom.mulLeft (starRingEnd ℂ (φ v))).comp φ.toAddMonoidHom)
  have ht : ∀ x' ∈ approximable_set_matroid_filtration_valuation, Complex.normSq (φ v - φ x') ≤ 2 * t (v - x') := by
    intro x' hx'
    have := hmax x' hx'
    simp only [Complex.normSq_apply] at this
    simp [t, Complex.normSq_apply]
    nlinarith
  have t0 : ∀ y ∈ cone_set O₁ v, ∀ x' ∈ cone_set (swap O₂) y, 0 ≤ t (v - x') := fun y hy x' hx' => by
    linarith [ht x' (closed x' ⟨y, hy, hx'⟩), Complex.normSq_nonneg (φ v - φ x')]
  have e' := congrArg t e
  simp only [map_sum, map_zero] at e'
  have z := (sum_eq_zero_iff_of_nonneg (t0 y' hy')).1
    ((sum_eq_zero_iff_of_nonneg fun y hy => sum_nonneg (t0 y hy)).1 e' y' hy') v' hv'
  have := ht v' (closed v' ⟨y', hy', hv'⟩)
  rw [z, mul_zero] at this
  exact hne' (φ.injective (sub_eq_zero.1 (Complex.normSq_eq_zero.1 (le_antisymm this (Complex.normSq_nonneg _))))).symm

end height_comparison_framework.compatible_valuation_family_structure

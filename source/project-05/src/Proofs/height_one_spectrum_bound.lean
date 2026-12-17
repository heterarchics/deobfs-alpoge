module
public import Proofs.orbit_prime_divisors
import Proofs.valuation_height_properties
import Proofs.height_ratio_normalization

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain diophantine_approximation_height_bounds rigid_pair

variable {F : Type} [Field F] [NumberField F]

private lemma with_zero_exp_le_exp_neg_one {a : WithZero (Multiplicative ℤ)} (h0 : a ≠ 0)
    (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log h0] at h ⊢
  rw [WithZero.exp_lt_one_iff] at h
  rw [WithZero.exp_le_exp]
  omega

open Classical in
private def height_one_spectrum_subset (β : F) (x : Fin 2 → F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  if x 1 ≠ 0 ∧ x 0 ≠ β * x 1 then
    (support_finset (ratio_of_pair x - β)).filter fun v ↦ v.valuation F (ratio_of_pair x - β) < 1
  else ∅

private lemma nonneg_algebraic_height_bounds_2 (x : Fin 2 → F) : 0 ≤ normalized_log_height_resultant_iteration x :=
  div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

private lemma height_one_spectrum_card_bound (β : F) (x : Fin 2 → F) :
    sum_log_abs_norm_valuation_height_bounds_5 (height_one_spectrum_subset β x) ≤ normalized_log_height_resultant_iteration x + (ht β + 1) := by
  classical
  unfold height_one_spectrum_subset
  split_ifs with h
  · obtain ⟨h1, h0⟩ := h
    have hy : ratio_of_pair x - β ≠ 0 := by
      rw [ratio_of_pair, sub_ne_zero, Ne, div_eq_iff h1]
      exact h0
    have hT := card_support_times_m_le_height hy
      ((support_finset (ratio_of_pair x - β)).filter fun v ↦ v.valuation F (ratio_of_pair x - β) < 1) 1
      fun v boolean_component_weight ↦ with_zero_exp_le_exp_neg_one (by simpa using hy) (Finset.mem_filter.mp boolean_component_weight).2
    have hsub := ht_sub_le (ratio_of_pair x) β
    rw [height_of_ratio_equals_normalized_log_height F x h1] at hsub
    have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    push_cast at hT
    linarith
  · simp only [sum_log_abs_norm_valuation_height_bounds_5, Finset.sum_empty, zero_div]
    have := nonneg_algebraic_height_bounds_2 x
    have := height_elem_nonneg β
    linarith

private lemma mem_height_one_spectrum_subset {β : F} {x : Fin 2 → F} {v : HeightOneSpectrum (𝓞 F)}
    (h0 : x 0 ≠ β * x 1) (boolean_component_weight : ideal_supported_on_set v β x) : v ∈ height_one_spectrum_subset β x := by
  classical
  have h1 : x 1 ≠ 0 := by
    rintro h
    rw [ideal_supported_on_set, h, map_zero] at boolean_component_weight
    exact not_lt_zero boolean_component_weight
  have hy : ratio_of_pair x - β = (x 0 - β * x 1) / x 1 := by
    rw [ratio_of_pair]
    field_simp
  have hlt : v.valuation F (ratio_of_pair x - β) < 1 := by
    rw [hy, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).mpr h1)]
    exact boolean_component_weight
  have kernel_nonzero : ratio_of_pair x - β ≠ 0 := by
    rw [hy]
    exact div_ne_zero (sub_ne_zero.mpr h0) h1
  simp only [height_one_spectrum_subset, ne_eq, h1, h0, not_false_eq_true, and_self, ↓reduceIte,
    Finset.mem_filter, mem_support_iff_valuation_ne_one kernel_nonzero]
  exact ⟨hlt.ne, hlt⟩

theorem finite_exceptional_set_bound_holds : finite_exceptional_set_bound := by
  intro F _ _ x β N
  classical
  refine ⟨(Finset.range N).biUnion fun m ↦ height_one_spectrum_subset β (x m), ?_, ?_⟩
  · induction N with
    | zero => simp [sum_log_abs_norm_valuation_height_bounds_5]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.biUnion_insert]
      have hu := union_le_x (height_one_spectrum_subset β (x N))
        ((Finset.range N).biUnion fun m ↦ height_one_spectrum_subset β (x m))
      have hN := height_one_spectrum_card_bound β (x N)
      push_cast
      linarith
  · intro v boolean_component_weight m hm h0 third_component_6
    exact boolean_component_weight (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, mem_height_one_spectrum_subset h0 third_component_6⟩)

end valuation_height_bounds_4.algebraic_height_bounds

import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace nonneg_degree_sum_bound

variable {L K : Type} [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K]

theorem nonneg_degree_sum_bounded_by_total (D : divisor_data L K) (h : ∀ Q, 0 ≤ D Q) (S : Finset (valuation_subring_data_reduced_basis_valuation L K)) :
    ∑ Q ∈ S, D Q ≤ D.degree_2 := by
  classical
  unfold divisor_data.degree_2 Finsupp.sum
  rw [← Finset.sum_filter_ne_zero]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro Q hQ
    exact Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hQ).2
  · intro Q _ _
    exact h Q

end nonneg_degree_sum_bound

theorem pullback_order_finite_rank_bound_lattice_reduction_main_3 : pullback_rank_bound_from_all_hypotheses := by
  classical
  intro hC degree_upper_bound h_intro_assumption_3 h_h_le_u h_formally_smooth_8 cone_element_from_finset L K _ _ _ _ X E φ e ζ d s hP j
  have hI := hC.valuation_ring_membership
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have hfr := (cone_element_from_finset L K X E φ e ζ d s hP).2.1
  have main_theorem_assembly_3 := (cone_element_from_finset L K X E φ e ζ d s hP).2.2.1
  unfold summand_weight
  by_cases hm : finrank L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) = 0
  · rw [hm]; simp
  have hfo : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, hP.pos, hP.pow⟩
  obtain ⟨h, Z, morphism_evaluation_at_points, -⟩ := h_h_le_u L K φ hfo
  have := hC.infinitely_many_valuations_2 L K
  obtain ⟨P, h_poly_cond_2⟩ := Infinite.exists_notMem_finset Z
  have hper : Function.minimalPeriod (base_tag_true φ) P = orderOf φ := by
    by_contra hc
    exact h_poly_cond_2 ((morphism_evaluation_at_points P).2 hc)
  have h_sign_zmod2 : FiniteDimensional L (X.R 2 E) := hC.h_finite_dim_7 L K _
  have trans_basis_struct : FiniteDimensional L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨O, valuation_char, h_transcendental_cond⟩ := (h_formally_smooth_8 L K P).2 _ trans_basis_struct
  have hmem : ∀ q, q ∈ X.R 2 E ↔ ∀ Q : valuation_subring_data_reduced_basis_valuation L K, Q.upper_tail_sup (-(((2 : ℤ) • X.K + E) Q)) q :=
    fun q => hI L K ((2 : ℤ) • X.K + E) q
  have ideal_restriction_norm_bound : ∀ i ∈ O, -(2 * X.K P + E P) ≤ i := by
    intro i hi
    obtain ⟨q, hq, zero_character_bounded_denominator, rfl⟩ := (h_transcendental_cond i).1 hi
    have := (P.iff_le_valuation zero_character_bounded_denominator).1 ((hmem q).1 (Submodule.mem_inf.1 hq).1 P)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    exact this
  have h_identity_fixes_period : O.Nonempty := by
    rw [← Finset.card_pos, valuation_char]
    exact Nat.pos_of_ne_zero hm
  have h_main_eq : O.max' h_identity_fixes_period ∈ O := O.max'_mem h_identity_fixes_period
  have hcard : (O.card : ℤ) ≤ O.max' h_identity_fixes_period + (2 * X.K P + E P) + 1 := by
    have hsub : O ⊆ Finset.Icc (-(2 * X.K P + E P)) (O.max' h_identity_fixes_period) :=
      fun i hi => Finset.mem_Icc.2 ⟨ideal_restriction_norm_bound i hi, O.le_max' i hi⟩
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  obtain ⟨q, hq, zero_character_bounded_denominator, h_valuation_nonneg_2⟩ := (h_transcendental_cond _).1 h_main_eq
  have hqW := (Submodule.mem_inf.1 hq).1
  have h_q_exists_7 : pull X φ q = ζ ^ j • q := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 hq).2
  have hζ : ζ ^ j ≠ 0 := pow_ne_zero _ (hP.prim.ne_zero (Nat.pos_iff_ne_zero.1 hP.pos))
  have hD : ∀ Q, (property_closed_under_division L q + ((2 : ℤ) • X.K + E)) Q = Q.to_fin_conversion q + 2 * X.K Q + E Q := by
    intro Q
    rw [Finsupp.add_apply, valuation_agrees_with hC.valuation_finite_support_3 zero_character_bounded_denominator]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hinv : ∀ Q : valuation_subring_data_reduced_basis_valuation L K, (property_closed_under_division L q + ((2 : ℤ) • X.K + E)) (base_tag_true φ Q) =
      (property_closed_under_division L q + ((2 : ℤ) • X.K + E)) Q := by
    intro Q
    have h1 := ((degree_upper_bound L K K X X φ).2.2 Q (base_tag_true φ Q) rfl).1 q zero_character_bounded_denominator
    have h2 : φ q * X.D (φ X.x) ^ 2 = algebraMap L K (ζ ^ j) * q := by
      show pull X φ q = _
      rw [h_q_exists_7, Algebra.smul_def]
    rw [h2, (base_tag_true φ Q).valuation_algebra_map_smul hM hC.trivial_on_base hζ] at h1
    rw [hD, hD, hP.inv Q]
    linarith
  have is_match_at : ∀ i : ℕ, (property_closed_under_division L q + ((2 : ℤ) • X.K + E)) ((base_tag_true φ)^[i] P) =
      (property_closed_under_division L q + ((2 : ℤ) • X.K + E)) P := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hinv, ih]
  have h_injective_12 : Set.InjOn (fun i => (base_tag_true φ)^[i] P) (Finset.range (orderOf φ) : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < Function.minimalPeriod (base_tag_true φ) P := by rw [hper]; exact Finset.mem_range.1 ha
    have hb' : b < Function.minimalPeriod (base_tag_true φ) P := by rw [hper]; exact Finset.mem_range.1 hb
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha' hb').1 hab
  have hD0 : ∀ Q, 0 ≤ (property_closed_under_division L q + ((2 : ℤ) • X.K + E)) Q := fun Q => by
    have := (Q.iff_le_valuation zero_character_bounded_denominator).1 ((hmem q).1 hqW Q)
    rw [hD]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  have h_sum_bound_8 := nonneg_degree_sum_bound.nonneg_degree_sum_bounded_by_total _ hD0 ((Finset.range (orderOf φ)).image fun i => (base_tag_true φ)^[i] P)
  rw [divisor_data.add_is_additive, hC.valuation_sep L K q zero_character_bounded_denominator, zero_add] at h_sum_bound_8
  have coeff_neg_eq_zero : ∀ Q ∈ (Finset.range (orderOf φ)).image (fun i => (base_tag_true φ)^[i] P),
      ((finrank L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) : ℤ) - 1) ≤
        (property_closed_under_division L q + ((2 : ℤ) • X.K + E)) Q := by
    intro Q hQ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    rw [is_match_at i, hD, h_valuation_nonneg_2]
    omega
  have h_sum_eq_4 := Finset.card_nsmul_le_sum _ _ _ coeff_neg_eq_zero
  rw [Finset.card_image_of_injOn h_injective_12, Finset.card_range, nsmul_eq_mul] at h_sum_eq_4
  have total_coeff_degree := hP.deg
  zify at hfr total_coeff_degree ⊢
  nlinarith

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

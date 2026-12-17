import Proofs.adelic_height_approximation
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Height

open Module lattice_reduction_core
open scoped Classical

namespace height_approximation_property

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem witt_vector_single_valuation (x : valuation_subring_data_reduced_basis_valuation k F) : divisor_data.degree_2 (Finsupp.single x (1 : ℤ) : divisor_data k F) = 1 := by
  unfold divisor_data.degree_2
  rw [Finsupp.sum_single_index rfl]

theorem derivation_nonneg {E : divisor_data k F} (hE : 0 ≤ E) : 0 ≤ E.degree_2 :=
  Finsupp.sum_nonneg fun x _ => hE x

variable [alg_closed_char_zero_with_transcendental_ext k F]

theorem height_rank_bound_single (hC : conjecture_bundle_reduced_basis_valuation) (Φ : Frame k F) (D : divisor_data k F) (x : valuation_subring_data_reduced_basis_valuation k F) :
    finrank k (bounded_element_submodule k D) ≤ finrank k (bounded_element_submodule k (D - Finsupp.single x 1)) + 1 := by
  have h1 := hC.linear_dim_growth k F Φ D
  have h2 := hC.linear_dim_growth k F Φ (D - Finsupp.single x 1)
  have hd : divisor_data.degree_2 (D - Finsupp.single x 1) = D.degree_2 - 1 := by rw [divisor_data.degree_sub, witt_vector_single_valuation]
  have hle : bounded_element_submodule k (Φ.K - D) ≤ bounded_element_submodule k (Φ.K - (D - Finsupp.single x 1)) := by
    apply frame_rank_monotone (k := k) (F := F) hC.valuation_ring_membership
    intro P
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    have : 0 ≤ (Finsupp.single x (1 : ℤ)) P := Finsupp.single_nonneg.mpr zero_le_one P
    omega
  have := hC.h_finite_dim_7 k F (Φ.K - (D - Finsupp.single x 1))
  have hm := Submodule.finrank_mono hle
  omega

end

section Family
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω}

def good_function_structure_probabilistic_independence_bounds (C : derivation_interpolation_data L F t) (η : ℝ) (E : divisor_data Ω F) : Prop :=
  ∃ (c : ℝ) (n₀ : ℤ), 0 ≤ c ∧ 2 ≤ n₀ ∧ ∀ n ≥ n₀, n * E.degree_2 * η - c ≤ sup_value C n 0 - sup_value C n E ∧
    (0 ≤ η → ∀ a ≥ c, lipschitz_volume_bound (C.ν n) (C.X.R n (-E)) a → lipschitz_volume_bound (C.ν n) (C.X.R n 0) a)

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem trivial_orthogonality_case (C : derivation_interpolation_data L F t) (η : ℝ) : good_function_structure_probabilistic_independence_bounds C η 0 :=
  ⟨0, 2, le_rfl, le_rfl, fun n _ => ⟨by simp [divisor_data.degree_2], fun _ _ _ h => by simpa using h⟩⟩

theorem height_approximation_add_point (hC : conjecture_bundle_reduced_basis_valuation) (hA : combined_axioms_bundle) (h_height_chain : height_function_properties_height_implication_chain) (hB : transcendental_extension_setup L t)
    (C : derivation_interpolation_data L F t) (h_bounded_6 : ∀ n ≥ (2 : ℤ), admissible_norm (C.ν n) (C.X.R n 0)) {η h : ℝ} (hh : η ≤ h)
    {E : divisor_data Ω F} (hE : 0 ≤ E) (x : valuation_subring_data_reduced_basis_valuation Ω F)
    (theorem_aux : ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * h - c ≤ sup_value C n E - sup_value C n (E + Finsupp.single x 1))
    (hg : good_function_structure_probabilistic_independence_bounds C η E) : good_function_structure_probabilistic_independence_bounds C η (E + Finsupp.single x 1) := by
  obtain ⟨c, n₀, hc, hn₀, h_k_exists⟩ := hg
  obtain ⟨c', n₁, hs⟩ := theorem_aux
  refine ⟨c + max c' 0, max n₀ n₁, by positivity, le_max_of_le_left hn₀, fun n hn => ?_⟩
  have quadratic_form_real_part_nonnegativity : n ≥ n₀ := le_trans (le_max_left _ _) hn
  have hn1 : n ≥ n₁ := le_trans (le_max_right _ _) hn
  have hn2 : (2 : ℤ) ≤ n := le_trans hn₀ quadratic_form_real_part_nonnegativity
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := h_k_exists n quadratic_form_real_part_nonnegativity
  have s1 := hs n hn1
  have hnr : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
  have aux_result : (n : ℝ) * η ≤ n * h := mul_le_mul_of_nonneg_left hh hnr
  have total_coeff_degree : divisor_data.degree_2 (E + Finsupp.single x 1) = E.degree_2 + 1 := by
    rw [divisor_data.add_is_additive, witt_vector_single_valuation]
  have hm := le_max_left c' 0
  refine ⟨?_, fun hη a ha hN => choice_alpha_exponential_bound hη a (by linarith [le_max_right c' 0]) ?_⟩
  · rw [total_coeff_degree]
    push_cast
    nlinarith
  ·
    set D : divisor_data Ω F := n • C.X.K + -E with hD
    have hW : C.X.R n (-E) = bounded_element_submodule Ω D := rfl
    have hW' : C.X.R n (-(E + Finsupp.single x 1)) = bounded_element_submodule Ω (D - Finsupp.single x 1) := by
      simp only [Frame.R, hD]
      congr 1
      abel
    rw [hW'] at hN
    rw [hW]
    have hle : bounded_element_submodule Ω (D - Finsupp.single x 1) ≤ bounded_element_submodule Ω D := by
      apply frame_rank_monotone (k := Ω) (F := F) hC.valuation_ring_membership
      intro P
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      have : 0 ≤ (Finsupp.single x (1 : ℤ)) P := Finsupp.single_nonneg.mpr zero_le_one P
      omega
    have h_height_bound_26 : bounded_element_submodule Ω D ≤ C.X.R n 0 := by
      apply frame_rank_monotone (k := Ω) (F := F) hC.valuation_ring_membership
      intro P
      simp only [hD, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, add_zero]
      have := hE P
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hr := height_rank_bound_single hC C.X D x
    have hfin : FiniteDimensional Ω (bounded_element_submodule Ω D) := hC.h_finite_dim_7 Ω F D
    have hm' := Submodule.finrank_mono hle
    by_cases heq : finrank Ω (bounded_element_submodule Ω (D - Finsupp.single x 1)) = finrank Ω (bounded_element_submodule Ω D)
    · rwa [Submodule.eq_of_le_of_finrank_eq hle heq] at hN
    · have normalized_cross_term := (hA.degree L Ω t hB F F F).sub (C.ν n) _ _ (h_bounded_6 n hn2) h_height_bound_26
      refine (h_height_chain L Ω t hB F (C.ν n) _ a normalized_cross_term).2.2.1 _ hle (by omega) hN ?_
      have s2 : -c' ≤ sup_value C n E - sup_value C n (E + Finsupp.single x 1) := by nlinarith
      have e1 : sup_value C n E = volume_of_submodule (C.ν n) (bounded_element_submodule Ω D) := rfl
      have e2 : sup_value C n (E + Finsupp.single x 1) = volume_of_submodule (C.ν n) (bounded_element_submodule Ω (D - Finsupp.single x 1)) := by
        rw [← hW']
        rfl
      rw [e1, e2] at s2
      linarith

end Family

theorem divisor_degree_bound_coeff {k F : Type} [Field k] [Field F] [Algebra k F] {E : divisor_data k F} (hE : 0 ≤ E)
    (x : valuation_subring_data_reduced_basis_valuation k F) : E x ≤ E.degree_2 := by
  by_cases hx : x ∈ E.support
  · exact Finset.single_le_sum (f := fun y => E y) (fun y _ => hE y) hx
  · rw [Finsupp.notMem_support_iff.mp hx]
    exact derivation_nonneg hE

theorem all_elements_distinguished {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
    {t : Ω} (hC : conjecture_bundle_reduced_basis_valuation) (hA : combined_axioms_bundle) (h_height_chain : height_function_properties_height_implication_chain) (hB : transcendental_extension_setup L t) (C : derivation_interpolation_data L F t)
    (h_bounded_6 : ∀ n ≥ (2 : ℤ), admissible_norm (C.ν n) (C.X.R n 0)) {η : ℝ} (hη : ∀ x h, height_ratio_existence C x h → η ≤ h)
    (h_ring_hypothesis : ∀ x, ∃ h, height_ratio_existence C x h)
    (h_weighted_bound_6 : ∀ x h, height_ratio_existence C x h → ∀ E ≥ (0 : divisor_data Ω F), ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀,
      n * h - c ≤ sup_value C n E - sup_value C n (E + Finsupp.single x 1)) :
    ∀ E ≥ (0 : divisor_data Ω F), good_function_structure_probabilistic_independence_bounds C η E := by
  suffices H : ∀ m : ℕ, ∀ E : divisor_data Ω F, 0 ≤ E → E.degree_2 = m → good_function_structure_probabilistic_independence_bounds C η E by
    intro E hE
    exact H E.degree_2.toNat E hE (by have := derivation_nonneg hE; omega)
  intro m
  induction m with
  | zero =>
    intro E hE hd
    have h0 : E = 0 := by
      ext x
      have := divisor_degree_bound_coeff hE x
      have := hE x
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      push_cast at hd
      omega
    rw [h0]
    exact trivial_orthogonality_case C η
  | succ m ih =>
    intro E hE hd
    have kernel_nonzero : E ≠ 0 := by
      rintro rfl
      simp [divisor_data.degree_2] at hd
      omega
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr kernel_nonzero
    have hpos : 0 < E x := lt_of_le_of_ne (hE x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
    have h_disjoint_surj_2 : 0 ≤ E - Finsupp.single x 1 := by
      intro y
      by_cases hy : y = x
      · subst hy
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply,
          Finsupp.single_eq_of_ne hy, sub_zero]
        exact hE y
    have hd₀ : divisor_data.degree_2 (E - Finsupp.single x 1) = m := by
      rw [divisor_data.degree_sub, witt_vector_single_valuation, hd]
      push_cast
      ring
    obtain ⟨h, hh⟩ := h_ring_hypothesis x
    have := height_approximation_add_point hC hA h_height_chain hB C h_bounded_6 (hη x h hh) h_disjoint_surj_2 x (h_weighted_bound_6 x h hh _ h_disjoint_surj_2) (ih _ h_disjoint_surj_2 hd₀)
    rwa [sub_add_cancel] at this

end height_approximation_property

theorem state_indicator : height_implication_chain_10 := by
  intro hC hA h_bounded_6 h_height_chain h_ring_hypothesis h_weighted_bound_6 L Ω F _ _ _ _ _ _ t hB hg C η hη E hE
  obtain ⟨c, n₀, -, -, h⟩ := height_approximation_property.all_elements_distinguished hC hA h_height_chain hB C (fun n hn => (h_bounded_6 L Ω F t hB hg C n hn).1) hη
    (h_ring_hypothesis L Ω F t hB hg C) (h_weighted_bound_6 L Ω F t hB hg C) E hE
  exact ⟨c, n₀, h⟩

end bounded_height_framework.reduced_basis_valuation.Height

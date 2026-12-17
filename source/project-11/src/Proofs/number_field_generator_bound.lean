import Proofs.padic_lattice_approximation
import Proofs.embedding_restriction_trace
import Proofs.integral_basis_approximation

section

noncomputable section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
open _root_.NumberField Module Polynomial Finset

theorem number_field_generator_bound_main_theorem_statement_implication_group : number_field_generator_bound_padic_derivative_nondegeneracy := by
  intro n K _ _ σ m hK delta_bound_hypothesis
  classical
  obtain ⟨θ, f, Δ, co, hT⟩ := approximation_teichmuller.number_field_p_adic_transfer.existence_of_integral_basis_data K (n + 1) hK
  obtain ⟨e, he⟩ := valuation_radical_condition.embedding_restriction_trace.embeddings_extension_exists σ hK
  subst he
  set D : ℝ := 1 + Real.log |(discr K : ℝ)| with hD
  set B : ℝ := Real.exp (((2 * (n + 1) + number_field_height_witt.cubic_degree_bound_number_field_height_witt (n + 1) : ℕ) : ℝ)
      * D) with hB
  have hα : ∀ π : Fin (n + 1) → Fin (n + 1), ∃ a : K, (a = 0 ∧ ∀ y, y ∉
      valuation_radical_condition.embedding_restriction_trace.noncontracting_embedding e π B) ∨
      (a ∈ valuation_radical_condition.embedding_restriction_trace.noncontracting_embedding e π B ∧ ∀ y ∈ valuation_radical_condition.embedding_restriction_trace.noncontracting_embedding e π B,
          ‖fun b => e b a‖ ≤ ‖fun b => e b y‖) := by
    intro π
    by_cases h : (valuation_radical_condition.embedding_restriction_trace.noncontracting_embedding e π B).Nonempty
    · obtain ⟨a, ha, exists_orthogonal_nilpotent_element⟩ := Set.exists_min_image (valuation_radical_condition.embedding_restriction_trace.noncontracting_embedding e π B)
        (fun y => ‖fun b => e b y‖)
        (valuation_radical_condition.embedding_restriction_trace.bounded_integral_elements_finite e π B) h
      exact ⟨a, Or.inr ⟨ha, exists_orthogonal_nilpotent_element⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, fun y hy => h ⟨y, hy⟩⟩⟩
  choose α hα using hα
  refine ⟨α, ?_, fun π => ?_⟩
  · by_contra hK₀
    set K₀ := IntermediateField.adjoin ℚ (Set.range α) with k_def
    set π := valuation_radical_condition.embedding_restriction_trace.inverse_restriction_index e K₀
    have h_not_in_k0 : (θ : K) ∉ K₀ :=
        fun h => hK₀ (valuation_radical_condition.embedding_restriction_trace.primitive_element_generates_full_field hK θ hT.linearIndependent K₀ h)
    set β : K := finrank K₀ K • (θ : K) - algebraMap K₀ K (Algebra.trace K₀ K θ) with hβ
    have trace_eq_zero : Algebra.trace K₀ K β = 0 := by
      rw [hβ, map_sub, map_nsmul, Algebra.trace_algebraMap, sub_self]
    have h_beta : β ≠ 0 := by
      intro h0
      apply h_not_in_k0
      have h1 : (finrank K₀ K : K) * (θ : K) ∈ K₀ := by
        have k_nonneg : finrank K₀ K • (θ : K) = algebraMap K₀ K (Algebra.trace K₀ K θ) := by
          rw [hβ] at h0
          exact sub_eq_zero.1 h0
        rw [← nsmul_eq_mul, k_nonneg]
        exact (Algebra.trace K₀ K θ).2
      have h2 : (finrank K₀ K : K) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos).ne'
      have h3 := K₀.mul_mem (K₀.inv_mem (K₀.natCast_mem (finrank K₀ K))) h1
      rwa [← mul_assoc, inv_mul_cancel₀ h2, one_mul] at h3
    have h_y_prop : IsIntegral ℤ (θ : K) := RingOfIntegers.isIntegral_coe θ
    have product_in_ideal : IsIntegral ℤ β :=
      (h_y_prop.nsmul _).sub ((Algebra.isIntegral_trace h_y_prop).algebraMap)
    have total_coeff_degree : finrank K₀ K ≤ n + 1 := by
      have := Module.finrank_mul_finrank ℚ K₀ K
      rw [hK] at this
      have hpos : 0 < finrank ℚ K₀ := Module.finrank_pos
      calc finrank K₀ K ≤ finrank ℚ K₀ * finrank K₀ K := Nat.le_mul_of_pos_left _ hpos
        _ = n + 1 := this
    have hH : ∀ b, ‖e b β‖ ≤ 2 * (n + 1) * house (θ : K) := by
      intro b
      have hs := valuation_radical_condition.embedding_restriction_trace.sum_embeddings_equals_trace e K₀
          (valuation_radical_condition.embedding_restriction_trace.flatness_restrict e K₀ b) (θ : K)
      have hb : e b (algebraMap K₀ K (Algebra.trace K₀ K θ)) = valuation_radical_condition.embedding_restriction_trace.flatness_restrict e
          K₀ b
          (Algebra.trace K₀ K θ) := rfl
      rw [hβ, map_sub, map_nsmul, hb, ← hs]
      have hsum : ‖∑ b' ∈ univ.filter
          (fun b' => valuation_radical_condition.embedding_restriction_trace.flatness_restrict e K₀ b' =
              valuation_radical_condition.embedding_restriction_trace.flatness_restrict e K₀ b),
          e b' (θ : K)‖ ≤
          (n + 1) * house (θ : K) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _
            (house (θ : K)) fun b' _ => norm_embedding_le_house _ _).trans ?_
        rw [nsmul_eq_mul]
        have hc : ((univ.filter
            (fun b' => valuation_radical_condition.embedding_restriction_trace.flatness_restrict e K₀ b' =
                valuation_radical_condition.embedding_restriction_trace.flatness_restrict e K₀ b)).card :
            ℝ) ≤ n + 1 := by
          have := Finset.card_filter_le (univ : Finset (Fin (n + 1)))
            (fun b' => valuation_radical_condition.embedding_restriction_trace.flatness_restrict e K₀ b' =
                valuation_radical_condition.embedding_restriction_trace.flatness_restrict e K₀ b)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hc (house_nonneg _)
      have first_map_eq : ‖finrank K₀ K • e b (θ : K)‖ ≤ (n + 1) * house (θ : K) := by
        refine norm_nsmul_le.trans ?_
        have : ((finrank K₀ K : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast total_coeff_degree
        exact mul_le_mul this (norm_embedding_le_house _ _) (norm_nonneg _) (by positivity)
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ (n + 1) * house (θ : K) + (n + 1) * house (θ : K) := add_le_add first_map_eq hsum
        _ = 2 * (n + 1) * house (θ : K) := by ring
    have hD1 : 1 ≤ D := by
      have h1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
        have := Int.one_le_abs (NumberField.discr_ne_zero K)
        rw [← Int.cast_abs]
        exact_mod_cast this
      have := Real.log_nonneg h1
      linarith
    have h_coeff_bound_2 : house (θ : K) ≤ Real.exp ((number_field_height_witt.cubic_degree_bound_number_field_height_witt (n + 1) : ℝ) *
        D) := by
      have h1 := hT.log_house_bound_house_infinite_place_bounds
      unfold height_bound_monomial_system.discr_log_bound_height_bound_monomial_system at h1
      calc house (θ : K) ≤ max 1 (house (θ : K)) := le_max_right _ _
        _ = Real.exp (Real.log (max 1 (house (θ : K)))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
        _ ≤ _ := Real.exp_le_exp.2 (by rw [hD]; exact h1)
    have h_card_le_iterate : ‖fun b => e b β‖ ≤ B := by
      refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun b => (hH b).trans ?_
      have hx : (2 * (n + 1) : ℝ) ≤ Real.exp (2 * (n + 1)) := by
        have := Real.add_one_le_exp (2 * (n + 1) : ℝ)
        linarith
      have hx' : Real.exp (2 * (n + 1)) ≤ Real.exp (2 * (n + 1) * D) :=
        Real.exp_le_exp.2 (le_mul_of_one_le_right (by positivity) hD1)
      calc 2 * (n + 1) * house (θ : K) ≤ Real.exp (2 * (n + 1) * D) * Real.exp
            ((number_field_height_witt.cubic_degree_bound_number_field_height_witt (n + 1) : ℝ) * D) :=
            mul_le_mul (hx.trans hx') h_coeff_bound_2 (house_nonneg _) (Real.exp_pos _).le
        _ = B := by
          rw [hB, ← Real.exp_add]
          congr 1
          push_cast
          ring
    have analytic_section_result : β ∈ valuation_radical_condition.embedding_restriction_trace.noncontracting_embedding e π B := ⟨product_in_ideal, h_beta,
        valuation_radical_condition.embedding_restriction_trace.trace_zero_implies_conjugate_sum_zero e K₀ β trace_eq_zero, h_card_le_iterate⟩
    rcases hα π with ⟨_, hnone⟩ | ⟨hS, _⟩
    · exact hnone β analytic_section_result
    · have hmem : α π ∈ K₀ := IntermediateField.subset_adjoin ℚ _ ⟨π, rfl⟩
      exact hS.2.1 (valuation_radical_condition.embedding_restriction_trace.conjugate_sum_zero_implies_zero e K₀ (α π) hmem hS.2.2.1)
  · rcases hα π with ⟨h0, _⟩ | ⟨hS, exists_orthogonal_nilpotent_element⟩
    · exact Or.inl h0
    · exact Or.inr
        ⟨fun b => e b (α π), valuation_radical_condition.embedding_restriction_trace.minimal_norm_element_is_integral e π B delta_bound_hypothesis (α π) hS exists_orthogonal_nilpotent_element,
            hS.2.2.2, rfl⟩


end multivariate_polynomial_homogeneous.minimal_poly_height_bounds

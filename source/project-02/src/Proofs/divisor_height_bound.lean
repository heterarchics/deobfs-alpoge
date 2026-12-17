import Proofs.main_approximation_statement

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures
open scoped Classical

theorem divisor_height_bound_from_hypothesis : divisor_bound_implication := by
  intro L F _ _ _ E _ _ _ P T D R n χ a hn hχ
  set φ : FinitePlace F → ℝ := fun l =>
    (R l : ℝ) * index_shift_fn l + χ * (P.restricted_degree l - Real.log (l (n : F))) with hφ
  have h_diff_det_hyp := L.derivative_of_minimal_polynomial F P
  have nonvanishing_log_representation := (L.plain F).2.2.2.2 n hn
  have hRs : (Function.support fun l : FinitePlace F => (R l : ℝ) * index_shift_fn l).Finite := by
    refine R.support.finite_toSet.subset ?_
    intro l hl
    by_contra h
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
    exact hl (by simp [h])
  have hdiff : (Function.support fun l : FinitePlace F =>
      P.restricted_degree l - Real.log (l (n : F))).Finite := by
    refine (h_diff_det_hyp.1.union nonvanishing_log_representation.1).subset ?_
    intro l hl
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hl (by simp [h.1, h.2])
  have chi_differentiable_at : (Function.support fun l : FinitePlace F =>
      χ * (P.restricted_degree l - Real.log (l (n : F)))).Finite :=
    hdiff.subset (Function.support_mul_subset_right _ _)
  have h_phi_exists_2 : (Function.support φ).Finite := by
    refine (hRs.union chi_differentiable_at).subset ?_
    exact Function.support_add _ _
  obtain ⟨y, hyi, hyf⟩ := (L.plain E).1 T (fun _ => a) (fun v => D.t v * φ (D.fin v))
  refine ⟨y, ?_, hyi, hyf, ?_⟩
  · have hsub : (Function.support fun v => y (T.fin v)) ⊆ D.fin ⁻¹' Function.support φ := by
      intro v frame_derivative_formula
      simp only [Function.mem_support, hyf] at frame_derivative_formula
      simp only [Set.mem_preimage, Function.mem_support]
      intro h0
      exact frame_derivative_formula (by rw [h0, mul_zero])
    exact (h_phi_exists_2.preimage' fun l _ => D.fibre l).subset hsub
  · have hsum : ∑ᶠ l, φ l = R.sum (fun l k => (k : ℝ) * index_shift_fn l) +
        χ * (∑ᶠ l, P.restricted_degree l - ∑ᶠ l : FinitePlace F, Real.log (l (n : F))) := by
      rw [hφ, finsum_add_distrib hRs chi_differentiable_at, ← mul_finsum, finsum_sub_distrib h_diff_det_hyp.1 nonvanishing_log_representation.1]
      congr 1
      rw [finsum_eq_sum_of_support_subset _ (s := R.support) ?_]
      · rfl
      · intro l hl
        by_contra h
        simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
        exact hl (by simp [h])
    have hle : ∑ᶠ l, φ l ≤ R.sum (fun l k => (k : ℝ) * index_shift_fn l) +
        χ * (safe_pair_index F + finrank ℚ F * Real.log n) := by
      rw [hsum, nonvanishing_log_representation.2]
      have := h_diff_det_hyp.2
      have : χ * (∑ᶠ l, P.restricted_degree l) ≤ χ * safe_pair_index F := mul_le_mul_of_nonneg_left this hχ
      nlinarith
    have bilinear_form_sub_left := D.place_sum_scaling_by_degree φ h_phi_exists_2
    have h_g_bound_4 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have d_le_e : (0 : ℝ) ≤ finrank ℚ E := by positivity
    have hinf : ∑ v : InfinitePlace E, (v.mult : ℝ) * y (T.inf v) = finrank ℚ E * a := by
      simp only [hyi]
      rw [← Finset.sum_mul]
      exact_mod_cast congrArg (fun k : ℕ => (k : ℝ) * a) InfinitePlace.sum_mult_eq
    have hfin : ∑ᶠ v, y (T.fin v) = finrank ℚ E * (∑ᶠ l, φ l) / finrank ℚ F := by
      rw [eq_div_iff h_g_bound_4.ne', mul_comm, ← bilinear_form_sub_left]
      simp only [hyf]
    unfold Ext.sum_phi
    rw [hinf, hfin]
    have key : finrank ℚ E * (∑ᶠ l, φ l) / finrank ℚ F ≤
        finrank ℚ E * ((R.sum (fun l k => (k : ℝ) * index_shift_fn l) + χ * safe_pair_index F) / finrank ℚ F +
          χ * Real.log n) := by
      rw [div_le_iff₀ h_g_bound_4]
      have h2 := mul_le_mul_of_nonneg_left hle d_le_e
      have h3 : finrank ℚ E * ((R.sum (fun l k => (k : ℝ) * index_shift_fn l) + χ * safe_pair_index F) /
          finrank ℚ F + χ * Real.log n) * finrank ℚ F = finrank ℚ E *
          (R.sum (fun l k => (k : ℝ) * index_shift_fn l) + χ * (safe_pair_index F + finrank ℚ F * Real.log n)) := by
        field_simp
        ring
      rw [h3]
      exact h2
    nlinarith

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem

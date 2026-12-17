import Proofs.subalgebra_saturation_lifting

noncomputable section

open bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_dual_optimal {Y : auxiliary_polynomial_system_height_bound_transcendence k K} (six_condition_conjunction_structure : ∀ b, Ideal (Y.local_deriv_bound b)) {R e : ℕ} (g : Fin R → K)
    (a : ∀ b, Fin R → Y.local_deriv_bound b) (ha : ∀ b l, (a b l : K) = g l / Y.x b ^ e)
    (left_kernel_of_one_minus_eps : ∀ b, six_condition_conjunction_structure b = Ideal.span (Set.range (a b))) (kernel_nonzero : ∃ l, g l ≠ 0) :
    ∃ G : span_structure Y, ∀ b, six_condition_conjunction_structure b = Ideal.span (Set.range (G.a b)) := by
  classical
  set S : Finset (Fin R) := Finset.univ.filter (fun l => g l ≠ 0) with hS
  have nonempty_set : S.Nonempty := by
    obtain ⟨l, hl⟩ := kernel_nonzero
    exact ⟨l, by simp [hS, hl]⟩
  obtain ⟨R', hR'⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr nonempty_set)
  set f := S.orderEmbOfFin hR' with hf
  have bilinear_form_action_on_f_i : ∀ i, f i ∈ S := fun i => S.orderEmbOfFin_mem hR' i
  have hfg : ∀ i, g (f i) ≠ 0 := fun i => by
    have := bilinear_form_action_on_f_i i
    simpa [hS] using this
  refine ⟨⟨R', e, fun i => g (f i), hfg, fun b i => a b (f i), fun b i => ha b (f i)⟩,
    fun b => ?_⟩
  rw [left_kernel_of_one_minus_eps b]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : g l = 0
    · have h0 : a b l = 0 := by
        apply Subtype.ext
        rw [ha b l, hl, zero_div]
        rfl
      rw [h0]
      exact Ideal.zero_mem _
    · have h_large_prime : l ∈ Set.range f := by
        rw [hf, Finset.range_orderEmbOfFin]
        simp [hS, hl]
      obtain ⟨i, rfl⟩ := h_large_prime
      exact Ideal.subset_span ⟨i, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨f i, rfl⟩

end bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting

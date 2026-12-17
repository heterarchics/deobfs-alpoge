module
public import Proofs.power_basis_height_bound

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

private lemma norm_structure_quotient_norm_decomposition.norm_nonneg_norm_axioms_number_field_3 (N : norm_structure_quotient_norm_decomposition K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h0 : N.toFun w 0 = 0 := by simpa using N.smul w 0 0
  have h1 : w (-1) = 1 := by rw [← InfinitePlace.norm_embedding_eq]; simp
  have hneg : N.toFun w (-s) = N.toFun w s := by simpa [h1] using N.smul w (-1) s
  have := N.add_le w s (-s)
  rw [add_neg_cancel, h0, hneg] at this
  linarith

private lemma integral_nonzero_has_large_place {x : K} (hx : IsIntegral ℤ x) (hx0 : x ≠ 0) :
    ∃ w : InfinitePlace K, 1 ≤ w x := by
  by_contra! h
  have h0 : (⟨x, hx⟩ : 𝓞 K) ≠ 0 := fun h ↦ hx0 (congrArg RingOfIntegers.val h)
  let w₀ := Classical.arbitrary (InfinitePlace K)
  exact (h w₀).not_ge (InfinitePlace.one_le_of_lt_one h0 fun z _ ↦ h z)

theorem minkowski_bound_main_theorem : exists_minimal_vector_norm_bound := by
  intro hden K _ _ E _ _ _ _ _ N M hM h_deformation _
  set b := Module.finBasis K E
  obtain ⟨n, hn, hint⟩ := hden K E M b hM
  choose B hB using fun (a : Fin (finrank K E)) w ↦ N.bounded (b.coord a) w
  set C : ℝ := 1 + ∑ a, ∑ w, |B a w|
  have hC : 0 < C := by positivity
  have hypothesis_name (a w s) : w (b.repr s a) ≤ C * N.toFun w s := by
    have hBC : B a w ≤ C :=
      calc B a w ≤ |B a w| := le_abs_self _
        _ ≤ ∑ w, |B a w| := Finset.single_le_sum (f := fun w ↦ |B a w|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)
        _ ≤ ∑ a, ∑ w, |B a w| := Finset.single_le_sum (f := fun a ↦ ∑ w, |B a w|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
        _ ≤ C := by linarith
    simpa using (hB a w s).trans (mul_le_mul_of_nonneg_right hBC (N.norm_nonneg_norm_axioms_number_field_3 w s))
  have ideal_restriction_norm_bound (s) (hs : s ∈ M) (hs0 : s ≠ 0) : ∃ w, 1 / (n * C) ≤ N.toFun w s := by
    obtain ⟨a, ha⟩ : ∃ a, b.repr s a ≠ 0 := by
      by_contra! h
      exact hs0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
    have quadratic_form_real_part_nonnegativity : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    obtain ⟨w, hw⟩ := integral_nonzero_has_large_place (hint s hs a) (mul_ne_zero quadratic_form_real_part_nonnegativity ha)
    refine ⟨w, ?_⟩
    rw [map_mul, InfinitePlace.map_natCast] at hw
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hypothesis_name a w s]
  let norm_fn (s : E) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w ↦ N.toFun w s
  set S := norm_fn '' {s | s ∈ M ∧ s ≠ 0}
  have hS : S.Nonempty := by
    by_contra h
    have hbot : Submodule.span K (M : Set E) = ⊥ :=
      Submodule.span_eq_bot.2 fun s hs ↦ by
        by_contra hs0
        exact h ⟨_, s, ⟨hs, hs0⟩, rfl⟩
    exact bot_ne_top (hbot.symm.trans h_deformation)
  have hbdd : ∀ y ∈ S, 1 / (n * C) ≤ y := by
    rintro _ ⟨s, ⟨hs, hs0⟩, rfl⟩
    obtain ⟨w, hw⟩ := ideal_restriction_norm_bound s hs hs0
    exact hw.trans (Finset.le_sup' (fun w ↦ N.toFun w s) (Finset.mem_univ w))
  have h_mu_bound_2 : 1 / (n * C) ≤ sInf S := le_csInf hS hbdd
  have cost_bound_scaled : 0 < 1 / ((n : ℝ) * C) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  obtain ⟨_, ⟨f, ⟨hfM, rational_in_zmultiples_implies_zero⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS
    (by linarith : sInf S < 2 * sInf S)
  refine ⟨f, hfM, rational_in_zmultiples_implies_zero, norm_fn f, cost_bound_scaled.trans_le (hbdd _ ⟨f, ⟨hfM, rational_in_zmultiples_implies_zero⟩, rfl⟩),
    fun w ↦ Finset.le_sup' (fun w ↦ N.toFun w f) (Finset.mem_univ w), fun s hs hs0 ↦ ?_⟩
  have hle : sInf S ≤ norm_fn s := csInf_le ⟨_, hbdd⟩ ⟨s, ⟨hs, hs0⟩, rfl⟩
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun w ↦ N.toFun w s
  refine ⟨w, ?_⟩
  have : norm_fn s = N.toFun w s := hw
  linarith

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

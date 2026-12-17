import Proofs.diophantine_implication_chains

set_option autoImplicit false

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems.D

theorem pade_approximation_main.lift_coefficient_tuple {E ι : Type} [Field E] [CharZero E] {t : ℕ} (x : ι → E) (ψ : Fin t → MvPolynomial ι ℚ) :
    ∃ 𝒯 : Set (Set E), 𝒯.Finite ∧ ∀ O : ValuationSubring E, Over ℚ O → ((∃ T ∈ 𝒯, T ⊆ O) ↔ good_basis_data ψ O x) := by
  refine ⟨(fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, (Set.toFinite _).image _,
    fun O fiber_over_set => ⟨?_, fun ⟨h, l, e⟩ => ⟨_, ⟨l, fun z => ?_, rfl⟩, Set.insert_subset ?_ (Set.range_subset_iff.2 h)⟩⟩⟩
  · rintro ⟨_, ⟨l, n, rfl⟩, h⟩
    have m : ∀ i, x i ∈ O := fun i => h (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have a : ∀ P : MvPolynomial ι ℚ, aeval x P ∈ O := fun P => by
      induction P using MvPolynomial.induction_on with
      | C c => rw [aeval_C]; exact fiber_over_set c
      | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (m i)
    have b := (O.valuation_le_one_iff _).2 (h (Set.mem_insert _ _))
    rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 n)] at b
    exact ⟨m, l, le_antisymm ((O.valuation_le_one_iff _).2 (a _)) b⟩
  · rw [z, map_zero] at e
    exact zero_ne_one e
  · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])

theorem pade_approximation_main.conditional_split {L : Type} [Field L] (i i' : Algebra ℚ L) (S : Set L) (x : L)
    (h : letI := i; IsAlgebraic (IntermediateField.adjoin ℚ S) x) :
    letI := i'; IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

attribute [local irreducible] column_degree_d_exponent_finset matrix_substitution_polynomial reconstruct_from_coefficients_ideal_saturation_main_theorems

theorem conditional_implication_chain_main_implication_chain_4 : base_hypotheses_bundle → (∀ a, 0 < a → height_bounds_and_homogenization a 0) → property_equivalence_existence → ideal_saturation_main_theorems.main_frame_existence_theorem → height_bound_via_frame → ∀ a, 0 < a → vanishing_to_gl_transform a 0 := by
  intro o hm cl fib partial_sum_mul_element a ha s N n d t E _ _ x ψ top holds_commutation_under_algebra_map gt_implies_trivial_gt
  obtain ⟨𝒯, fin, hT⟩ := pade_approximation_main.lift_coefficient_tuple x ψ
  obtain ⟨c', θ, membership_predicate_from_set_family, tor⟩ := hm a ha N n d (index_data_structure s N d)
  obtain ⟨𝒞, hC⟩ := cl _ _ _ _ _ _ θ tor
  obtain ⟨p, m, τ, f, g, forall_measurable, pair_zero_eq_eq, ga, fr⟩ := fib _ _ _ _ _ _ c' θ 𝒞 membership_predicate_from_set_family ℚ E (reconstruct_from_coefficients_ideal_saturation_main_theorems x) 𝒯 ((hC E _).2 holds_commutation_under_algebra_map) fin
    fun T q O fiber_over_set l => ⟨_, 1, gt_implies_trivial_gt O ((hT O fiber_over_set).1 ⟨T, q, l⟩), (o.matrix_substitution_polynomial _ _ _ _).1.symm⟩
  exact ⟨p, τ, g, partial_sum_mul_element E _ t p m x ψ τ f top forall_measurable pair_zero_eq_eq fun O fiber_over_set => by simpa only [hT O fiber_over_set] using fr O fiber_over_set,
    fun α => pade_approximation_main.conditional_split _ _ _ _ (ga α)⟩

end ideal_saturation_main_theorems.D

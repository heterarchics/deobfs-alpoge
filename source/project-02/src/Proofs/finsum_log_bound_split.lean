module
public import Proofs.subspace_theorem_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.frames_log_sum_bounds
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds

private theorem finsum_sum_split_sum_type {α β : Type} (f : α ⊕ β → ℝ) (hf : f.support.Finite) :
    ∑ᶠ x, f x = ∑ᶠ a, f (.inl a) + ∑ᶠ b, f (.inr b) := by
  rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
    finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (hf.inter_of_right _) (hf.inter_of_right _),
    finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective]

theorem log_sum_bound_number_field (hPL : main_hypotheses_bundle_main_approximation_theorem) {F B ι : Type} [Field F] [NumberField F] [Finite B] [Finite ι]
    (j : B → F) (u : B → ι → F) (hj : ∀ β, j β ≠ 0) (hu : ∀ β i, u β i ≠ 0) (c : valuation_subring_data_reduced_basis_valuation F → B) (N : ℕ+)
    (ℓ : valuation_subring_data_reduced_basis_valuation F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w, ℓ w ≤ Real.log (w.norm (j (c w))) - cone_relative_height w (u (c w)) + Real.log (w.bound N)) :
    ∑ᶠ w, ℓ w ≤ height_sum_diophantine_approximation_framework_2_2 j u (fun v => c (.inl v)) (fun v => c (.inr v)) + 2 * finrank ℚ F * Real.log (N : ℕ) := by
  classical
  obtain ⟨-, -, hfin, hsum, -⟩ := hPL F
  let A : valuation_subring_data_reduced_basis_valuation F → ℝ := fun w => Real.log (w.norm (j (c w))) - cone_relative_height w (u (c w))
  let bounded_by_m : valuation_subring_data_reduced_basis_valuation F → ℝ := fun w => Real.log (w.bound N)
  have support_finite_2 : A.support.Finite := by
    refine (Set.finite_iUnion fun β : B => (hfin _ (hj β)).1.union
      (Set.finite_iUnion fun i : ι => (hfin _ (hu β i)).1)).subset ?_
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨c w, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    exact hw (by simp [A, cone_relative_height, h1, h2])
  have hN : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have h_b_finite : bounded_by_m.support.Finite := by
    refine (hfin _ hN).1.subset fun w hw => ?_
    simp only [Set.mem_ofPred_eq]
    intro h1
    exact hw (by simp [bounded_by_m, valuation_subring_data_reduced_basis_valuation.bound, h1])
  have hframe : ∑ᶠ w, A w = height_sum_diophantine_approximation_framework_2_2 j u (fun v => c (.inl v)) (fun v => c (.inr v)) := by
    rw [finsum_sum_split_sum_type A support_finite_2, finsum_eq_sum_of_fintype]
    unfold height_sum_diophantine_approximation_framework_2_2
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      have hc (x : ι → F) : cone_relative_height (.inl v : valuation_subring_data_reduced_basis_valuation F) x = 0 := by
        unfold cone_relative_height
        split <;> rfl
      simp [A, hc, valuation_subring_data_reduced_basis_valuation.norm, Real.log_pow]
  calc ∑ᶠ w, ℓ w ≤ ∑ᶠ w, (A w + bounded_by_m w) :=
        finsum_le_finsum hℓ ((support_finite_2.union h_b_finite).subset (Function.support_add A bounded_by_m)) fun w => h w
    _ = ∑ᶠ w, A w + ∑ᶠ w, bounded_by_m w := finsum_add_distrib support_finite_2 h_b_finite
    _ = _ := by rw [hframe, hsum N]

end bounded_height_framework.distance_completeness.frames_log_sum_bounds

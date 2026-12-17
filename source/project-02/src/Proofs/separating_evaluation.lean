import Proofs.valuation_extension_lift

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V WithZero

namespace valuation_evaluation_extension
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]

theorem exists_separating_evaluation (h : combinatorial_structure_probabilistic_independence_bounds_2) {x y y' : place_type_measure_minkowski_constructions K L} (a : y ≠ x) (a' : y' ≠ x) (n : y ≠ y') :
    ∃ k : ℕ, ∃ z ∈ bounded_element_submodule (k • scaled_y0 x), y.ev z ≠ y'.ev z := by
  classical
  obtain ⟨z, m, e⟩ := (h K L).2 ((2 * genus_2 K L + 1) • scaled_y0 x) ((2 * genus_2 K L + 1) • scaled_y0 x - scaled_y0 y - scaled_y0 y')
    (by
      rw [sub_sub]
      exact sub_le_self _ (add_nonneg (Finsupp.single_nonneg.2 zero_le_one) (Finsupp.single_nonneg.2 zero_le_one)))
    (by simp only [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul]; push_cast; omega) (Pi.single y 1)
    fun P => by
      by_cases p : P = y
      · subst p; simp [a.symm]
      · simp [p]
  have l : exp (-1 : ℤ) < 1 := by rw [← exp_zero, exp_lt_exp]; omega
  have e1 : y.1 (1 - z) ≤ exp (-1 : ℤ) := by simpa [Finsupp.single_apply, a.symm, n.symm] using e y
  have e2 : y'.1 z ≤ exp (-1 : ℤ) := by simpa [Finsupp.single_apply, a'.symm, n, n.symm] using e y'
  refine ⟨_, z, m, ?_⟩
  rw [y.valuation_residue_unique (a := 1) (by rw [map_one, y.1.map_sub_swap]; exact e1.trans_lt l),
    y'.valuation_residue_unique (a := 0) (by rw [map_zero, sub_zero]; exact e2.trans_lt l)]
  exact one_ne_zero

end valuation_evaluation_extension
open valuation_evaluation_extension

theorem approximation_existence_from_level_six (h : prop_level_6_valuation_approximation_hierarchy_3) : valuation_approximation_hierarchy.injective_nonzero_galois_stable := by
  intro K L _ _ _ _ _ _ F _ _ _ _ A ψ m x y τ R ap
  classical
  have ne : ∀ j, y j ≠ x := fun j e => ap.1 ⟨j, e⟩
  obtain ⟨s, hs⟩ := R.finite.out
  refine ⟨(Finset.univ ×ˢ s).image fun p => (y p.1).ev (ψ p.2), fun E _ _ σ hσ => ?_⟩
  have H : ∀ j, ∃ χ : A →ₐ[F] E, ∀ a, σ (χ a) = (y j).ev (ψ a) := fun j => by
    obtain ⟨φ, hφ⟩ := (y j).ev_factors_through_ring_hom
    obtain ⟨χ, hχ⟩ := local_ring_lift (F := F) (φ.comp (ψ.codRestrict (y j).1.valuationSubring fun a => R.reg a _ (ne j)))
      (σ : E →+* K) σ.injective (fun c => by
        refine (hφ _).trans (Eq.trans ?_ (σ.commutes c).symm)
        exact (congrArg (y j).ev (R.const c)).trans (ev_algebraMap_eq_id _ _)) hs fun a m => by
        obtain ⟨b, e⟩ := hσ (Finset.mem_coe.2 (Finset.mem_image.2
          ⟨(j, a), Finset.mem_product.2 ⟨Finset.mem_univ _, m⟩, rfl⟩))
        exact ⟨b, e.trans (hφ ⟨ψ a, R.reg a _ (ne j)⟩).symm⟩
    exact ⟨χ, fun a => (hχ a).trans (hφ _)⟩
  choose χ hχ using H
  refine ⟨χ, fun j j' e => by_contra fun n => ?_, hχ⟩
  obtain ⟨k, z, substitution_preserves_property, d⟩ := exists_separating_evaluation h.construct_jacket_instance (ne j) (ne j') (ap.2.ne n)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (R.span k substitution_preserves_property)
  refine d ?_
  rw [Finsupp.sum, (residue_map_finsum (y j) ψ (fun a => R.reg a _ (ne j)) _ _).2,
    (residue_map_finsum (y j') ψ (fun a => R.reg a _ (ne j')) _ _).2]
  exact Finset.sum_congr rfl fun a _ => by rw [← hχ, ← hχ, e]

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy

module
public import Proofs.adic_degree_representation
public import Proofs.p_adic_root_valuation

@[expose] public section
namespace bounded_height_framework_2.distance_completeness

private theorem integral_element_in_adjoin_valuation_wronskian_derivation_main {k K ι : Type} [Field k] [Field K] [Algebra k K] {b : ι → K}
    {f : K} (hf : IsIntegral (Algebra.adjoin k (Set.range b)) f) : ∃ e, valuation_bound_property_valuation_wronskian_derivation_main k b e f := by
  classical
  obtain ⟨p, pm_intertwining_2, hp⟩ := hf
  have hc : ∀ j, ∃ e, valuation_bound_property_valuation_wronskian_derivation_main k b e ((p.map (algebraMap (Algebra.adjoin k (Set.range b)) K)).coeff j) :=
    fun j => by
      rw [Polynomial.coeff_map]
      exact adic_valuation_degree_bound.adjoin_element_has_representation (p.coeff j).2
  choose e he using hc
  refine ⟨(Finset.range (p.natDegree + 1)).sup e,
    adic_valuation_degree_bound.p_adic_valuation_of_root (pm_intertwining_2.map (algebraMap _ K)) ?_ fun j => ?_⟩
  · rw [Polynomial.eval_map]
    exact hp
  · by_cases hj : j ≤ p.natDegree
    · exact adic_valuation_degree_bound.degree_monotone_adic_valuation_degree_bound
        (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) (he j)
    · rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hj), map_zero]
      intro O _ B _ _
      simp

theorem transcendence_basis_mult_property_holds : adic_valuation_degree_bound := by
  intro k K ι _ _ _ _ n τ b hτ
  classical
  have := Fintype.ofFinite ι
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range τ)) K := hτ.isAlgebraic
  obtain ⟨y, hy0, hy⟩ :=
    Algebra.IsAlgebraic.exists_integral_multiples (Algebra.adjoin k (Set.range τ)) (Finset.univ.image b)
  have hint : ∀ i, ∃ e, valuation_bound_property_valuation_wronskian_derivation_main k τ e ((y : K) * b i) := fun i => by
    have h := hy (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
    rw [Algebra.smul_def] at h
    exact integral_element_in_adjoin_valuation_wronskian_derivation_main h
  choose e he using hint
  have hmem : (y : K) ∈ (MvPolynomial.aeval (R := k) τ).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval k τ]
    exact y.2
  obtain ⟨q, hq⟩ := hmem
  replace hq : MvPolynomial.aeval τ q = (y : K) := hq
  refine ⟨q, Finset.univ.sup e, ?_, fun i => ?_⟩
  · rintro rfl
    apply hy0
    ext
    simp [← hq]
  · rw [hq]
    exact adic_valuation_degree_bound.degree_monotone_adic_valuation_degree_bound (Finset.le_sup (Finset.mem_univ i)) (he i)

end bounded_height_framework_2.distance_completeness

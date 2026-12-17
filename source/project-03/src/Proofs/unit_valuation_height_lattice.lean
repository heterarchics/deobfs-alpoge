module
public import Proofs.bounded_height_diophantine

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

private lemma height_monotone_in_places {K : Type} [Field K] [NumberField K]
    {T T' : Finset (FinitePlace K)} (hT : T ⊆ T') {x : K} (hx : unit_outside_finite_places T x) :
    unit_outside_finite_places T' x :=
  ⟨hx.1, fun v boolean_component_weight => hx.2 v fun h => boolean_component_weight (hT h)⟩

private lemma linear_independence_scalar_multiple {ι K : Type} [Field K] {y z : ι → K} {I : Finset ι}
    {c : K} (hc : c ≠ 0) (hz : ∀ j ∈ I, z j = c * y j) (hy : minimal_vanishing_subset y I) :
    minimal_vanishing_subset z I := by
  obtain ⟨hcard, kernel_nonzero, hsum, hsub⟩ := hy
  have left_kernel_of_one_minus_eps : ∀ J ⊆ I, ∑ j ∈ J, z j = c * ∑ j ∈ J, y j := fun J hJI => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => hz j (hJI hj)
  refine ⟨hcard, fun j hj => ?_, ?_, fun J hJI j_nonzero => ?_⟩
  · rw [hz j hj]
    exact mul_ne_zero hc (kernel_nonzero j hj)
  · rw [left_kernel_of_one_minus_eps I subset_rfl, hsum, mul_zero]
  · rw [left_kernel_of_one_minus_eps J hJI.subset]
    exact mul_ne_zero hc (hsub J hJI j_nonzero)

private lemma ratio_of_products {K : Type} [Field K] {k : ℕ} (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    prod_units_pow γ n / prod_units_pow δ n = ∏ i, (γ i / δ i) ^ n i := by
  unfold prod_units_pow
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (div_zpow (γ i) (δ i) (n i)).symm

theorem valuation_constrained_parametrized_implication_height_and_lattice_definitions_2 : valuation_constrained_parametrized_implication_height_and_lattice_definitions_3 := by
  classical
  intro h_chain_ratio_sum hfinite K _ _ r k a β I j₀ sieve_bound
  choose T hT using fun j : Fin r => h_chain_ratio_sum K (Fin k) fun i => β j i / β j₀ i
  refine (hfinite K (Finset.univ.biUnion T) r a I j₀ sieve_bound).subset ?_
  rintro ρ ⟨n, exists_orthogonal_nilpotent_element, rfl⟩
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · simp [ratio_units_indicator, sieve_bound]
  · simp [ratio_units_indicator, hj]
  · simp only [ratio_units_indicator, hj, ↓reduceIte, ratio_of_products]
    exact height_monotone_in_places (Finset.subset_biUnion_of_mem T (Finset.mem_univ j)) (hT j n)
  · refine linear_independence_scalar_multiple (c := ((prod_units_pow (β j₀) n)⁻¹ : Kˣ)) (Units.ne_zero _)
      (fun j hj => ?_) exists_orthogonal_nilpotent_element
    simp only [ratio_units_indicator, hj, ↓reduceIte, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
    ring

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

module
public import Proofs.weierstrass_point_map

@[expose] public section

namespace valuation_height_bounds_4

open scoped Classical in
private lemma sum_inv_pow_lattice_sublattice {L L' : PeriodPair} (hle : L.lattice ≤ L'.lattice) {t : ℂ}
    (ht : t ∈ L'.lattice) {r : ℕ} (hr : 2 < r) :
    HasSum (fun z : L'.lattice ↦ if (z : ℂ) - t ∈ L.lattice then ((z : ℂ) ^ r)⁻¹ else 0)
      (L.sumInvPow (-t) r) := by
  let φ : L.lattice → L'.lattice := fun l ↦ ⟨l + t, L'.lattice.add_mem (hle l.2) ht⟩
  have hφ : Function.Injective φ := by
    intro a b hab
    have h : (a : ℂ) + t = b + t := congrArg Subtype.val hab
    exact Subtype.ext (add_right_cancel h)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ z ∉ Set.range φ,
      (if (z : ℂ) - t ∈ L.lattice then ((z : ℂ) ^ r)⁻¹ else 0) = 0 := by
    intro z hz
    rw [ite_eq_right_iff]
    intro hmem
    exfalso
    exact hz ⟨⟨_, hmem⟩, Subtype.ext (by simp [φ])⟩
  rw [← hφ.hasSum_iff house_zero_eq_zero_house_function_and_theta_polynomials]
  convert L.hasSum_sumInvPow (-t) hr using 1
  funext l
  simp [φ]

theorem g_r_decomposition {L L' : PeriodPair} {s : Finset ℂ} (hs : lattice_coset_representatives L L' s)
    {r : ℕ} (hr : 3 ≤ r) : L'.G r = L.G r + ∑ t ∈ s, L.sumInvPow (-t) r := by
  obtain ⟨hle, hsL, h_injective_4, hcov⟩ := hs
  have hr' : 2 < r := by omega
  have h0 := sum_inv_pow_lattice_sublattice hle L'.lattice.zero_mem hr'
  rw [neg_zero, congrFun L.sumInvPow_zero r] at h0
  have hsum := h0.add (hasSum_sum fun t ht ↦ sum_inv_pow_lattice_sublattice hle (hsL t ht).1 hr')
  refine HasSum.tsum_eq (f := fun z : L'.lattice ↦ ((z : ℂ) ^ r)⁻¹) ?_
  convert hsum using 1
  funext z
  classical
  by_cases hz : (z : ℂ) ∈ L.lattice
  · rw [Finset.sum_eq_zero, add_zero]
    · simp only [sub_zero, hz, ↓reduceIte]
    intro t ht
    rw [ite_eq_right_iff]
    intro hzt
    exfalso
    apply (hsL t ht).2
    simpa using L.lattice.sub_mem hz hzt
  · obtain hz' | ⟨t, ht, hzt⟩ := hcov z z.2
    · exact absurd hz' hz
    rw [Finset.sum_eq_single_of_mem t ht]
    · simp only [sub_zero, hz, hzt, ↓reduceIte, zero_add]
    intro t' ht' kernel_nonzero
    rw [ite_eq_right_iff]
    intro h_intro_43
    exfalso
    apply kernel_nonzero
    refine h_injective_4 t' ht' t ht ?_
    simpa using L.lattice.sub_mem hzt h_intro_43

end valuation_height_bounds_4

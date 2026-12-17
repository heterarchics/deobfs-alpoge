module
public import Proofs.lattice_torsion_decomp

@[expose] public section

namespace valuation_height_bounds_4

theorem intermediate_lattice_exists (L : PeriodPair) (M : AddSubgroup ℂ) {n : ℕ}
    (hn : 0 < n) (h_extend_scalars_2 : ∀ x ∈ L.lattice, x ∈ M) (hM : ∀ x ∈ M, (n : ℂ) * x ∈ L.lattice) :
    ∃ L' : PeriodPair, ∀ z, z ∈ L'.lattice ↔ z ∈ M := by
  classical
  have cost_bound_scaled : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let S : PeriodPair :=
    { ω₁ := (n : ℂ)⁻¹ * L.ω₁
      ω₂ := (n : ℂ)⁻¹ * L.ω₂
      indep := by
        refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
        refine LinearIndependent.pair_iff.mp L.indep s t ?_
        have h := congrArg ((n : ℂ) * ·) hst
        simp only [Complex.real_smul, mul_zero] at h ⊢
        rw [← h]
        field_simp }
  let N : Submodule ℤ ℂ := M.toIntSubmodule
  have h_contradiction_2 : (N : Set ℂ) ⊆ S.lattice := by
    intro x hx
    obtain ⟨a, b, e⟩ := PeriodPair.mem_lattice.mp (hM x hx)
    refine PeriodPair.mem_lattice.mpr ⟨a, b, ?_⟩
    calc (a : ℂ) * ((n : ℂ)⁻¹ * L.ω₁) + b * ((n : ℂ)⁻¹ * L.ω₂)
        = (n : ℂ)⁻¹ * (a * L.ω₁ + b * L.ω₂) := by ring
      _ = x := by rw [e, inv_mul_cancel_left₀ cost_bound_scaled]
  have : DiscreteTopology N :=
    DiscreteTopology.of_subset (s := (S.lattice : Set ℂ))
      (inferInstanceAs (DiscreteTopology S.lattice)) h_contradiction_2
  have : IsZLattice ℝ N := by
    refine ⟨eq_top_iff.mpr ?_⟩
    rw [← L.basis.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simpa [N] using h_extend_scalars_2 _ L.ω₁_mem_lattice
    · simpa [N] using h_extend_scalars_2 _ L.ω₂_mem_lattice
  have hr : Module.finrank ℤ N = 2 := by
    rw [ZLattice.rank ℝ N, Complex.finrank_real_complex]
  have := ZLattice.module_free ℝ N
  have := ZLattice.module_finite ℝ N
  let B := (Module.finBasisOfFinrankEq ℤ N hr).ofZLatticeBasis ℝ N
  have hB : ![B 0, B 1] = ⇑B := by
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨B 0, B 1, hB ▸ B.linearIndependent⟩, fun z => ?_⟩
  have h_lift_preserves_pair : ({B 0, B 1} : Set ℂ) = Set.range B := by
    rw [← hB, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
    rfl
  change z ∈ Submodule.span ℤ {B 0, B 1} ↔ z ∈ N
  rw [h_lift_preserves_pair, Module.Basis.ofZLatticeBasis_span]

end valuation_height_bounds_4

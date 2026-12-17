module
public import Proofs.det_over_linear_form
public import Proofs.j_invariant_surjectivity
public import Proofs.upper_half_plane_lattice

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem lattice_scaling_implies_ring_hom_equality (f : Frame W p L) (h_total_coeff_3 : IntermediateField.adjoin ℚ {j_invariant_variant W} = ⊤)
    (a b : F →+* L) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ (period_pair_from_tau (f.τ b)).lattice ↔ ∃ ω ∈ (period_pair_from_tau (f.τ a)).lattice, z = c * ω) :
    a = b := by
  have hbasis : (period_pair_of_upper_half_plane (f.τ a) c hc).lattice = (period_pair_of_upper_half_plane (f.τ b) 1 one_ne_zero).lattice := by
    ext z
    rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
    have hb : (∃ m n : ℤ, (m : ℂ) * 1 + n * (1 * (f.τ b : ℂ)) = z) ↔
        ∃ ω ∈ (period_pair_from_tau (f.τ a)).lattice, z = c * ω := by
      simp only [one_mul]
      exact PeriodPair.mem_lattice.symm.trans (h z)
    have ha : (∃ m n : ℤ, (m : ℂ) * c + n * (c * (f.τ a : ℂ)) = z) ↔
        ∃ ω ∈ (period_pair_from_tau (f.τ a)).lattice, z = c * ω := by
      constructor
      · rintro ⟨m, n, rfl⟩
        exact ⟨m * 1 + n * (f.τ a : ℂ), PeriodPair.mem_lattice.2 ⟨m, n, rfl⟩, by ring⟩
      · rintro ⟨ω, hω, rfl⟩
        obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hω
        refine ⟨m, n, ?_⟩
        rw [← hmn]
        change (m : ℂ) * c + n * (c * (f.τ a : ℂ)) = c * (m * 1 + n * (f.τ a : ℂ))
        ring
    exact ha.trans hb.symm
  obtain ⟨g, hg⟩ := same_lattice_implies_sl2z_equiv hc hbasis
  have left_kernel_of_one_minus_eps : modular_j_invariant_ratio (f.τ a) = modular_j_invariant_ratio (f.τ b) := (j_invariant_surjectivity.2 _ _).2 ⟨g, hg⟩
  have hj : a (j_invariant_variant W) = b (j_invariant_variant W) := by
    apply f.ι.injective
    rw [j_invariant_variant, f.invariant, f.invariant, left_kernel_of_one_minus_eps]
  ext x
  have hx : x ∈ IntermediateField.adjoin ℚ {j_invariant_variant W} := h_total_coeff_3 ▸ IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact hj
  | algebraMap r => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | inv y _ hy => rw [map_inv₀, map_inv₀, hy]
  | mul y z _ _ hy hz => rw [map_mul, map_mul, hy, hz]

end valuation_height_bounds_4.entropy_structure

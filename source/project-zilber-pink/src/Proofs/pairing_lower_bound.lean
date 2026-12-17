import Mathlib
import Proofs.diophantine_approx_bound_4

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_valuation_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.solution_constraints Matrix

theorem predicate_R_monotone {K : Type} [CommRing K] {R R' : ℕ} {x : K} (h : vanishing_ideal_cone_geometry R x) (l : R ≤ R') : vanishing_ideal_cone_geometry R' x := by
  obtain ⟨P, p0, p1, p2, two_pow_le_ack_three⟩ := h
  exact ⟨P, p0, p1.trans l, fun i => (p2 i).trans (by exact_mod_cast l), two_pow_le_ack_three⟩

theorem lower_bound_A_1 (R : ℕ) : 2 * R + 3 ≤ A 1 R := by
  show 2 * R + 3 ≤ ack 6 R
  rw [← ack_two]
  exact ack_le_ack (by norm_num) le_rfl

theorem pairing_property_unconditional : pairing_property := by
  intro D D' R ⟨b, ⟨n1, c1⟩, a1⟩ ⟨_, ⟨shift_two, c2⟩, a2⟩
  have l := lower_bound_A_1 R
  unfold growth_param_conditions at b
  have hR : ((R : ℤ)) ≤ ((A 1 R : ℕ) : ℤ) := by exact_mod_cast (by omega : R ≤ A 1 R)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · show 65536 ≤ A 1 R
    omega
  · show D.n + D'.n ≤ A 1 R
    omega
  · intro i j k
    show |(graph_subalgebra D.L D'.L).c i j k| ≤ ((A 1 R : ℕ) : ℤ)
    obtain ⟨i, rfl⟩ := (exp_decay_factor D.n D'.n).surjective i
    obtain ⟨j, rfl⟩ := (exp_decay_factor D.n D'.n).surjective j
    obtain ⟨k, rfl⟩ := (exp_decay_factor D.n D'.n).surjective k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [graph_subalgebra, sum_elim_inl_inr, Sum.elim_inl, Sum.elim_inr, blockDiagAlgHom_entry, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero] <;>
      first | exact (c1 _ _ _).trans hR | exact (c2 _ _ _).trans hR | positivity
  · rintro ⟨p, u⟩
    obtain ⟨i, rfl⟩ := (exp_decay_factor D.n D'.n).surjective (p : Fin (D.n + D'.n))
    rcases i with i | i
    · have e : derivation_basis_structure.e (K := ℝ) (diag_combine D D').y₀ (exp_decay_factor D.n D'.n (.inl i), u) = derivation_basis_structure.e (K := ℝ) D.y₀ (i, u) := by
        show vec_concat D.y₀ D'.y₀ (exp_decay_factor D.n D'.n (.inl i)) = D.y₀ i
        rw [sum_elim_inl_inr]; rfl
      rw [e]
      exact predicate_R_monotone (a1 (i, u)) (by omega)
    · have e : derivation_basis_structure.e (K := ℝ) (diag_combine D D').y₀ (exp_decay_factor D.n D'.n (.inr i), u) = derivation_basis_structure.e (K := ℝ) D'.y₀ (i, u) := by
        show vec_concat D.y₀ D'.y₀ (exp_decay_factor D.n D'.n (.inr i)) = D'.y₀ i
        rw [sum_elim_inl_inr]; rfl
      rw [e]
      exact predicate_R_monotone (a2 (i, u)) (by omega)

end fast_growing_bounds_algebraic.approximation_valuation_bounds

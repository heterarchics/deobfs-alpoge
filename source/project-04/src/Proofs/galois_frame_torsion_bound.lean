module
public import Proofs.eisenstein_weierstrass_rho
public import Proofs.galois_embedding_stabilizer
public import Proofs.galois_action_iteration
public import Proofs.height_one_spectrum_valuation
public import Proofs.height_one_spectrum_2

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem galois_descent_bound_j_invariant_torsion_3 : galois_descent_bound_j_invariant_torsion_2 := by
  intro B hB F _ _ W p d _ L _ _ f a b h_main_bound hd hp h_not_in_ball hab h_apply_3
  obtain ⟨hΔ, preservation, h_total_coeff_3, -⟩ := h_main_bound
  have hj := weierstrass_invariant_j_nonzero hΔ preservation
  have hj' := weierstrass_invariant_j_ne_1728 hΔ preservation
  obtain ⟨X₀, h_x_nonneg, hgen⟩ :=
    unique_minimal_matrix_relation (fun _ hα => lattice_stabilizer_is_integer f hΔ preservation a hα) h_apply_3
  have det_bound_divisibility := determinant_bound_by_growth_function hB f hΔ preservation hd a b h_x_nonneg hgen
  have hpos : 0 < X₀.det := h_x_nonneg.1
  have hn : 1000 * X₀.det < p := by
    have : ((1000 * B (60 * d ^ 2) : ℕ) : ℤ) < p := by exact_mod_cast h_not_in_ball
    push_cast at this
    linarith
  have height_invariance_under_field_embedding : (X₀.map ((↑) : ℤ → ZMod p)).det = ((X₀.det : ℤ) : ZMod p) := by
    rw [show X₀.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X₀ from rfl,
      ← RingHom.map_det]
    rfl
  have hY : (X₀.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
    rw [height_invariance_under_field_embedding]
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := Int.le_of_dvd hpos h
    linarith
  obtain ⟨M, omega1_relation, hMp, hM⟩ :=
    frame_distinct_homomorphism_bound f h_total_coeff_3 hp a b hab h_x_nonneg hn
  refine ⟨X₀, X₀.map ((↑) : ℤ → ZMod p), M, rfl, hgen, hY,
    integral_j_invariant_commutation hB f hΔ hj hj' preservation hd hp h_not_in_ball a b h_x_nonneg hgen hY, omega1_relation, hMp, ?_⟩
  intro w s hw h_nilpotent hs hsab
  refine ⟨hM w s hw h_nilpotent hs hsab, ?_⟩
  have h_j_pow_eq_w_pow : valuation_log_at w (6 * p : L) = 0 := by
    have h := height_one_spectrum_mul_cancel (w := w) (x := 6 * p) (y := M) omega1_relation.ne'
      (by push_cast; exact hw)
    push_cast at h
    exact h
  exact main_existence_theorem_mod_p hB f hΔ hj hj' preservation hd hp h_not_in_ball a b h_x_nonneg hgen w s h_j_pow_eq_w_pow h_nilpotent hs hsab

end valuation_height_bounds_4.entropy_structure

module

public import Proofs.gl2_zmod_perm_galois
public import Proofs.cayley_hamilton_nilpotent
public import Proofs.quadratic_residue_gf_field
public import Proofs.matrix_eigenvalue_fixed

@[expose] public section

namespace valuation_height_bounds_3

variable {p : ℕ} [Fact p.Prime]

theorem fixed_points_of_noncentral_gl2_modp {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) (hp : ¬ p ∣ orderOf g) :
    {x | gl2_zmod_to_perm_galois p g x = x}.ncard = 2 := by
  set f := algebraMap (ZMod p) (GaloisField p 2)
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) := (g : Matrix (Fin 2) (Fin 2) (ZMod p))
  set G := Matrix.GeneralLinearGroup.map f g
  have hG : (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) = f.mapMatrix M := rfl
  have pred_trace : Matrix.trace (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) = f M.trace := by
    rw [hG]; simp [Matrix.trace_fin_two]
  have det_bound_divisibility : (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)).det = f M.det := by
    rw [hG, RingHom.map_det]
  have discr_nonzero : M.trace ^ 2 - 4 * M.det ≠ 0 := by
    intro h
    apply gl2_noncentral_eigenvalue_discriminant_nonzero hg hp
    rw [Matrix.det_fin_two]
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace_fin_two]
    simp
    linear_combination -h
  obtain ⟨z, hz⟩ := quadratic_residue_galois_field (p := p) (-M.trace) M.det
  have key := fixed_points_ncard_two G ⟨z, by rw [pred_trace, det_bound_divisibility]; simpa [sub_eq_add_neg] using hz⟩
    (by
      rw [pred_trace, det_bound_divisibility]
      intro h
      apply discr_nonzero
      apply f.injective
      simpa [map_sub, map_mul, map_pow, map_ofNat] using h)
  exact key

end valuation_height_bounds_3

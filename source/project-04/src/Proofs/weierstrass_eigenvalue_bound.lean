module
public import Proofs.intermediate_field_finite_dim
public import Proofs.galois_weierstrass_points
public import Proofs.weierstrass_curve_torsion

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField Module Matrix
open scoped MatrixGroups Classical

theorem eigenvalue_bound_on_weierstrass_curve {B : ℕ → ℕ} (hB : add_order_bound_j_invariant_torsion B) {F : Type} [Field F]
    [NumberField F] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW : cm_by_integer_multiplication W) {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W} (he : full_p_torsion_embedding W p e)
    (H : Subgroup (GL (Fin 2) (ZMod p))) {v : Fin 2 → ZMod p} (fatou_component : v ≠ 0)
    (hH : ∀ g ∈ H, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v) {m : ℕ}
    (hm : finrank ℚ F * (H.comap (galois_to_gl_hom_j_invariant_torsion he)).index ≤ m) : p ≤ B m := by
  classical
  obtain ⟨E, hEfin, hE⟩ := exists_finite_extension_with_bounded_galois_action he
  have h_intro_70 : E.fixingSubgroup ≤ H.comap (galois_to_gl_hom_j_invariant_torsion he) := fun σ hσ => by
    have h1 : galois_to_gl_hom_j_invariant_torsion he σ = 1 := MonoidHom.mem_ker.mp (hE hσ)
    rw [Subgroup.mem_comap, h1]
    exact H.one_mem
  obtain ⟨F', h_field_ext, h_degree_lt, intermediate_field⟩ := intermediate_field_from_subgroup_index E _ h_intro_70
  have h_selector_def : p • v = 0 := by
    ext i
    simp
  have hT : addOrderOf (e v) = p := by
    rw [addOrderOf_injective e he.1 v]
    exact addOrderOf_eq_prime h_selector_def fatou_component
  have hstab : ∀ σ ∈ F'.fixingSubgroup, galois_action_morphism_group W σ (e v) ∈ AddSubgroup.zmultiples (e v) := by
    intro σ hσ
    obtain ⟨c, hc⟩ := hH _ (intermediate_field hσ)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(c.val : ℤ), ?_⟩
    rw [galois_action_gl_matrix_eq he σ v, hc, natCast_zsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have key := weierstrass_curve_torsion_bound hB hΔ hW F' (e v) hstab
    (le_trans (Nat.mul_le_mul_left _ h_degree_lt) hm)
  rwa [hT] at key

end valuation_height_bounds_4.entropy_structure

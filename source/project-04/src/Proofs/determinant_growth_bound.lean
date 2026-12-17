module
public import Proofs.galois_descent_order
public import Proofs.alg_closed_point_lifting

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem determinant_bound_by_growth_function {B : ℕ → ℕ} (hB : add_order_bound_j_invariant_torsion B) (f : Frame W p L)
    (hΔ : W.Δ ≠ 0) (preservation : cm_by_integer_multiplication W) {d : ℕ} (hd : finrank ℚ F ≤ d) (a b : F →+* L)
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_x_nonneg : perm_preserves_agreement_sets X₀ (f.τ a) (f.τ b))
    (hgen : ∀ X, perm_preserves_agreement_sets X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) :
    X₀.det ≤ B (60 * d ^ 2) := by
  obtain ⟨P, add_order_eq_n, hstab⟩ := add_order_and_galois_descent f hΔ a b h_x_nonneg hgen
  rcases le_or_gt X₀.det 0 with hle | hlt
  · exact hle.trans (Int.natCast_nonneg _)
  have hP : 0 < addOrderOf P := by exact_mod_cast add_order_eq_n ▸ hlt
  set unitary_condition : IntermediateField ℚ L := a.toRatAlgHom.fieldRange
  set alg_closure : IntermediateField ℚ L := b.toRatAlgHom.fieldRange
  set K : IntermediateField ℚ L := unitary_condition ⊔ alg_closure
  have mem_adjoin : ∀ y, a y ∈ K := fun y => le_sup_left (a := unitary_condition) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have quotient_mv_poly_prop : ∀ y, b y ∈ K := fun y => le_sup_right (b := alg_closure) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have h_val_nonneg : finrank ℚ unitary_condition = finrank ℚ F := (AlgHom.equivFieldRange _).toLinearEquiv.finrank_eq.symm
  have d_le_b : finrank ℚ alg_closure = finrank ℚ F := (AlgHom.equivFieldRange _).toLinearEquiv.finrank_eq.symm
  have total_coeff_degree : finrank ℚ K ≤ 60 * d ^ 2 := by
    refine (IntermediateField.finrank_sup_le unitary_condition alg_closure).trans ?_
    rw [h_val_nonneg, d_le_b]
    calc finrank ℚ F * finrank ℚ F ≤ d * d := Nat.mul_le_mul hd hd
      _ ≤ 60 * d ^ 2 := by nlinarith
  let f' : F →+* K := a.codRestrict K mem_adjoin
  let κ : K →+* ℂ := f.ι.comp (algebraMap K L)
  have hf : κ.comp f' = f.ι.comp a := RingHom.ext fun _ => rfl
  have hbound := addOrder_bounded_by_function hB hΔ preservation (f.ι.comp a) f' κ hf total_coeff_degree P hP
    fun τ h hτ => hstab τ h (fun y => hτ ⟨a y, mem_adjoin y⟩) (fun y => hτ ⟨b y, quotient_mv_poly_prop y⟩)
  rw [← add_order_eq_n]
  exact_mod_cast hbound

end valuation_height_bounds_4.entropy_structure

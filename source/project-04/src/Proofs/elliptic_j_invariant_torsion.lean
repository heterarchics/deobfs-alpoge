module
public import Proofs.torsion_bound_weierstrass
public import Proofs.height_valuation_bounds_2
import Proofs.modular_construction_holds
import Proofs.lattice_equiv_j_invariant

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


open diophantine_approximation_height_bounds UpperHalfPlane
open scoped MatrixGroups

private lemma tau_equals_j_invariant_j_invariant_torsion {F M : Type} [Field F] [Field M] [Algebra F M]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} {κ : M →+* ℂ} {ζ : M}
    (P : Weierstrass_cyclotomic_data F M W p κ ζ) :
    modular_j_invariant_ratio P.τ = κ (algebraMap F M (j_invariant_variant W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have delta_ne_zero_5 : (W.map (κ.comp (algebraMap F M))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [j_invariant_equality_for_weierstrass_curve j_invariant_six_properties_conjunction.2.2.2.1 _ delta_ne_zero_5 Λ hΛ P.τ hτ]
  simp [j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

theorem existence_of_elliptic_point_for_j {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ)
    [Fact p.Prime] (hp : 1000 ≤ p) (τ : ℍ) (j : L) (hj : ι j = modular_j_invariant_ratio τ) (h0 : j ≠ 0)
    (h_1728_ne_zero : j ≠ 1728) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (_ : FiniteDimensional L M)
      (_ : IsGalois L M) (κ : M →+* ℂ) (ζ : M) (W : WeierstrassCurve L)
      (P : Weierstrass_cyclotomic_data L M W p κ ζ) (γ : SL(2, ℤ)),
      κ.comp (algebraMap L M) = ι ∧ IsPrimitiveRoot ζ p ∧ W.Δ ≠ 0 ∧ j_invariant_variant W = j ∧ P.τ = γ • τ := by
  have hjm : j - 1728 ≠ 0 := sub_ne_zero.2 h_1728_ne_zero
  have hΔ : (WeierstrassCurve.ofJNe0Or1728 j).Δ ≠ 0 := by
    rw [WeierstrassCurve.ofJNe0Or1728_Δ]
    exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ hjm)
  have pow_j_le_w : j_invariant_variant (WeierstrassCurve.ofJNe0Or1728 j) = j := by
    rw [j_invariant_variant, WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
    field_simp
  obtain ⟨M, residue_field_alg_inst, iN, iA, total_index_bound, h_frame_closure, κ, ζ, def_bounded_approximation_arrays_2, e, τ', h_w_nonneg, -, hζ, hκ, -, he, h_det_bound, hcyc, -⟩ :=
    main_construction_statement_holds L _ _ ι p hΔ hΔ hp
  let P : Weierstrass_cyclotomic_data L M (def_bounded_approximation_arrays_2 0) p κ ζ :=
    { e := e 0
      e_injective_4 := (he 0).1
      torsion_in_range := (he 0).2
      τ := τ' 0
      lattice := h_det_bound 0
      cyclotomic := fun σ A hA => hcyc σ 0 A hA }
  have h_ne_zero_right : (def_bounded_approximation_arrays_2 0).Δ ≠ 0 := by rw [h_w_nonneg]; exact hΔ
  have h_mem_p : modular_j_invariant_ratio τ = modular_j_invariant_ratio P.τ := by
    rw [tau_equals_j_invariant_j_invariant_torsion h_ne_zero_right P, h_w_nonneg, pow_j_le_w, ← RingHom.comp_apply, hκ, hj]
  obtain ⟨γ, hγ⟩ := (j_invariant_six_properties_conjunction.1.2 τ P.τ).1 h_mem_p
  exact ⟨M, residue_field_alg_inst, iN, iA, total_index_bound, h_frame_closure, κ, ζ, def_bounded_approximation_arrays_2 0, P, γ, hκ, hζ, h_ne_zero_right, by rw [h_w_nonneg]; exact pow_j_le_w, hγ.symm⟩

end valuation_height_bounds_4.entropy_structure

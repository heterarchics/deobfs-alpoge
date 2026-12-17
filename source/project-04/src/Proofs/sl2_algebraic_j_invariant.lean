module
public import Proofs.weierstrass_galois_data
import Proofs.modular_construction_holds
import Proofs.modular_form_algebraic_dependence

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev nonzero_pair_zmod (p : ℕ) : Type := {v : Fin 2 → ZMod p // v ≠ 0}

private theorem sl2_zmodp_mulVec_preserves_nonzero {p : ℕ} (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (fatou_component : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply fatou_component
  have det_bound_divisibility : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at this
    exact this.symm
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, det_bound_divisibility, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private noncomputable instance nonzero_pair_zmod.sl2zmodp_pair_mul_action (p : ℕ) :
    MulAction SL(2, ℤ) (nonzero_pair_zmod p) where
  smul g a := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1, sl2_zmodp_mulVec_preserves_nonzero g a.2⟩
  one_smul a := by
    refine Subtype.ext ?_
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.1 = a.1
    simp
  mul_smul g h a := by
    refine Subtype.ext ?_
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.1 =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.1)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private theorem root_of_algebraic_monic_is_algebraic {z : ℂ} {P : Polynomial ℂ} (hP : P.Monic)
    (hc : ∀ i, P.coeff i ∈ (algebraicClosure ℚ ℂ).toSubfield) (hz : P.eval z = 0) :
    IsAlgebraic ℚ z := by
  have hl : P ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ ℂ) ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  have hi : IsIntegral (algebraicClosure ℚ ℂ) z := ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hz]⟩
  exact (isIntegral_trans _ hi).isAlgebraic

variable {p : ℕ} [Fact p.Prime]

theorem is_algebraic_j_invariant_torsion : IsAlgebraic ℚ (std_add_char_zmod p) := by
  refine IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_
  rw [std_add_char_zmod, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

private theorem member_in_algebraic_closure {x : ℂ} (hx : x ∈ cyclotomic_subring p) :
    x ∈ (algebraicClosure ℚ ℂ).toSubfield := by
  have hle : cyclotomic_subring p ≤ (algebraicClosure ℚ ℂ).toSubalgebra.toSubring := by
    rw [cyclotomic_subring, Subring.closure_le, Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.2 (is_algebraic_j_invariant_torsion (p := p))
  exact hle hx

theorem is_algebraic_of_is_algebraic_j_invariant (k : Fin 3) (v : Fin 2 → ZMod p) {τ : ℍ}
    (h : IsAlgebraic ℚ (modular_j_invariant_ratio τ)) : IsAlgebraic ℚ (scaled_weierstrass_triple k p v τ) := by
  classical
  by_cases fatou_component : v = 0
  · rw [fatou_component, eisenstein_series_zero_index_vanishes]
    exact isAlgebraic_zero
  let f : nonzero_pair_zmod p → ℍ → ℂ := fun w σ => (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p w.1 σ
  have exp_nilpotent_intertiner : ∀ w : nonzero_pair_zmod p, ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomic_subring p) ∧
      qexp_weakly_holomorphic p p (f w) β := fun w => seven_theta_modular_properties_conjunction.2.2.1 k p w.1 w.2
  have hinv : ∀ (g : SL(2, ℤ)) w σ, f (g • w) (g • σ) = f w σ := by
    intro g w σ
    change (power_of_twelve_p k p : ℂ) *
      scaled_weierstrass_triple k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec w.1) (g • σ) = _
    rw [seven_theta_modular_properties_conjunction.2.1 k p g w.1 σ]
  obtain ⟨P, p_eq_maximal_ideal, hPc, hPe⟩ := modular_function_algebraic_dependence symmetric_function_factorization_holds f p exp_nilpotent_intertiner hinv
    (algebraicClosure ℚ ℂ).toSubfield (fun x hx => member_in_algebraic_closure hx) τ
    (mem_algebraicClosure_iff.2 h) ⟨v, fatou_component⟩
  have hm : (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p v τ ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.2 (root_of_algebraic_monic_is_algebraic p_eq_maximal_ideal hPc hPe)
  have kernel_nonzero : (power_of_twelve_p k p : ℂ) ≠ 0 := by
    simp [power_of_twelve_p, (Fact.out : p.Prime).ne_zero]
  rw [← inv_mul_cancel_left₀ kernel_nonzero (scaled_weierstrass_triple k p v τ)]
  exact mem_algebraicClosure_iff.1 (mul_mem (inv_mem (natCast_mem _ _)) hm)

end valuation_height_bounds_4.entropy_structure

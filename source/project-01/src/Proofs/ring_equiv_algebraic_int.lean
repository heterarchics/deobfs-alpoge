module
public import Proofs.valuation_extension_complex
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main bounded_height_framework_2.gaussian_theta_transformations.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.schmidt_subspace_valuation

variable [Algebra dual_algebraic_closure_Q ℂ]

theorem ring_equiv_preserves_algebraic_integers (σ : ℂ ≃+* ℂ) (q : dual_algebraic_closure_Q) :
    ∃ q' : dual_algebraic_closure_Q, σ (algebraMap dual_algebraic_closure_Q ℂ q) = algebraMap dual_algebraic_closure_Q ℂ q' := by
  set f := algebraMap dual_algebraic_closure_Q ℂ
  have hq : IsIntegral ℚ q := (Algebra.IsAlgebraic.isAlgebraic q).isIntegral
  have hp0 : (minpoly ℚ q).map (algebraMap ℚ dual_algebraic_closure_Q) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hq)
  have bounded_integral_power_and_root : (((minpoly ℚ q).map (algebraMap ℚ dual_algebraic_closure_Q)).map f).IsRoot (σ (f q)) := by
    rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map]
    have h1 : f.comp (algebraMap ℚ dual_algebraic_closure_Q) = (σ : ℂ →+* ℂ).comp (f.comp (algebraMap ℚ dual_algebraic_closure_Q)) :=
      RingHom.ext_rat _ _
    have h2 := minpoly.aeval ℚ q
    rw [Polynomial.aeval_def] at h2
    rw [h1, show σ (f q) = (σ : ℂ →+* ℂ) (f q) from rfl, ← Polynomial.hom_eval₂,
      ← Polynomial.hom_eval₂, h2, map_zero, map_zero]
  obtain ⟨q', hq'⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot hp0 bounded_integral_power_and_root
  exact ⟨q', hq'.symm⟩

theorem ring_equiv_preserves_convergence {J : Type} (σ : ℂ ≃+* ℂ) {t : J → ℂ} {y : ℂ} (hy : algebraic_over_adjoined t y) :
    algebraic_over_adjoined (fun j => σ (t j)) (σ y) := by
  set K := IntermediateField.adjoin dual_algebraic_closure_Q (Set.range t)
  set K' := IntermediateField.adjoin dual_algebraic_closure_Q (Set.range fun j => σ (t j))
  have hmem : ∀ x : K, σ (x : ℂ) ∈ K' := by
    have hle : K.toSubfield ≤ K'.toSubfield.comap (σ : ℂ →+* ℂ) := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro s (⟨q, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨q', hq'⟩ := ring_equiv_preserves_algebraic_integers σ q
        change σ (algebraMap dual_algebraic_closure_Q ℂ q) ∈ K'
        rw [hq']
        exact K'.algebraMap_mem q'
      · exact IntermediateField.subset_adjoin dual_algebraic_closure_Q _ ⟨j, rfl⟩
    intro x
    exact hle x.2
  let φ : K →+* K' := RingHom.codRestrict ((σ : ℂ →+* ℂ).comp (algebraMap K ℂ)) K' hmem
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp, ?_⟩
  have hcomp : (algebraMap K' ℂ).comp φ = (σ : ℂ →+* ℂ).comp (algebraMap K ℂ) := rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, show σ y = (σ : ℂ →+* ℂ) y from rfl,
    ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpy, map_zero]

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.schmidt_subspace_valuation

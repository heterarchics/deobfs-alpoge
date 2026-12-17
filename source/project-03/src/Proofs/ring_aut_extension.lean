import Proofs.computable_function_closure
import Proofs.alg_closure_automorphisms
import Proofs.standard_etale_chart

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic
variable {p : Fin 6 → ℂ × ℂ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem ring_aut_extends_to_group_action (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {K : intermediate_field_Q_galois_stabilizer_arithmetic} {σ : RingAut ℂ} (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : stabilizer_of_intermediate_field K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosure.isGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic
  let _ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ := e.toAlgebra
  have : IsScalarTower ℚ algebraic_closure_Q_galois_stabilizer_arithmetic ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' algebraic_closure_Q_galois_stabilizer_arithmetic x) := fun x =>
    (ψ.restrictNormal_commutes algebraic_closure_Q_galois_stabilizer_arithmetic x).symm
  exact ⟨⟨(ψ.restrictNormal' algebraic_closure_Q_galois_stabilizer_arithmetic).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem ring_aut_fixes_composite_map (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic)) = e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic) :=
  RingHom.ext fun z => hσ z z.2

end group_action_lifting.T

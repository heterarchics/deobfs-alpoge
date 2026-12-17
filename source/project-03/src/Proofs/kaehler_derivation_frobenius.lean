module
public import Proofs.artin_schreier_lifting

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

theorem kaehler_derivation_extension_descent_data_frobenius_lifting_2 : kaehler_derivation_extension_descent_data_frobenius_lifting_3 := by
  intro p _ B A K _ _ _ _ _ π h hh hB
  let φ : A →+* K := (frobenius K p).comp π
  let : Module A K := Module.compHom K φ
  let : Module B K := Module.compHom K (φ.comp (algebraMap B A))
  have : IsScalarTower B A K := ⟨fun b a x => by
    change φ (b • a) * x = φ (algebraMap B A b) * (φ a * x)
    rw [Algebra.smul_def, map_mul, mul_assoc]⟩
  have bound_add_diophantine_approximation_bounds_7 : ∀ a b, h (a + b) = h a + h b := fun a b => by simp [hh.map_add]
  have hmul : ∀ a b, h (a * b) = φ a * h b + φ b * h a := fun a b => by
    simp [φ, frobenius_def, hh.map_mul]
  let L : A →ₗ[B] K :=
    { toFun := h
      map_add' := bound_add_diophantine_approximation_bounds_7
      map_smul' := fun b a => by
        change h (b • a) = φ (algebraMap B A b) * h a
        rw [Algebra.smul_def, hmul, hB, mul_zero, add_zero] }
  let D : Derivation B A K := Derivation.mk' L hmul
  refine ⟨D.liftKaehlerDifferential.toAddMonoidHom, fun a ω => ?_, fun a => ?_⟩
  · change D.liftKaehlerDifferential (a • ω) = _
    rw [map_smul]
    change φ a * _ = _
    simp [φ, frobenius_def]
  · exact D.liftKaehlerDifferential_comp_D a

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

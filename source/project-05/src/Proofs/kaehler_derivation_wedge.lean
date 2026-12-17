module
public import Proofs.conditional_transcendence_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation.algebraic_independence_and_ring_homomorphisms
open bounded_height_framework.V.extended_scheme_height_properties

section auxiliary_system_monotonicity
variable {L : Type} [Field L] [Algebra ℚ L]

theorem derivation_vanishes_on_algebraic_elements_algebraic_independence_and_ring_homomorphisms [CharZero L] {ι : Type} (δ : Derivation ℚ L (Ω[L⁄ℚ])) {z : ι → L}
    (hz : ∀ i, δ (z i) = 0) {y : L} (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z)) y) : δ y = 0 := by
  set F := IntermediateField.adjoin ℚ (Set.range z)
  have hF : ∀ c : F, δ (c : L) = 0 := fun ⟨c, hc⟩ => by
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hz i
    | algebraMap q => exact δ.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have key : ∀ p : Polynomial F,
      δ (Polynomial.aeval y p) = Polynomial.aeval y (Polynomial.derivative p) • δ y := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_smul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
        IntermediateField.algebraMap_apply, hF c, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial, smul_zero, add_zero, map_mul, map_natCast,
        IntermediateField.algebraMap_apply, ← Nat.cast_smul_eq_nsmul L, smul_smul, smul_smul]
  have h := key (minpoly F y)
  rw [minpoly.aeval, map_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left
    ((minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F y))

theorem kaehler_diff_expansion_in_basis [CharZero L] (x y : L) (D₁ D₂ : Derivation ℚ L L)
    (hd : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1)
    (halg : ∀ z : L, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![x, y])) z) (z : L) :
    KaehlerDifferential.D ℚ L z =
      D₁ z • KaehlerDifferential.D ℚ L x + D₂ z • KaehlerDifferential.D ℚ L y := by
  let δ : Derivation ℚ L (Ω[L⁄ℚ]) := KaehlerDifferential.D ℚ L -
    (LinearMap.toSpanSingleton L _ (KaehlerDifferential.D ℚ L x)).compDer D₁ -
    (LinearMap.toSpanSingleton L _ (KaehlerDifferential.D ℚ L y)).compDer D₂
  have hδ : ∀ w, δ w = KaehlerDifferential.D ℚ L w -
      (D₁ w • KaehlerDifferential.D ℚ L x + D₂ w • KaehlerDifferential.D ℚ L y) := fun w => by
    simp [δ, Derivation.coe_comp, sub_sub]
  have h0 : ∀ i, δ (![x, y] i) = 0 := fun i => by
    fin_cases i <;> simp [hδ, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  exact sub_eq_zero.1 ((hδ z).symm.trans (derivation_vanishes_on_algebraic_elements_algebraic_independence_and_ring_homomorphisms δ h0 (halg z)))

end auxiliary_system_monotonicity

private theorem update_vec2_index0 {M : Type} (u v w : M) : Function.update ![u, v] 0 w = ![w, v] := by
  ext i; fin_cases i <;> rfl

private theorem update_vec2_index1 {M : Type} (u v w : M) : Function.update ![u, v] 1 w = ![u, w] := by
  ext i; fin_cases i <;> rfl

section Alternating
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem bilinear_2x2_determinant (g : M [⋀^Fin 2]→ₗ[R] N) (P Q : M) (a b c d : R) :
    g ![a • P + b • Q, c • P + d • Q] = (a * d - b * c) • g ![P, Q] := by
  have g_additive_in_first : ∀ u u' v, g ![u + u', v] = g ![u, v] + g ![u', v] := fun u u' v => by
    rw [← update_vec2_index0 u v (u + u'), g.map_update_add, update_vec2_index0, update_vec2_index0]
  have h_additive : ∀ u v v', g ![u, v + v'] = g ![u, v] + g ![u, v'] := fun u v v' => by
    rw [← update_vec2_index1 u v (v + v'), g.map_update_add, update_vec2_index1, update_vec2_index1]
  have smul₀ : ∀ (r : R) u v, g ![r • u, v] = r • g ![u, v] := fun r u v => by
    rw [← update_vec2_index0 u v (r • u), g.map_update_smul, update_vec2_index0]
  have smul₁ : ∀ (r : R) u v, g ![u, r • v] = r • g ![u, v] := fun r u v => by
    rw [← update_vec2_index1 u v (r • v), g.map_update_smul, update_vec2_index1]
  have T_r_determine_point : ∀ u, g ![u, u] = 0 := fun u => g.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
  have swap : g ![Q, P] = -g ![P, Q] := by
    have := g.map_swap ![P, Q] (i := 0) (j := 1) (by decide)
    rw [← this]
    congr 1
    ext i; fin_cases i <;> rfl
  rw [g_additive_in_first, h_additive, h_additive, smul₀, smul₀, smul₀, smul₀, smul₁, smul₁, smul₁, smul₁, T_r_determine_point, T_r_determine_point, swap]
  module

end Alternating

section Wedge
variable {L : Type} [Field L] [Algebra ℚ L] [CharZero L]

theorem wedge2_change_of_basis (x y : L) (D₁ D₂ : Derivation ℚ L L) (hd : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1)
    (halg : ∀ z : L, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![x, y])) z) (u v : L) :
    kaehler_differential_wedge ℚ 2 ![u, v] = (D₁ u * D₂ v - D₂ u * D₁ v) • kaehler_differential_wedge ℚ 2 ![x, y] := by
  have hw : ∀ a b : L, kaehler_differential_wedge ℚ 2 ![a, b] =
      exteriorPower.ιMulti L 2 ![KaehlerDifferential.D ℚ L a, KaehlerDifferential.D ℚ L b] := fun a b => by
    unfold kaehler_differential_wedge
    congr 1
    ext i; fin_cases i <;> rfl
  rw [hw, hw, kaehler_diff_expansion_in_basis x y D₁ D₂ hd halg u, kaehler_diff_expansion_in_basis x y D₁ D₂ hd halg v, bilinear_2x2_determinant]

def det_derivation_exterior_equiv (D₁ D₂ : Derivation ℚ L L) : ⋀[L]^2 (Ω[L⁄ℚ]) →ₗ[L] L :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi ![D₁.liftKaehlerDifferential, D₂.liftKaehlerDifferential]))

theorem det_derivation_eval_on_wedge (D₁ D₂ : Derivation ℚ L L) (u v : L) :
    det_derivation_exterior_equiv D₁ D₂ (kaehler_differential_wedge ℚ 2 ![u, v]) = D₁ u * D₂ v - D₂ u * D₁ v := by
  unfold det_derivation_exterior_equiv kaehler_differential_wedge
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.compLinearMap_apply]
  show Matrix.det (Matrix.of fun i => (LinearMap.pi ![D₁.liftKaehlerDifferential, D₂.liftKaehlerDifferential])
    ((KaehlerDifferential.D ℚ L) (![u, v] i))) = _
  rw [Matrix.det_fin_two]
  simp [Derivation.liftKaehlerDifferential_comp_D]

theorem tprod_wedge_nonzero (x y : L) (D₁ D₂ : Derivation ℚ L L)
    (hd : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1) (m : ℕ) (c : L) (hc : c ≠ 0) :
    c • (PiTensorProduct.tprod L fun _ : Fin m => kaehler_differential_wedge ℚ 2 ![x, y] : tensor_exterior_power ℚ L 2 m) ≠ 0 := by
  intro h
  have := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra L (Fin m) L).compLinearMap
    fun _ => det_derivation_exterior_equiv D₁ D₂)) h
  rw [map_smul, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, map_zero] at this
  simp only [det_derivation_eval_on_wedge, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, mul_one, mul_zero, sub_zero,
    Finset.prod_const_one, smul_eq_mul] at this
  exact hc this

theorem tprod_scalar_pullout_algebraic_independence_and_ring_homomorphisms {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (m : ℕ) (j : R) (W : M) :
    (PiTensorProduct.tprod R fun _ : Fin m => j • W) = j ^ m • PiTensorProduct.tprod R fun _ : Fin m => W := by
  rw [show (fun _ : Fin m => j • W) = fun i => (fun _ => j) i • (fun _ => W) i from rfl,
    MultilinearMap.map_smul_univ]
  simp

end Wedge

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation.algebraic_independence_and_ring_homomorphisms

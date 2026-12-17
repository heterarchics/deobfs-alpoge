module
public import Proofs.galois_descent_chain
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial KaehlerDifferential

private theorem alg_indep_gen_module_basis (k K : Type) [Field k] [Field K]
    [Algebra k K] (g : ℕ) (x : Fin g → K) (hx : AlgebraicIndependent k x)
    (htop : IntermediateField.adjoin k (Set.range x) = ⊤) :
    ∃ b : Module.Basis (Fin g) K Ω[K⁄k], ∀ j, b j = D k K (x j) := by
  let _ : Algebra (MvPolynomial (Fin g) k) K :=
    (aeval x : MvPolynomial (Fin g) k →ₐ[k] K).toRingHom.toAlgebra
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ p, algebraMap (MvPolynomial (Fin g) k) K p = aeval x p := fun _ => rfl
  have _ : IsScalarTower k (MvPolynomial (Fin g) k) K :=
    IsScalarTower.of_algebraMap_eq fun r => by rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, MvPolynomial.algebraMap_eq, aeval_C]
  have _ : FaithfulSMul (MvPolynomial (Fin g) k) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraicIndependent_iff_injective_aeval.1 hx)
  have _ : IsFractionRing (MvPolynomial (Fin g) k) K := .of_field _ _ fun z => by
    have hz : z ∈ IntermediateField.adjoin k (Set.range x) := htop ▸ IntermediateField.mem_top
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff k x z).1 hz
    exact ⟨r, s, hrs⟩
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin g) k) K :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin g) k))
  have hb := isBaseChange_of_formallyEtale k (MvPolynomial (Fin g) k) K
  refine ⟨hb.basis (mvPolynomialBasis k (Fin g)), fun j => ?_⟩
  rw [IsBaseChange.basis_apply, mvPolynomialBasis_apply, map_D, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, aeval_X]

private theorem transc_basis_gen_module_basis (k K : Type) [Field k] [CharZero k]
    [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K) (hx : IsTranscendenceBasis k x) :
    ∃ b : Module.Basis (Fin g) K Ω[K⁄k], ∀ j, b j = D k K (x j) := by
  set E := IntermediateField.adjoin k (Set.range x)
  let y : Fin g → E := fun j => ⟨x j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩
  have hy : AlgebraicIndependent k y := AlgebraicIndependent.of_comp E.val hx.1
  have htop : IntermediateField.adjoin k (Set.range y) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (IntermediateField.adjoin k (Set.range y)).map E.val = E := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have hz : (z : K) ∈ (IntermediateField.adjoin k (Set.range y)).map E.val := map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.ge z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have diff_nonzero : w = z := Subtype.ext hwz
    exact diff_nonzero ▸ hw
  obtain ⟨b₀, hb₀⟩ := alg_indep_gen_module_basis k E g y hy htop
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.IsAlgebraic E K := hx.isAlgebraic_field
  have : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  have hb := isBaseChange_of_formallyEtale k E K
  refine ⟨hb.basis b₀, fun j => ?_⟩
  rw [IsBaseChange.basis_apply, hb₀, map_D]
  rfl

private theorem alternating_map_det_scaling {F V N : Type} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup N] [Module F N] {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι F V) (f : V [⋀^ι]→ₗ[F] N) (v : ι → V) : f v = e.det v • f e := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff F _).1 fun φ => ?_
  have h := congrArg (fun G => G v) ((φ.compAlternatingMap f).eq_smul_basis_det e)
  simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at h
  rw [map_sub, map_smul, h, smul_eq_mul, mul_comm, sub_self]

private theorem exterior_power_basis_nonzero {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (b : Module.Basis (Fin n) F V) : exteriorPower.ιMulti F n ⇑b ≠ 0 := by
  intro h
  have h₁ := exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b.det ⇑b
  rw [h, map_zero, Module.Basis.det_self] at h₁
  exact zero_ne_one h₁

theorem vector_proportionality_property : vector_proportionality := by
  intro g L E _ _ _ _ m m'
  obtain ⟨b, hb⟩ := transc_basis_gen_module_basis L E g
    (fun j => (m.coord j : E)) m.isTranscendenceBasis
  obtain ⟨b', hb'⟩ := transc_basis_gen_module_basis L E g
    (fun j => (m'.coord j : E)) m'.isTranscendenceBasis
  have hc : (m.coeff : E) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have hc' : (m'.coeff : E) ≠ 0 := fun h => m'.coeff_ne_zero (Subtype.ext h)
  have group_convolution_form : m.eval_2 = (m.coeff : E) • exteriorPower.ιMulti E g ⇑b := by
    rw [transcendence_basis_data_gaussian_theta_transformations.eval_2, show (fun j => D L E (m.coord j : E)) = ⇑b from (funext hb).symm]
  have h_submodule_eq_pull : m'.eval_2 = (m'.coeff : E) • exteriorPower.ιMulti E g ⇑b' := by
    rw [transcendence_basis_data_gaussian_theta_transformations.eval_2, show (fun j => D L E (m'.coord j : E)) = ⇑b' from (funext hb').symm]
  have h_intro_var_10 : exteriorPower.ιMulti E g ⇑b = b'.det ⇑b • exteriorPower.ιMulti E g ⇑b' :=
    alternating_map_det_scaling b' (exteriorPower.ιMulti E g) ⇑b
  have det_bound_divisibility : b'.det ⇑b ≠ 0 := by
    intro h
    apply exterior_power_basis_nonzero b
    rw [h_intro_var_10, h, zero_smul]
  refine ⟨?_, (m.coeff : E) * b'.det ⇑b / m'.coeff, ?_, ?_⟩
  · rw [group_convolution_form]
    exact smul_ne_zero hc (exterior_power_basis_nonzero b)
  · exact div_ne_zero (mul_ne_zero hc det_bound_divisibility) hc'
  · rw [group_convolution_form, h_submodule_eq_pull, h_intro_var_10, smul_smul, smul_smul, div_mul_cancel₀ _ hc']

end bounded_height_framework_2.gaussian_theta_transformations

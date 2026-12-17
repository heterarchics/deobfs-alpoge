module
public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

namespace formal_derivations_on_power_series

section Construction

local instance (priority := 10000) inst_algebra_ore_loc : Algebra ℚ E := OreLocalization.instAlgebra

theorem coeff_derivative_commute (g : lie_adjoint_and_bilinear_forms) (n : ℕ) : (polynomial_derivative g).coeff n = derivative (g.coeff n) := by
  rw [polynomial_derivative, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem formal_derivative_of_X : polynomial_derivative (C X) = 1 := by
  ext n : 1
  rw [coeff_derivative_commute, coeff_C, coeff_one]
  split_ifs <;> simp

def formal_derivative_derivation : Derivation ℚ lie_adjoint_and_bilinear_forms lie_adjoint_and_bilinear_forms :=
  Derivation.mk'
    { toFun := polynomial_derivative
      map_add' := fun a b => by ext n : 1; simp [coeff_derivative_commute]
      map_smul' := fun q a => by ext n : 1; simp [coeff_derivative_commute] }
    (fun a b => by
      rw [smul_eq_mul, smul_eq_mul, mul_comm b]
      ext n : 1
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_derivative_commute, coeff_mul, coeff_add, map_sum,
        derivative_mul, Finset.sum_add_distrib]
      rw [add_comm])

def polynomial_derivative_derivation : Derivation ℚ lie_adjoint_and_bilinear_forms lie_adjoint_and_bilinear_forms := (derivative' : Derivation ℚ[X] lie_adjoint_and_bilinear_forms lie_adjoint_and_bilinear_forms).restrictScalars ℚ

theorem poly_derivation_eq_derivative (g : lie_adjoint_and_bilinear_forms) : polynomial_derivative_derivation g = derivative g := rfl

def cast_succ_2 (d : Derivation ℚ lie_adjoint_and_bilinear_forms lie_adjoint_and_bilinear_forms) : Derivation ℚ E E :=
  (((Algebra.linearMap lie_adjoint_and_bilinear_forms E).compDer d).liftKaehlerDifferential.liftBaseChange E ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ lie_adjoint_and_bilinear_forms E).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℚ E)

theorem lifted_derivation_on_embedding (d : Derivation ℚ lie_adjoint_and_bilinear_forms lie_adjoint_and_bilinear_forms) (g : lie_adjoint_and_bilinear_forms) : cast_succ_2 d (ι g) = ι (d g) := by
  simp [cast_succ_2, ι, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

def lead_from_matrix (f : lie_adjoint_and_bilinear_forms) : Derivation ℚ E E :=
  cast_succ_2 formal_derivative_derivation - (ι (polynomial_derivative f) / ι (derivative f)) • cast_succ_2 polynomial_derivative_derivation

theorem corrected_derivation_on_embedding (f g : lie_adjoint_and_bilinear_forms) :
    lead_from_matrix f (ι g) = ι (polynomial_derivative g) - ι (polynomial_derivative f) / ι (derivative f) * ι (derivative g) := by
  simp [lead_from_matrix, lifted_derivation_on_embedding, formal_derivative_derivation, poly_derivation_eq_derivative]

end Construction

theorem derivation_transfer_across_module_structures {a₁ a₂ : Algebra ℚ E} {m₁ m₂ : Module ℚ E}
    (D : @Derivation ℚ E E _ _ _ a₁ _ m₁) :
    ∃ D' : @Derivation ℚ E E _ _ _ a₂ _ m₂, ∀ z, D' z = D z := by
  obtain rfl : a₁ = a₂ := Subsingleton.elim _ _
  obtain rfl : m₁ = m₂ := Subsingleton.elim _ _
  exact ⟨D, fun _ => rfl⟩

def derivation_ker_is_intermediate_field (D : Derivation ℚ E E) : IntermediateField ℚ E where
  carrier := {z | D z = 0}
  mul_mem' {a b} ha hb := by simp_all [D.leibniz]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := D.map_zero
  algebraMap_mem' q := D.map_algebraMap q
  inv_mem' a ha := by simp_all [D.leibniz_inv]

theorem derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure (D : Derivation ℚ E E) (k : IntermediateField ℚ E)
    (hk : ∀ c ∈ k, D c = 0) {z : E} (hz : IsAlgebraic k z) : D z = 0 := by
  let D' : Derivation k E E := Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c a => by simp [Algebra.smul_def, D.leibniz, hk c c.2] }
    (fun a b => D.leibniz a b)
  have h := D'.map_aeval (minpoly k z) z
  rw [minpoly.aeval, D'.map_zero, smul_eq_mul] at h
  have hsep : aeval z (derivative (minpoly k z)) ≠ 0 :=
    (minpoly.irreducible hz.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval k z)
  exact (mul_eq_zero.mp h.symm).resolve_left hsep

theorem transcendence_degree_eq_two : Algebra.trdeg ℚ E = 2 := by
  have : FaithfulSMul lie_adjoint_and_bilinear_forms E :=
    (faithfulSMul_iff_algebraMap_injective lie_adjoint_and_bilinear_forms E).mpr (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)
  have h1 : Algebra.trdeg ℚ lie_adjoint_and_bilinear_forms = 2 := by
    rw [← trdeg_add_eq ℚ ℚ[X] (A := lie_adjoint_and_bilinear_forms), Polynomial.trdeg_of_isDomain,
      Polynomial.trdeg_of_isDomain]
    norm_num
  have h2 : Algebra.trdeg lie_adjoint_and_bilinear_forms E = 0 := by
    have := IsLocalization.isAlgebraic (S := E) (nonZeroDivisors lie_adjoint_and_bilinear_forms)
    exact trdeg_eq_zero
  have : @IsScalarTower ℚ lie_adjoint_and_bilinear_forms E _ Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  rw [← trdeg_add_eq ℚ lie_adjoint_and_bilinear_forms (A := E), h1, h2, add_zero]

theorem nonzero_derivative_implies_transcendental (f : lie_adjoint_and_bilinear_forms) (hf : ι (derivative f) ≠ 0) : Transcendental ℚ (ι f) := by
  intro h
  obtain ⟨dyadic_divisibility, h_d_eq_eval⟩ := derivation_transfer_across_module_structures (a₂ := DivisionRing.toRatAlgebra)
    (m₂ := OreLocalization.instModuleOfIsScalarTower) (cast_succ_2 polynomial_derivative_derivation)
  have h0 := derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure dyadic_divisibility ⊥
    (fun c hc => by obtain ⟨q, rfl⟩ := mem_bot.mp hc; exact Derivation.map_algebraMap _ q)
    (h.extendScalars (algebraMap ℚ (⊥ : IntermediateField ℚ E)).injective)
  rw [h_d_eq_eval, lifted_derivation_on_embedding] at h0
  exact hf h0

end formal_derivations_on_power_series

open formal_derivations_on_power_series in
theorem special_derivation_existence_result : formal_derivations_on_power_series := by
  intro f hf hc
  have hfy : derivative f ≠ 0 := fun h => by
    have := derivative_eq_zero.mp h
    omega
  have h_deriv_ne_zero_3 : ι (derivative f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).mpr hfy
  obtain ⟨D, h_d_mul_d_inv⟩ := derivation_transfer_across_module_structures (a₂ := DivisionRing.toRatAlgebra)
    (m₂ := OreLocalization.instModuleOfIsScalarTower) (lead_from_matrix f)
  have hD : ∀ g, D (ι g) * ι (derivative f) = ι (polynomial_derivative g * derivative f - derivative g * polynomial_derivative f) := by
    intro g
    rw [h_d_mul_d_inv, corrected_derivation_on_embedding]
    have h' := h_deriv_ne_zero_3
    simp only [ι, map_sub, map_mul] at h' ⊢
    field_simp
  have hDf : D (ι f) = 0 := by
    have : D (ι f) * ι (derivative f) = 0 := by
      rw [hD f]
      simp [ι, mul_comm]
    exact (mul_eq_zero.mp this).resolve_right h_deriv_ne_zero_3
  have rep_zero_witness : D (ι (C X)) = 1 := by
    rw [h_d_mul_d_inv, corrected_derivation_on_embedding, formal_derivative_of_X, derivative_C]
    simp [ι]
  have existence_of_differentiable_determinant_function : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯ := by
    intro z
    constructor
    · intro hz
      by_contra hnot
      have h_not_algebraic : ¬ IsAlgebraic ℚ⟮ι f⟯ z := fun h => hnot (hc z h)
      have padic_val_bound : Algebra.adjoin ℚ (Set.range fun _ : Unit => ι f) ≤ ℚ⟮ι f⟯.toSubalgebra :=
        Algebra.adjoin_le (by rintro _ ⟨_, rfl⟩; exact mem_adjoin_simple_self ℚ (ι f))
      have hind : AlgebraicIndependent ℚ (fun o : Option Unit => o.elim z fun _ => ι f) :=
        AlgebraicIndependent.option_iff.mpr
          ⟨algebraicIndependent_unique_type_iff.mpr (nonzero_derivative_implies_transcendental f h_deriv_ne_zero_3),
            fun h => h_not_algebraic (h.tower_top_of_subalgebra_le padic_val_bound)⟩
      have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [transcendence_degree_eq_two]; simp)
      have halg := hb.isAlgebraic
      have hle : Algebra.adjoin ℚ (Set.range fun o : Option Unit => o.elim z fun _ => ι f) ≤
          (derivation_ker_is_intermediate_field D).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨o, rfl⟩
        cases o
        exacts [hz, hDf]
      have h0 := derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure D (derivation_ker_is_intermediate_field D) (fun c hc => hc)
        ((Algebra.IsAlgebraic.isAlgebraic (ι (C X))).tower_top_of_subalgebra_le hle)
      rw [rep_zero_witness] at h0
      exact one_ne_zero h0
    · intro hz
      exact (adjoin_simple_le_iff.mpr hDf : ℚ⟮ι f⟯ ≤ derivation_ker_is_intermediate_field D) hz
  exact ⟨D, rep_zero_witness, hD, existence_of_differentiable_determinant_function⟩

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation

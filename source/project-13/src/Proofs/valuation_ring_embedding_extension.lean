import Proofs.field_extension_transfer
import Proofs.rational_weight_approximation

section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2
open diophantine_approximation_height_bounds NumberField MvPolynomial Module Matrix bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois (choose_witness)
open Fintype (card)

def valuation_ring_closed_under_inverses {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

structure filtration_data_structure_submodule_filtration_floor_decomposition : Type 1 extends transcendence_data_diophantine_approximation_framework_2 where
  γ : Type
  ι : Type
  [fintype_gamma : Fintype γ]
  [h_fintype_8 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : valuation_data_diophantine_approximation_framework_2 K ℚ
  isLocal : valuation_ring_closed_under_inverses z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] filtration_data_structure_submodule_filtration_floor_decomposition.fintype_gamma filtration_data_structure_submodule_filtration_floor_decomposition.h_fintype_8

namespace filtration_data_structure_submodule_filtration_floor_decomposition
variable (X : filtration_data_structure_submodule_filtration_floor_decomposition)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def size_parameter_class (g : ℕ) : Prop := field_structure_field_extension_transfer g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ := fun a => X.z.val (v a f / f)

end filtration_data_structure_submodule_filtration_floor_decomposition

variable (G G' : ℕ → ℕ)

end bounded_height_framework.V.height_bound_framework_2

end

end

section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def existence_of_specialized_valuation_extension : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : valuation_data_diophantine_approximation_framework_2 K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → independent_extension_on_complement T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : valuation_data_diophantine_approximation_framework_2 K' F), valuation_ring_closed_under_inverses z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
          (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

end bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain

end

end

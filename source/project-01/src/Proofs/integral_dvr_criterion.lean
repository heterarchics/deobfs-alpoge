import Proofs.derivation_valuation_bound_4

set_option autoImplicit false
namespace valuation_height_framework
open IntermediateField derivation_approximation_framework Set

def Integral (k : Type) {Ω ι β : Type} [Field k] [Field Ω] [Algebra k Ω] (b : β → Ω) (J : Set ι) (y : ι → Ω) : Prop :=
  ∀ O : ValuationSubring Ω, IsDiscreteValuationRing O → (∀ c : k, algebraMap k Ω c ∈ O) → (∀ i, b i ∈ O) → exists_nonvanishing_homogeneous J O.valuation y
def irreducibility_height_bounds : Prop := entropy_method_data fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → (⊤ : IntermediateField k Ω).FG →
  ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω), (∃ j ∈ J, x j ≠ 0) → derivation_system_property Ω J x →
    (∀ G : Finset R, ∃ p : R → Ω, valuation_ring_structure Ω G p ∧ Integral k b J (p ∘ x)) → ∃ K : IntermediateField k R, K.FG ∧ adjoin Ω (K : Set R) = ⊤ ∧
      Algebra.trdeg Ω R = Algebra.trdeg k K ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, valuation_ring_structure Ω G p → Integral k b J (p ∘ x) → p a ∈ range (algebraMap k Ω)

end valuation_height_framework

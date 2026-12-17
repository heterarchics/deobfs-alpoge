import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem galois_extension_cyclic_complex_primitive_root (K : Type) [Field K] [NumberField K] {n : ℕ} (hn : 3 ≤ n) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (_ : IsGalois K K'),
      (∀ a b : Gal(K'/K), a * b = b * a) ∧ (∀ w : InfinitePlace K', w.IsComplex) ∧
      ∃ ζ : K', IsPrimitiveRoot ζ n := by
  have : NeZero n := ⟨by omega⟩
  have hζ := IsCyclotomicExtension.zeta_spec n K (CyclotomicField n K)
  refine ⟨CyclotomicField n K, inferInstance, inferInstance, inferInstance,
    IsCyclotomicExtension.isGalois {n} K (CyclotomicField n K), ?_, ?_, ⟨_, hζ⟩⟩
  · intro a b
    apply hζ.autToPow_injective K
    rw [map_mul, map_mul, mul_comm]
  · have h0 : nrRealPlaces (CyclotomicField n K) = 0 := hζ.nrRealPlaces_eq_zero_of_two_lt (by omega)
    have hT : IsTotallyComplex (CyclotomicField n K) := nrRealPlaces_eq_zero_iff.mp h0
    exact hT.isComplex

end

end invariant_function_structure.hecke_characters_and_lseries

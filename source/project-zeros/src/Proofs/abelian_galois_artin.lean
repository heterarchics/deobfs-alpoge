import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.maximal_ideal_galois_existence

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem abelian_galois_artin_existence {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 3 ≤ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (c : HeckeCharacter K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ artin_l_frobenius.has_ramification_above K L p ∧ c.toFun p = ψ (artin_l_frobenius.up_one_order_equiv K L p) := by
  obtain ⟨L, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, index_type_d_lower_bound_one, k_times_index_type_d_bounded_by, hab, ψ, a, ha, -, h⟩ :=
    invariant_function_structure.hecke_characters_and_lseries.covering_map_topology.existence_galois_extension_with_character hn hζ c hc ∅ (by simp)
  exact ⟨L, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, index_type_d_lower_bound_one, k_times_index_type_d_bounded_by, hab, ψ, a, ha, h⟩

end

end invariant_function_structure.hecke_characters_and_lseries

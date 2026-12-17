import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.real_place_character
import Proofs.real_place_galoisie_membership

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem real_embedding_norm_pos (v : {v : InfinitePlace K // v.IsReal}) (boolean_component_weight : v ∈ complex_places_filter K M) (z : M)
    (hz : z ≠ 0) : 0 < embedding_of_isReal v.2 (Algebra.norm K z) := by
  obtain ⟨φ, τ, hφ, hτ⟩ := invariant_function_structure.artin_l_function_frobenius.real_place_extends_to_conj_embedding (L := M) v
  have hτ1 : τ ≠ 1 := (invariant_function_structure.artin_l_frobenius.galois_character_descend.real_place_membership_iff_gal_nontrivial v φ τ hφ hτ).mp boolean_component_weight
  have tau_in_coset : τ * τ = 1 := AlgEquiv.ext fun x => by
    rw [AlgEquiv.mul_apply, ComplexEmbedding.isConj_apply_apply hτ]; rfl
  have hu : ∀ σ : Gal(M/K), φ (σ z) ≠ 0 := fun σ => by simp [hz]
  have hcoe : ((embedding_of_isReal v.2 (Algebra.norm K z) : ℝ) : ℂ) =
      ∏ σ : Gal(M/K), φ (σ z) := by
    rw [embedding_of_isReal_apply, ← hφ, RingHom.comp_apply,
      Algebra.norm_eq_prod_automorphisms, map_prod]
  have hf : ∏ σ : Gal(M/K), (φ (σ z) / (‖φ (σ z)‖ : ℂ)) = 1 := by
    refine Finset.prod_involution (fun σ _ => τ * σ) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
    · intro σ _
      have h0 := hu σ
      simp only [AlgEquiv.mul_apply, hτ.eq]
      generalize φ (σ z) = u at h0 ⊢
      have hn : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [norm_star, div_mul_div_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, div_eq_one_iff_eq (mul_ne_zero hn hn)]
      push_cast
      ring
    · intro σ _ _ h
      exact hτ1 (mul_right_cancel (h.trans (one_mul σ).symm))
    · intro σ _
      rw [← mul_assoc, tau_in_coset, one_mul]
  have H_product_rule : ∏ σ : Gal(M/K), φ (σ z) = ((∏ σ : Gal(M/K), ‖φ (σ z)‖ : ℝ) : ℂ) := by
    have hs : ∀ σ : Gal(M/K), φ (σ z) = φ (σ z) / (‖φ (σ z)‖ : ℂ) * (‖φ (σ z)‖ : ℂ) :=
      fun σ => (div_mul_cancel₀ _
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hu σ)))).symm
    rw [Finset.prod_congr rfl (fun σ _ => hs σ), Finset.prod_mul_distrib, hf, one_mul,
      Complex.ofReal_prod]
  have finrank_eq_3 : embedding_of_isReal v.2 (Algebra.norm K z) = ∏ σ : Gal(M/K), ‖φ (σ z)‖ :=
    Complex.ofReal_injective (hcoe.trans H_product_rule)
  rw [finrank_eq_3]
  exact Finset.prod_pos fun σ _ => norm_pos_iff.mpr (hu σ)

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure

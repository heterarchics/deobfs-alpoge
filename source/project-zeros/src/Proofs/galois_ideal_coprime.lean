import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.galois_frobenius_lift_2
import Proofs.hecke_frobenius_abelian
import Proofs.frobenius_generates_galois

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

theorem galois_ideal_coprime_gauss_sum_condition (hH : Hecke_functional_equation_and_growth) (h₁ : conductor_degree_bound_exists)
    (h₂ : class_count_degree_bound) {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra E L] [IsGalois E L] (ψ : Gal(L/E) →* ℂˣ) (hψ : Function.Injective ψ) {Q : ℕ}
    (hQ : Q.Prime) (card_lower_bound_5 : 2 < Q) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ Q)
    (h_faithful_smul : ∀ g : Gal(L/E), g • ζ = ζ → g = 1) :
    ∃ m₀ : Ideal (𝓞 E), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 E), p.IsMaximal → (m₀ ≤ p ↔ has_ramification_above E L p)) ∧
      ∀ m : Ideal (𝓞 E), m ≠ ⊥ → m ≤ m₀ → m ≤ Ideal.span {(Q : 𝓞 E)} →
        ∀ I : Ideal (𝓞 E), I ≠ ⊥ → IsCoprime I m →
          (L_function_partial_product E L ψ I = 1 ↔ equiv_ideal_relation E L m I ⊤) := by
  have hab : ∀ a b : Gal(L/E), a * b = b * a := fun a b =>
    hψ (by rw [map_mul, map_mul, mul_comm])
  have hc : IsCyclic Gal(L/E) := injective_char_implies_cyclic ψ hψ
  obtain ⟨m₀, hm₀, hsupp, h_co_idx_mapping⟩ := h₁ E L hc
  refine ⟨m₀, hm₀, hsupp, ?_⟩
  intro m hm find_min_le h_m_ne_zero_2
  have hidx : equiv_class_count E L m = Module.finrank E L :=
    le_antisymm (h₂ E L m hm) (h_co_idx_mapping m hm find_min_le)
  have h_max_ideal_bound : ∀ p : Ideal (𝓞 E), p.IsMaximal → has_ramification_above E L p → m ≤ p :=
    fun p hp hr => find_min_le.trans ((hsupp p hp).2 hr)
  have hsurj := frobenius_elements_generate_galois_group h₁ hc m hm
  have cubic_diophantine_bound_for_helper_fn : ∀ v : {v : InfinitePlace E // v.IsReal}, v ∈ complex_places_filter E L := by
    intro v
    obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := L) (k := E) v.1
    simp only [complex_places_filter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, hw, primitive_root_implies_complex_place_artin_l_frobenius card_lower_bound_5 hζ w⟩
  have assoc_prime_loc : ∀ c : 𝓞 E, totally_positive_mod_m E L m c → L_function_partial_product E L ψ (Ideal.span {c}) = 1 := by
    rintro c ⟨hc0, hc1, hcpos⟩
    have mat_vec_eq_delta : c - 1 ∈ Ideal.span {(Q : 𝓞 E)} := h_m_ne_zero_2 hc1
    have hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (c : E) :=
      fun w hw => hcpos ⟨w, hw⟩ (cubic_diophantine_bound_for_helper_fn ⟨w, hw⟩)
    have infimum_related_value := absNorm_congruent_one_mod_Q hc0 mat_vec_eq_delta hpos
    have hcop : IsCoprime (Ideal.span {c}) (Ideal.span {(Q : 𝓞 E)}) := by
      rw [Ideal.isCoprime_iff_add, Ideal.one_eq_top, Ideal.eq_top_iff_one]
      have h1 : (1 : 𝓞 E) = c + -(c - 1) := by ring
      rw [h1]
      exact Submodule.add_mem_sup (Ideal.subset_span rfl) (neg_mem mat_vec_eq_delta)
    have h_deformation : Ideal.span {c} ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨g, hg1, hg2⟩ := frobenius_action_on_root_of_unity ψ hQ hζ.pow_eq_one h_deformation hcop
    have hN : Ideal.absNorm (Ideal.span {c}) % Q = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff (Ideal.absNorm (Ideal.span {c})) 1 Q).1
        (by simpa using infimum_related_value)
      unfold Nat.ModEq at h
      rw [h]
      exact Nat.mod_eq_of_lt (by omega)
    have house_pow_le_pow_house : ζ ^ Ideal.absNorm (Ideal.span {c}) = ζ := by
      calc ζ ^ Ideal.absNorm (Ideal.span {c})
          = ζ ^ (Q * (Ideal.absNorm (Ideal.span {c}) / Q) +
              Ideal.absNorm (Ideal.span {c}) % Q) := by rw [Nat.div_add_mod]
        _ = ζ := by rw [hN, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, pow_one]
    have hg : g = 1 := h_faithful_smul g (hg2.trans house_pow_le_pow_house)
    rw [hg1, hg, map_one, Units.val_one]
  refine hecke_trivial_iff_split_forward ψ hψ hm h_max_ideal_bound hidx hsurj ?_
  intro I hI hIm hrel
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_key_result_3, b_le_approximation, heq⟩ := hrel
  rw [Ideal.mul_top] at heq
  have hsa : Ideal.span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
  have quadratic_form_bound_by_rank : Ideal.span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb.1
  have hnA : Ideal.relNorm (𝓞 E) A ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
  have hnB : Ideal.relNorm (𝓞 E) B ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
  have key := congrArg (L_function_partial_product E L ψ) heq
  rw [artin_l_multiplicative ψ (mul_ne_zero hsa hnA) hI, artin_l_multiplicative ψ hsa hnA,
    artin_l_multiplicative ψ quadratic_form_bound_by_rank hnB, assoc_prime_loc a ha, assoc_prime_loc b hb, hecke_char_trivial_on_coprime_norm hab ψ h_max_ideal_bound hA h_key_result_3,
    hecke_char_trivial_on_coprime_norm hab ψ h_max_ideal_bound hB b_le_approximation] at key
  simpa using key

end

end artin_l_frobenius

end invariant_function_structure

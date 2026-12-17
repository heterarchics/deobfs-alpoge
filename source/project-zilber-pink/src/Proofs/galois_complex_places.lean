import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.artin_l_function_characters
import Proofs.real_place_character
import Proofs.character_sum_group

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [IsGalois K L] in
open scoped Classical in
private lemma galois_filter_cardinality_half (hab : ∀ a b : Gal(L/K), a * b = b * a) (τ : Gal(L/K))
    (hτ : orderOf τ = 2) :
    ((all_characters_finset K L).filter (fun ψ => ψ τ ≠ 1)).card = Nat.card Gal(L/K) / 2 := by
  have hsum := sum_trivial_characters_on_subgroup hab (Subgroup.zpowers τ) 1
  rw [Nat.card_zpowers, hτ] at hsum
  simp only [Subgroup.one_mem, ite_true] at hsum
  have hiff : ∀ ψ : Gal(L/K) →* ℂˣ, (∀ x ∈ Subgroup.zpowers τ, ψ x = 1) ↔ ψ τ = 1 := by
    intro ψ
    rw [Subgroup.forall_mem_zpowers]
    exact ⟨fun h => by simpa using h 1, fun h m => by rw [map_zpow, h, one_zpow]⟩
  have heq : ((all_characters_finset K L).filter (fun ψ => ψ τ = 1)).card = Nat.card Gal(L/K) / 2 := by
    have h2 : ∑ ψ ∈ all_characters_finset K L, (if ψ τ = 1 then (1 : ℂ) else 0) =
        ((Nat.card Gal(L/K) / 2 : ℕ) : ℂ) := by
      rw [← hsum]
      refine Finset.sum_congr rfl (fun ψ _ => ?_)
      by_cases h : ψ τ = 1
      · simp [h, hiff]
      · simp [h, hiff]
    rw [Finset.sum_boole] at h2
    exact_mod_cast h2
  have h_sum_bound_12 : (all_characters_finset K L).card = Nat.card Gal(L/K) := card_characters_eq_card_group hab
  have hsplit : ((all_characters_finset K L).filter (fun ψ => ψ τ = 1)).card +
      ((all_characters_finset K L).filter (fun ψ => ψ τ ≠ 1)).card = (all_characters_finset K L).card := by
    convert Finset.card_filter_add_card_filter_not (s := all_characters_finset K L)
      (fun ψ : Gal(L/K) →* ℂˣ => ψ τ = 1)
  have homogeneous_form_eval_diophantine_approximation_main_2 : 2 ∣ Nat.card Gal(L/K) := hτ ▸ orderOf_dvd_natCard τ
  omega

theorem complex_places_count_formula (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a) :
    ∑ ψ ∈ all_characters_finset K L, (choose_artin_l_function hr ψ).real_infinite_places.card + Nat.card Gal(L/K) * nrComplexPlaces K =
      nrComplexPlaces L := by
  classical
  choose φ τ hφ hτ using fun v : {v : InfinitePlace K // v.IsReal} =>
    real_place_extends_to_conj_embedding (L := L) v
  have hU : ∀ v, τ v = 1 ↔ v.1.IsUnramifiedIn L := by
    intro v
    have hc : (InfinitePlace.mk (φ v)).comap (algebraMap K L) = v.1 := by
      rw [comap_mk, hφ v, mk_embedding]
    rw [← hc, isUnramifiedIn_comap, (hτ v).isUnramified_mk_iff]
  have h_factorization_13 : ∀ v, ((all_characters_finset K L).filter (fun ψ => ψ (τ v) ≠ 1)).card =
      if v.1.IsUnramifiedIn L then 0 else Nat.card Gal(L/K) / 2 := by
    intro v
    split_ifs with h
    · rw [← hU] at h
      simp [h]
    · rw [← hU] at h
      exact galois_filter_cardinality_half hab _ (ComplexEmbedding.orderOf_isConj_two_of_ne_one (hτ v) h)
  have h1 : ∀ ψ, (choose_artin_l_function hr ψ).real_infinite_places = Finset.univ.filter (fun v => ψ (τ v) ≠ 1) := by
    intro ψ
    ext v
    simp [real_place_in_support_iff_char_nontrivial hr ψ v (φ v) (τ v) (hφ v) (hτ v)]
  have hL : ∑ ψ ∈ all_characters_finset K L, (choose_artin_l_function hr ψ).real_infinite_places.card =
      (Finset.univ.filter
        (fun v : {v : InfinitePlace K // v.IsReal} => ¬ v.1.IsUnramifiedIn L)).card *
        (Nat.card Gal(L/K) / 2) := by
    calc ∑ ψ ∈ all_characters_finset K L, (choose_artin_l_function hr ψ).real_infinite_places.card
        = ∑ ψ ∈ all_characters_finset K L, ∑ v, (if ψ (τ v) ≠ 1 then 1 else 0) := by
          refine Finset.sum_congr rfl (fun ψ _ => ?_)
          rw [h1, Finset.card_filter]
      _ = ∑ v : {v : InfinitePlace K // v.IsReal}, ∑ ψ ∈ all_characters_finset K L, (if ψ (τ v) ≠ 1 then 1 else 0) := Finset.sum_comm
      _ = ∑ v : {v : InfinitePlace K // v.IsReal}, (if v.1.IsUnramifiedIn L then 0 else Nat.card Gal(L/K) / 2) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [← Finset.card_filter, h_factorization_13]
      _ = _ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have finrank_eq_3 : ∀ v : InfinitePlace K, ¬ v.IsUnramifiedIn L → v.IsReal := by
    intro v boolean_component_weight
    by_contra hc
    rw [not_isReal_iff_isComplex] at hc
    exact boolean_component_weight (fun w hw => isUnramified_iff.mpr (Or.inr (by rw [hw]; exact hc)))
  have hB : (Finset.univ.filter
        (fun v : {v : InfinitePlace K // v.IsReal} => ¬ v.1.IsUnramifiedIn L)).card =
      (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card := by
    rw [Finset.compl_filter]
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha
      simpa using ha
    · intro a _ b _ h
      exact Subtype.ext h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨⟨b, finrank_eq_3 b hb⟩, by simpa using hb, rfl⟩
  have A_succ2_E1 := card_eq_card_isUnramifiedIn K L
  have lie_adjugation_intertwining := Finset.card_add_card_compl ({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at A_succ2_E1 lie_adjugation_intertwining
  have E2 := card_add_two_mul_card_eq_rank L
  rw [← Module.finrank_mul_finrank ℚ K L, ← card_add_two_mul_card_eq_rank K] at E2
  have bounded_integer_matrix_span : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  rw [← bounded_integer_matrix_span] at A_succ2_E1 E2
  have homogeneous_form_eval_diophantine_approximation_main_2 : (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card = 0 ∨
      2 * (Nat.card Gal(L/K) / 2) = Nat.card Gal(L/K) := by
    rcases Nat.eq_zero_or_pos (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card
      with h | h
    · exact Or.inl h
    · right
      obtain ⟨v, boolean_component_weight⟩ := Finset.card_pos.mp h
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at boolean_component_weight
      exact Nat.two_mul_div_two_of_even (even_card_aut_of_not_isUnramifiedIn boolean_component_weight)
  rw [hL, hB]
  generalize (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card = B at A_succ2_E1 lie_adjugation_intertwining homogeneous_form_eval_diophantine_approximation_main_2 ⊢
  generalize ((Finset.univ.filter (fun v : InfinitePlace K => v.IsUnramifiedIn L))).card = U
    at A_succ2_E1 lie_adjugation_intertwining
  generalize Nat.card Gal(L/K) / 2 = m at A_succ2_E1 homogeneous_form_eval_diophantine_approximation_main_2 ⊢
  generalize Nat.card Gal(L/K) = n at A_succ2_E1 E2 homogeneous_form_eval_diophantine_approximation_main_2 ⊢
  have weight_decomposition_proximity : B * n = 2 * (B * m) := by
    rcases homogeneous_form_eval_diophantine_approximation_main_2 with h | h
    · simp [h]
    · rw [← h]; ring
  zify at A_succ2_E1 E2 lie_adjugation_intertwining weight_decomposition_proximity ⊢
  linear_combination A_succ2_E1 - E2 + (n : ℤ) * lie_adjugation_intertwining - weight_decomposition_proximity

end

end artin_l_function_frobenius
end invariant_function_structure

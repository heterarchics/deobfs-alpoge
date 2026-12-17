import Proofs.sum_type_reindex_injection
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open scoped Classical

theorem finsum_congr_valuation_chart_existence {α : Type} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) (f : α → ℤ) :
    ∑ᶠ (x) (_ : P x), f x = ∑ᶠ (x) (_ : Q x), f x := by
  have : P = Q := funext fun x => propext (h x)
  rw [this]

theorem main_result_6 : valuation_chart_sum_formula_implication := by
  intro G K hCS L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE h_zero_locus_line h_ideal_6
  intro β' a e e' h1 h2
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [smul_zero, map_zero] at h1
    exact zero_ne_one h1
  have hg : ∀ i f, ∃ d, M.v i f = b.1 d := fun i => ((K.valuation_implication L Ω F t hB X b).2 S M.tovaluation_reduction_data_reduced_basis_valuation hM.tocompatible_valuation_axioms i).2.1
  have sc : ∀ i, ∃ d : Ω, M.v i (d • a) = 1 := fun i => by
    obtain ⟨d, -, hd⟩ := hM.tocompatible_valuation_axioms.unique_threshold_index (hg i) ha0
    exact ⟨d, hd⟩
  have hsym : ∀ x (β'' : Σ i, valuation_subring_data_reduced_basis_valuation L (S.indexed_field_family C i)),
      (M.extend_model_from_indexed_family I sp p).Over x β'' ↔ (M.extend_model_from_indexed_family I sp p).Over x (I.H_dominates_image β'') := by
    intro x β''
    constructor
    · rintro (h | h)
      · exact Or.inr (h.trans (I.involution_is_identity β'').symm)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (h.trans (I.involution_is_identity β''))
  have dominates_implies_bound : ∀ β : S.dependent_pair_type, S.H_dominates_image β ∈ S.count_in_N → β ∈ S.count_in_N := fun β hb =>
    (mem_iff_conj_ne S β).2 (fun h3 => ((mem_iff_conj_ne S _).1 hb) (by rw [S.involution_is_identity, h3]))
  rcases h_ideal_6.cases β' with ⟨β, rfl⟩ | ⟨e0, l, rfl⟩
  · by_cases h : β ∈ E
    ·
      let e0 : E := ⟨β, h⟩
      have hk : I.H_dominates_image (S.sum_map_inl_x C β) = S.inject_extended_element C e0 none := I.head e0
      have hs : ∀ x, (M.extend_model_from_indexed_family I sp p).Over x (S.sum_map_inl_x C β) ↔ M.Over x β ∧ (C e0).τ x = none :=
        fun x => (hsym x _).trans (by rw [hk]; exact h_ideal_6.cut e0 none x)
      have hm : (C e0).m (e' • a) = 1 := by
        have h3 : (M.extend_model_from_indexed_family I sp p).v (I.H_dominates_image (S.sum_map_inl_x C β)).1 (e' • a) = 1 := h2
        rw [hk] at h3
        exact h3
      obtain ⟨d, hd⟩ := sc (S.H_dominates_image β).1
      have := hCS L Ω F t hB X b S M hM β (hE β h).1 (c β) (C e0) (h_zero_locus_line e0) none a e' e d hm h1 hd
      have key : I.extend_system.H_dominates_image (S.sum_map_inl_x C β) = S.inject_extended_element C e0 none := hk
      rw [key, finsum_congr_valuation_chart_existence hs]
      split_ifs with hc
      swap
      · exact absurd ((h_ideal_6.nodes.1 β).2 (hE β h).1) hc
      rw [this, if_pos rfl, if_neg (by simp), add_zero, add_comm]
      rfl
    · by_cases h' : S.H_dominates_image β ∈ E
      ·
        let e0 : E := ⟨S.H_dominates_image β, h'⟩
        have hk : I.H_dominates_image (S.sum_map_inl_x C β) = S.inject_extended_element C e0 (some 0) := by
          have t := I.tail e0
          simp only [e0, S.involution_is_identity] at t
          exact t
        have hs : ∀ x, (M.extend_model_from_indexed_family I sp p).Over x (S.sum_map_inl_x C β) ↔ M.Over x (S.H_dominates_image β) ∧ (C e0).τ x = some 0 :=
          fun x => (hsym x _).trans (by rw [hk]; exact h_ideal_6.cut e0 (some 0) x)
        have hm : (C e0).m (e' • a) = 1 := by
          have h3 : (M.extend_model_from_indexed_family I sp p).v (I.H_dominates_image (S.sum_map_inl_x C β)).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        obtain ⟨d, hd⟩ := sc (S.H_dominates_image β).1
        have h_coeff_eq_15 : M.v (S.H_dominates_image (S.H_dominates_image β)).1 (e • a) = 1 := by rw [S.involution_is_identity]; exact h1
        have := hCS L Ω F t hB X b S M hM (S.H_dominates_image β) (hE _ h').1 (c (S.H_dominates_image β)) (C e0) (h_zero_locus_line e0) (some 0) a e' d e
          hm hd h_coeff_eq_15
        have key : I.extend_system.H_dominates_image (S.sum_map_inl_x C β) = S.inject_extended_element C e0 (some 0) := hk
        rw [key, finsum_congr_valuation_chart_existence hs]
        split_ifs with hc
        swap
        · exact absurd ((h_ideal_6.nodes.1 β).2 (dominates_implies_bound β (hE _ h').1)) hc
        rw [this, if_neg (by simp), if_pos rfl, S.involution_is_identity, add_zero, add_comm]
        rfl
      ·
        have hk := I.keep β h h'
        have h2' : M.v (S.H_dominates_image β).1 (e' • a) = 1 := by
          have h3 : (M.extend_model_from_indexed_family I sp p).v (I.H_dominates_image (S.sum_map_inl_x C β)).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        have := hM.slope β a e e' h1 h2'
        have key : I.extend_system.H_dominates_image (S.sum_map_inl_x C β) = S.sum_map_inl_x C (S.H_dominates_image β) := hk
        rw [key, finsum_congr_valuation_chart_existence (h_ideal_6.keep β h h')]
        split_ifs with hc
        · rw [if_pos ((h_ideal_6.nodes.1 β).1 hc)] at this
          exact this
        · rw [if_neg (fun h3 => hc ((h_ideal_6.nodes.1 β).2 h3))] at this
          exact this
  ·
    rw [finsum_congr_valuation_chart_existence (h_ideal_6.cut e0 l)]
    rcases l with _ | l'
    · have hk : I.H_dominates_image (S.inject_extended_element C e0 none) = S.sum_map_inl_x C e0.1 := by rw [← I.head e0, I.involution_is_identity]
      have h2' : M.v e0.1.1 (e' • a) = 1 := by
        have h3 : (M.extend_model_from_indexed_family I sp p).v (I.H_dominates_image (S.inject_extended_element C e0 none)).1 (e' • a) = 1 := h2
        rw [hk] at h3
        exact h3
      obtain ⟨d, hd⟩ := sc (S.H_dominates_image e0.1).1
      have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c             e0.1) (C e0) (h_zero_locus_line e0) none a e e' d h1 h2' hd
      have key : I.extend_system.H_dominates_image (S.inject_extended_element C e0 none) = S.sum_map_inl_x C e0.1 := hk
      rw [key]
      split_ifs with hc
      swap
      · exact absurd ((h_ideal_6.nodes.2 e0 none).2 (Or.inl rfl)) hc
      rw [this, if_pos rfl, if_neg (by simp), add_zero]
      rfl
    · by_cases hl : l' = 0
      · subst hl
        have hk : I.H_dominates_image (S.inject_extended_element C e0 (some 0)) = S.sum_map_inl_x C (S.H_dominates_image e0.1) := by rw [← I.tail e0, I.involution_is_identity]
        have h2' : M.v (S.H_dominates_image e0.1).1 (e' • a) = 1 := by
          have h3 : (M.extend_model_from_indexed_family I sp p).v (I.H_dominates_image (S.inject_extended_element C e0 (some 0))).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        obtain ⟨d, hd⟩ := sc e0.1.1
        have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c e0.1) (C e0) (h_zero_locus_line e0) (some 0) a e d e' h1 hd h2'
        have key : I.extend_system.H_dominates_image (S.inject_extended_element C e0 (some 0)) = S.sum_map_inl_x C (S.H_dominates_image e0.1) := hk
        rw [key]
        split_ifs with hc
        swap
        · exact absurd ((h_ideal_6.nodes.2 e0 (some 0)).2 (Or.inr rfl)) hc
        rw [this, if_neg (by simp), if_pos rfl, add_zero]
        rfl
      · have hnn : S.inject_extended_element C e0 (some l') ∉ I.extend_system.count_in_N := fun hn => by
          rcases (h_ideal_6.nodes.2 e0 (some l')).1 hn with h3 | h3 <;> simp_all
        obtain ⟨d, hd⟩ := sc e0.1.1
        obtain ⟨d', hd'⟩ := sc (S.H_dominates_image e0.1).1
        have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c e0.1) (C e0) (h_zero_locus_line e0) (some l') a e d d' h1 hd hd'
        split_ifs with hc
        · exact absurd hc hnn
        rw [this, if_neg (by simp), if_neg (by simpa using hl)]
        simp only [add_zero]
        rfl

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

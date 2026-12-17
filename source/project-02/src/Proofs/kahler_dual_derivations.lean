import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace dual_derivations_existence_2

theorem leading_coefficient_characterization {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ}
    {D : Fin n → Derivation L K K} {z : Fin n → K} (hD : lattice_pairing_integer_def D z) {w : K} {c : Fin n → K}
    (h : KaehlerDifferential.D L K w = ∑ j, c j • KaehlerDifferential.D L K (z j)) (i : Fin n) :
    D i w = c i := by
  classical
  have := congrArg (D i).liftKaehlerDifferential h
  simpa [Derivation.liftKaehlerDifferential_comp_D, hD.1] using this

theorem existence_of_dual_derivations_dual_derivations_existence_2 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ}
    {s z : Fin n → K} {D : Fin n → Derivation L K K}
    (hD : ∀ a i, D a (s i) = if a = i then 1 else 0)
    (hs : Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (s i)) = ⊤)
    (hz : Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤) :
    ∃ D' : Fin n → Derivation L K K, lattice_pairing_integer_def D' z := by
  classical
  have li : LinearIndependent K (fun i => KaehlerDifferential.D L K (s i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have := congrArg (D a).liftKaehlerDifferential hg
    simpa [Derivation.liftKaehlerDifferential_comp_D, hD] using this
  have hr : Module.finrank K (KaehlerDifferential L K) = n := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk li hs.ge), Fintype.card_fin]
  let fin2_to_int_embedding := basisOfTopLeSpanOfCardEqFinrank (fun i => KaehlerDifferential.D L K (z i)) hz.ge
    (by rw [hr, Fintype.card_fin])
  have hbz : ∀ i, fin2_to_int_embedding i = KaehlerDifferential.D L K (z i) := fun i => by simp [fin2_to_int_embedding]
  refine ⟨fun a => (fin2_to_int_embedding.coord a).compDer (KaehlerDifferential.D L K), fun a i => ?_, fun w => ?_⟩
  · simp [← hbz, Finsupp.single_apply, eq_comm]
  · conv_lhs => rw [← fin2_to_int_embedding.sum_repr (KaehlerDifferential.D L K w)]
    simp [hbz]

def field {L K : Type} [Field L] [Field K] [Algebra L K]
    (N : Submodule K (KaehlerDifferential L K)) : IntermediateField L K where
  carrier := {w | KaehlerDifferential.D L K w ∈ N}
  mul_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz] at *
    exact N.add_mem (N.smul_mem _ hc) (N.smul_mem _ ha)
  one_mem' := by simp
  add_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact N.add_mem ha hc
  zero_mem' := by simp
  algebraMap_mem' r := by simp
  inv_mem' a ha := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · have := (KaehlerDifferential.D L K).leibniz_of_mul_eq_one (inv_mul_cancel₀ h)
      simp only [Set.mem_ofPred_eq] at *
      rw [this]
      exact N.smul_mem _ ha

end dual_derivations_existence_2

theorem dual_derivations_existence_2 : pair_prop_dual := by
  intro hdiff L K _ _ _ _ n z
  refine ⟨fun hz => ?_, fun X b q pred_trace H => ?_⟩
  · obtain ⟨D, hD⟩ := (hdiff L K n).1 z hz.1
    exact dual_derivations_existence_2.existence_of_dual_derivations_dual_derivations_existence_2 hD ((hdiff L K n).2.1 z hz).1 ((hdiff L K n).2.1 z hz).1
  · obtain ⟨s, hs⟩ := pred_trace
    obtain ⟨D, hD⟩ := (hdiff L K n).1 s hs.1
    have hz : Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤ := by
      set N := Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))
      have hloc : ∀ u ∈ X.stalk_image_subring b q, u ∈ dual_derivations_existence_2.field N := fun u hu => by
        obtain ⟨c, -, hdu⟩ := H u hu
        show KaehlerDifferential.D L K u ∈ N
        rw [hdu]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hx : ∀ i, X.x i ∈ dual_derivations_existence_2.field N := fun i => by
        have h1 := hloc _ (element_in_localization_at_prime q (ratio_in_localization X b i))
        have h0 := hloc _ (element_in_localization_at_prime q (ratio_in_localization X b 0))
        have : X.x i / X.x b * (X.x 0 / X.x b)⁻¹ = X.x i := by
          rw [X.x_zero, one_div, inv_inv, div_mul_cancel₀ _ (X.x_ne b)]
        rw [← this]
        exact mul_mem h1 (inv_mem h0)
      have htop : dual_derivations_existence_2.field N = ⊤ := by
        rw [eq_top_iff, ← X.adjoin_eq_top_4, IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact hx i
      rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      have hw : w ∈ dual_derivations_existence_2.field N := htop ▸ IntermediateField.mem_top
      exact hw
    obtain ⟨D', hD'⟩ := dual_derivations_existence_2.existence_of_dual_derivations_dual_derivations_existence_2 hD ((hdiff L K n).2.1 s hs).1 hz
    refine ⟨D', hD', fun p hpq i w hw => ?_⟩
    have local_deriv_bound : ∀ u ∈ X.local_deriv_bound b, D' i u ∈ X.stalk_image_subring b p := fun u hu => by
      obtain ⟨c, hc, hdu⟩ := H u (element_in_localization_at_prime q hu)
      rw [dual_derivations_existence_2.leading_coefficient_characterization hD' hdu i]
      exact localization_antitone_in_prime hpq (hc i)
    obtain ⟨t, ht, h_const_apply⟩ := id hw
    have key : D' i w = (t : K)⁻¹ * (D' i ((t : K) * w) - w * D' i (t : K)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp [not_in_span_implies_nonzero ht]
      ring
    rw [key]
    exact (center_subring p).mul_mem (inverse_outside_prime_in_localization ht)
      ((center_subring p).sub_mem (local_deriv_bound _ h_const_apply) ((center_subring p).mul_mem hw (local_deriv_bound _ t.2)))

end bounded_height_framework.schanuel_main

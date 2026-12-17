module

public import Proofs.wronskian_valuation_extension

@[expose] public section

noncomputable section

namespace bounded_height_framework.distance_completeness

open IsLocalRing

namespace derivation_witness_decomposition

theorem derivation_list_commutes_with_ring_map {A B ι κ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (d : ι → Derivation ℤ A A)
    (δ : ι → Derivation ℤ B B) (hδ : ∀ l a, δ l (φ a) = φ (d l a)) (c : κ → ι) (L : List κ) (h : A) :
    φ (iterated_derivation d (L.map c) h) = iterated_derivation (δ ∘ c) L (φ h) := by
  induction L with
  | nil => simp [iterated_derivation]
  | cons i L ih =>
    simp only [iterated_derivation, List.map_cons, List.foldr_cons, Function.comp_apply] at ih ⊢
    rw [← ih, hδ]

theorem derivation_fin_commutes_with_ring_map {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (φ : A →+* B) (d : Fin n → Derivation ℤ A A)
    (δ : Fin n → Derivation ℤ B B) (hδ : ∀ l a, δ l (φ a) = φ (d l a)) (p : Fin n → A) :
    φ (wronskian_determinant_valuation_wronskian_derivation_main d p) = wronskian_determinant_valuation_wronskian_derivation_main δ fun i => φ (p i) := by
  simp only [wronskian_determinant_valuation_wronskian_derivation_main, RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

def subset_insert_equiv {r n : ℕ} (l : Fin r ↪ Fin n) : Fin r ⊕ {i // i ∉ Set.range l} ≃ Fin n :=
  haveI := Classical.decPred (· ∈ Set.range l)
  (Equiv.sumCongr (Equiv.ofInjective l l.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range l))

@[simp] theorem fin_embedding_sum_equiv_inl {r n : ℕ} (l : Fin r ↪ Fin n) (m : Fin r) : subset_insert_equiv l (Sum.inl m) = l m := by
  simp [subset_insert_equiv]

@[simp] theorem fin_embedding_sum_equiv_inr {r n : ℕ} (l : Fin r ↪ Fin n) (c : {i // i ∉ Set.range l}) :
    subset_insert_equiv l (Sum.inr c) = c.1 := by
  simp [subset_insert_equiv]

theorem witness_function_restriction {B : Type} [CommRing B] {r n : ℕ} (l : Fin r ↪ Fin n) (δ : Fin n → Derivation ℤ B B)
    (u : Fin n → B) (g : Fin r → B) (hu : ∀ m, u (l m) = g m)
    (hw : ∀ i, i ∉ Set.range l → ∀ j, δ j (u i) = if i = j then 1 else 0) : wronskian_determinant_valuation_wronskian_derivation_main δ u = wronskian_determinant_valuation_wronskian_derivation_main (δ ∘ l) g := by
  unfold wronskian_determinant_valuation_wronskian_derivation_main
  rw [← Matrix.det_submatrix_equiv_self (subset_insert_equiv l)]
  have h_claim : (Matrix.of fun i j => δ j (u i)).submatrix (subset_insert_equiv l) (subset_insert_equiv l) =
      Matrix.fromBlocks (Matrix.of fun m m' => (δ ∘ l) m' (g m)) (Matrix.of fun m c => δ c.1 (g m)) 0 1 := by
    ext (s | s) (t | t)
    · simp [hu]
    · simp [hu]
    · have kernel_nonzero : s.1 ≠ l t := fun h => s.2 ⟨t, h.symm⟩
      simp [hw s.1 s.2, kernel_nonzero]
    · simp [hw s.1 s.2, Matrix.one_apply, Subtype.ext_iff]
  rw [h_claim, Matrix.det_fromBlocks_zero₂₁]
  simp

end derivation_witness_decomposition

open derivation_witness_decomposition in
theorem opaque_main_theorem_implication_valuation_wronskian_derivation_main : derivation_witness_decomposition := by
  intro hB hS hC hV hP A K _ _ _ ρ O n d y p h hdom hy hp det_ratio_eq h_main_hyp hN
  obtain ⟨R, _, _, _, _, homogeneous_lift_valuation_coefficient_matrix_encoding, aeval_homogeneous_scaling_span_integrality_transcendence, hmax, r, z, hz, h_final_property⟩ := hN
  let B := AdicCompletion (maximalIdeal R) R
  let _ : Algebra ℤ B := Ring.toIntAlgebra B
  let φ : A →+* B := algebraMap A B
  have hφ : ∀ a, φ a = algebraMap R B (algebraMap A R a) := fun a => IsScalarTower.algebraMap_apply A R B a
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → Derivation ℤ B B, ∀ l a, δ l (φ a) = φ (d l a) := by
    choose extended_derivation_iterated_derivations_taylor_expansion h_iterated_derivations using fun l => hS A R (d l)
    choose ab_det_eval h_coefficient_2 using fun l => hC R (maximalIdeal R) (extended_derivation_iterated_derivations_taylor_expansion l)
    exact ⟨ab_det_eval, fun l a => by rw [hφ, hφ, ← h_iterated_derivations]; exact h_coefficient_2 l _⟩
  have : Module.Flat A B := Module.Flat.trans A R B
  have : IsLocalHom φ := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have h1 : algebraMap A R a ∈ maximalIdeal R :=
      hmax ▸ Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 hna)
    rw [hφ] at ha
    exact (IsLocalRing.mem_maximalIdeal _).1 h1 (isUnit_of_map_unit _ _ ha)
  obtain ⟨F, _, O', ι, ρ', hcomm, comm_condition, hcomap⟩ := hV A B K ρ O hdom
  have h_one_le_rho : ∀ a, ρ' (φ a) = ι (ρ a) := fun a => RingHom.congr_fun hcomm a
  have h_deformation : Ideal.span (Set.range fun i => φ (p i)) = maximalIdeal B := by
    have h_abs_m_bound : Ideal.map φ (maximalIdeal A) = maximalIdeal B := by
      rw [AdicCompletion.maximalIdeal_eq_map, ← congrArg (Ideal.map (algebraMap R B)) hmax, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq]
    rw [← h_abs_m_bound, ← hp, Ideal.map_span, ← Set.range_comp]
    rfl
  have hunit : IsUnit (wronskian_determinant_valuation_wronskian_derivation_main δ fun i => φ (p i)) := by
    have := det_ratio_eq.map φ
    rwa [derivation_fin_commutes_with_ring_map φ d δ hδ] at this
  obtain ⟨l, hl⟩ := hP B n r δ (fun i => φ (p i)) z h_deformation hunit hz
  let v := O'.valuation.comap ρ'
  have associated_prod_x : Associated (φ h) (∏ i, z i) := by rw [hφ]; exact h_final_property
  have hv1 : ∀ a, v a ≤ 1 := fun a => (O'.valuation_le_one_iff _).2 (comm_condition.1 a)
  have hz' : ∀ i, v (z i) ≠ 0 ∧ v (z i) < 1 := by
    intro i
    refine ⟨?_, comm_condition.2 (z i) (hz.1 i)⟩
    obtain ⟨w, hw⟩ := associated_prod_x
    have H_product_rule : ρ' (∏ i, z i) ≠ 0 := by
      rw [← hw, map_mul, h_one_le_rho]
      exact mul_ne_zero ((map_ne_zero ι).2 h_main_hyp) ((w.isUnit.map ρ').ne_zero)
    rw [map_prod, Finset.prod_ne_zero_iff] at H_product_rule
    exact (Valuation.ne_zero_iff O'.valuation).2 (H_product_rule i (Finset.mem_univ i))
  obtain ⟨AuxiliaryDataStructure, hlen, kernel_nonzero, hineq⟩ := hB B O'.ValueGroup v r (δ ∘ l) z (φ h) hv1 hz' hl associated_prod_x
  let u : Fin n → A := fun i => Sum.elim (fun m => iterated_derivation d ((AuxiliaryDataStructure m).map l) h) (fun c => y c.1)
    ((subset_insert_equiv l).symm i)
  have hul : ∀ m, u (l m) = iterated_derivation d ((AuxiliaryDataStructure m).map l) h := by
    intro m
    simp only [u, ← fin_embedding_sum_equiv_inl l m, Equiv.symm_apply_apply, Sum.elim_inl]
  have huc : ∀ c : {i // i ∉ Set.range l}, u c.1 = y c.1 := by
    intro c
    simp only [u, ← fin_embedding_sum_equiv_inr l c, Equiv.symm_apply_apply, Sum.elim_inr]
  have left_kernel_of_one_minus_eps : φ (wronskian_determinant_valuation_wronskian_derivation_main d u) = wronskian_determinant_valuation_wronskian_derivation_main (δ ∘ l) fun m => iterated_derivation (δ ∘ l) (AuxiliaryDataStructure m) (φ h) := by
    rw [derivation_fin_commutes_with_ring_map φ d δ hδ]
    refine witness_function_restriction l δ _ _ (fun m => by rw [hul, derivation_list_commutes_with_ring_map φ d δ hδ]) ?_
    intro i hi j
    rw [show i = (⟨i, hi⟩ : {i // i ∉ Set.range l}).1 from rfl, huc, hδ, hy]
    split_ifs <;> simp
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_embedding l
  refine ⟨u, fun i => ?_, fun h0 => kernel_nonzero ?_, ?_⟩
  · rcases hs : (subset_insert_equiv l).symm i with m | c
    · exact Or.inr ⟨(AuxiliaryDataStructure m).map l, by simpa using (hlen m).trans_le hrn, by simp [u, hs]⟩
    · exact Or.inl ⟨c.1, by simp [u, hs]⟩
  · change O'.valuation (ρ' _) = 0
    rw [← left_kernel_of_one_minus_eps, h_one_le_rho, h0, map_zero, map_zero]
  · have hequiv : (O'.valuation.comap ι).IsEquiv O.valuation :=
      Valuation.isEquiv_of_val_le_one fun x => by
        rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
          ValuationSubring.valuation_le_one_iff, ← hcomap, ValuationSubring.mem_comap]
    rw [← map_prod O.valuation, ← map_prod ρ, ← map_mul O.valuation, ← map_mul ρ]
    refine (hequiv _ _).1 ?_
    simp only [Valuation.comap_apply, map_mul, ← h_one_le_rho, left_kernel_of_one_minus_eps]
    change v (φ (∏ i, u i)) ≤ v (φ h) * v (wronskian_determinant_valuation_wronskian_derivation_main (δ ∘ l) fun m => iterated_derivation (δ ∘ l) (AuxiliaryDataStructure m) (φ h))
    rw [map_prod, map_prod, ← (subset_insert_equiv l).prod_comp, Fintype.prod_sum_type]
    simp only [fin_embedding_sum_equiv_inl, fin_embedding_sum_equiv_inr, hul, huc, derivation_list_commutes_with_ring_map φ d δ hδ]
    calc _ ≤ ∏ m, v (iterated_derivation (δ ∘ l) (AuxiliaryDataStructure m) (φ h)) :=
          mul_le_of_le_one_right' (Finset.prod_le_one fun c _ => hv1 _)
      _ ≤ _ := hineq

end bounded_height_framework.distance_completeness

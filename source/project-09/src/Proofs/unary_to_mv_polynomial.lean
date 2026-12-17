import Proofs.schanuel_height_framework

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial V.extended_scheme_height_properties V.algebraic_independence_bounding

namespace computable_witness_evaluation

lemma ring_hom_commutes_with_poly_eval_alt {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : signed_nat_list) :
    φ (p.val x) = p.val (φ ∘ x) := by
  simp only [signed_nat_list.val, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  obtain ⟨b, l⟩ := m
  cases b <;> simp [map_list_prod, List.map_map]

lemma range_eq_ite {R : Type} [Zero R] (n : ℕ) (y : ℕ → R) (j : ℕ) :
    indicator_fin2 (List.range n) y j = if j < n then y j else 0 := by
  by_cases h : j < n <;> simp [indicator_fin2, List.getD_eq_getElem?_getD, h]

lemma list_eq_ite {R : Type} [Zero R] (T : List ℕ) (y : ℕ → R) (j : ℕ) :
    indicator_fin2 T y j = if h : j < T.length then y (T.get ⟨j, h⟩) else 0 := by
  by_cases h : j < T.length <;> simp [indicator_fin2, List.getD_eq_getElem?_getD, h]

def mv_poly_from_unary (N : ℕ) (U : signed_nat_list) : MvPolynomial (Fin N) ℤ := U.val fun j => if h : j < N then X ⟨j, h⟩ else 0

def ev (N : ℕ) (U : signed_nat_list) (η : ℕ → ℂ) : ℂ := U.val (indicator_fin2 (List.range N) η)

lemma aeval_mv_poly_from_unary {R : Type} [CommRing R] (n : ℕ) (w : Fin n → R) (U : signed_nat_list) :
    aeval w (mv_poly_from_unary n U) = U.val fun j => if h : j < n then w ⟨j, h⟩ else 0 := by
  have := ring_hom_commutes_with_poly_eval_alt (aeval w).toRingHom (fun j => if h : j < n then (X ⟨j, h⟩ : MvPolynomial (Fin n) ℤ) else 0) U
  refine this.trans (congrArg (fun y => signed_nat_list.val y U) (funext fun j => ?_))
  by_cases h : j < n <;> simp [h]

lemma rename_mv_poly_from_unary (n : ℕ) (U : signed_nat_list) :
    rename Fin.val (mv_poly_from_unary n U) = U.val (indicator_fin2 (List.range n) (X : ℕ → MvPolynomial ℕ ℤ)) := by
  have := ring_hom_commutes_with_poly_eval_alt (rename (R := ℤ) (Fin.val : Fin n → ℕ)).toRingHom
    (fun j => if h : j < n then (X ⟨j, h⟩ : MvPolynomial (Fin n) ℤ) else 0) U
  refine this.trans (congrArg (fun y => signed_nat_list.val y U) (funext fun j => ?_))
  by_cases h : j < n <;> simp [h, range_eq_ite]

lemma ev_eq_aeval (N : ℕ) (U : signed_nat_list) (η : ℕ → ℂ) : ev N U η = aeval (fun i : Fin N => η i) (mv_poly_from_unary N U) := by
  rw [aeval_mv_poly_from_unary]
  unfold ev
  congr 1
  funext j
  by_cases h : j < N <;> simp [h, range_eq_ite]

lemma ev_vanishes_under_agreement {N : ℕ} {η x : ℕ → ℂ} (h : equiv_structure N η x) (U : signed_nat_list) (hU : ev N U η = 0) : ev N U x = 0 := by
  rw [ev_eq_aeval] at hU ⊢; exact h _ hU

lemma agreement_transitive {N : ℕ} {a b c : ℕ → ℂ} (h₁ : equiv_structure N a b) (h₂ : equiv_structure N b c) : equiv_structure N a c :=
  fun f hf => h₂ f (h₁ f hf)

lemma ring_hom_commutes_with_aeval_witt_vector_pair_constructions (σ : ℂ →+* ℂ) {N : ℕ} (w : Fin N → ℂ) (f : MvPolynomial (Fin N) ℤ) :
    σ (aeval w f) = aeval (σ ∘ w) f := by
  induction f using MvPolynomial.induction_on <;> simp_all

lemma sigma_maps_eta_to_x {N : ℕ} {η x : ℕ → ℂ} (σ : ℂ →+* ℂ) (h : ∀ i < N, σ (η i) = x i) : equiv_structure N x η := by
  intro f hf
  have h' : (σ ∘ fun i : Fin N => η i) = fun i : Fin N => x i := funext fun i => h i i.2
  rw [← h', ← ring_hom_commutes_with_aeval_witt_vector_pair_constructions] at hf
  exact σ.injective (hf.trans (map_zero σ).symm)

lemma eval_congr_of_eta_eq {T : List ℕ} {N : ℕ} (hT : ∀ i ∈ T, i < N) {η η' : ℕ → ℂ} (h : ∀ i < N, η i = η' i) :
    indicator_fin2 T η = indicator_fin2 T η' := by
  funext l; unfold indicator_fin2; congr 1; exact List.map_congr_left fun i hi => h i (hT i hi)

lemma mk_respects_equality (c : certificate_type) {N : ℕ} {T : List ℕ} (hT : ∀ i ∈ T, i < N) {η η' : ℕ → ℂ}
    (h : ∀ i < N, η i = η' i) (boolean_component_weight : c.good_hypotheses N T η) : c.good_hypotheses N T η' := by
  have h1 := eval_congr_of_eta_eq hT h
  have h2 := eval_congr_of_eta_eq (T := List.range N) (fun i hi => List.mem_range.1 hi) h
  have hc : c.mv_polynomial_var_image N T η = c.mv_polynomial_var_image N T η' := by funext j; unfold certificate_type.mv_polynomial_var_image; rw [h1, h2]
  have hs : c.ratio_mod_p N T η = c.ratio_mod_p N T η' := by funext l j; unfold certificate_type.ratio_mod_p; rw [hc, h1]
  have hf : c.submodule_x N T η = c.submodule_x N T η' := by funext i; unfold certificate_type.submodule_x; rw [hc]
  have hm : c.reindexed_matrix_det N T η = c.reindexed_matrix_det N T η' := by funext b I; unfold certificate_type.reindexed_matrix_det; rw [hs, hc]
  unfold certificate_type.good_hypotheses at boolean_component_weight ⊢
  rw [h1, hc, hf, hm] at boolean_component_weight
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := boolean_component_weight
  exact ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, fun i hi => by rw [← h i hi]; exact ackermann_bound_by_A i hi, iterate_ack_four_le_ack_six, a7⟩

lemma predicate_transfer_via_ring_hom (hD : arithmetically_definable_relation_axioms) (hV : conjunction_two_universal_props) (c : certificate_type) {N : ℕ} {T : List ℕ}
    (hT : ∀ i ∈ T, i < N) {η x : ℕ → ℂ} (σ : ℂ →+* ℂ) (h : ∀ i < N, σ (η i) = x i) (boolean_component_weight : c.good_hypotheses N T η) :
    c.good_hypotheses N T x :=
  mk_respects_equality c hT h (hD.map hV.1.1 ((N, T), c) η σ boolean_component_weight)

lemma nonvanishing_implies_root_bound (hC : computable_polynomial_axioms) (hB : polynomial_l1_norm_height) {s : ℕ} {T : List ℕ} {x : ℕ → ℂ} (D : signed_nat_list)
    (hs : size D ≤ s) (h0 : D.val (indicator_fin2 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0)
    (hz : D.val (indicator_fin2 T x) = 0) : indexed_height_bound s T x := by
  refine ⟨mv_poly_from_unary T.length D, fun hp => h0 ?_, (hB _ Unit _ _ _ 0).1 hs (hC.bounded D _ fun i => ?_), ?_⟩
  · rw [← rename_mv_poly_from_unary, hp, map_zero]
  · by_cases h : i < T.length
    · exact Or.inr ⟨⟨i, h⟩, by simp [h]⟩
    · exact Or.inl (by simp [h])
  · rw [aeval_mv_poly_from_unary]
    refine (congrArg (fun y => signed_nat_list.val y D) (funext fun j => ?_)).trans hz
    rw [list_eq_ite]

lemma list_choice_surjection {α β : Type} (S : List α) (p : α → β → Prop) (h : ∀ a ∈ S, ∃ b, p a b) :
    ∃ B : List β, (∀ b ∈ B, ∃ a ∈ S, p a b) ∧ ∀ a ∈ S, ∃ b ∈ B, p a b := by
  induction S with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a S ih =>
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨B, h1, h2⟩ := ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: B, fun b' hb' => ?_, fun a' ha' => ?_⟩
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨a, List.mem_cons_self .., hb⟩
      · obtain ⟨a', ha', h'⟩ := h1 b' hb'
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩
    · rcases List.mem_cons.1 ha' with rfl | ha'
      · exact ⟨b, List.mem_cons_self .., hb⟩
      · obtain ⟨b', hb', h'⟩ := h2 a' ha'
        exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

end computable_witness_evaluation

end bounded_height_framework.computable_polynomial_axioms_and_schanuel

import Proofs.unary_to_mv_polynomial

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial V.extended_scheme_height_properties V.algebraic_independence_bounding Computable

namespace computable_witness_evaluation

abbrev search_state_type : Type := ((ℕ × List signed_nat_list) × List ℕ × List signed_nat_list) × ℕ

abbrev witness_data_type_computable_witness_evaluation : Type := List certificate_type × List (List signed_nat_list) × signed_nat_list

def positive_condition (N : ℕ) (T : List ℕ) (Q : List signed_nat_list) (cs : List certificate_type) (ad_invariant_set : List (List signed_nat_list)) (η : ℕ → ℂ) :
    Prop :=
  covers_indices_or_vanishes N T Q η ∧ (∀ L ∈ ad_invariant_set, ∃ U ∈ L, ¬ ev N U η = 0) ∧ ∀ c ∈ cs, ¬ c.good_hypotheses N T η

def negative_condition (N : ℕ) (E : List signed_nat_list) (T : List ℕ) (Q : List signed_nat_list) (ad_invariant_set : List (List signed_nat_list)) (x : ℕ → ℂ) : Prop :=
  satisfiable_by_interleave E x ∧ covers_indices_or_vanishes N T Q x ∧ ∃ L ∈ ad_invariant_set, ∀ U ∈ L, ev N U x = 0

def weight_partition (σ : List ℕ × certificate_type → ℕ) (y : search_state_type × witness_data_type_computable_witness_evaluation) : Prop :=
  (∀ c ∈ y.2.1, σ (y.1.1.2.1, c) ≤ y.1.2) ∧ size y.2.2.2 ≤ y.1.2 ∧
  ¬ y.2.2.2.val (indicator_fin2 (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) = 0 ∧
  (∀ η, positive_condition y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2.1 y.2.2.1 η → ¬ good_hypothesis y.1.1.2.1 η) ∧
  ∀ x, ¬ (negative_condition y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2 y.2.2.1 x ∧ ¬ y.2.2.2.val (indicator_fin2 y.1.1.2.1 x) = 0)


instance primcodable : Primcodable certificate_type := inferInstance

instance witness_data_type_primcodable : Primcodable witness_data_type_computable_witness_evaluation := inferInstance

instance primcodable_instance_for_product : Primcodable (search_state_type × witness_data_type_computable_witness_evaluation) := inferInstance

variable {α : Type} [Primcodable α]

lemma computable_evaluation_of_computable_sequence (hT : recursion_scheme_axioms) {n : α → ℕ} {U : α → signed_nat_list} (hn : Computable n) (hU : Computable U) :
    binary_tree fun a x => ev (n a) (U a) x :=
  hT.val (c := U) (φ := fun (p : α × ℕ) x => indicator_fin2 (List.range (n p.1)) (fun i => x i) p.2) hU
    (hT.pick (T := fun a => List.range (n a)) (ψ := fun (p : α × ℕ) x => x p.2)
      (Primrec.list_range.to_comp.comp hn) (hT.var (f := fun p : α × ℕ => p.2) snd))

lemma primrec_list_nth_is (hT : recursion_scheme_axioms) {T : α → List ℕ} {U : α → signed_nat_list} (hT' : Computable T) (hU : Computable U) :
    binary_tree fun a x => (U a).val (indicator_fin2 (T a) x) :=
  hT.val (c := U) (φ := fun (p : α × ℕ) x => indicator_fin2 (T p.1) (fun i => x i) p.2) hU
    (hT.pick (T := T) (ψ := fun (p : α × ℕ) x => x p.2) hT' (hT.var (f := fun p : α × ℕ => p.2) snd))

lemma computable_zero_set_of_computable_function (hT : recursion_scheme_axioms) {φ : α → (ℕ → ℂ) → ℂ} (h : binary_tree φ) :
    bi_arithmetically_definable fun a x => φ a x = 0 := by
  simpa using hT.eq h (hT.int (f := fun _ : α => (0 : ℤ)) (const 0))

lemma computable_function_from_domain_and_valuation (hD : arithmetically_definable_relation_axioms) (hV : conjunction_two_universal_props) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (y : search_state_type × witness_data_type_computable_witness_evaluation) η => covers_indices_or_vanishes y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 η :=
  hD.comp hV.2.1 (f := fun y : search_state_type × witness_data_type_computable_witness_evaluation => ((y.1.1.1.1, y.1.1.2.1), y.1.1.2.2))
    (v := fun p : (search_state_type × witness_data_type_computable_witness_evaluation) × ℕ => p.2)
    (((fst.comp (fst.comp (fst.comp fst))).pair (fst.comp (snd.comp (fst.comp fst)))).pair
      (snd.comp (snd.comp (fst.comp fst)))) snd

lemma computable_function_with_extra_parameters (hD : arithmetically_definable_relation_axioms) (hT : recursion_scheme_axioms) (hV : conjunction_two_universal_props) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (y : search_state_type × witness_data_type_computable_witness_evaluation) η => positive_condition y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2.1 y.2.2.1 η := by
  have hN : Computable fun y : search_state_type × witness_data_type_computable_witness_evaluation => y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have h_indep_family : Computable fun y : search_state_type × witness_data_type_computable_witness_evaluation => y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hU : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (y : search_state_type × witness_data_type_computable_witness_evaluation) η => ∀ L ∈ y.2.2.1, ∃ U ∈ L, ¬ ev y.1.1.1.1 U η = 0 :=
    hD.all (l := fun y : search_state_type × witness_data_type_computable_witness_evaluation => y.2.2.1) (hD.any (l := fun p : (search_state_type × witness_data_type_computable_witness_evaluation) × List signed_nat_list => p.2)
      (computable_zero_set_of_computable_function hT (computable_evaluation_of_computable_sequence hT (n := fun q : ((search_state_type × witness_data_type_computable_witness_evaluation) × List signed_nat_list) × signed_nat_list => q.1.1.1.1.1.1)
        (U := fun q => q.2) (hN.comp (fst.comp fst)) snd)).2 snd) (fst.comp (snd.comp snd))
  have hc : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (y : search_state_type × witness_data_type_computable_witness_evaluation) η => ∀ c ∈ y.2.1, ¬ c.good_hypotheses y.1.1.1.1 y.1.1.2.1 η :=
    hD.all (l := fun y : search_state_type × witness_data_type_computable_witness_evaluation => y.2.1) (hD.comp hV.1.2
      (f := fun p : (search_state_type × witness_data_type_computable_witness_evaluation) × certificate_type => ((p.1.1.1.1.1, p.1.1.1.2.1), p.2))
      (v := fun p : ((search_state_type × witness_data_type_computable_witness_evaluation) × certificate_type) × ℕ => p.2) (((hN.comp fst).pair (h_indep_family.comp fst)).pair snd) snd)
      (fst.comp snd)
  exact hD.and (computable_function_from_domain_and_valuation hD hV) (hD.and hU hc)

lemma computable_function_with_real_argument (hD : arithmetically_definable_relation_axioms) (hT : recursion_scheme_axioms) (hV : conjunction_two_universal_props) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (y : search_state_type × witness_data_type_computable_witness_evaluation) x => negative_condition y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2 y.2.2.1 x := by
  have hN : Computable fun y : search_state_type × witness_data_type_computable_witness_evaluation => y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hS : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (y : search_state_type × witness_data_type_computable_witness_evaluation) x => satisfiable_by_interleave y.1.1.1.2 x :=
    ⟨fun y => y.1.1.1.2, snd.comp (fst.comp (fst.comp fst)), fun _ _ => Iff.rfl⟩
  have hU : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (y : search_state_type × witness_data_type_computable_witness_evaluation) x => ∃ L ∈ y.2.2.1, ∀ U ∈ L, ev y.1.1.1.1 U x = 0 :=
    hD.any (l := fun y : search_state_type × witness_data_type_computable_witness_evaluation => y.2.2.1) (hD.all (l := fun p : (search_state_type × witness_data_type_computable_witness_evaluation) × List signed_nat_list => p.2)
      (computable_zero_set_of_computable_function hT (computable_evaluation_of_computable_sequence hT (n := fun q : ((search_state_type × witness_data_type_computable_witness_evaluation) × List signed_nat_list) × signed_nat_list => q.1.1.1.1.1.1)
        (U := fun q => q.2) (hN.comp (fst.comp fst)) snd)).1 snd) (fst.comp (snd.comp snd))
  exact hD.and hS (hD.and (computable_function_from_domain_and_valuation hD hV) hU)

lemma repred_existential_with_computable_witness (hC : eval_ring_homomorphism_properties) (h_finrank_bound_2 : computable_polynomial_axioms) (hD : arithmetically_definable_relation_axioms) (hT : recursion_scheme_axioms) (hE : computable_relation_axioms)
    (he_exists : computable_repred_separation) (hV : conjunction_two_universal_props) {σ : List ℕ × certificate_type → ℕ} (hσ : Computable σ) :
    REPred fun z : search_state_type => ∃ w : witness_data_type_computable_witness_evaluation, weight_partition σ (z, w) := by
  have h_indep_family : Computable fun y : search_state_type × witness_data_type_computable_witness_evaluation => y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hs : Computable fun y : search_state_type × witness_data_type_computable_witness_evaluation => y.1.2 := snd.comp fst
  have hdc_2 : Computable fun y : search_state_type × witness_data_type_computable_witness_evaluation => y.2.2.2 := snd.comp (snd.comp snd)
  obtain ⟨_, hle⟩ := Primrec.nat_le
  obtain ⟨_, hlt⟩ := Primrec.nat_lt
  have h1 : REPred fun y : search_state_type × witness_data_type_computable_witness_evaluation => ∀ c ∈ y.2.1, σ (y.1.1.2.1, c) ≤ y.1.2 :=
    hE.all (l := fun y : search_state_type × witness_data_type_computable_witness_evaluation => y.2.1)
      (P := fun p : (search_state_type × witness_data_type_computable_witness_evaluation) × certificate_type => σ (p.1.1.1.2.1, p.2) ≤ p.1.1.2) (ComputablePred.to_re ⟨inferInstance,
      (hle.to_comp.comp ((hσ.comp ((h_indep_family.comp fst).pair snd)).pair (hs.comp fst))).of_eq
        fun _ => decide_eq_decide.2 Iff.rfl⟩) (fst.comp snd)
  have h2 : REPred fun y : search_state_type × witness_data_type_computable_witness_evaluation => size y.2.2.2 ≤ y.1.2 :=
    ComputablePred.to_re (p := fun y : search_state_type × witness_data_type_computable_witness_evaluation => size y.2.2.2 ≤ y.1.2) ⟨inferInstance, (hle.to_comp.comp ((h_finrank_bound_2.size.comp hdc_2).pair hs)).of_eq
      fun _ => decide_eq_decide.2 Iff.rfl⟩
  have h_closure_prop : computable_function_closure_2 fun y : search_state_type × witness_data_type_computable_witness_evaluation =>
      y.2.2.2.val (indicator_fin2 (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) := by
    have hlt' : ComputablePred fun p : (search_state_type × witness_data_type_computable_witness_evaluation) × ℕ => p.2 < p.1.1.1.2.1.length :=
      ⟨inferInstance, (hlt.to_comp.comp (snd.pair (list_length.comp (h_indep_family.comp fst)))).of_eq
        fun _ => decide_eq_decide.2 Iff.rfl⟩
    obtain ⟨c, hc, h_s_c_ne_zero⟩ := h_finrank_bound_2.subst (p := fun y : search_state_type × witness_data_type_computable_witness_evaluation => y.2.2.2.val X) ⟨fun y => y.2.2.2, hdc_2, fun _ => rfl⟩
      (h_finrank_bound_2.ite hlt' (h_finrank_bound_2.var (f := fun p : (search_state_type × witness_data_type_computable_witness_evaluation) × ℕ => p.2) snd) (h_finrank_bound_2.int (f := fun _ => (0 : ℤ)) (const 0)))
    refine ⟨c, hc, fun y => (h_s_c_ne_zero y).trans ?_⟩
    have key := (hC y.2.2.2 []).2.2.2.2.2.1 (MvPolynomial ℕ ℤ) (indicator_fin2 (List.range y.1.1.2.1.length) X)
    dsimp only
    rw [key]
    congr 2
    funext i
    rw [range_eq_ite]
    simp
  have h3 : REPred fun y : search_state_type × witness_data_type_computable_witness_evaluation =>
      ¬ y.2.2.2.val (indicator_fin2 (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
    ComputablePred.to_re (h_finrank_bound_2.isZero h_closure_prop).not
  have h4 := (he_exists _ _ (computable_function_with_extra_parameters hD hT hV)).2 _ h_indep_family
  have h5 := (he_exists _ _ (hD.and (computable_function_with_real_argument hD hT hV) (computable_zero_set_of_computable_function hT (primrec_list_nth_is hT h_indep_family hdc_2)).2)).1
  exact hE.ex (hE.and h1 (hE.and h2 (hE.and h3 (hE.and h4 h5))))

end computable_witness_evaluation

end bounded_height_framework.computable_polynomial_axioms_and_schanuel

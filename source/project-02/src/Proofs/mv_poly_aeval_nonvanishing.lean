import Proofs.polynomial_eval_computability

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

namespace denominator_clearing_and_aeval

open MvPolynomial V.extended_scheme_height_properties

theorem aeval_mvpolynomial_eval_commutes {σ : Type} (y : ℕ → MvPolynomial σ ℤ) (p : signed_nat_list) :
    p.val y = aeval y (p.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  simp [signed_nat_list.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem list_getD_mem {β : Type} {l : List β} {i : ℕ} (d : β) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem repred_nonvanishing_polynomial (hC : eval_ring_homomorphism_properties) (orbit_separation : computable_polynomial_axioms) (h_etale_field : computable_relation_axioms) {α : Type} [Primcodable α]
    {E : α → List signed_nat_list} (hE : Computable E) :
    REPred fun a => ∀ z : ℕ → ℂ, ∃ c ∈ E a, c.val z ≠ 0 := by
  have hP : ComputablePred fun b : α × (ℕ × List signed_nat_list) =>
      ∑ i ∈ Finset.range (E b.1).length, (b.2.2.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) *
        ((E b.1).getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) = ((b.2.1 + 1 : ℕ) : MvPolynomial ℕ ℤ) := by
    refine (orbit_separation.isZero (orbit_separation.sub (orbit_separation.sum (Computable.list_length.comp (hE.comp .fst))
      (orbit_separation.mul
        (p := fun q : (α × (ℕ × List signed_nat_list)) × ℕ => (q.1.2.2.getD q.2 []).val (X : ℕ → MvPolynomial ℕ ℤ))
        (q := fun q : (α × (ℕ × List signed_nat_list)) × ℕ => ((E q.1.1).getD q.2 []).val (X : ℕ → MvPolynomial ℕ ℤ))
        ⟨fun q => q.1.2.2.getD q.2 [], (Primrec.list_getD []).to_comp.comp
          (Computable.snd.comp (Computable.snd.comp .fst)) .snd, fun _ => rfl⟩
        ⟨fun q => (E q.1.1).getD q.2 [], (Primrec.list_getD []).to_comp.comp
          (hE.comp (Computable.fst.comp .fst)) .snd, fun _ => rfl⟩))
      (orbit_separation.sum (n := fun b : α × (ℕ × List signed_nat_list) => b.2.1 + 1)
        (Computable.succ.comp (Computable.fst.comp .snd))
        (orbit_separation.int (f := fun _ : (α × (ℕ × List signed_nat_list)) × ℕ => (1 : ℤ)) (Computable.const 1))))).of_eq
      fun b => ?_
    simp [sub_eq_zero]
  refine (h_etale_field.ex hP.to_re).of_eq fun a => ?_
  constructor
  · rintro ⟨⟨e, G⟩, hb⟩ z
    by_contra hz
    simp only [not_exists, not_and, ne_eq, not_not] at hz
    have h0 := congrArg (aeval z) hb
    simp only [map_sum, map_mul, map_natCast] at h0
    have hs : ∑ i ∈ Finset.range (E a).length, aeval z ((G.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ)) *
        aeval z (((E a).getD i []).val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [← eval_as_aeval_transcendental_element_existence z ((E a).getD i []), hz _ (list_getD_mem _ (Finset.mem_range.1 hi)), mul_zero]
    rw [hs] at h0
    exact Nat.cast_add_one_ne_zero e (by push_cast at h0; exact h0.symm)
  · intro hz
    have hF : ∀ z : ℕ → ℂ, ∃ i : Fin (E a).length,
        aeval z (((E a)[i]).val (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0 := by
      intro z
      obtain ⟨c, hc, kernel_nonzero⟩ := hz z
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact ⟨⟨i, hi⟩, by rwa [← eval_as_aeval_transcendental_element_existence]⟩
    obtain ⟨d, hd, g, hg⟩ := integer_polynomial_combination_equals_denominator _ hF
    choose r hr using fun i => (hC [] []).2.2.2.2.2.2 (g i)
    refine ⟨(d - 1, List.ofFn r), ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hd, Finset.sum_range, ← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, (hr i).1,
      List.getD_eq_getElem _ _ i.isLt]
    rfl

theorem nonvanishing_under_substitution_denominator_clearing_and_aeval (T : List ℕ) (D : signed_nat_list) (x : ℕ → ℂ) (hg : good_hypothesis T x)
    (hD : D.val (indicator_one (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0) : D.val (indicator_one T x) ≠ 0 := by
  let g : ℕ → MvPolynomial (Fin T.length) ℤ := fun l => if h : l < T.length then X ⟨l, h⟩ else 0
  let Q := aeval g (D.val (X : ℕ → MvPolynomial ℕ ℤ))
  have hQ : rename Fin.val Q = D.val (indicator_one (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) := by
    rw [aeval_mvpolynomial_eval_commutes (indicator_one (List.range T.length) X)]
    change ((rename Fin.val).comp (aeval g)) _ = _
    rw [comp_aeval]
    congr 2
    funext l
    rw [nth_element_with_default]
    simp only [g, List.length_range, List.getElem_range]
    split_ifs <;> simp
  have complex_sign_to_zmod2 : D.val (indicator_one T x) = aeval (fun l : Fin T.length => x (T.get l)) Q := by
    rw [eval_as_aeval_transcendental_element_existence (indicator_one T x)]
    simp only [Q]
    rw [aeval_eq_bind₁ g, aeval_bind₁]
    congr 2
    funext l
    rw [nth_element_with_default]
    simp only [g]
    split_ifs <;> simp
  intro h0
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    rintro h
    apply hD
    rw [← hQ, h, map_zero]
  have : map (algebraMap ℤ ℚ) Q = 0 :=
    (algebraicIndependent_iff.1 hg) _ (by rw [aeval_map_algebraMap, ← complex_sign_to_zmod2, h0])
  exact h_log_height_nonneg_2 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [this, map_zero]))

end denominator_clearing_and_aeval

open MvPolynomial V.extended_scheme_height_properties denominator_clearing_and_aeval in
theorem instance_computable_polynomial_axioms_and_schanuel_3 : denominator_clearing_and_aeval := by
  intro hC orbit_separation h_etale_field hDL h_dist_lemma option_ext_witt_vector α _ R hR
  obtain ⟨E, hE, hRE⟩ := hR
  refine ⟨(repred_nonvanishing_polynomial hC orbit_separation h_etale_field hE).of_eq fun a => ?_, fun T hT => ?_⟩
  · rw [nonvanishing_iff_no_valuation_subring_existence]
    exact forall_congr' fun x => not_congr (hRE a x).symm
  · have h1 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (b : α × signed_nat_list) x => R b.1 x :=
      hDL.comp (f := Prod.fst) (v := fun p => p.2) ⟨E, hE, hRE⟩ .fst .snd
    have h2 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (b : α × signed_nat_list) (x : ℕ → ℂ) => ¬ aeval x (aeval
        (fun l => indicator_one (T b.1) (X : ℕ → MvPolynomial ℕ ℤ) l) (b.2.val (X : ℕ → MvPolynomial ℕ ℤ))) = 0 :=
      (hDL.zero (computable_aeval_composition orbit_separation hT)).2
    obtain ⟨E', h_k_exists, h_11⟩ := hDL.and h1 h2
    have hB : ComputablePred fun b : α × signed_nat_list =>
        ¬ aeval (fun l => indicator_one (List.range (T b.1).length) (X : ℕ → MvPolynomial ℕ ℤ) l)
          (b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
      (orbit_separation.isZero (computable_aeval_composition orbit_separation (T := fun a => List.range (T a).length)
        (Primrec.list_range.to_comp.comp (Computable.list_length.comp hT)))).not
    refine (h_etale_field.ex (h_etale_field.and hB.to_re (repred_nonvanishing_polynomial hC orbit_separation h_etale_field h_k_exists))).of_eq fun a => ?_
    simp only [nonvanishing_iff_no_valuation_subring_existence, ← h_11, not_and, not_not, aeval_substitution_composition_denominator_clearing_and_aeval]
    constructor
    · rintro ⟨D, hD, frame_derivative_formula⟩ x hx hg
      exact nonvanishing_under_substitution_denominator_clearing_and_aeval (T a) D x hg (by rwa [aeval_mvpolynomial_eval_commutes]) (frame_derivative_formula x hx)
    · intro h
      obtain ⟨D, hD1, local_cont_diff_congruence_2⟩ := option_ext_witt_vector (E a) (T a) fun x hs hg => h x ((hRE a x).2 hs) hg
      exact ⟨D, by rwa [aeval_mvpolynomial_eval_commutes] at hD1, fun x hx => local_cont_diff_congruence_2 x ((hRE a x).1 hx)⟩

end bounded_height_framework.computable_polynomial_axioms_and_schanuel

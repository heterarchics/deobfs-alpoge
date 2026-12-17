module
public import Proofs.algebraic_independence_bounding

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent e P) :
    main_estimates_and_descent e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : bounded_dependence_with_constant e y x) : bounded_dependence_with_constant e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hee hb, hz⟩

private theorem growth_function_lower_bound_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b := by
  have house_pow_le_pow_house : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
  have cone_satisfaction := hG.2 b
  omega

private theorem growth_function_linear_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  have hsq : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have cone_satisfaction := hG.2 b
  nlinarith

private theorem lift_composition_inequality {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G (G b) ≤ G' b := by
  have hn : ∀ n, G^[2] b ≤ G^[n + 2] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Function.iterate_succ_apply' G (n + 2)]
      exact ih.trans (growth_function_lower_bound_b h.1 _)
  exact (hn 97).trans (h.2 b)

private theorem coeff_sum_alg_equiv_decompose {α β : Type} (R : MvPolynomial (α ⊕ β) ℤ) (a : α →₀ ℕ) (b : β →₀ ℕ) :
    ((sumAlgEquiv ℤ α β R).coeff a).coeff b = R.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private theorem finsupp_equiv_sum_additive {α β : Type} (a : α →₀ ℕ) (b : β →₀ ℕ) :
    ((Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)).sum fun _ e => e) =
      (a.sum fun _ e => e) + (b.sum fun _ e => e) := by
  simp [Finsupp.sumFinsuppAddEquivProdFinsupp, Finsupp.sum_sumElim]
  rfl

private theorem sumAlgEquiv_coeff_height {α β : Type} {e : ℕ} {R : MvPolynomial (α ⊕ β) ℤ} (hR : main_estimates_and_descent e R)
    (a : α →₀ ℕ) : main_estimates_and_descent e ((sumAlgEquiv ℤ α β R).coeff a) := by
  classical
  have hj : Function.Injective fun b : β →₀ ℕ => Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) := by
    intro b b' h
    have := congrArg (fun m => (Finsupp.sumFinsuppAddEquivProdFinsupp m).2) h
    simpa using this
  have hsupp : ∀ b ∈ ((sumAlgEquiv ℤ α β R).coeff a).support,
      Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) ∈ R.support := by
    intro b hb
    rw [mem_support_iff] at hb ⊢
    rwa [← coeff_sum_alg_equiv_decompose]
  refine ⟨Finset.sup_le fun b hb => ?_, ?_⟩
  · have h1 := (le_totalDegree (hsupp b hb)).trans hR.1
    rw [finsupp_equiv_sum_additive] at h1
    omega
  · calc ∑ b ∈ ((sumAlgEquiv ℤ α β R).coeff a).support, (((sumAlgEquiv ℤ α β R).coeff a).coeff b).natAbs
          = ∑ m ∈ ((sumAlgEquiv ℤ α β R).coeff a).support.image
              (fun b => Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)), (R.coeff m).natAbs := by
          rw [Finset.sum_image hj.injOn]
          simp only [coeff_sum_alg_equiv_decompose]
      _ ≤ ∑ m ∈ R.support, (R.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
          intro m hm
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hm
          exact hsupp b hb
      _ ≤ 2 ^ e := hR.2

private theorem rename_height {σ τ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent e P) {f : σ → τ}
    (hf : Function.Injective f) : main_estimates_and_descent e (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem algebraic_dependence_witness_bounded_complexity_framework_2 {ι K : Type} [Fintype ι] [Field K] [CharZero K] (z : ι → K)
    (hz : ¬ AlgebraicIndependent ℚ z) : ∃ (S : Finset ι) (i₀ : ι), i₀ ∉ S ∧ AlgebraicIndepOn ℚ z S ∧
      IsAlgebraic (Algebra.adjoin ℚ (z '' S)) (z i₀) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset ι => AlgebraicIndepOn ℚ z S) Finset.card
    ⟨∅, by simpa [AlgebraicIndepOn] using (algebraMap ℚ K).injective⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hz (hS.comp (fun i => ⟨i, h i⟩) fun i j hij => congrArg Subtype.val hij)
  refine ⟨S, i₀, hi₀, hS, ?_⟩
  by_contra pred_trace
  have h_algebraic_indep : AlgebraicIndepOn ℚ z (insert i₀ S : Finset ι) := by
    rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi₀)]
    exact ⟨hS, pred_trace⟩
  have := hmax _ h_algebraic_indep
  rw [Finset.card_insert_of_notMem hi₀] at this
  omega

theorem main_theorem_bounded_complexity_framework : transcendence_basis_derivations_2 := by
  intro G G' hL h_extra_21 hC E g ι _ z hz not_indep_x
  classical
  obtain ⟨S, i₀, hi₀, hS, halg⟩ := algebraic_dependence_witness_bounded_complexity_framework_2 z not_indep_x
  set M := AlgebraicIndependent.matroid ℚ E.K
  set I : Set E.K := z '' S
  have maximal_indep_subset : M.Indep I := AlgebraicIndependent.matroid_indep_iff.2 hS.image
  obtain ⟨J, left_kernel_of_one_minus_eps, hIJ⟩ := maximal_indep_subset.subset_isBasis_of_subset (Set.subset_union_left (t := Set.range E.y))
  set Q : Set E.K := J \ I
  have q_in_witt_ideal : ∀ q ∈ Q, q ∈ Set.range E.y := fun q hq =>
    (left_kernel_of_one_minus_eps.subset hq.1).resolve_left hq.2
  have : Fintype Q := ((Set.finite_range E.y).subset q_in_witt_ideal).fintype
  have y_is_independent : M.Indep (Set.range E.y) :=
    AlgebraicIndependent.matroid_indep_iff.2 E.indep.to_subtype_range
  have h_anti_commute : (Set.range E.y).encard ≤ J.encard :=
    (y_is_independent.encard_le_eRk_of_subset (Set.subset_union_right.trans left_kernel_of_one_minus_eps.subset_closure)).trans
      ((M.eRk_closure_eq J).le.trans (M.eRk_le_encard J))
  have range_encard_eq : (Set.range E.y).encard = Fintype.card E.τ := by
    rw [← Set.image_univ, E.indep.injective.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  have encard_le_card_x : I.encard ≤ S.card := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_image_le _ _
  have encard_eq_fintype_card : Q.encard = Fintype.card Q := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  have encard_bound : J.encard ≤ I.encard + Q.encard := by
    calc J.encard ≤ (I ∪ Q).encard := Set.encard_le_encard fun x hx => by
          by_cases h : x ∈ I
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
      _ ≤ I.encard + Q.encard := Set.encard_union_le _ _
  have hcard : Fintype.card E.τ ≤ S.card + Fintype.card Q := by
    have h : (Fintype.card E.τ : ℕ∞) ≤ S.card + Fintype.card Q := by
      calc (Fintype.card E.τ : ℕ∞) = (Set.range E.y).encard := range_encard_eq.symm
        _ ≤ J.encard := h_anti_commute
        _ ≤ I.encard + Q.encard := encard_bound
        _ ≤ S.card + Fintype.card Q := by rw [encard_eq_fintype_card]; exact add_le_add encard_le_card_x le_rfl
    exact_mod_cast h
  have h_roots_card_eq_degree : Fintype.card Q ≤ Fintype.card E.τ := by
    have h : (Fintype.card Q : ℕ∞) ≤ Fintype.card E.τ := by
      rw [← encard_eq_fintype_card, ← range_encard_eq]
      exact Set.encard_le_encard q_in_witt_ideal
    exact_mod_cast h
  have h_indep_subset : AlgebraicIndepOn ℚ id J := AlgebraicIndependent.matroid_indep_iff.1 left_kernel_of_one_minus_eps.indep
  have weighted_sum_def : AlgebraicIndependent ℚ (Sum.elim (fun q : Q => (q : E.K)) fun i : I => (i : E.K)) := by
    have hinj : Function.Injective
        (Sum.elim (fun q : Q => (⟨q, q.2.1⟩ : J)) fun i : I => (⟨i, hIJ i.2⟩ : J)) := by
      refine Function.Injective.sumElim ?_ ?_ ?_
      · intro a b h
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h
      · intro a b h
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h
      · intro q i h
        have h' : (q : E.K) = i := congrArg Subtype.val h
        exact q.2.2 (h' ▸ i.2)
    convert h_indep_subset.comp _ hinj using 1
    funext x
    cases x <;> rfl
  set R₀ := Algebra.adjoin ℚ (Set.range fun i : I => (i : E.K))
  set hat_predicate := Subalgebra.algebraicClosure R₀ E.K
  have h_alg_indep_4 : AlgebraicIndependent hat_predicate (fun q : Q => (q : E.K)) :=
    (AlgebraicIndependent.sumElim_iff.1 weighted_sum_def).2.subalgebraAlgebraicClosure
  set v : Option S → E.K := fun o => o.elim (z i₀) fun s => z s
  set w : Q ⊕ Option S → E.K := Sum.elim (fun q => (q : E.K)) v
  have h_y_property : ∀ t, bounded_dependence_with_constant (G g) E.y (E.y t) := (h_extra_21 E g (z i₀) (z i₀) (hz.2.2 i₀) (hz.2.2 i₀)).2.2.2.2.1
  have h_g_dominates : g ≤ G g := growth_function_lower_bound_b hL.1 g
  have hSc : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have h_destruct : Fintype.card E.τ < Fintype.card (Q ⊕ Option S) := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    omega
  have card_sum_bound_2 : Fintype.card (Q ⊕ Option S) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    have := growth_function_linear_lower_bound hL.1 g
    have := hz.1
    have := hz.2.1
    omega
  have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation (G g) w := by
    refine ⟨hz.1.trans h_g_dominates, card_sum_bound_2, ?_⟩
    rintro (q | _ | s)
    · obtain ⟨t, ht⟩ := q_in_witt_ideal q q.2
      change bounded_dependence_with_constant (G g) E.y (q : E.K)
      rw [← ht]
      exact h_y_property t
    · exact approximation_monotone_in_degree_approximation_ring_operations h_g_dominates (hz.2.2 i₀)
    · exact approximation_monotone_in_degree_approximation_ring_operations h_g_dominates (hz.2.2 s)
  obtain ⟨H, h_alg_indep_apply, h_second_component_10, h_coeff_degree_2⟩ := hC E (G g) (Q ⊕ Option S) w bounded_submodule_family h_destruct
  have height_pos_x : sumAlgEquiv ℤ Q (Option S) H ≠ 0 :=
    (map_ne_zero_iff _ (sumAlgEquiv ℤ Q (Option S)).injective).2 h_alg_indep_apply
  obtain ⟨a, ha⟩ := ne_zero_iff.1 height_pos_x
  have hcb : main_estimates_and_descent (G (G g)) ((sumAlgEquiv ℤ Q (Option S) H).coeff a) := sumAlgEquiv_coeff_height h_second_component_10 a
  have h_hat_pred : ∀ o, v o ∈ hat_predicate := by
    rintro (_ | s)
    · refine (Subalgebra.mem_algebraicClosure _ _).2 ?_
      change IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : I => (i : E.K))) (z i₀)
      rw [Subtype.range_coe]
      exact halg
    · exact (Subalgebra.mem_algebraicClosure _ _).2
        (isAlgebraic_algebraMap (⟨z s, Algebra.subset_adjoin ⟨⟨z s, Set.mem_image_of_mem z s.2⟩, rfl⟩⟩ : R₀))
  set φ : MvPolynomial (Option S) ℤ →ₐ[ℤ] hat_predicate := aeval fun o => ⟨v o, h_hat_pred o⟩
  have hφ : ∀ p, (φ p : E.K) = aeval v p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp [φ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p o hp => simp [hp, φ]
  have key : ∀ P : MvPolynomial (Q ⊕ Option S) ℤ,
      aeval (fun q : Q => (q : E.K)) (map (φ : MvPolynomial (Option S) ℤ →+* hat_predicate) (sumAlgEquiv ℤ Q (Option S) P)) =
        aeval w P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rcases i with q | o
      · simp [hp, w]
      · simp [hp, w, φ]
  have is_unit_preserved_under_ring_map : map (φ : MvPolynomial (Option S) ℤ →+* hat_predicate) (sumAlgEquiv ℤ Q (Option S) H) = 0 :=
    h_alg_indep_4.eq_zero_of_aeval_eq_zero _ (by rw [key]; exact h_coeff_degree_2)
  have hvc : aeval v ((sumAlgEquiv ℤ Q (Option S) H).coeff a) = 0 := by
    have h := congrArg (fun P : MvPolynomial Q hat_predicate => P.coeff a) is_unit_preserved_under_ring_map
    simp only [coeff_map] at h
    have h0 : φ ((sumAlgEquiv ℤ Q (Option S) H).coeff a) = 0 := by simpa using h
    rw [← hφ, h0, ZeroMemClass.coe_zero]
  set f : Option S → ι := fun o => o.elim i₀ Subtype.val
  have hf : Function.Injective f := by
    rintro (_ | ⟨s, hs⟩) (_ | ⟨s', hs'⟩) h
    · rfl
    · simp only [f, Option.elim_none, Option.elim_some] at h
      exact absurd (h ▸ hs') hi₀
    · simp only [f, Option.elim_none, Option.elim_some] at h
      exact absurd (h ▸ hs) hi₀
    · simp only [f, Option.elim_some] at h
      subst h
      rfl
  have hzf : z ∘ f = v := by
    funext o
    cases o <;> rfl
  refine ⟨rename f ((sumAlgEquiv ℤ Q (Option S) H).coeff a), ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (rename_injective f hf)).2 ha
  · exact integrality_degree_monotone_polynomial_homogenization_lift (lift_composition_inequality hL g) (rename_height hcb hf)
  · rw [aeval_rename, hzf]
    exact hvc

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class

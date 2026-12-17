import Proofs.algebraic_independence_heights
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.K
open MvPolynomial Module Set
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

theorem alg_indep_iff_matroid_closure {z : ι → Ω} {a : Ω} : polynomial_data_structure k z a ↔ a ∈ (AlgebraicIndependent.matroid k Ω).closure (range z) := by
  rw [AlgebraicIndependent.matroid_closure_eq]; rfl
theorem polynomial_data_structure.trans {t : σ → Ω} {z : ι → Ω} {a : Ω} (ha : polynomial_data_structure k z a) (h : ∀ i, polynomial_data_structure k t (z i)) : polynomial_data_structure k t a :=
  alg_indep_iff_matroid_closure.2 (Matroid.closure_subset_closure_of_subset_closure (range_subset_iff.2 fun i => alg_indep_iff_matroid_closure.1 (h i)) (alg_indep_iff_matroid_closure.1 ha))
theorem alg_indep_aeval (z : ι → Ω) (P : MvPolynomial ι k) : polynomial_data_structure k z (aeval z P) :=
  isAlgebraic_algebraMap (R := Algebra.adjoin k (range z)) ⟨_, by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩⟩
theorem alg_indep_at_element (z : ι → Ω) (i : ι) : polynomial_data_structure k z (z i) := aeval_X (R := k) z i ▸ alg_indep_aeval z (X i)
theorem alg_indep_rank_monotone {t : σ → Ω} {z : ι → Ω} (h : ∀ i, polynomial_data_structure k t (z i)) : rank_in_subset k z ≤ rank_in_subset k t :=
  (Matroid.eRk_mono _ (range_subset_iff.2 fun i => alg_indep_iff_matroid_closure.1 (h i))).trans_eq (Matroid.eRk_closure_eq _ _)
theorem trans_degree_le_card [Fintype σ] (t : σ → Ω) : rank_in_subset k t ≤ Fintype.card σ := (Matroid.eRk_le_encard _ _).trans (by
  rw [← image_univ]; exact (encard_image_le _ _).trans (by simp))
theorem alg_indep_iff_rank_eq_card [Fintype σ] {t : σ → Ω} : AlgebraicIndependent k t ↔ (Fintype.card σ : ℕ∞) ≤ rank_in_subset k t := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [rank_in_subset, Matroid.Indep.eRk_eq_encard (M := AlgebraicIndependent.matroid k Ω) h.to_subtype_range, ← image_univ,
      h.injective.encard_image]
    simp
  · have e : (t '' univ).encard = (univ : Set σ).encard := (encard_image_le _ _).antisymm (by
      rw [image_univ]; exact le_trans (by simp) (h.trans (Matroid.eRk_le_encard _ _)))
    refine .of_subtype_range (injOn_univ.1 (finite_univ.injOn_of_encard_image_eq e))
      ((Matroid.indep_iff_eRk_eq_encard_of_finite (M := AlgebraicIndependent.matroid k Ω) (finite_range t)).2
        ((Matroid.eRk_le_encard _ _).antisymm (le_trans ?_ h)))
    rw [← image_univ, e]; simp
theorem alg_indep_extend_to_maximal [Fintype ι] (z : ι → Ω) {J : Finset ι} (h : AlgebraicIndependent k fun i : J => z i) :
    ∃ I : Finset ι, J ⊆ I ∧ (AlgebraicIndependent k fun i : I => z i) ∧ ∀ i, polynomial_data_structure k (fun i : I => z i) (z i) := by
  classical
  obtain ⟨I, a, b⟩ := (toFinite {I : Finset ι | AlgebraicIndependent k fun i : I => z i}).exists_le_maximal h
  refine ⟨I, a, b.1, fun i => by_contra fun n => ?_⟩
  have hi : i ∉ I := fun hi => n (alg_indep_at_element (fun i : I => z i) ⟨i, hi⟩)
  have := (AlgebraicIndepOn.insert_iff (x := z) (s := I) hi).2 ⟨b.1, by rw [image_eq_range]; exact n⟩
  rw [← Finset.coe_insert] at this
  exact hi (b.2 this (Finset.subset_insert i I) (Finset.mem_insert_self i I))
theorem alg_indep_preserved_under_kernel_order {z : ι → Ω} {z' : ι → Ω'} (h : witt_ideal k z' ≤ witt_ideal k z) (w : σ → MvPolynomial ι k)
    (hi : AlgebraicIndependent k fun a => aeval z (w a)) : AlgebraicIndependent k fun a => aeval z' (w a) :=
  algebraicIndependent_iff.2 fun P hP => algebraicIndependent_iff.1 hi P
    ((comp_aeval_apply w (aeval z) P).symm.trans (h ((comp_aeval_apply w (aeval z') P).trans hP)))
theorem ideal_eq_kernel_of_alg_indep {z : ι → Ω} {P : Ideal (MvPolynomial ι k)} (h : witt_ideal k z ≤ P) (w : σ → MvPolynomial ι k)
    (ha : ∀ i, polynomial_data_structure k (fun a => aeval z (w a)) (z i)) (hP : ∀ c : MvPolynomial σ k, aeval w c ∈ P → aeval w c ∈ witt_ideal k z) :
    P ≤ witt_ideal k z := fun g hg => by_contra fun n => by
  haveI : (witt_ideal k z).IsPrime := RingHom.ker_isPrime _
  obtain ⟨χ, h0, e⟩ := (alg_indep_aeval z g).trans ha
  obtain ⟨p, hp⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := (aeval fun a => aeval z (w a) :
    MvPolynomial σ k →ₐ[k] Ω).toRingHom) (χ.map (algebraMap _ Ω))).2 fun i => by
      rw [Polynomial.coeff_map]; exact (Algebra.adjoin_range_eq_range_aeval k _).le (χ.coeff i).2)
  refine (Ideal.comap_lt_comap_of_root_mem_sdiff (f := (aeval w : MvPolynomial σ k →ₐ[k] _).toRingHom) h ⟨hg, n⟩ (p := p)
    (fun e0 => h0 ((Polynomial.map_eq_zero_iff Subtype.val_injective).1 (hp.symm.trans (Polynomial.ext fun i => ?_)))) ?_).not_ge hP
  · rw [Polynomial.coeff_map]
    exact (comp_aeval_apply w (aeval z) _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.1
      ((Polynomial.coeff_map _ i).symm.trans (congrArg (Polynomial.coeff · i) e0)))
  · refine (Polynomial.hom_eval₂ p _ (aeval z : _ →ₐ[k] Ω).toRingHom g).trans (Eq.trans ?_ e)
    rw [← Polynomial.eval_map_algebraMap, ← hp, Polynomial.eval_map]
    exact congrArg (fun f => p.eval₂ f _) (RingHom.ext (comp_aeval_apply w (aeval z)))
variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}
theorem top_iff_adjoin_eq_top {z : ι → Ω} : Top S z ↔ witt_ideal k z ∈ (Ideal.span S).minimalPrimes := by
  refine ⟨fun h => ⟨⟨RingHom.ker_isPrime _, Ideal.span_le.2 h.1⟩, fun P hP le => ?_⟩, fun h => ⟨Ideal.span_le.1 h.1.2,
    fun K _ _ _ z' a b => ?_⟩⟩
  · obtain ⟨K, _, _, _, z', rfl⟩ := reduction_valuation_roth.D.evaluation_2 hP.1
    obtain ⟨I, -, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := alg_indep_extend_to_maximal (k := k) z (J := ∅) algebraicIndependent_empty_type
    obtain ⟨I', ring_int_embedding, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := alg_indep_extend_to_maximal (k := k) z' (J := I) (by simpa using alg_indep_preserved_under_kernel_order le (fun i : I => X i.1) (by simpa))
    have := ((alg_indep_iff_rank_eq_card.1 aeval_ring_hom_transcendence_composite_result).trans (alg_indep_rank_monotone fun i => alg_indep_at_element z' i.1)).trans ((h.2 K z' (Ideal.span_le.1 hP.2) le).trans
      ((alg_indep_rank_monotone choice_alpha_exponential_bound).trans (trans_degree_le_card _)))
    obtain rfl := Finset.eq_of_subset_of_card_le ring_int_embedding (by simpa using this)
    refine ideal_eq_kernel_of_alg_indep le (fun i : I => X i.1) (by simpa using j_cusp_form_discriminant_decay) fun c hc => ?_
    rw [algebraicIndependent_iff.1 choice_I2_lower_bound c (by simpa using (comp_aeval_apply _ (aeval z) c).symm.trans hc), map_zero]
    exact zero_mem _
  · obtain ⟨I, -, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := alg_indep_extend_to_maximal (k := k) z' (J := ∅) algebraicIndependent_empty_type
    exact ((alg_indep_rank_monotone choice_alpha_exponential_bound).trans (trans_degree_le_card _)).trans ((alg_indep_iff_rank_eq_card.1 (alg_indep_preserved_under_kernel_order (h.2 ⟨RingHom.ker_isPrime _, Ideal.span_le.2 a⟩ b)
      (fun i : I => X i.1) (by simpa))).trans (alg_indep_rank_monotone fun i => alg_indep_aeval z _))
theorem transdegree_power_decomposition [Infinite k] {m : ℕ} (w : Fin m → Ω) (t : ι → Ω) (h : ∀ i, polynomial_data_structure k w (t i)) : ∃ c : Fin m → ι → k,
    ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O t ≤ max 1 (value_group_of_family O fun a => ∑ i, c a i • t i) := by
  obtain ⟨u, h1, h2⟩ := reduction_valuation_roth.D.valuation_bound_over_intermediate_field (k := k) ⊥
    ((algebraicClosure (adjoin k (range w)) Ω).toSubfield.toIntermediateField fun c =>
      (algebraicClosure (adjoin k (range w)) Ω).algebraMap_mem ⟨c, (bot_le (a := adjoin k (range w))) c.2⟩) m
    (ciSup_le' fun s => by
      have i := ((s.2.map' (f := IntermediateField.val _) Subtype.val_injective).restrictScalars (algebraMap k _).injective)
      have := (Matroid.Indep.eRk_eq_encard (M := AlgebraicIndependent.matroid k Ω) i.to_subtype_range).ge.trans
        ((alg_indep_rank_monotone (t := w) fun a => IntermediateField.isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 a.1.2)).trans
          (trans_degree_le_card w))
      rw [← Cardinal.mk_range_eq _ i.injective, ← Cardinal.toENat_le_natCast]
      rwa [Fintype.card_fin] at this) _ ι t le_rfl
    fun i => mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (h i))
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun k).1 (h1 a)
  refine ⟨c, fun O hO => (funext hc : _ = u) ▸ h2 O fun x => ?_⟩
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 x.2
  exact (hy ▸ hO y : (x : Ω) ∈ O)
theorem valuation_le_sup_weight (O : ValuationSubring Ω) (t : ι → Ω) (i : ι) : O.valuation (t i) ≤ value_group_of_family O t :=
  Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)
theorem membership_from_norm_bound [Fintype σ] {O : ValuationSubring Ω} {t : ι → Ω} {u : σ → Ω} (h : value_group_of_family O t ≤ max 1 (value_group_of_family O u))
    (hu : ∀ a, u a ∈ O) (i : ι) : t i ∈ O := (O.valuation_le_one_iff _).1 (((valuation_le_sup_weight O t i).trans h).trans
      (max_le le_rfl (Finset.sup_le fun a _ => (O.valuation_le_one_iff _).2 (hu a))))
theorem integrality_transfer_by_norm [Fintype σ] {t : ι → Ω} {u : σ → Ω} (h : ∀ O, Over k O → value_group_of_family O t ≤ max 1 (value_group_of_family O u)) {a : Ω}
    (ha : IsIntegral (Algebra.adjoin k (range t)) a) : IsIntegral (Algebra.adjoin k (range u)) a :=
  (reduction_valuation_roth.D.integral_iff_valuation_subring _ _).2 fun O hO => (reduction_valuation_roth.D.integral_iff_valuation_subring _ _).1 ha O fun b hb => by
    have o : Over k O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
    obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval k t).le hb
    exact reduction_valuation_roth.zeta_theta_valuation_subring.aeval_in_over_ring o (membership_from_norm_bound (h O o) fun a => hO _ (Algebra.subset_adjoin ⟨a, rfl⟩)) P
theorem aeval_bounded_by_degree_algebraic_independence_heights_3 (z : ι → Ω) {P : MvPolynomial ι k} (h : P.totalDegree ≤ T) : lattice_reindexing_linear_maps k z T (aeval z P) := fun O hO => by
  rw [aeval_def, eval₂_eq]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO _))).trans ((Finset.prod_le_prod' fun i _ =>
    (map_pow _ _ _).trans_le (pow_le_pow_left' ((valuation_le_sup_weight O z i).trans (le_max_right 1 _)) _)).trans ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right' (le_max_left _ _) ((le_totalDegree hd).trans h)
theorem separation_two_valuations {I p : Ideal (MvPolynomial ι k)} (hp : p ∈ I.minimalPrimes) (c : MvPolynomial ι k → Prop)
    (h : ∀ Q ∈ I.minimalPrimes, ¬ Q ≤ p → ∃ r ∈ Q, r ∉ p ∧ c r) : ∃ (s : Finset (Ideal (MvPolynomial ι k))) (r : _ → MvPolynomial ι k),
      ↑s ⊆ I.minimalPrimes ∧ (∀ Q ∈ s, c (r Q)) ∧ ∏ Q ∈ s, r Q ∉ p ∧ ∀ P, P.IsPrime → I ≤ P → ∏ Q ∈ s, r Q ∉ P → p ≤ P := by
  classical
  choose! r r1 r2 real_inequality_convexity using h
  haveI := hp.1.1
  have m : ∀ Q, Q ∈ (I.finite_minimalPrimes_of_isNoetherianRing _).toFinset.filter (¬ · ≤ p) ↔ Q ∈ I.minimalPrimes ∧ ¬ Q ≤ p :=
    fun Q => by simp
  refine ⟨_, r, fun Q hQ => ((m Q).1 hQ).1, fun Q hQ => real_inequality_convexity Q ((m Q).1 hQ).1 ((m Q).1 hQ).2, fun e => ?_, fun P _ le n => ?_⟩
  · obtain ⟨Q, hQ, e⟩ := Ideal.IsPrime.prod_mem_iff.1 e
    exact r2 Q ((m Q).1 hQ).1 ((m Q).1 hQ).2 e
  · obtain ⟨Q, hQ, e⟩ := Ideal.exists_minimalPrimes_le le
    exact (hp.2 hQ.1 (by_contra fun k => n (Ideal.prod_mem _ ((m Q).2 ⟨hQ, k⟩) (e (r1 Q hQ k))))).trans e
theorem zariski_main_property_via_adjoin {z : ι → Ω} (f : τ → MvPolynomial ι k) (w : σ → MvPolynomial ι k)
    (hz : witt_ideal k z ∈ (Ideal.span (range f)).minimalPrimes) (ha : ∀ i, polynomial_data_structure k (fun a => aeval z (w a)) (z i)) :
    Algebra.ZariskisMainProperty (Algebra.adjoin k (range (Sum.elim f w))) (witt_ideal k z) := by
  obtain ⟨s, r, -, -, r1, r2⟩ := separation_two_valuations hz (fun _ => True) fun Q _ h => by simpa using SetLike.not_le_iff_exists.1 h
  haveI := hz.1.1
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType k (Algebra.adjoin k (range (Sum.elim f w))) (MvPolynomial ι k)
  haveI := Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber (R := Algebra.adjoin k (range (Sum.elim f w))) ⟨witt_ideal k z, hz.1.1⟩
    ⟨_, (PrimeSpectrum.basicOpen (∏ Q ∈ s, r Q)).2, Set.ext fun P => ⟨fun h => by
      have e : ∀ a ∈ Algebra.adjoin k (range (Sum.elim f w)), a ∈ P.1.1 ↔ a ∈ witt_ideal k z := fun a ha =>
        SetLike.ext_iff.1 (congrArg PrimeSpectrum.asIdeal P.2) ⟨a, ha⟩
      have le := r2 _ P.1.2 (Ideal.span_le.2 (range_subset_iff.2 fun j => (e _ (Algebra.subset_adjoin ⟨.inl j, rfl⟩)).2
        (hz.1.2 (Ideal.subset_span ⟨j, rfl⟩)))) h
      exact Subtype.ext (PrimeSpectrum.ext ((ideal_eq_kernel_of_alg_indep le w ha fun c => (e _ (Algebra.adjoin_mono (range_comp_subset_range
        Sum.inr (Sum.elim f w)) ((Algebra.adjoin_range_eq_range_aeval k w).ge ⟨c, rfl⟩))).1).antisymm le)), by rintro rfl; exact r1⟩⟩
  exact .of_finiteType _

end
end height_chain_conjectures.K

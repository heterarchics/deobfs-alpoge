import Proofs.alg_independence_and_alg_hom_bounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.K
open MvPolynomial Module Set
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

omit [Fintype ι] in
theorem mem_kernel_iff_aeval_zero {y : ι → Ω} {P : MvPolynomial ι k} : P ∈ witt_ideal k y ↔ aeval y P = 0 := RingHom.mem_ker
theorem prime_ideal_contains_irreducible {I : Ideal (MvPolynomial ι k)} (hI : I.IsPrime) {P} (h : P ∈ I) (h0 : P ≠ 0) : ∃ R ∈ I, Irreducible R :=
  (hI.exists_mem_prime_of_ne_bot fun e => h0 (e.le h)).imp fun _ h => ⟨h.1, h.2.irreducible⟩
omit [Fintype ι] in
theorem degreeOf_le_of_dvd_algebraic_independence_heights_3 {R P : MvPolynomial σ k} (h : R ∣ P) (h0 : P ≠ 0) (l : σ) : R.degreeOf l ≤ P.degreeOf l := by
  obtain ⟨Q, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
  exact Nat.le_add_right _ _
omit [Fintype ι] in
theorem degreeOf_rename_avoided_var (f : τ → σ) (P : MvPolynomial τ k) {l : σ} (h : ∀ a, f a ≠ l) : (rename f P).degreeOf l = 0 := by
  classical
  refine not_not.1 (mt mem_vars_iff_degreeOf_ne_zero.2 fun m => ?_)
  obtain ⟨a, -, e⟩ := Finset.mem_image.1 (vars_rename _ _ m)
  exact h a e
omit [Fintype ι] in
theorem polynomial_evaluation_in_adjoin (F : Type) [Field F] [Algebra k F] [Algebra F Ω] [IsScalarTower k F Ω] (z : ι → Ω)
    (P : MvPolynomial ι k) : aeval z P ∈ adjoin F (range z) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, IsScalarTower.algebraMap_apply k F]; exact IntermediateField.algebraMap_mem _ _
  | add p q a b => rw [map_add]; exact add_mem a b
  | mul_X p i a => rw [map_mul, aeval_X]; exact mul_mem a (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
omit [Fintype ι] in
theorem polynomial_data_structure.independence_descend {t : σ → Ω} {a : Ω} (φ : Ω →ₐ[k] Ω') (h : polynomial_data_structure k (φ ∘ t) (φ a)) : polynomial_data_structure k t a := by
  rw [polynomial_data_structure, range_comp, ← AlgHom.map_adjoin] at h
  exact IsAlgebraic.of_ringHom_of_comp_eq (φ.subalgebraMap _).toRingHom φ.toRingHom h (φ.subalgebraMap_surjective _)
    φ.injective rfl
theorem existence_of_irreducible_defining_polynomial [CharZero k] [Fintype σ] (hT : 1 ≤ T) (hS : filtered_ring_structure_witt_verschiebung_filtration S T) (y : Option σ → MvPolynomial ι k)
    (hy : ∀ a, (y a).totalDegree ≤ T) {z : ι → Ω} (hz : Top S z) (hi : AlgebraicIndependent k fun a => aeval z (y (some a)))
    (ha : ∀ i, polynomial_data_structure k (fun a => aeval z (y (some a))) (z i)) : ∃ R : MvPolynomial (Option σ) k, Irreducible R ∧
      R.totalDegree ≤ (Fintype.card ι + 1) * T ^ Fintype.card ι ∧ ∀ P, aeval (fun a => aeval z (y a)) P = 0 ↔ R ∣ P := by
  classical
  obtain ⟨P₀, p1, p0⟩ : ∃ P : MvPolynomial (Option σ) k, aeval (fun a => aeval z (y a)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    have := (alg_indep_iff_rank_eq_card.1 (algebraicIndependent_iff.2 h)).trans ((alg_indep_rank_monotone fun a => (alg_indep_aeval z _).trans ha).trans (trans_degree_le_card _))
    rw [Fintype.card_option] at this
    exact Nat.not_succ_le_self _ (Nat.cast_le.1 this)
  obtain ⟨R, poly_f, hR⟩ := prime_ideal_contains_irreducible (I := witt_ideal k fun a => aeval z (y a)) (RingHom.ker_isPrime _) (mem_kernel_iff_aeval_zero.2 p1) p0
  rw [mem_kernel_iff_aeval_zero] at poly_f
  have cd : ∀ l : Option σ, Fintype.card {b // b ≠ l} = Fintype.card σ := fun l => by simp
  have adjugate_times_eval := (gauss_norm (y := fun a => aeval z (y a)) none (alg_indep_iff_rank_eq_card.2 ((Nat.cast_le.2 (cd none).le).trans ((alg_indep_iff_rank_eq_card.1 hi).trans
    (alg_indep_rank_monotone (t := fun b : {b : Option σ // b ≠ none} => aeval z (y b.1)) fun a =>
      alg_indep_at_element (fun b : {b : Option σ // b ≠ none} => aeval z (y b.1)) ⟨some a, Option.some_ne_none a⟩)))) hR poly_f).1
  refine ⟨R, hR, Finset.sup_le fun m hm => ?_, fun P => ⟨adjugate_times_eval P, fun ⟨Q, e⟩ => by rw [e, map_mul, poly_f, zero_mul]⟩⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  refine (Finset.sum_le_card_nsmul _ _ (T ^ Fintype.card ι) fun l _ => (monomial_le_degreeOf l hm).trans ?_).trans
    (Nat.mul_le_mul_right _ (by
      rw [Finset.card_univ, Fintype.card_option]
      exact Nat.succ_le_succ (Nat.cast_le.1 ((alg_indep_iff_rank_eq_card.1 hi).trans ((alg_indep_rank_monotone fun a => alg_indep_aeval z _).trans (trans_degree_le_card z))))))
  by_cases d : R.degreeOf l = 0
  · exact d.trans_le (Nat.zero_le _)
  have interleave_sequences_arithmetical_definability : AlgebraicIndependent k fun b : {b // b ≠ l} => aeval z (y b) := algebraicIndependent_iff.2 fun P hP =>
    by_contra fun n => d (Nat.le_zero.1 ((degreeOf_le_of_dvd_algebraic_independence_heights_3 (adjugate_times_eval (rename Subtype.val P) (by rwa [aeval_rename]))
      (fun e => n (rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) l).trans_eq
        (degreeOf_rename_avoided_var _ _ fun a => a.2)))
  have al : ∀ i, polynomial_data_structure k (fun b : {b // b ≠ l} => aeval z (y b)) (z i) := fun i => by_contra fun n => by
    have := (alg_indep_iff_rank_eq_card.1 (AlgebraicIndependent.option_iff.2 ⟨interleave_sequences_arithmetical_definability, n⟩)).trans ((alg_indep_rank_monotone (t := fun a => aeval z (y (some a))) (by
      rintro (_ | b); exacts [ha i, (alg_indep_aeval z _).trans ha])).trans (trans_degree_le_card _))
    rw [Fintype.card_option, cd] at this
    exact Nat.not_succ_le_self _ (Nat.cast_le.1 this)
  let φ := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  obtain ⟨F, _, _, _, _, f1, f2⟩ := (gauss_norm (y := φ ∘ fun a => aeval z (y a)) l (interleave_sequences_arithmetical_definability.map' φ.injective) hR
    (by rw [reduction_valuation_roth.zeta_theta_valuation_subring.aeval_composition_aeval_homogeneous_representation, poly_f, map_zero])).2
  obtain ⟨_, pair_three_eq_not⟩ := finite_dimensional_bound_over_subfield hT hS (fun b : {b // b ≠ l} => y b) (fun b => hy b) (hz.map φ)
    (fun i => by simp only [reduction_valuation_roth.zeta_theta_valuation_subring.aeval_composition_aeval_homogeneous_representation]; exact (al i).map φ) F fun b => by rw [reduction_valuation_roth.zeta_theta_valuation_subring.aeval_composition_aeval_homogeneous_representation]; exact f1 b b.2
  have mem := polynomial_evaluation_in_adjoin F (φ ∘ z) (y l)
  rw [reduction_valuation_roth.zeta_theta_valuation_subring.aeval_composition_aeval_homogeneous_representation] at mem
  have := (minpoly.natDegree_le (⟨_, mem⟩ : adjoin F (range (φ ∘ z)))).trans pair_three_eq_not
  rw [IntermediateField.minpoly_eq] at this
  exact f2.ge.trans this
theorem two_pow_q_le_C {T : ℕ} (hT : 2 ≤ T) (n : ℕ) : (n + 1) * T ^ n ≤ T ^ (2 * n) := by
  rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hT)

theorem deriv_ideal_of_power_series_namespace_K : scaled_convexity_bound := fun ι κ _ _ => ⟨2 * Fintype.card ι, fun T S Ω _ _ z q hT hS hz hq hn => by
  classical
  obtain ⟨J, -, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := alg_indep_extend_to_maximal (k := dual_algebraic_closure_Q) (fun i => aeval z (q i)) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨l, hl⟩ : ∃ l, l ∉ J := by
    by_contra! h
    exact hn (aeval_ring_hom_transcendence_composite_result.comp (fun a => ⟨a, h a⟩) fun _ _ e => congrArg Subtype.val e)
  obtain ⟨I, i0, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := alg_indep_extend_to_maximal (k := dual_algebraic_closure_Q) (fun a : J ⊕ ι => aeval z (Sum.elim (fun j : J => q j) X a))
    (J := Finset.univ.map .inl) (alg_indep_iff_rank_eq_card.2 (le_trans (by rw [Fintype.card_coe, Finset.card_map, Finset.card_univ]) ((alg_indep_iff_rank_eq_card.1 aeval_ring_hom_transcendence_composite_result).trans (alg_indep_rank_monotone fun a => alg_indep_at_element
      (fun b : Finset.univ.map (Function.Embedding.inl : J ↪ J ⊕ ι) => aeval z (Sum.elim (fun j : J => q j) X b.1))
        ⟨.inl a, by simp⟩))))
  obtain ⟨R, r1, r2, real_inequality_convexity⟩ := existence_of_irreducible_defining_polynomial (by omega) hS (fun o : Option I => o.elim (q l) fun b => Sum.elim (fun j : J => q j) X b.1)
    (by
      rintro (_ | ⟨b | b, _⟩)
      exacts [hq _, hq _, (totalDegree_X b).trans_le (by omega)]) hz choice_I2_lower_bound fun i => by simpa using choice_alpha_exponential_bound (.inr i)
  let f : Option J → Option I := Option.map fun j => ⟨.inl j, i0 (by simp)⟩
  have proper_subgroup_existence : Function.Injective f := Option.map_injective fun _ _ e => Sum.inl_injective (congrArg Subtype.val e)
  obtain ⟨P, p1, p0⟩ : ∃ P : MvPolynomial (Option J) dual_algebraic_closure_Q,
      aeval (fun o : Option J => o.elim (aeval z (q l)) fun j => aeval z (q j)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 h)).2 (j_cusp_form_discriminant_decay l)
  obtain ⟨R', rfl⟩ := exists_rename_eq_of_vars_subset_range R f proper_subgroup_existence fun a ha => by_contra fun n =>
    mem_vars_iff_degreeOf_ne_zero.1 ha (Nat.le_zero.1 ((degreeOf_le_of_dvd_algebraic_independence_heights_3 ((real_inequality_convexity (rename f P)).1 (by
      rw [aeval_rename, ← p1]; congr 2; funext o; cases o <;> rfl)) (fun e => p0 (rename_injective _ proper_subgroup_existence
        (e.trans (map_zero _).symm))) a).trans_eq (degreeOf_rename_avoided_var _ _ fun b e => n ⟨b, e⟩)))
  refine ⟨rename (fun o : Option I => o.elim l fun b => Sum.elim (↑) (fun _ => l) b.1) (rename f R'), fun e => r1.ne_zero ?_,
    (totalDegree_rename_le _ _).trans (r2.trans (two_pow_q_le_C hT _)), ?_⟩
  · rw [rename_rename] at e
    rw [rename_injective _ ?_ (e.trans (map_zero _).symm), map_zero]
    rintro (_ | a) (_ | b) h
    exacts [rfl, (hl ((show l = b from h) ▸ b.2)).elim, (hl ((show a = l from h) ▸ a.2)).elim, congrArg some (Subtype.ext h)]
  · rw [← (real_inequality_convexity _).2 dvd_rfl, aeval_rename, aeval_rename, aeval_rename]
    congr 2; funext o; cases o <;> rfl⟩

theorem alg_closed_extension_exists (F : Type) [Field F] [Algebra F Ω] [Algebra F Ω'] [IsAlgClosed Ω] : Nonempty (algebraicClosure F Ω' →ₐ[F] Ω) :=
  ⟨IsAlgClosed.lift⟩
omit [Fintype ι] in
theorem sum_map_id_inl [IsAlgClosed Ω] {z : ι → Ω'} (e : σ → ι) (hi : AlgebraicIndependent k (z ∘ e)) (ha : ∀ i, polynomial_data_structure k (z ∘ e) (z i))
    {t : σ → Ω} (ht : AlgebraicIndependent k t) : ∃ z' : ι → Ω, witt_ideal k z' = witt_ideal k z ∧ z' ∘ e = t ∧ ∀ i, polynomial_data_structure k t (z' i) := by
  let g : adjoin k (range (z ∘ e)) →ₐ[k] Ω := (IntermediateField.val _).comp (hi.aevalEquivField.symm.trans ht.aevalEquivField).toAlgHom
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower k (adjoin k (range (z ∘ e))) Ω := .of_algebraMap_eq fun c => (g.commutes c).symm
  obtain ⟨j⟩ := alg_closed_extension_exists (Ω := Ω) (Ω' := Ω') (adjoin k (range (z ∘ e)))
  let v := (algebraicClosure (adjoin k (range (z ∘ e))) Ω').val.restrictScalars k
  let y : ι → algebraicClosure (adjoin k (range (z ∘ e))) Ω' := fun i =>
    ⟨z i, mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (ha i))⟩
  have e1 : j.restrictScalars k ∘ y ∘ e = t := funext fun a => by
    have := j.commutes (hi.aevalEquivField (algebraMap (MvPolynomial σ k) _ (X a)))
    refine (congrArg j (Subtype.ext ?_)).trans (this.trans ?_)
    · exact ((hi.aevalEquivField_algebraMap_apply_coe _).trans (aeval_X _ _)).symm
    · exact (congrArg (fun x => (ht.aevalEquivField x : Ω)) (hi.aevalEquivField.symm_apply_apply _)).trans
        ((ht.aevalEquivField_algebraMap_apply_coe _).trans (aeval_X _ _))
  refine ⟨j.restrictScalars k ∘ y, (reduction_valuation_roth.zeta_theta_valuation_subring.transcendence_degree_comap_rename _ y).trans (reduction_valuation_roth.zeta_theta_valuation_subring.transcendence_degree_comap_rename v y).symm, e1, fun i => ?_⟩
  rw [← e1]
  exact (polynomial_data_structure.independence_descend (t := y ∘ e) (a := y i) v (ha i)).map (j.restrictScalars k)
theorem minimal_primes_card_bound [CharZero k] (hT : 2 ≤ T) (hS : filtered_ring_structure_witt_verschiebung_filtration S T) (s : Finset (Ideal (MvPolynomial ι k)))
    (hs : ↑s ⊆ (Ideal.span S).minimalPrimes) : s.card ≤ T ^ (2 * Fintype.card ι) := by
  classical
  obtain ⟨K, _, _, _, x, hx⟩ := reduction_valuation_roth.D.evaluation_2 (k := k) (ι := ι) Ideal.isPrime_bot
  have h := fun I : Finset ι => main_assembly (one_le_two.trans hT) hS (fun i : I => X i.1)
    (fun i => (totalDegree_X _).trans_le (by omega)) fun i : I => x i
  refine (Finset.card_le_card (t := Finset.univ.biUnion fun I => (finite_of_encard_le_coe (h I)).toFinset.image (witt_ideal k))
    fun Q hQ => ?_).trans ((Finset.card_biUnion_le_card_mul _ _ (T ^ Fintype.card ι) fun I _ => Finset.card_image_le.trans
      (Nat.cast_le.1 ((Finite.encard_eq_coe_toFinset_card _).ge.trans (h I)))).trans ?_)
  · obtain ⟨L, _, _, _, z, rfl⟩ := reduction_valuation_roth.D.evaluation_2 (hs hQ).1.1
    obtain ⟨I, -, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := alg_indep_extend_to_maximal (k := k) z (J := ∅) algebraicIndependent_empty_type
    obtain ⟨z', a, b, c⟩ := sum_map_id_inl (z := z) ((↑) : I → ι) choice_I2_lower_bound choice_alpha_exponential_bound ((algebraicIndependent_iff.2 fun P h => hx.le (mem_kernel_iff_aeval_zero.2 h)).comp
      ((↑) : I → ι) Subtype.val_injective)
    exact Finset.mem_biUnion.2 ⟨I, Finset.mem_univ _, Finset.mem_image.2 ⟨z', (Finite.mem_toFinset _).2
      ⟨top_iff_adjoin_eq_top.2 (by rw [a]; exact hs hQ), by simp only [aeval_X]; exact b, c⟩, a⟩⟩
  · rw [Finset.card_univ, Fintype.card_finset, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hT _)
theorem main_result_unqualified : field_torsion_bound := fun ι _ => ⟨2 * Fintype.card ι, fun T S hT hS =>
  ⟨((Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _).toFinset, minimal_primes_card_bound hT hS _ (by simp),
    fun Ω _ _ z hz => (Finite.mem_toFinset _).2 (top_iff_adjoin_eq_top.1 hz), fun a ha => by
      haveI : (witt_ideal dual_algebraic_closure_Q a).IsPrime := RingHom.ker_isPrime _
      obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := witt_ideal dual_algebraic_closure_Q a) (Ideal.span_le.2 ha)
      obtain ⟨L, _, _, _, z, rfl⟩ := reduction_valuation_roth.D.evaluation_2 hQ.1.1
      exact ⟨L, _, _, ‹_›, z, top_iff_adjoin_eq_top.2 hQ, le⟩⟩⟩

end
end height_chain_conjectures.K

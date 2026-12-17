import Proofs.shift_invariant_sequences

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth.flattening_exists
open MvPolynomial IntermediateField bounded_height_and_index
noncomputable section
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {S : geometric_setup_reduction_valuation_roth k} {O V : ValuationSubring Ω}
  {x x' : S.ι → Ω} {y y' : ℤ → S.ι → Ω} {D D' : Ideal S.R}

omit [IsAlgClosed k] in
theorem surjective_alg_hom_trdeg_bound {A A' : Type} [CommRing A] [CommRing A'] [IsDomain A] [IsDomain A'] [Algebra k A] [Algebra k A']
    (φ : A →ₐ[k] A') (hφ : Function.Surjective φ) {g : A} (hg : g ≠ 0) (h0 : φ g = 0) :
    Algebra.trdeg k A' + 1 ≤ Algebra.trdeg k A := by
  obtain ⟨ι, x', hx'⟩ := exists_isTranscendenceBasis' k A'
  choose x hx using fun i => hφ (x' i)
  have e : φ ∘ x = x' := funext hx
  have hi : AlgebraicIndependent k x := AlgebraicIndependent.of_comp φ (e ▸ hx'.1)
  have ht : Transcendental (Algebra.adjoin k (Set.range x)) g := fun ha => by
    obtain ⟨⟨r, hr⟩, h1, c, h2⟩ := ha.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hg)
    rw [Algebra.adjoin_range_eq_range_aeval] at hr
    obtain ⟨P, rfl⟩ := hr
    have h3 : φ (aeval x P) = φ (g * c) := congrArg φ h2
    rw [map_mul, h0, zero_mul, comp_aeval_apply, show (fun i => φ (x i)) = x' from e] at h3
    have := hx'.1.eq_zero_of_aeval_eq_zero P h3
    subst this
    exact h1 (Subtype.ext (map_zero _))
  have := (AlgebraicIndependent.option_iff.2 ⟨hi, ht⟩).cardinalMk_le_trdeg
  rwa [Cardinal.mk_option, hx'.cardinalMk_eq_trdeg] at this

theorem rank_range_invariance (h : S.is_pull_family x) : sqrt_eight_lambda_eta k (Set.range (S.primrec_fst_of_tuple x)) = sqrt_eight_lambda_eta k (Set.range x) := by
  have hle : S.subfield_gen (S.primrec_fst_of_tuple x) ≤ S.subfield_gen x := adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩; exact algebra_adjoin_le_adjoin _ _ (iterated_transform_in_adjoin x 1 i))
  have h1 : Algebra.IsAlgebraic (S.subfield_gen (S.primrec_fst_of_tuple x)) (extendScalars hle) := by
    rw [show extendScalars hle = adjoin (S.subfield_gen (S.primrec_fst_of_tuple x)) (Set.range x) from extendScalars_adjoin hle]
    refine isAlgebraic_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (S.subfield_gen (S.primrec_fst_of_tuple x)).toSubalgebra)
      (algebra_adjoin_le_adjoin _ _) (S.integral_element_under_transform h i).isAlgebraic).isIntegral
  exact trdeg_eq_of_algebraic_extension_galois_automorphism_kernel_invariance k (S.subfield_gen (S.primrec_fst_of_tuple x)) (extendScalars hle)

theorem prime_ideal_dimension_existence (S : geometric_setup_reduction_valuation_roth k) : ∃ dim : Ideal S.R → ℕ, ∀ D : Ideal S.R, D.IsPrime → S.I ≤ D →
    dim D ≤ S.n + S.M ∧ dim (S.push D) = dim D ∧ (S.is_good_prime D ↔ dim D + 1 = S.n) ∧
      ∀ D' : Ideal S.R, D'.IsPrime → D < D' → dim D' < dim D := by
  have hb : ∀ D : Ideal S.R, Algebra.trdeg k (S.R ⧸ D) ≤ (S.n + S.M : ℕ) := fun D => by
    refine (trdeg_le_of_surjective (Ideal.Quotient.mkₐ k D) Ideal.Quotient.mk_surjective).trans ?_
    rw [MvPolynomial.trdeg_of_isDomain]; simp
  choose dim hd using fun D => Cardinal.lt_aleph0.1 ((hb D).trans_lt (Cardinal.natCast_lt_aleph0))
  refine ⟨dim, fun D h1 h2 => ⟨by have := hb D; rw [hd] at this; exact_mod_cast this, ?_, ?_, fun D' h3 h4 => ?_⟩⟩
  · obtain ⟨K, _, _, _, z, rfl⟩ := bounded_point_existence h1
    have := rank_range_invariance (S := S) (x := z) h2
    rw [← (trdeg_ring_hom_image_eq _).2, ← (trdeg_ring_hom_image_eq _).1, ← (trdeg_ring_hom_image_eq _).2, ← (trdeg_ring_hom_image_eq _).1, S.commutation_of_transform_and_push, hd, hd] at this
    exact_mod_cast this
  · rw [geometric_setup_reduction_valuation_roth.is_good_prime, hd]
    exact ⟨fun h => by exact_mod_cast h.2.2, fun h => ⟨h1, h2, by exact_mod_cast h⟩⟩
  · obtain ⟨g, a1, a2⟩ := SetLike.exists_of_lt h4
    have := surjective_alg_hom_trdeg_bound (Ideal.Quotient.factorₐ k h4.le) (Ideal.Quotient.factor_surjective h4.le)
      (g := Ideal.Quotient.mk D g) (fun h => a2 (Ideal.Quotient.eq_zero_iff_mem.1 h))
      (Ideal.Quotient.eq_zero_iff_mem.2 a1)
    rw [hd, hd] at this
    exact_mod_cast this
theorem periodic_chain_existence (hS : S.chain_and_tails_property) {π : ℕ} (hπ : 0 < π) : ∃ c : epsilon_function_data S.R, c.I = S.I ∧
    (∀ j D, c.Φ^[j] D = S.push^[j * π] D) ∧ ∀ a D, c.ε a D = S.implies_loc (a * π) D := by
  obtain ⟨G, -, hG⟩ := S.exists_generator_for_iterated_push π hπ
  obtain ⟨dim, hd⟩ := prime_ideal_dimension_existence S
  have e : Ideal.comap (bind₁ G : S.R →ₐ[k] S.R).toRingHom = S.push^[π] := funext fun D => (hG D).symm
  have e' : ∀ j D, (Ideal.comap (bind₁ G : S.R →ₐ[k] S.R).toRingHom)^[j] D = S.push^[j * π] D := fun j D => by
    rw [e, ← Function.iterate_mul, mul_comm]
  have hd' : ∀ (l : ℕ) (D : Ideal S.R), D.IsPrime → S.I ≤ D → dim (S.push^[l] D) = dim D := fun l D h1 h2 => by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', (hd _ (push_iterate_preserves_prime_and_valuation h1 h2 l).1 (push_iterate_preserves_prime_and_valuation h1 h2 l).2.1).2.1, ih]
  refine ⟨⟨(bind₁ G : S.R →ₐ[k] S.R).toRingHom, S.I, fun a D => S.implies_loc (a * π) D, dim, S.d ^ (π * S.n), S.n + S.M,
    ?_, fun D h1 h2 => ?_, fun a b D h1 h2 => ?_, fun a D h1 h2 => (localization_prime_bound hS _ h1 h2).2.1, fun a D h1 h2 => ?_,
    fun a D D' h1 h2 h3 h4 => S.loc_monotone_in_refinement hS h1 h2 h3 h4 (localization_prime_bound hS _ h1 h3).1 (localization_prime_bound hS _ h2 (h3.trans h4)).1,
    fun a D h1 h2 => ?_, fun D h1 h2 => (hd D h1 h2).1, fun D h1 h2 => ?_,
    fun D D' h1 h2 h3 h4 => (hd D h1 h3).2.2.2 D' h2 h4⟩, rfl, e', fun _ _ => rfl⟩
  · rw [e, iterate_push_fixes_identity]
  · rw [zero_mul]; exact (valuation_multiplicative_in_exponent hS h1 h2 0 0).2
  · rw [e', add_mul]; exact (valuation_multiplicative_in_exponent hS h1 h2 _ _).1
  · rw [← pow_mul, mul_comm (π * S.n), ← mul_assoc]; exact (localization_prime_bound hS _ h1 h2).2.2.1
  · obtain ⟨ρ, a1, a2⟩ := S.exists_element_outside_all_prime_extensions hS h1 h2 (localization_prime_bound hS (a * π) h1 h2).1
    exact ⟨ρ, a1, fun D' box_power box_scalar_multiple card_le_two_pow_threshold => (localization_prime_bound hS _ box_power (h2.trans box_scalar_multiple)).2.2.2 _ (a2 D' box_power box_scalar_multiple card_le_two_pow_threshold)⟩
  · rw [e]; exact hd' π D h1 h2
theorem maximal_ideal_uniqueness (h : S.is_good_prime D) (h' : S.is_good_prime D') (hle : D ≤ D') : D = D' := by
  obtain ⟨dim, hd⟩ := prime_ideal_dimension_existence S
  by_contra kernel_nonzero
  have a := (hd D h.1 h.2.1).2.2
  have a1 := a.1.1 h
  have a2 := (hd D' h'.1 h'.2.1).2.2.1.1 h'
  have := a.2 D' h'.1 (lt_of_le_of_ne hle kernel_nonzero)
  omega
theorem nat_cast_nonzero_in_field (hS : S.chain_and_tails_property) {r : ℕ} (h0 : 0 < r) (hr : r ≤ S.d ^ S.n) : (r : k) ≠ 0 := fun h => by
  have hd := (ringChar.spec k r).1 h
  have hp : (ringChar k).Prime := CharP.char_prime_of_ne_zero k (fun e => by rw [e] at hd; omega)
  obtain ⟨L, _, _, w, hw, -⟩ := S.gen_from_step_converse
  have h1 := hS _ hp ((ringChar.spec k _).2 dvd_rfl) L w hw
  have hle : adjoin k (Set.range fun i => w (.inl i)) ≤ S.subfield_gen w :=
    adjoin.mono k _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
  have h2 : FiniteDimensional (adjoin k (Set.range fun i => w (.inl i))) (extendScalars hle) := by
    rw [show extendScalars hle = adjoin _ (Set.range w) from extendScalars_adjoin hle]
    refine finiteDimensional_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (adjoin k (Set.range fun i => w (.inl i))).toSubalgebra)
      (algebra_adjoin_le_adjoin _ _) (integral_element_under_hypothesis (implies_valuation_adjoin_integrality_automorphism hw) i).isAlgebraic).isIntegral
  rw [relfinrank_eq_finrank_of_le hle] at h1
  have h3 := Nat.le_mul_of_pos_left (S.d ^ S.n) 
    (Module.finrank_pos (R := adjoin k (Set.range fun i => w (.inl i))) (M := extendScalars hle))
  have := Nat.le_of_dvd h0 hd
  omega
theorem valuation_automorphism_fixpoint [IsAlgClosed Ω] (hS : S.chain_and_tails_property) (hV : Over k V) (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ a, a ≠ 0 → V.valuation (τ a - a) < V.valuation a) (h : S.field_data x) (l : ℕ)
    (hl : τ ∘ S.primrec_fst_of_tuple^[l] x = S.primrec_fst_of_tuple^[l] x) : τ ∘ x = x := by
  induction l generalizing x with
  | zero => exact hl
  | succ l ih =>
    have hg := (S.algebraic_independence_iff_after (implies_valuation_adjoin_integrality_automorphism h)).2 h
    have h1 := ih hg hl
    have hf := S.fiber_of_relation_finite 1 (S.primrec_fst_of_tuple x)
    have hc := S.ncard_shift_preimage_set hS 1 hg
    rw [one_mul, Set.ncard_eq_toFinset_card _ hf] at hc
    have hp : ∀ n : ℕ, ⇑(τ ^ n) ∘ S.primrec_fst_of_tuple x = S.primrec_fst_of_tuple x := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ]; exact (congrArg (⇑(τ ^ n) ∘ ·) h1).trans ih
    obtain ⟨a, ha, b, hb, kernel_nonzero, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (S.d ^ S.n + 1))
      (t := hf.toFinset) (by rw [hc, Finset.card_range]; omega) (f := fun n => ⇑(τ ^ n) ∘ x) fun n _ => by
        rw [Set.Finite.coe_toFinset]
        exact ⟨invariant_under_automorphism (implies_valuation_adjoin_integrality_automorphism h) _, (iterate_commutes_with_automorphism _ x 1).trans (hp n)⟩
    wlog hab : a < b generalizing a b
    · exact this b hb a ha kernel_nonzero.symm e.symm (by omega)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [Finset.mem_range] at hb
    funext i
    refine fixed_point_of_contractive_automorphism hV τ hτ (nat_cast_nonzero_in_field hS (Nat.succ_pos r) (by omega)) ((τ ^ a).injective ?_)
    have := congrFun e i
    rw [add_assoc, pow_add] at this
    exact this.symm
theorem good_prime_has_element_outside_ideal (h : S.is_good_prime D) : ∃ g ∈ D, g ∉ S.I := by
  refine SetLike.exists_of_lt (lt_of_le_of_ne h.2.1 fun e => ?_)
  obtain ⟨L, _, _, w, hw, -⟩ := S.gen_from_step_converse
  have h1 := h.2.2
  rw [← e, ← hw, (trdeg_ring_hom_image_eq w).1, (trdeg_ring_hom_image_eq w).2, (S.spanning_set_iff_vanishing (implies_valuation_adjoin_integrality_automorphism hw)).1 hw] at h1
  have : S.n + 1 = S.n := by exact_mod_cast h1
  omega
theorem exists_close_index {A : Set (Ideal S.R)} (hA : A.Finite) (h : ∀ D ∈ A, S.is_good_prime D) : ∃ g ∉ S.I, ∀ D ∈ A, g ∈ D := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨1, (Ideal.ne_top_iff_one _).1 S.prime.ne_top, fun _ h => h.elim⟩
  | @insert D A _ _ ih =>
    obtain ⟨g, h1, h2⟩ := ih fun D hD => h D (Or.inr hD)
    obtain ⟨g', h3, h4⟩ := good_prime_has_element_outside_ideal (h D (Or.inl rfl))
    refine ⟨g * g', fun h => (S.prime.mem_or_mem h).elim h1 h4, ?_⟩
    rintro D' (rfl | hD')
    · exact D'.mul_mem_left _ h3
    · exact D'.mul_mem_right _ (h2 D' hD')
theorem push_preimage_finite_nonempty (h : S.is_good_prime D) (l : ℕ) :
    {D' | S.is_good_prime D' ∧ S.push^[l] D' = D}.Finite ∧ {D' | S.is_good_prime D' ∧ S.push^[l] D' = D}.Nonempty := by
  constructor
  · have hm : ∀ (l : ℕ) (g : S.R) (D : Ideal S.R), g ∈ S.push^[l] D ↔ (bind₁ S.F)^[l] g ∈ D := fun l => by
      induction l with
      | zero => exact fun _ _ => Iff.rfl
      | succ l ih => intro g D; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']; rfl
    obtain ⟨g, h1, h2⟩ := good_prime_has_element_outside_ideal h
    refine (S.finite_primes_with_containing_element (g := (bind₁ S.F)^[l] g) fun h => h2 ?_).subset fun D' hD' => ⟨hD'.1, (hm _ _ _).1 ?_⟩
    · rw [← iterate_push_fixes_identity S l]; exact (hm _ _ _).2 h
    · rw [hD'.2]; exact h1
  · induction l with
    | zero => exact ⟨D, h, rfl⟩
    | succ l ih =>
      obtain ⟨D', h1, h2⟩ := ih
      obtain ⟨K, _, _, _, z, rfl⟩ := bounded_point_existence h1.1
      obtain ⟨w, h3, rfl⟩ := S.mvpoly_eq_sum_monomials_from_support (z := z) h1.2.1
      rw [S.commutation_of_transform_and_push] at h1 h2
      exact ⟨witt_ideal k w, (S.push_preserves_for_prime_containing_I (RingHom.ker_isPrime _) h3).1 h1, h2⟩
theorem solution_set_finite_galois_automorphism_kernel_invariance [IsAlgClosed Ω] (hS : S.chain_and_tails_property) (sym_implies : S.polynomial_data_structure Ω) (E : IntermediateField k Ω) [IsAlgClosed E] (hV : Over k V)
    (h : S.field_data x) (hx : ∀ i, x i ∈ V) {m : ℕ} (hm : sqrt_eight_lambda_eta E (Set.range x) = m) {u : Fin m → S.ι} (hu : valuation_congruence_condition_reduction_valuation_roth V E (x ∘ u)) :
    (S.equivalence_class_with_valuation_membership E V x).Finite := by
  have ha := is_algebraic_of_composition hu hm (sym_implies x h)
  have hg : ∀ w ∈ S.equivalence_class_with_valuation_membership E V x, S.field_data w := fun w hw => (ker_eq_descends_to_subfield le_rfl hw.1).2.trans h
  have H : ∀ w ∈ S.equivalence_class_with_valuation_membership E V x, ∃ (j : Ω ≃ₐ[k] Ω) (v : S.ι → Ω), (∀ a, a ≠ 0 → V.valuation (j a - a) < V.valuation a) ∧
      w = j ∘ v ∧ ∃ τ : Ω ≃ₐ[k] Ω, (∀ a ∈ (E ⊔ fderiv_comp_T_n k (x ∘ u) : IntermediateField k Ω), τ a = a) ∧ v = τ ∘ x := by
    intro w hw
    obtain ⟨ρ, h1, rfl⟩ := automorphism_extending_kernel_eq E hw.1.symm (sym_implies x h) (sym_implies w (hg w hw))
    obtain ⟨l, hl⟩ := hw.2
    obtain ⟨η, h2, h3⟩ := extend_integral_closure_equiv_alg_closed hV ha ρ (automorphism_preserves_valuation_on_adjoined_field hu (fun a => hx _) ρ h1 fun a => hl.2.2 (u a))
    refine ⟨ρ * η, η.symm ∘ x, fun a h0 => ?_, by funext i; simp, η.symm, fun a ha => η.symm_apply_eq.2 (h2 a ha).symm, rfl⟩
    obtain ⟨θ, box_power, box_scalar_multiple⟩ := valuation_realized_by_algebraic_element hu (fun a => hx _) ha a
    have card_le_two_pow_threshold : V.valuation θ ≠ 0 := by rw [← box_scalar_multiple]; simpa using h0
    have := h3 (a / θ) ((V.valuation_le_one_iff _).1 (by rw [map_div₀, box_scalar_multiple, div_self card_le_two_pow_threshold]))
    rw [map_div₀, map_div₀, h2 θ ((le_sup_left : E ≤ _) box_power), h1 θ box_power, ← sub_div, map_div₀,
      div_lt_one₀ (zero_lt_iff.2 card_le_two_pow_threshold), ← box_scalar_multiple] at this
    exact this
  choose! j v h1 h2 h3 using H
  refine Set.Finite.of_finite_image (f := v) ((orbit_of_tuple_finite _ x fun i => ha.1 _).subset ?_) fun w hw w' hw' e => ?_
  · rintro _ ⟨w, hw, rfl⟩; exact h3 w hw
  have e1 : ⇑(j w * (j w').symm) ∘ w' = w := by
    funext i
    rw [congrFun (h2 w hw) i, e, Function.comp_apply, congrFun (h2 w' hw') i]; simp
  obtain ⟨l, hl⟩ := hw.2
  obtain ⟨l', hl'⟩ := hw'.2
  rw [← e1]
  refine valuation_automorphism_fixpoint hS hV _ (fun a h0 => ?_) (hg w' hw') (l + l') ?_
  · obtain ⟨b, rfl⟩ := (j w').surjective a
    have index_three : b ≠ 0 := fun h => h0 (by rw [h, map_zero])
    have box_power := h1 w' hw' b index_three
    have := V.valuation.map_sub_lt (h1 w hw b index_three) box_power
    rw [V.valuation.map_eq_of_sub_lt box_power]
    simpa using this
  · rw [← iterate_commutes_with_automorphism, e1, (ball_monotone_in_radius_galois_automorphism_kernel_invariance (Nat.le_add_right l l') hl).2.1, (ball_monotone_in_radius_galois_automorphism_kernel_invariance (Nat.le_add_left l' l) hl').2.1]
theorem abs_val [IsAlgClosed Ω] (hS : S.chain_and_tails_property) (h : S.compatible_shift_sequences y y') {b : ℤ} (hc : valuation_ideal_condition O (y b) D) (hc' : valuation_ideal_condition O (y' b) D')
    (hD : S.is_good_prime D) (hD' : S.is_good_prime D') (hf : S.independent_pair_structure S.domain_conditions D') (hu : ∃ u, S.not_locally_trivial (S.push^[u] D)) :
    ∃ u, S.not_locally_trivial (S.push^[u] D') := by
  by_contra hn
  obtain ⟨u, hu⟩ := hu
  obtain ⟨l, hl⟩ := closed_under h b
  have h1 : ∀ t, S.implies_loc t D' = 1 := fun t => by
    induction t with
    | zero => exact (valuation_multiplicative_in_exponent hS hD'.1 hD'.2.1 0 0).2
    | succ t ih =>
      have a := push_iterate_preserves_prime_and_valuation hD'.1 hD'.2.1 t
      rw [(valuation_multiplicative_in_exponent hS hD'.1 hD'.2.1 t 1).1, ih, (localization_prime_bound hS 1 a.1 a.2.1).2.2.2 1 (not_not.1 fun h => hn ⟨t, h⟩)]
  obtain ⟨p, p1, p2, main_composite_result_height_bounds, -, primrec2_pair_fst, -⟩ := S.valuation_group_generated_by_uniformizer_with_ramification hS (h.h_shift_invariant.1 b) hD hc (localization_prime_bound hS (u + (1 + l)) hD.1 hD.2.1).1
  obtain ⟨q, -, -, ev_negation_identity, existence_of_z_v_t_pi, -, a, field_extension_rational_function_closure, pointwise_has_witness⟩ :=
    S.valuation_group_generated_by_uniformizer_with_ramification hS (h.h_shift_invariant_2.1 b) hD' hc' (localization_prime_bound hS (u + (1 + l)) hD'.1 hD'.2.1).1
  rw [h1, pow_one] at pointwise_has_witness
  rw [hl _ (by omega)] at field_extension_rational_function_closure
  obtain ⟨c, c1, c2⟩ := geometric_setup_reduction_valuation_roth.compatible_shift_sequences.weight_join_bound S hS (geometric_setup_reduction_valuation_roth.compatible_shift_sequences.symm S hS h) b O hD' hc' hf p
    ((le_sup_right : _ ≤ S.subfield_gen (y' b) ⊔ S.subfield_gen (y b)) p1)
  have p0 : O.valuation p ≠ 0 := by simpa using main_composite_result_height_bounds
  obtain ⟨n, e1⟩ := existence_of_z_v_t_pi c c1 fun h => p0 (by rw [c2, h, map_zero])
  obtain ⟨n', e2⟩ := primrec2_pair_fst a field_extension_rational_function_closure fun h => ev_negation_identity (by rw [h, map_zero] at pointwise_has_witness; simpa using pointwise_has_witness.symm)
  rw [← c2, ← pointwise_has_witness, e2, ← zpow_mul, mul_assoc] at e1
  have phi_preserves_sum_condition : (1 : ℤ) = _ := zpow_right_injective₀ (zero_lt_iff.2 p0) p2.ne ((zpow_one _).trans e1)
  have bounded_rational_projection_from_linear_map := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) phi_preserves_sum_condition.symm
  have a := push_iterate_preserves_prime_and_valuation hD.1 hD.2.1 u
  rw [Nat.cast_eq_one, (valuation_multiplicative_in_exponent hS hD.1 hD.2.1 _ _).1, (valuation_multiplicative_in_exponent hS a.1 a.2.1 _ _).1] at bounded_rational_projection_from_linear_map
  have bounded_height_and_index_main_implication := (localization_prime_bound hS 1 a.1 a.2.1).1
  rw [Nat.eq_one_of_mul_eq_one_right (Nat.eq_one_of_mul_eq_one_left bounded_rational_projection_from_linear_map)] at bounded_height_and_index_main_implication
  exact hu bounded_height_and_index_main_implication

theorem orbit_finite_set_bounded_gap {α : Type} (f : α → α) {c : α} (hw : (Set.range fun j : ℕ => f^[j] c).Infinite) {K : Set α}
    (hK : K.Finite) : ∃ a : ℕ, ∀ κ ∈ K, ∀ l j, f^[l] κ = f^[j] c → l ≤ j + a ∧ j ≤ l + a := by
  have h0 : ∀ i j, i < j → f^[i] c ≠ f^[j] c := fun i j hij e => hw (((Set.finite_Iio j).image fun j => f^[j] c).subset (by
    rintro _ ⟨t, rfl⟩
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < j
      · exact ⟨t, ht, rfl⟩
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 ht)
        have := ih (r + i) (by omega)
        simpa only [Function.iterate_add_apply, e] using this))
  have h1 : ∀ i j, f^[i] c = f^[j] c → i = j := fun i j e => by
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (h0 i j h), h, absurd e.symm (h0 j i h)]
  refine ((Filter.eventually_all_finite hK (l := Filter.atTop)).2 fun κ _ => ?_).exists
  by_cases h : ∃ l j, f^[l] κ = f^[j] c
  · obtain ⟨l₀, j₀, e₀⟩ := h
    filter_upwards [Filter.eventually_ge_atTop (l₀ + j₀)] with a ha l j e
    have := h1 (l₀ + j) (l + j₀) (by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, ← e, ← e₀, ← Function.iterate_add_apply,
        ← Function.iterate_add_apply, add_comm])
    omega
  · exact Filter.Eventually.of_forall fun a l j e => absurd ⟨l, j, e⟩ h
theorem tag_of (hS : S.chain_and_tails_property) {c : Ideal S.R} (hc : S.is_good_prime c) (hw : (Set.range fun j : ℕ => S.push^[j] c).Infinite) {g : S.R}
    (hg : g ∉ S.I) : ∃ h ∉ S.I, ∃ (D : Ideal S.R) (i : ℕ), S.is_good_prime D ∧ S.push^[i] D = c ∧ g ∉ D ∧
      ∀ (D' : Ideal S.R) (l : ℕ), S.is_good_prime D' → S.push^[l] D' = S.push^[l] D →
        S.independent_pair_structure S.domain_conditions D' ∧ ((∃ u, S.not_locally_trivial (S.push^[u] D')) → h ∈ D') := by
  obtain ⟨a, ha⟩ := orbit_finite_set_bounded_gap S.push hw ((special_primes_are_finite hS).union (S.finite_primes_with_containing_element hg))
  obtain ⟨D, h1, h2⟩ := (push_preimage_finite_nonempty hc (a + 1)).2
  obtain ⟨p, p1, p2⟩ := exists_close_index ((special_primes_are_finite hS).biUnion fun κ hκ => (Set.finite_Iic (a + 1 + a)).biUnion fun u _ =>
    (push_preimage_finite_nonempty hκ.1 u).1) fun D hD => by
      simp only [Set.mem_iUnion] at hD
      obtain ⟨_, _, _, _, h⟩ := hD
      exact h.1
  refine ⟨p, p1, D, a + 1, h1, h2, fun h => ?_, fun D' l h3 h4 => ?_⟩
  · have := ha D (Or.inr ⟨h1, h⟩) (a + 1) 0 h2
    omega
  have e : S.push^[a + 1 + l] D' = S.push^[l] c := by
    rw [Function.iterate_add_apply, h4, ← h2, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  constructor
  · rintro j _ ⟨κ, hκ, rfl⟩ rfl
    have := ha κ (Or.inl hκ) (a + 1 + l + (j + 1)) l (by rw [Function.iterate_add_apply]; exact e)
    omega
  · rintro ⟨u, hu⟩
    have hκ : S.is_good_prime (S.push^[u] D') ∧ _ := ⟨(push_iterate_preserves_prime_and_valuation h3.1 h3.2.1 u).2.2.2 h3, hu⟩
    have := ha _ (Or.inl hκ) (a + 1 + l) (u + l) (by
      rw [Function.iterate_add_apply _ u, ← e, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm])
    exact p2 D' (Set.mem_biUnion hκ (Set.mem_biUnion (x := u) (show u ≤ a + 1 + a by omega) ⟨h3, rfl⟩))

end
end reduction_valuation_roth.flattening_exists

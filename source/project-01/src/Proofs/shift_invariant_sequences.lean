import Proofs.valuation_extension_criterion
import Proofs.prime_ideal_comap_iteration

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth.flattening_exists
open MvPolynomial IntermediateField bounded_height_and_index
noncomputable section
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {S : geometric_setup_reduction_valuation_roth k} {O V : ValuationSubring Ω}
  {x x' : S.ι → Ω} {y y' : ℤ → S.ι → Ω} {D D' : Ideal S.R}

theorem localization_prime_bound (hS : S.chain_and_tails_property) (l : ℕ) (h : D.IsPrime) (h' : S.I ≤ D) : S.Loc l D (S.implies_loc l D) ∧ 0 < S.implies_loc l D ∧
    S.implies_loc l D ≤ S.d ^ (l * S.n) ∧ ∀ e, S.Loc l D e → S.implies_loc l D = e := by
  obtain ⟨e, h1, h2, h3, h4⟩ := S.exists_loc_at_point hS l h h'
  have : S.implies_loc l D = e := h4 _ (Nat.sInf_mem (s := {e | S.Loc l D e}) ⟨e, h3⟩)
  rw [this]
  exact ⟨h3, h1, h2, fun e' he => (h4 e' he).symm⟩
theorem push_iterate_preserves_prime_and_valuation (h : D.IsPrime) (h' : S.I ≤ D) (l : ℕ) : (S.push^[l] D).IsPrime ∧ S.I ≤ S.push^[l] D ∧
    (S.is_good_prime (S.push^[l] D) ↔ S.is_good_prime D) := by
  induction l with
  | zero => exact ⟨h, h', Iff.rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1
    exact ⟨Ideal.comap_isPrime _ _, fun P hP => ih.2.1 (S.maps P hP), (S.push_preserves_for_prime_containing_I ih.1 ih.2.1).trans ih.2.2⟩
theorem valuation_multiplicative_in_exponent (hS : S.chain_and_tails_property) (h : D.IsPrime) (h' : S.I ≤ D) (a b : ℕ) :
    S.implies_loc (a + b) D = S.implies_loc a D * S.implies_loc b (S.push^[a] D) ∧ S.implies_loc 0 D = 1 := by
  have hp := push_iterate_preserves_prime_and_valuation h h' a
  refine ⟨(localization_prime_bound hS _ h h').2.2.2 _ (S.localization_composition hS (localization_prime_bound hS a h h').1 (localization_prime_bound hS b hp.1 hp.2.1).1), ?_⟩
  have := localization_prime_bound hS 0 h h'
  have h2 := this.2.2.1
  rw [zero_mul, pow_zero] at h2
  exact le_antisymm h2 this.2.1
omit [IsAlgClosed k] in
theorem aeval_in_over_ring {ι : Type} {t : ι → Ω} (hO : Over k O) (ht : ∀ i, t i ∈ O) (P : MvPolynomial ι k) : aeval t P ∈ O :=
  integral_element_in_valuation_subring_derivation_conductor_valuation hO ht (aeval_is_integral_valuation_adjoin_integrality_automorphism t P)
omit [IsAlgClosed k] in
theorem oval_shift_preserved_under_push (h : valuation_ideal_condition O x D) (l : ℕ) : valuation_ideal_condition O (S.primrec_fst_of_tuple^[l] x) (S.push^[l] D) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨ih.1, fun i => aeval_in_over_ring ih.1 ih.2.1 _, fun P => (ih.2.2 (bind₁ S.F P)).trans ?_⟩
    rw [aeval_bind₁]; rfl
omit [IsAlgClosed k] in
theorem shift_iterate_decomposition (h : S.is_shift_invariant_sequence y) (b : ℤ) (l : ℕ) : S.primrec_fst_of_tuple^[l] (y b) = y (b - l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, ← h.2 (b - (l + 1 : ℕ))]
    congr 2; push_cast; ring
omit [IsAlgClosed k] in
theorem closed_under (h : S.compatible_shift_sequences y y') (b : ℤ) : ∃ l₀ : ℕ, ∀ l ≥ l₀, S.primrec_fst_of_tuple^[l] (y' b) = S.primrec_fst_of_tuple^[l] (y b) := by
  obtain ⟨a, ha⟩ := h.meet
  refine ⟨(b - a).toNat, fun l hl => ?_⟩
  rw [shift_iterate_decomposition h.h_shift_invariant, shift_iterate_decomposition h.h_shift_invariant_2, show b - l = a - ((a - (b - l)).toNat : ℤ) by omega, ← shift_iterate_decomposition h.h_shift_invariant,
    ← shift_iterate_decomposition h.h_shift_invariant_2, ha]
theorem int_independent_of_index (h : S.is_pull_family x) (h' : S.is_pull_family x') {l l' : ℕ} (he : S.primrec_fst_of_tuple^[l] x = S.primrec_fst_of_tuple^[l'] x') (a : Ω) :
    IsIntegral (m_theorem k x) a ↔ IsIntegral (m_theorem k x') a := by
  have : ∀ (x : S.ι → Ω) (l : ℕ), S.is_pull_family x → (IsIntegral (m_theorem k x) a ↔ IsIntegral (m_theorem k (S.primrec_fst_of_tuple^[l] x)) a) := fun x l h =>
    ⟨transitivity_of_integral_over_adjoin (integral_over_iterated_adjoin_transform h l),
      transitivity_of_integral_over_adjoin fun j => isIntegral_algebraMap (x := (⟨_, iterated_transform_in_adjoin x l j⟩ : m_theorem k x))⟩
  rw [this x l h, this x' l' h', he]
omit [IsAlgClosed k] in
theorem mv_polynomial_stabilizes_to_univariate (P : MvPolynomial (ℤ × S.ι) k) : ∀ᶠ b in Filter.atTop, ∃ P' : S.R, ∀ w : ℤ → S.ι → Ω, S.is_shift_invariant_sequence w →
    aeval (fun p : ℤ × S.ι => w p.1 p.2) P = aeval (w b) P' := by
  have hX : ∀ (l : ℕ) (i), ∃ P' : S.R, ∀ x : S.ι → Ω, S.primrec_fst_of_tuple^[l] x i = aeval x P' := fun l => by
    induction l with
    | zero => exact fun i => ⟨X i, fun x => by simp⟩
    | succ l ih =>
      intro i
      obtain ⟨P, hP⟩ := ih i
      exact ⟨bind₁ S.F P, fun x => by rw [Function.iterate_succ_apply, hP, aeval_bind₁]; rfl⟩
  induction P using MvPolynomial.induction_on with
  | C a => exact Filter.Eventually.of_forall fun b => ⟨C a, fun w _ => by simp⟩
  | add p q hp hq =>
    filter_upwards [hp, hq] with b ⟨p', h1⟩ ⟨q', h2⟩
    exact ⟨p' + q', fun w hw => by rw [map_add, map_add, h1 w hw, h2 w hw]⟩
  | mul_X p n hp =>
    filter_upwards [hp, Filter.eventually_ge_atTop n.1] with b ⟨p', h1⟩ hb
    obtain ⟨q', h2⟩ := hX (b - n.1).toNat n.2
    refine ⟨p' * q', fun w hw => ?_⟩
    rw [map_mul, map_mul, h1 w hw, ← h2, shift_iterate_decomposition hw, aeval_X, show b - ((b - n.1).toNat : ℤ) = n.1 by omega]
theorem equivalent_sequences_related_by_automorphism [IsAlgClosed Ω] (sym_implies : S.polynomial_data_structure Ω) (h : S.is_shift_invariant_sequence y) (h' : S.is_shift_invariant_sequence y') :
    ∃ τ : Ω ≃ₐ[k] Ω, ∀ b, τ ∘ y b = y' b := by
  have ha : ∀ w : ℤ → S.ι → Ω, S.is_shift_invariant_sequence w → Algebra.IsAlgebraic (fderiv_comp_T_n k fun p : ℤ × S.ι => w p.1 p.2) Ω := fun w hw =>
    is_algebraic_extension_of_subfield (adjoin.mono k _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨(0, i), rfl⟩)) (sym_implies _ (hw.1 0))
  obtain ⟨τ, hτ⟩ := embeddings_differ_by_ring_aut (k := k) (Ideal.ext fun P => by
    obtain ⟨b, P', hP⟩ := (mv_polynomial_stabilizes_to_univariate (Ω := Ω) P).exists
    have := SetLike.ext_iff.1 ((h.1 b).trans (h'.1 b).symm) P'
    simp only [witt_ideal, RingHom.mem_ker] at this ⊢
    rw [hP y h, hP y' h', this]) (ha y h) (ha y' h')
  exact ⟨τ, fun b => funext fun i => congrFun hτ (b, i)⟩
omit [IsAlgClosed k] in
theorem algebraic_independence_preserved_under_field_embedding {ι L : Type} [Field L] [Algebra k L] (f : L →ₐ[k] Ω) (w : ι → L) : witt_ideal k (f ∘ w) = witt_ideal k w := by
  ext P
  simp only [witt_ideal, RingHom.mem_ker]
  rw [show aeval (f ∘ w) P = f (aeval w P) from (comp_aeval_apply w f P).symm, map_eq_zero]
omit [IsAlgClosed k] in
theorem algebraic_independence_preserved_under_automorphism {ι : Type} (τ : Ω ≃ₐ[k] Ω) (w : ι → Ω) : witt_ideal k (τ ∘ w) = witt_ideal k w := algebraic_independence_preserved_under_field_embedding (τ : Ω →ₐ[k] Ω) w
theorem shift_and_automorphism_preserves_sequence_property (h : S.is_shift_invariant_sequence y) (τ : Ω ≃ₐ[k] Ω) (c : ℤ) : S.is_shift_invariant_sequence fun b => τ ∘ y (b + c) := by
  refine ⟨fun b => (algebraic_independence_preserved_under_automorphism τ _).trans (h.1 _), fun b => ?_⟩
  show S.primrec_fst_of_tuple^[1] (τ ∘ y (b + 1 + c)) = τ ∘ y (b + c)
  rw [iterate_commutes_with_automorphism, shift_iterate_decomposition h]
  congr 2; push_cast; ring
theorem equivalence_preserved_under_automorphism_and_shift (hS : S.chain_and_tails_property) (h : S.compatible_shift_sequences y y') (τ : Ω ≃ₐ[k] Ω) (c : ℤ) :
    S.compatible_shift_sequences (fun b => τ ∘ y (b + c)) fun b => τ ∘ y' (b + c) :=
  geometric_setup_reduction_valuation_roth.compatible_shift_sequences.shift_transfer S hS h (shift_and_automorphism_preserves_sequence_property h.h_shift_invariant τ c) (shift_and_automorphism_preserves_sequence_property h.h_shift_invariant_2 τ c) c fun b => by
    rw [← Sum.comp_elim, algebraic_independence_preserved_under_automorphism]
omit [IsAlgClosed k] in
theorem sequence_equivalence_reflexive (h : S.is_shift_invariant_sequence y) : S.compatible_shift_sequences y y :=
  ⟨h, h, ⟨0, rfl⟩, ∅, Set.finite_empty, fun _ _ _ _ _ _ _ _ _ => ⟨fun a ha => ⟨a, ha, rfl⟩, fun a ha => ⟨a, ha, rfl⟩⟩⟩
theorem wronskian_criterion [IsAlgClosed Ω] (sym_implies : S.polynomial_data_structure Ω) (h : S.field_data x) (h' : S.field_data x') (hc : valuation_ideal_condition V x D) (hc' : valuation_ideal_condition O x' D') (hle : D ≤ D') :
    ∃ τ : Ω ≃ₐ[k] Ω, τ ∘ x = x' ∧ equiv_structure k x V (O.comap (τ : Ω →+* Ω)) := by
  obtain ⟨τ, hτ⟩ := embeddings_differ_by_ring_aut (k := k) (h.trans h'.symm) (sym_implies _ h) (sym_implies _ h')
  rw [← hτ] at hc'
  have h0 := (comap_equiv_ideal_iff τ _ _).2 hc'
  obtain ⟨ρ, h1, h2⟩ := gt_implies_trivial_gt (V := V) (O := O.comap (τ : Ω →+* Ω)) (m_theorem k x) (integral_closure_is_integrally_closed_valuation_adjoin_integrality_automorphism h) (is_algebraic_ring_hom_image_implies_field_hom_image (sym_implies _ h))
    (fun a ha => by obtain ⟨P, rfl⟩ := mem_ring_hom_image_iff_aeval.1 ha; exact aeval_in_over_ring hc.1 hc.2.1 P)
    (fun a ha => by obtain ⟨P, rfl⟩ := mem_ring_hom_image_iff_aeval.1 ha; exact aeval_in_over_ring h0.1 h0.2.1 P)
    (fun a ha ratio_le_sum_cross => by obtain ⟨P, rfl⟩ := mem_ring_hom_image_iff_aeval.1 ha; exact (h0.2.2 P).1 (hle ((hc.2.2 P).2 ratio_le_sum_cross)))
  refine ⟨τ * ρ, ?_, fun a ha ratio_le_sum_cross => (comap_valuation_lt_one_iff_valuation_adjoin_integrality_automorphism _ _ _).2 ((comap_valuation_lt_one_iff_valuation_adjoin_integrality_automorphism (τ : Ω →+* Ω) O (ρ a)).1 (h2 a ha ratio_le_sum_cross))⟩
  rw [← hτ]; funext i
  show τ (ρ (x i)) = τ (x i)
  rw [h1 _ (Algebra.subset_adjoin ⟨i, rfl⟩)]
theorem exists_valuation_equivalence [IsAlgClosed Ω] (sym_implies : S.polynomial_data_structure Ω) (h : S.field_data x) (hc : valuation_ideal_condition O x D') (hD : D.IsPrime) (hI : S.I ≤ D)
    (hle : D ≤ D') : ∃ V, valuation_ideal_condition V x D ∧ equiv_structure k x V O := by
  obtain ⟨V, hV⟩ := exists_valuation_subring_from_prime_ideal x hD (h.le.trans hI)
  obtain ⟨τ, h1, h2⟩ := wronskian_criterion sym_implies h h hV hc hle
  have h3 : ∀ i, τ.symm (x i) = x i := fun i => τ.symm_apply_eq.2 (congrFun h1 i).symm
  refine ⟨V.comap (τ.symm : Ω →+* Ω), (comap_equiv_ideal_iff τ.symm _ _).2 (by rwa [show τ.symm ∘ x = x from funext h3]),
    fun a ha ratio_le_sum_cross => ?_⟩
  have := (comap_valuation_lt_one_iff_valuation_adjoin_integrality_automorphism _ _ _).1 (h2 _ (map_subtype_integral h3 ha) ((comap_valuation_lt_one_iff_valuation_adjoin_integrality_automorphism _ _ _).1 ratio_le_sum_cross))
  simpa using this
theorem equivariant_map_lift (h : S.field_data x) (ha : Algebra.IsAlgebraic (S.subfield_gen x) Ω) : S.polynomial_data_structure Ω := fun x' h' => by
  have e1 := trdeg_add_eq k (S.subfield_gen x) (A := Ω)
  have e2 := trdeg_add_eq k (S.subfield_gen x') (A := Ω)
  have phi_preserves_sum_condition : Algebra.trdeg k (S.subfield_gen x) = S.n := (S.spanning_set_iff_vanishing (implies_valuation_adjoin_integrality_automorphism h)).1 h
  have bounded_rational_projection_from_linear_map : Algebra.trdeg k (S.subfield_gen x') = S.n := (S.spanning_set_iff_vanishing (implies_valuation_adjoin_integrality_automorphism h')).1 h'
  rw [trdeg_eq_zero (A := Ω), phi_preserves_sum_condition] at e1
  rw [bounded_rational_projection_from_linear_map, ← e1, add_comm, add_comm _ 0, Cardinal.add_nat_inj] at e2
  exact trdeg_eq_zero_iff.1 e2
theorem iterate_push_fixes_identity (S : geometric_setup_reduction_valuation_roth k) (l : ℕ) : S.push^[l] S.I = S.I := by
  obtain ⟨L, _, _, w, hw, -⟩ := S.gen_from_step_converse
  have := kernel_of_iterated_transform_eq_iterated_push w l
  rw [(condition_preserved_under_iterated_transform (implies_valuation_adjoin_integrality_automorphism hw) l).2 hw, hw] at this
  exact this.symm
theorem special_primes_are_finite (hS : S.chain_and_tails_property) : {c | S.is_good_prime c ∧ S.not_locally_trivial c}.Finite := by
  obtain ⟨Δ, h1, -, h2, -⟩ := S.determinant_valuation_factorization hS
  exact (S.finite_primes_with_containing_element (g := bind₁ S.F Δ) fun h => h1 ((iterate_push_fixes_identity S 1).le h)).subset fun c hc =>
    ⟨hc.1, h2 c hc.1.1 hc.1.2.1 hc.2⟩
omit [IsAlgClosed k] in
theorem ball_monotone_in_radius_galois_automorphism_kernel_invariance {l l' : ℕ} (h : l ≤ l') : S.of_target O l x ⊆ S.of_target O l' x := fun w hw => by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact ⟨hw.1, by rw [Function.iterate_add_apply, Function.iterate_add_apply, hw.2.1], hw.2.2⟩
theorem strict_measure_inequality_for_disjoint_balls [IsAlgClosed Ω] (hS : S.chain_and_tails_property) (h : S.field_data x) (hc : valuation_ideal_condition V x D) (hc' : valuation_ideal_condition O x D') (hb : equiv_structure k x V O) {l : ℕ}
    (h₁ : x' ∈ S.of_target O l x) (h₂ : x' ∉ S.of_target V l x) : S.implies_loc l D < S.implies_loc l D' := by
  have hX : ∀ (w : S.ι → Ω) (i), IsIntegral (m_theorem k w) (w i) := fun w i => by simpa using aeval_is_integral_valuation_adjoin_integrality_automorphism (k := k) w (X i)
  rw [← (localization_prime_bound hS l (prime_ideal_from_valuation_subring_valuation_adjoin_integrality_automorphism hc).1 ((implies_valuation_adjoin_integrality_automorphism h).trans (prime_ideal_from_valuation_subring_valuation_adjoin_integrality_automorphism hc).2)).1 Ω x V h hc,
    ← (localization_prime_bound hS l (prime_ideal_from_valuation_subring_valuation_adjoin_integrality_automorphism hc').1 ((implies_valuation_adjoin_integrality_automorphism h).trans (prime_ideal_from_valuation_subring_valuation_adjoin_integrality_automorphism hc').2)).1 Ω x O h hc']
  refine Set.ncard_lt_ncard ⟨fun w hw => ⟨hw.1, hw.2.1, fun i => hb _ ?_ (hw.2.2 i)⟩, fun hs => h₂ (hs h₁)⟩
    ((S.fiber_of_relation_finite l _).subset fun w hw => ⟨hw.1, hw.2.1⟩)
  exact ((int_independent_of_index hw.1 (implies_valuation_adjoin_integrality_automorphism h) hw.2.1 _).1 (hX w i)).sub (hX x i)
omit [IsAlgClosed k] in
theorem map_commutes_with_field_automorphism (τ : Ω ≃ₐ[k] Ω) (x : S.ι → Ω) : S.subfield_gen (τ ∘ x) = (S.subfield_gen x).map (τ : Ω →ₐ[k] Ω) := by
  rw [geometric_setup_reduction_valuation_roth.subfield_gen, geometric_setup_reduction_valuation_roth.subfield_gen, adjoin_map, Set.range_comp]; rfl
omit [IsAlgClosed k] in
theorem relation_invariant_under_automorphism (τ : Ω ≃ₐ[k] Ω) (h : S.definable_by_approx_fixed x x' D) : S.definable_by_approx_fixed (τ ∘ x) (τ ∘ x') D := by
  intro O D' h1 h2 h3 a ha
  rw [map_commutes_with_field_automorphism] at ha ⊢
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨r, b, hb, e⟩ := h _ D' h1 h2 ((comap_equiv_ideal_iff τ _ _).2 h3) a ha
  refine ⟨r, τ b, ⟨b, hb, rfl⟩, ?_⟩
  rw [← map_pow] at e
  have := le_antisymm ((valuation_le_comap_iff _ _ _ _).1 e.le) ((valuation_le_comap_iff _ _ _ _).1 e.ge)
  simpa using this
omit [IsAlgClosed k] in
theorem covering_property_descends_from_iterate {C : Set (Ideal S.R)} {i : ℕ} (h : S.independent_pair_structure C (S.push^[i] D)) : S.independent_pair_structure C D := fun j c hc e =>
  h (i + j) c hc (by rw [Function.iterate_add_apply, e])

end
end reduction_valuation_roth.flattening_exists

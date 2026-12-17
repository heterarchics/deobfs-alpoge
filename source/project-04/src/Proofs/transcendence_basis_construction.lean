import Proofs.valuation_wronskian_bound_2
import Proofs.ideal_valuation_degree_bounds
import Proofs.algebraic_dependence_degree_2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_main_conjectures.transcendence_basis_construction.Y
open MvPolynomial IntermediateField Set GT effective_complexity_bounds bounded_ackermann_dependence_framework bounded_polynomial_systems.algebraic_independence_bounding Function
open reduction_valuation_roth (witt_ideal)
open E291425 (dual_algebraic_closure_Q)
open Fintype (card)
variable {K σ : Type} [Field K] [Fintype σ] {w : σ → K} {g n : ℕ}

theorem sub_2 {ι : Type} (y : ι → K) [CharZero K] :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (j : E →+* K) (x : ι → E), j ∘ x = y ∧ adjoin ℚ (range x) = ⊤ := by
  let E := Subfield.closure (range y)
  let x : ι → E := fun i => ⟨y i, Subfield.subset_closure ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, E.subtype, x, rfl, top_le_iff.1 fun a _ => ?_⟩
  obtain ⟨b, m, e⟩ := (Subfield.closure_le (t := (adjoin ℚ (range x)).toSubfield.map E.subtype)).2
    (range_subset_iff.2 fun i => ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ m
theorem exists_alg_ind_ep_finite_dim {k ι : Type} [Field k] [Algebra k K] [Finite ι] {y : ι → K} (top : adjoin k (range y) = ⊤) :
    ∃ (r : ℕ) (φ : Fin r → ι), IsTranscendenceBasis k (y ∘ φ) := by
  have := isAlgebraic_adjoin_iff_top.1 ⟨fun x => isAlgebraic_algebraMap (⟨x, top.ge trivial⟩ : adjoin k (range y))⟩
  obtain ⟨T, hT, b⟩ := exists_isTranscendenceBasis_subset (R := k) (range y)
  have := ((finite_range y).subset hT).to_subtype
  choose φ hφ using fun i => hT ((Finite.equivFin T).symm i).2
  exact ⟨_, φ, (funext hφ : y ∘ φ = (↑) ∘ (Finite.equivFin T).symm) ▸ (isTranscendenceBasis_equiv _).2 b⟩
theorem aeval_invariant_under_ring_hom {A B ι : Type} [Field A] [CharZero A] [Field B] [CharZero B] (j : A →+* B) (x : ι → A) (P : MvPolynomial ι ℚ) :
    aeval (j ∘ x) P = 0 ↔ aeval x P = 0 := by
  rw [show aeval (j ∘ x) P = j (aeval x P) from (comp_aeval_apply x j.toRatAlgHom P).symm, map_eq_zero]

variable [Algebra dual_algebraic_closure_Q K]
theorem exists_transcendence_basis_with_independence (ids : effective_algebraic_independence) (descend_2 : derivation_approximation_framework.height_property_simplified_transfer) (s : bounded_degree_ideal_with_card_condition g w) (top : adjoin dual_algebraic_closure_Q (range w) = ⊤) (gt : transcendence_basis_derivation_property dual_algebraic_closure_Q K) (e : Fin (card σ) ≃ σ) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (n : ℕ) (x : Fin (card σ) → E) (T : Fin n → Fin (card σ)) (j : E →+* K), j ∘ x = w ∘ e ∧
      adjoin ℚ (range x) = ⊤ ∧ IsTranscendenceBasis ℚ (x ∘ T) ∧ (∀ b, bounded_dependence_with_constant (U 40 (g + g)) (x ∘ T) (x b)) ∧ transcendence_basis_derivation_property ℚ E ∧
      IsTranscendenceBasis dual_algebraic_closure_Q (w ∘ e ∘ T) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q K).injective
  obtain ⟨E, _, _, j, x, hx, commutator_defect_with_ab⟩ := sub_2 (w ∘ e)
  obtain ⟨n, T, b⟩ := exists_alg_ind_ep_finite_dim (y := w ∘ e) (by rwa [e.surjective.range_comp])
  have le := Fintype.card_le_of_injective T (Injective.of_comp b.1.injective)
  rw [Fintype.card_fin (card σ)] at le
  have sz : ∀ b, bounded_dependence_with_constant (U 40 (g + g)) (x ∘ T) (x b) := fun l => by
    obtain ⟨H, h0, h1, h2⟩ := ((ids K σ (Fin n) (g + g) (add_le_add s.1 (le.trans s.1)) w _ b.1).2.2 (s.mono le_self_add)
      (range_comp_subset_range (e ∘ T) w) (e l) (mem_algebraicClosure_iff.2 (b.isAlgebraic_field.isAlgebraic _))).2
    refine ⟨H, h0, h1, (map_eq_zero j).1 ((comp_aeval_apply _ j.toIntAlgHom H).trans (Eq.trans ?_ h2))⟩
    congr 2
    ext o
    cases o
    exacts [congrFun hx _, congrFun hx _]
  have i : AlgebraicIndependent ℚ (x ∘ T) := .of_comp j.toRatAlgHom (by
    rw [show j.toRatAlgHom ∘ x ∘ T = (w ∘ e) ∘ T from congrArg (· ∘ T) hx]
    exact b.1.restrictScalars (algebraMap ℚ dual_algebraic_closure_Q).injective)
  have tb : IsTranscendenceBasis ℚ (x ∘ T) := i.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 ⟨fun a =>
    mem_algebraicClosure_iff.1 ((adjoin_le_iff (T := (algebraicClosure (adjoin ℚ (range (x ∘ T))) E).restrictScalars ℚ)).2
      (range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (of_not_not fun c => ?_))) (commutator_defect_with_ab.ge trivial))⟩)
  · refine ⟨E, _, inferInstance, n, x, T, j, hx, commutator_defect_with_ab, tb, sz, descend_2 ℚ dual_algebraic_closure_Q K E j.toRatAlgHom (show FG ⊤ from commutator_defect_with_ab ▸ fg_adjoin_of_finite (finite_range x))
      ⟨top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun l => ⟨x (e.symm l), by simpa using congrFun hx (e.symm l)⟩))),
        b.cardinalMk_eq_trdeg.symm.trans tb.cardinalMk_eq_trdeg⟩ gt, b⟩
  · obtain ⟨H, h0, -, h2⟩ := sz l
    exact h0 ((((i.option_iff_transcendental _).2 c).restrictScalars (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero H h2)

theorem make_instance (ids : effective_algebraic_independence) (descend_2 : derivation_approximation_framework.height_property_simplified_transfer) (s : bounded_degree_ideal_with_card_condition g w) (gt : transcendence_basis_derivation_property dual_algebraic_closure_Q (adjoin dual_algebraic_closure_Q (range w))) (nb : adjoin dual_algebraic_closure_Q (range w) ≠ ⊥)
    (e : Fin (card σ) ≃ σ) : ∃ (E : Type) (_ : Field E) (_ : CharZero E) (n : ℕ) (x : Fin (card σ) → E) (T : Fin (n + 1) → Fin (card σ)),
      adjoin ℚ (range x) = ⊤ ∧ IsTranscendenceBasis ℚ (x ∘ T) ∧ (∀ b, bounded_dependence_with_constant (U 40 (g + g)) (x ∘ T) (x b)) ∧ transcendence_basis_derivation_property ℚ E ∧
      AlgebraicIndependent dual_algebraic_closure_Q (w ∘ e ∘ T) ∧ ∀ y : σ → dual_algebraic_closure_Q, witt_ideal dual_algebraic_closure_Q w ≤ witt_ideal dual_algebraic_closure_Q y → ∀ (F : Type) [Field F] [CharZero F] (φ : F →+* dual_algebraic_closure_Q)
        (y' : Fin (card σ) → F), φ ∘ y' = y ∘ e → witt_ideal ℚ x ≤ witt_ideal ℚ y' := by
  let A := adjoin dual_algebraic_closure_Q (range w)
  let u : σ → A := fun i => ⟨w i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have top : adjoin dual_algebraic_closure_Q (range u) = ⊤ := lift_injective A (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)
  have id : witt_ideal dual_algebraic_closure_Q u = witt_ideal dual_algebraic_closure_Q w := Ideal.ext fun P => (map_eq_zero_iff A.val Subtype.val_injective).symm.trans
    (Eq.congr_left (comp_aeval_apply u A.val P))
  obtain ⟨E, _, _, n, x, T, j, hx, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, b⟩ := exists_transcendence_basis_with_independence ids descend_2 (w := u) ⟨s.1, id ▸ s.2⟩ top gt e
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q A).injective
  cases n with
  | zero =>
    have := b.isEmpty_iff_isAlgebraic.1 inferInstance
    refine (nb (eq_bot_iff.2 fun a m => ?_)).elim
    obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := dual_algebraic_closure_Q) (K := A)).2 ⟨a, m⟩
    exact IntermediateField.mem_bot.2 ⟨c, congrArg Subtype.val e⟩
  | succ n =>
    refine ⟨E, _, inferInstance, n, x, T, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, b.1.map' (f := A.val) Subtype.val_injective, fun y h F _ _ φ y' e' P p => ?_⟩
    have := (id.trans_le h) (x := rename e (map (algebraMap ℚ dual_algebraic_closure_Q) P)) (by
      change aeval u _ = 0
      rw [aeval_rename, aeval_map_algebraMap, ← hx]
      exact (aeval_invariant_under_ring_hom j x P).2 p)
    change aeval y _ = 0 at this
    rw [aeval_rename, aeval_map_algebraMap, ← e'] at this
    exact (aeval_invariant_under_ring_hom φ y' P).1 this

theorem one_2 (binomial_poly_def : ranking_property) (h_effective_transcendence : effective_transcendence_bounds) {f : Fin (n + 1) → σ} (i : AlgebraicIndependent dual_algebraic_closure_Q (w ∘ f)) (c : card σ ≤ g) :
    ∃ P ∉ witt_ideal dual_algebraic_closure_Q w, monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 4 g) P ∧ ∀ y : σ → dual_algebraic_closure_Q, (bounded_algebraic_dependence g (y ∘ f) ∨ dimension_parameters (U 1 g) (y (f 0))) → eval y P = 0 := by
  have box_power : g + 65536 ≤ U 1 g := U_succ_lower_bound 0 g
  have box_scalar_multiple : g + 65536 ≤ U 2 g := U_succ_lower_bound 1 g
  have pull_preserves_finite_type := Injective.of_comp i.injective
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := ((h_effective_transcendence K σ Empty (U 2 g) (by simp; omega)).2.2.1 (witt_ideal dual_algebraic_closure_Q w) (RingHom.ker_isPrime _)).1
  refine ⟨P, p1, p2.mono (lie_ideal_dimension_bounds le_rfl), fun y h => ?_⟩
  suffices ∃ Q ≠ 0, monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 2 g) Q ∧ aeval (y ∘ f) Q = 0 by
    obtain ⟨Q, q0, q_bracket_bound, pm_identity⟩ := this
    obtain ⟨R, rfl⟩ := two_pow_le_ack_three (rename f Q) (fun c => q0 (i.eq_zero_of_aeval_eq_zero Q ((aeval_rename _ _ _).symm.trans c))) (q_bracket_bound.multi_poly_index_map (by omega) pull_preserves_finite_type)
    rw [map_mul, eval_rename, ← coe_aeval_eq_eval]
    exact mul_eq_zero_of_left pm_identity _
  have le := (Fintype.card_le_of_injective f pull_preserves_finite_type).trans c
  rcases h with ⟨H, h0, h1, h2⟩ | h
  · exact ⟨_, (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℤ dual_algebraic_closure_Q).injective_int)).2 h0,
      ((binomial_poly_def K _ Empty g (by simpa using le)).2.2.1 H h1).mono (by omega), by rwa [aeval_map_algebraMap]⟩
  · have := ((binomial_poly_def K (Fin (n + 1)) (Fin 2) (U 1 g) (by rw [Fintype.card_fin 2]; omega)).2.1 ![C (y (f 0)), monomial (Finsupp.single 0 1) ((-1 : ℤ) : dual_algebraic_closure_Q)]
      (Fin.forall_fin_two.2 ⟨constant_polynomial_valuation (by omega) h, monomial_valuation_bound_effective_complexity_bounds (by omega) (int_natAbs_lt_implies_valuation (by simp; omega)) (by simp; omega)⟩)).1
    refine ⟨_, fun c => ?_, this.mono (lie_ideal_dimension_bounds le_rfl), by simp [eval_monomial]⟩
    simpa [eval_monomial] using congrArg (MvPolynomial.eval fun _ => y (f 0) + 1) c

theorem reduction_map_nonvanishing_coefficient (g : ℕ) : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (φ : F →+* dual_algebraic_closure_Q), Module.finrank ℚ F ≤ U 1 g ∧
    (NumberField.discr F).natAbs ≤ U 1 g ∧ (∀ a ∈ galois_stability_and_eigenvalue_rigidity g, ∃ b, φ b = a) ∧ ∀ b (c : ℕ), g ≤ c → Height.logHeight₁ b ≤ c → dimension_parameters (U 1 c) (φ b) := by
  obtain ⟨i, a, b⟩ := (le_of_le_default g).2.2.2.2.2.2
  refine ⟨galois_stability_and_eigenvalue_rigidity g, _, i, (galois_stability_and_eigenvalue_rigidity g).subtype, a.trans (T_small_le_U_succ (U_lower_bound 0 _)), b.trans (T_small_le_U_succ (U_lower_bound 0 _)), fun a m => ⟨⟨a, m⟩, rfl⟩,
    fun x c l h => ((le_of_le_default c).2.2.1 _ (monotone_bounded_ackermann_dependence_framework l x.2) ?_).mono (T_small_le_U_succ (U_lower_bound 0 _))⟩
  have e : algebraic_height_dependence.ht_power_le_one x.1 = Height.logHeight₁ x / Module.finrank ℚ (galois_stability_and_eigenvalue_rigidity g) := algebraic_height_dependence.monomial_decomposition.log_height_one_eq_normalized ⟨galois_stability_and_eigenvalue_rigidity g, i.to_finiteDimensional⟩ x
  exact e.trans_le ((div_le_self (Height.zero_le_logHeight₁ x) (Nat.one_le_cast.2 Module.finrank_pos)).trans h)
end transcendence_main_conjectures.transcendence_basis_construction.Y

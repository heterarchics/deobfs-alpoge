import Proofs.algebraic_independence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.W
open MvPolynomial IntermediateField E291425 height_chain_conjectures.approximation_germ_main
open reduction_valuation_roth (ratio_in_field sqrt_eight_lambda_eta witt_ideal)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x : Fin 3 → Ω} {f g : homogeneous_injective_system κ 2} {q : hermitian_complex_structure Ω 2} {u : Ω} {φ : Ω →ₐ[κ] Ω}

structure witness_structure_algebraic_independence_closure (g : homogeneous_injective_system κ 2) (x : Fin 3 → Ω) (φ : Ω →ₐ[κ] Ω) (q : hermitian_complex_structure Ω 2) (u : Ω) : Prop where
  ind : AlgebraicIndependent κ x
  app : φ ∘ x = g.primrec_fst_of_tuple x
  bi : Function.Bijective φ
  prime : Prime q
  form : complex_structure_matrix q
  on : eval x q = 0
  one : eval_tuple q ⊆ epsilon_closure κ {u}
  alg : eval_tuple q ⊆ epsilon_closure κ (Set.range x)
  dvd : q ∣ up Ω g (map_subst_x φ q)
theorem eval_map_commutes_with_alg_hom (σ : Ω →ₐ[κ] Ω) (y : Fin 3 → κ) (q : hermitian_complex_structure Ω 2) :
    eval (algebraMap κ Ω ∘ y) (map_subst_x σ q) = σ (eval (algebraMap κ Ω ∘ y) q) := by
  rw [← eval_commutes_with_twisted_form, show σ ∘ algebraMap κ Ω ∘ y = algebraMap κ Ω ∘ y from funext fun i => σ.commutes _]
theorem pull_commutes_with_algebra_map_algebraic_independence_closure (g : homogeneous_injective_system κ 2) (y : Fin 3 → κ) : g.primrec_fst_of_tuple (algebraMap κ Ω ∘ y) = algebraMap κ Ω ∘ g.primrec_fst_of_tuple y :=
  funext fun i => aeval_algebraMap_apply Ω y (g.F i)
theorem reduction_map_lift_addMonoidHom {A B : hermitian_complex_structure κ 2} (h : MvPolynomial.map (algebraMap κ Ω) A ∣ MvPolynomial.map (algebraMap κ Ω) B) : A ∣ B := by
  classical
  obtain ⟨r, hr⟩ := h
  obtain ⟨π, hπ⟩ := (Algebra.linearMap κ Ω).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap κ Ω).injective)
  refine ⟨∑ β ∈ r.support, monomial β (π (r.coeff β)), MvPolynomial.ext _ _ fun α => ?_⟩
  have e := congrArg (fun p => π (p.coeff α)) hr
  simp only [coeff_mul, coeff_map, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul] at e
  rw [coeff_mul]
  refine (LinearMap.congr_fun hπ _).symm.trans (e.trans (Finset.sum_congr rfl fun p _ => congrArg _ ?_))
  by_cases h : r.coeff p.2 = 0 <;> simp [coeff_sum, coeff_monomial, h]
variable [IsAlgClosed κ]
theorem lo (g : homogeneous_injective_system κ 2) {p p' : hermitian_complex_structure κ 2} (h : ∀ a, p ∣ g.pull a → p' ∣ a) {y : Fin 3 → κ} (e : eval y p' = 0) :
    ∃ z, eval z p = 0 ∧ g.primrec_fst_of_tuple z = y := by
  have key : ∀ (A B : Type) [CommRing A] [CommRing B] (j : A →+* B), j.IsIntegral → ∀ (P : Ideal A) [P.IsMaximal] (I : Ideal B),
      I.comap j ≤ P → ∃ Q ≥ I, Q.IsMaximal ∧ Q.comap j = P := fun A B _ _ j hj P _ I h => by
    letI := j.toAlgebra
    haveI : Algebra.IsIntegral A B := ⟨hj⟩
    obtain ⟨Q, a, b, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P I h
    exact ⟨Q, a, Ideal.isMaximal_of_isIntegral_of_isMaximal_comap j hj Q (by rw [show Q.comap j = P from c]; infer_instance), c⟩
  obtain ⟨Q, a, b, c⟩ := key _ _ _ g.pull_is_integral (vanishingIdeal κ {y}) (Ideal.span {p}) fun A hA =>
    (mem_vanishingIdeal_singleton_iff _ _).2 (term_zero_x (h A (Ideal.mem_span_singleton.1 hA)) e)
  obtain ⟨z, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 b
  refine ⟨z, (mem_vanishingIdeal_singleton_iff _ _).1 (a (Ideal.mem_span_singleton_self p)), funext fun i => ?_⟩
  have := (mem_vanishingIdeal_singleton_iff _ _).1 (c.ge ((mem_vanishingIdeal_singleton_iff y (X i - C (y i))).2 (by simp)))
  simpa [sub_eq_zero] using (g.pull_aeval_commute z _).symm.trans this
theorem eigenvalue_cardinality_bound (pair_eliminate : main_conjecture_approximation_germ_main) {E H : hermitian_complex_structure κ 2} (hE : Prime E) (lift_to_zmod_p_pow : complex_structure_matrix E) (H0 : H ≠ 0) {S : Set ℕ} (hS : S.Infinite)
    (h : ∀ n ∈ S, E ∣ (f.pow n).pull H) : valuation_algebraic_dependence_2 f E := by
  choose P p1 p2 main_composite_result_height_bounds using fun n => (pair_eliminate.1 κ 2 (f.pow n)).1 E hE
  obtain ⟨a, -, b, -, lt, e⟩ := hS.exists_lt_map_eq_of_mapsTo (f := fun n => Associates.mk (P n))
    (fun n hn => Associates.mk_dvd_mk.2 ((main_composite_result_height_bounds n H).1 (h n hn))) (finite_divisors_of_nonzero H0)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt lt
  refine ⟨lift_to_zmod_p_pow, fun E' h1 h2 => ⟨P a, a, ⟨p1 a, p2 a lift_to_zmod_p_pow, c + 1, c.succ_pos, (main_composite_result_height_bounds a _).1 ?_⟩, h2.trans ((main_composite_result_height_bounds a _).2 dvd_rfl)⟩⟩
  rw [← homogeneous_injective_system.compose_pull, ← homogeneous_injective_system.pow_add_morphism_pullback_composition]
  exact (main_composite_result_height_bounds _ _).2 (Associates.mk_eq_mk_iff_associated.1 e).symm.dvd
variable [CharZero κ]
theorem subgroup_map [transcendental_extension_class_derivation_conductor_valuation κ Ω] (v : surjective_valuation_structure κ Ω) {p : hermitian_complex_structure Ω 2} (h : complex_structure_matrix p) : ∃ (n : ℤ) (r : hermitian_complex_structure κ 2), complex_structure_matrix r ∧ (∀ α, v.valuation_bound_by_exp (p.coeff α) n) ∧
    (∃ α ∈ p.support, v.to_fin_conversion (p.coeff α) = n) ∧ ∀ y, v.valuation_bound_by_exp (eval (algebraMap κ Ω ∘ y) p) n ∧
      (v.valuation_bound_by_exp (eval (algebraMap κ Ω ∘ y) p) (n + 1) ↔ eval y r = 0) := by
  classical
  obtain ⟨β, hβ, m⟩ := p.support.exists_min_image (fun α => v.to_fin_conversion (p.coeff α)) (support_nonempty.2 h.1)
  have index_three := mem_support_iff.1 hβ
  have ge : ∀ α, v.valuation_bound_by_exp (p.coeff α) (v.to_fin_conversion (p.coeff β)) := fun α => (v.le_valuation_iff_general).2 ((em _).imp_right fun c => m α (mem_support_iff.2 c))
  have sc : ∀ a n, v.valuation_bound_by_exp ((p.coeff β)⁻¹ * a) n ↔ v.valuation_bound_by_exp a (v.to_fin_conversion (p.coeff β) + n) := fun a n => by
    rw [surjective_valuation_structure.val_mul_shift (inv_ne_zero index_three), surjective_valuation_structure.valuation_inv_eq_neg, sub_neg_eq_add, add_comm]
  choose c hc using fun α => v.lattice_shift_surjection ((sc _ 0).2 (by simpa using ge α))
  have c1 : c β = 1 := (sub_eq_zero.1 ((v.algebraMap_val_ge_one_iff_eq_zero).1 (by simpa [index_three] using hc β))).symm
  refine ⟨_, ∑ α ∈ p.support, monomial α (c α), (complex_structure_matrix.is_nonzero_homogeneous_intro (.sum _ _ _ fun α a => isHomogeneous_monomial _
    (by_contra fun n => mem_support_iff.1 a (h.2.coeff_eq_zero n))) fun e => ?_).1, ge, ⟨β, hβ, rfl⟩, fun y => ?_⟩
  · simpa [coeff_sum, coeff_monomial, index_three, c1] using congrArg (·.coeff β) e
  have k : v.valuation_bound_by_exp ((p.coeff β)⁻¹ * eval (algebraMap κ Ω ∘ y) p - algebraMap κ Ω (eval y (∑ α ∈ p.support, monomial α (c α)))) 1 := by
    convert surjective_valuation_structure.valuation_bound_by_exp.G_sum fun α (_ : α ∈ p.support) => (hc α).smul (∏ i, y i ^ α i) using 1
    rw [eval_eq', map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by simp [eval_monomial, Algebra.smul_def]; ring
  generalize eval y (∑ α ∈ p.support, monomial α (c α)) = d at k ⊢
  rw [← sc, ← v.algebraMap_val_ge_one_iff_eq_zero]
  exact ⟨by simpa using (sc _ 0).1 (by simpa using (k.mono zero_le_one).add (v.algebraMap_val_nonneg d)),
    fun a => by simpa using a.sub_2 k, fun a => by simpa using k.add a⟩
variable [IsAlgClosed Ω]
theorem witness_structure_algebraic_independence_closure.lift_2 (pair_eliminate : main_conjecture_approximation_germ_main) (w : witness_structure_algebraic_independence_closure g x φ q u) (y : Fin 3 → κ) (h : eval (algebraMap κ Ω ∘ g.primrec_fst_of_tuple y) q = 0) :
    eval (algebraMap κ Ω ∘ y) q = 0 := by
  have p := bijective_map_preserves_prime w.bi w.prime
  obtain ⟨r, r1, r2, real_inequality_convexity⟩ := trdeg_quotient_chain_inequality (algebraMap κ Ω ∘ y) (up Ω g (map_subst_x φ q)) ((span_2 Ω g).pull_preserves_irreducibility_and_degree (alg_hom_congruence _ w.form).1).1.1
    ((up_eval_identity g _ _).trans (by rw [pull_commutes_with_algebra_map_algebraic_independence_closure, eval_map_commutes_with_alg_hom, h, map_zero]))
  obtain ⟨s, s1, -, s2⟩ := (pair_eliminate.1 Ω 2 (span_2 Ω g)).1 r r1
  obtain ⟨z, term_one_x, total_scale⟩ := lo (span_2 Ω g) (fun a => (s2 a).1) (y := g.primrec_fst_of_tuple x) (term_zero_x (s1.associated_of_dvd p ((s2 _).1 r2)).symm.dvd (by
    rw [← w.app, eval_commutes_with_twisted_form, w.on, map_zero]))
  rw [lift_preserves_evaluation] at total_scale
  obtain ⟨σ, rfl, k⟩ := pull w.ind w.app w.bi w.prime w.form w.on w.one w.alg w.dvd total_scale
  have a := braid_vector (u := φ u) (.alg_indep_implies_nonvanishing (w.ind.map' (f := σ.toAlgHom) σ.injective)) r1 (bijective_map_preserves_prime (σ := σ.toAlgHom) σ.bijective w.prime) term_one_x
    (by rw [eval_commutes_with_twisted_form, w.on, map_zero]) p (alg_hom_congruence _ w.form).1
    (alg_hom_maps_zero_set_subset φ w.one) r2 ((_root_.map_dvd _ w.dvd).trans
      (((eigenform_of_q_under_fixing_set p.ne_zero subset_rfl).up g).dvd_eventually _ (by rintro _ ⟨α, β, rfl⟩; rw [automorphism_preserves_coeff_ratios]; exact k _ ⟨α, β, rfl⟩)).dvd)
  exact (map_eq_zero σ.toAlgHom).1 ((eval_map_commutes_with_alg_hom _ y q).symm.trans (term_zero_x a.dvd real_inequality_convexity))

theorem witness_structure_algebraic_independence_closure.main_conclusion (pair_eliminate : main_conjecture_approximation_germ_main) (den : frame_data_structures.valuation_span_membership) (d2 : 2 ≤ f.d) {l : ℕ} (integral_operator_analytic : 0 < l) (w : witness_structure_algebraic_independence_closure (f.pow l) x φ q u) : n_fibering_set f := by
  classical
  have primrec_composition_preserves_relation := generators_not_proportional (.alg_indep_implies_nonvanishing w.ind) w.form w.on
  obtain ⟨t, t1, t2⟩ := Set.not_subset.1 primrec_composition_preserves_relation
  haveI := (zero_set_degree2_finite q).to_subtype
  haveI : transcendental_extension_class_derivation_conductor_valuation κ (adjoin κ (eval_tuple q)) := trdeg_one_transcendental_structure (fun c : eval_tuple q => ⟨c, subset_adjoin _ _ c.2⟩)
    (map_injective (adjoin κ (eval_tuple q)).val (by
      rw [adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]; exact congrArg _ Subtype.range_coe))
    (trace_nonzero_char_zero.2 ⟨t, subset_adjoin _ _ t1, mt alg_indep_closure_empty_iff_algebraic.2 t2, w.one.trans (limit_height_le_a (Set.singleton_subset_iff.2 (by
      simpa using Matroid.mem_closure_insert t2 (by simpa using w.one t1))))⟩).le (t := ⟨t, subset_adjoin _ _ t1⟩)
    fun c => t2 (alg_indep_closure_empty_iff_algebraic.2 (c.algebraMap (A := Ω)))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : adjoin κ (eval_tuple q) →ₐ[κ] adjoin κ (eval_tuple q), ∀ a, (ψ a : Ω) = φ a :=
    ⟨(φ.comp (adjoin κ (eval_tuple q)).val).codRestrict (adjoin κ (eval_tuple q)).toSubalgebra fun a =>
      (adjoin_le_iff (T := (adjoin κ (eval_tuple q)).comap φ)).2 (by
        rintro _ ⟨α, β, rfl⟩
        exact composition_bound pair_eliminate w.prime (bijective_map_preserves_prime w.bi w.prime) w.dvd ⟨α, β, (automorphism_preserves_coeff_ratios _ q α β).symm⟩) a.2, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 w.form.1
  obtain ⟨Q, hQ⟩ : C (q.coeff β)⁻¹ * q ∈ Set.range (MvPolynomial.map (algebraMap (adjoin κ (eval_tuple q)) Ω)) :=
    mem_range_map_iff_coeffs_subset.2 fun a ha => by
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
      exact ⟨⟨_, subset_adjoin _ _ ⟨α, β, rfl⟩⟩, by rw [coeff_C_mul, ← div_eq_inv_mul]; rfl⟩
  have aQ : Associated (MvPolynomial.map (algebraMap _ Ω) Q) q := hQ ▸ associated_unit_mul_left _ _ ((inv_ne_zero hβ).isUnit.map C)
  clear hQ
  generalize adjoin κ (eval_tuple q) = L at *
  have eval_mv_poly_times_discriminant_power : complex_structure_matrix Q := (complex_structure_matrix.is_nonzero_homogeneous_intro (.of_map (algebraMap L Ω).injective (w.form.val_aeval_dvd aQ.dvd).2) fun z =>
    aQ.ne_zero_iff.2 w.form.1 (by rw [z, map_zero])).1
  have ev : ∀ y, eval (algebraMap κ L ∘ y) Q = 0 ↔ eval (algebraMap κ Ω ∘ y) q = 0 := fun y => by
    rw [← map_eq_zero (algebraMap L Ω), map_eval]
    exact ⟨term_zero_x aQ.dvd, term_zero_x aQ.symm.dvd⟩
  obtain ⟨R, hR⟩ : Q ∣ up L (f.pow l) (map_subst_x ψ Q) := reduction_map_lift_addMonoidHom (Ω := Ω) (aQ.dvd.trans (w.dvd.trans ((_root_.map_dvd _
    (_root_.map_dvd _ aQ.symm.dvd)).trans (dvd_of_eq (by
      simp only [up, map_bind₁, MvPolynomial.map_map]
      congr 3
      exact RingHom.ext fun a => (hψ a).symm)))))
  have rel_n_e_definable : complex_structure_matrix R := complex_structure_matrix.val_aeval_dvd (complex_structure_matrix.is_nonzero_homogeneous_intro ((span_2 L (f.pow l)).pull_preserves_homogeneity (alg_hom_congruence (ψ : L →+* L) eval_mv_poly_times_discriminant_power).1.2)
    fun e => by
      obtain ⟨z, hz⟩ := not_forall.1 fun h : ∀ z, eval (algebraMap κ Ω ∘ z) q = 0 => w.form.1 (funext_set
        (fun _ => Set.range (algebraMap κ Ω)) (fun _ => Set.infinite_range_of_injective (algebraMap κ Ω).injective) fun z hz => by
          choose z' hz' using fun i => hz i trivial
          exact (funext hz' : algebraMap κ Ω ∘ z' = z) ▸ h z')
      refine hz (w.lift_2 pair_eliminate z ((ev _).1 ((map_eq_zero ψ).1 ?_)))
      rw [← eval_map_commutes_with_alg_hom, ← pull_commutes_with_algebra_map_algebraic_independence_closure, ← up_eval_identity]
      exact (congrArg _ e).trans (map_zero _)).1 (Dvd.intro_left Q hR.symm)
  choose n r r1 r2 real_inequality_convexity zmod4_eval_ring_hom using fun v : surjective_valuation_structure κ L => subgroup_map v eval_mv_poly_times_discriminant_power
  have step : ∀ v y, eval y (r v) = 0 → eval ((f.pow l).primrec_fst_of_tuple y) (r (project_x ψ v)) = 0 := fun v y h => by
    obtain ⟨m, s, s1, -, -, s2⟩ := subgroup_map v rel_n_e_definable
    have e : ∀ y, ψ (eval (algebraMap κ L ∘ (f.pow l).primrec_fst_of_tuple y) Q) = eval (algebraMap κ L ∘ y) Q * eval (algebraMap κ L ∘ y) R :=
      fun y => by rw [← eval_map_commutes_with_alg_hom, ← pull_commutes_with_algebra_map_algebraic_independence_closure, ← up_eval_identity, hR, map_mul]
    obtain ⟨z, hz⟩ := not_forall.1 fun h : ∀ z, eval z (r v * s) = 0 => ((r1 v).mul s1).1 (MvPolynomial.funext h)
    rw [map_mul, mul_eq_zero, not_or, ← (zmod4_eval_ring_hom v z).2, ← (s2 z).2] at hz
    have le : top_index ψ v * n (project_x ψ v) ≤ n v + m := not_lt.1 fun c => hz.2 (surjective_valuation_structure.valuation_bound_by_exp.val_mul_cancel
      ((e z ▸ (valuation_divisibility_equiv ψ v _ _).2 (zmod4_eval_ring_hom _ _).1).mono (by omega)) hz.1)
    have := e y ▸ ((zmod4_eval_ring_hom v y).2.2 h).mul (s2 y).1
    rw [surjective_valuation_structure.le_valuation_iff_general, valuation_pullback_formula, map_eq_zero] at this
    exact (zmod4_eval_ring_hom _ _).2.1 ((surjective_valuation_structure.le_valuation_iff_general _).2 (this.imp_right fun c => lt_of_mul_lt_mul_left (by omega) (Int.natCast_nonneg (top_index ψ v))))
  have zero : ∀ a : L, Transcendental κ a → ∃ v : surjective_valuation_structure κ L, 0 < v.to_fin_conversion a := fun a ha => by_contra fun c =>
    (transcendence_degree_positive_derivation_conductor_valuation ha).ne' (Int.natCast_eq_zero.1 ((finsupp_sum_valuation_equals_degree a).symm.trans
      (finsum_eq_zero_of_forall_eq_zero fun v => max_eq_right (not_lt.1 fun h => c ⟨v, h⟩))))
  obtain ⟨v₀, -⟩ := zero _ (transcendental_extension_class_derivation_conductor_valuation.out (k := κ) (Φ := L)).choose_spec.1
  intro G germ_at_zero
  obtain ⟨y, a, b, lt, cyc, hy⟩ := den κ (Fin 3) _ (f.pow l).F ⟨(f.pow_degree l).symm ▸ d2.trans (Nat.le_self_pow integral_operator_analytic.ne' _),
    (f.pow l).hom, (f.pow l).factorial_from_nonvanishing⟩ _ (mul_ne_zero germ_at_zero (r1 v₀).1)
  change (f.pow l).primrec_fst_of_tuple^[a] y = (f.pow l).primrec_fst_of_tuple^[b] y at cyc
  rw [map_mul, mul_ne_zero_iff] at hy
  have nb : ∀ i, eval (algebraMap κ L ∘ (f.pow l).primrec_fst_of_tuple^[i] y) Q ≠ 0 := fun i => by
    induction i with
    | zero => exact fun e => hy.2 ((zmod4_eval_ring_hom v₀ y).2.1 (e.symm ▸ v₀.zero_all _))
    | succ i ih => rw [Function.iterate_succ_apply']; exact fun e => ih ((ev _).2 (w.lift_2 pair_eliminate _ ((ev _).1 e)))
  have fin : (⋃ i < a, {v | eval ((f.pow l).primrec_fst_of_tuple^[i] y) (r v) = 0}).Finite := (Set.finite_lt_nat a).biUnion fun i _ =>
    ((nonzero_valuation_set_finite _).union (Q.support.finite_toSet.biUnion fun α _ => nonzero_valuation_set_finite (Q.coeff α))).subset fun v ratio_le_sum_cross =>
      or_iff_not_imp_left.2 fun c => by
        obtain ⟨α, h1, h2⟩ := real_inequality_convexity v
        have := (v.le_valuation_iff_int (nb i)).1 ((zmod4_eval_ring_hom v _).2.2 ratio_le_sum_cross)
        rw [not_not.1 c] at this
        exact Set.mem_biUnion h1 (show v.to_fin_conversion _ ≠ 0 by omega)
  have le_mul_pow_zero : eval (algebraMap κ L ∘ y) Q ≠ 0 := nb 0
  obtain ⟨α, hα⟩ : ∃ α, Transcendental κ (eval (algebraMap κ L ∘ y) Q / Q.coeff α) := not_forall.1 fun h => primrec_composition_preserves_relation (by
    rintro _ ⟨α, β, rfl⟩
    rw [linear_map_on_scalar_map aQ, coeff_map, coeff_map, ← map_div₀, ← div_div_div_cancel_left' _ _ le_mul_pow_zero, div_eq_mul_inv (_ / _)]
    exact alg_indep_closure_empty_iff_algebraic.2 (((h β).mul (h α).inv).algebraMap))
  obtain ⟨v, ratio_le_sum_cross⟩ := zero _ hα
  have a0 : Q.coeff α ≠ 0 := fun e => by simp [e] at ratio_le_sum_cross
  rw [v.valuation_div_eq_sub le_mul_pow_zero a0] at ratio_le_sum_cross
  obtain ⟨E, e1, e2, phi_preserves_sum_condition⟩ := trdeg_quotient_chain_inequality y (r v) (r1 v).1 ((zmod4_eval_ring_hom v y).2.1 ((v.le_valuation_iff_int le_mul_pow_zero).2 (by
    have := (v.le_valuation_iff_int a0).1 (r2 v α); omega)))
  have it : ∀ i z, eval z E = 0 → eval ((f.pow l).primrec_fst_of_tuple^[i] z) (r ((project_x ψ)^[i] v)) = 0 := fun i z h => by
    induction i with
    | zero => exact term_zero_x e2 h
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact step _ _ ih
  have low : ∀ i, ∃ j < a, (f.pow l).primrec_fst_of_tuple^[i] y = (f.pow l).primrec_fst_of_tuple^[j] y := fun i => by
    induction i with
    | zero => exact ⟨0, by omega, rfl⟩
    | succ i ih =>
      obtain ⟨j, h, e⟩ := ih
      rw [Function.iterate_succ_apply', e, ← Function.iterate_succ_apply' (f.pow l).primrec_fst_of_tuple]
      exact (Nat.succ_le_of_lt h).eq_or_lt.elim (fun c => ⟨b, lt, c.symm ▸ cyc⟩) fun c => ⟨_, c, rfl⟩
  refine ⟨E, e1, eigenvalue_cardinality_bound pair_eliminate e1 ((r1 v).val_aeval_dvd e2) (Finset.prod_ne_zero_iff.2 fun v (_ : v ∈ fin.toFinset) => (r1 v).1)
    (Set.infinite_range_of_injective (mul_right_injective₀ integral_operator_analytic.ne')) ?_, fun d => hy.1 (term_zero_x d phi_preserves_sum_condition)⟩
  rintro _ ⟨i, rfl⟩
  haveI := (Ideal.span_singleton_prime e1.ne_zero).2 e1
  refine Ideal.mem_span_singleton.1 ((IsPrime.vanishingIdeal_zeroLocus (K := κ) _).le fun z hz => ?_)
  obtain ⟨j, h, e⟩ := low i
  rw [homogeneous_injective_system.pull_aeval_commute, homogeneous_injective_system.pow_eval_iterate, Function.iterate_mul, ← funext (f.pow_eval_iterate (L := κ) l)]
  exact term_zero_x (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 (Set.mem_biUnion h (show eval _ _ = 0 from e ▸ it i y phi_preserves_sum_condition))))
    (it i z (hz E (Ideal.mem_span_singleton_self E)))

end
end height_chain_conjectures.W

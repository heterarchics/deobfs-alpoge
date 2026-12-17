import Proofs.quadratic_form_auxiliary_data
import Proofs.discriminant_log_bounds_2
import Proofs.galois_stable_product_condition

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField IntermediateField galois_stabilizer_arithmetic.padic_norm_roots_of_unity

variable {L : field_structure_def} [NumberField L] {p n : ℕ}

private theorem nontrivial_aut_gives_large_norm_diff [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discr L) (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) {γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic}
    {z : algebraic_closure_Q_galois_stabilizer_arithmetic} (hz : z ∈ L) (ne : γ z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖ := by
  obtain ⟨y, hy⟩ := embedding_separation_unit (p_not_div_discr_implies h) (ι.comp ((γ : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic).comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic)))
    (ι.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic)) fun e => ne (ι.injective (RingHom.congr_fun e ⟨z, hz⟩))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖)
    (have := (RingOfIntegers.basis L).index_nonempty; Finset.univ_nonempty)
  let j := algebraMap (𝓞 L) algebraic_closure_Q_galois_stabilizer_arithmetic
  exact ⟨i, (hy.trans_eq (one_mul _)).trans (ring_homomorphism_norm_bound_padic_norm_bounds_and_embeddings ((ι.comp ((γ : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic).comp j)).toAddMonoidHom -
    (ι.comp j).toAddMonoidHom) (norm_nonneg _) (fun k => (congrArg norm (map_sub ι _ _)).ge.trans
      (hi k (Finset.mem_univ k))) y)⟩

theorem p_adic_invariance_discriminant_criterion_result : p_adic_invariance_discriminant_criterion := fun L _ n => by
  refine ⟨fun h p hp hn c => ?_, fun h z hz p hp ι γ hn f => by_contra fun ne => ?_⟩
  · have := Fact.mk hp
    have : NumberField (⊥ : field_structure_def) := {}
    refine discriminant_bound_number_field.unramified_prime_preserved_under_extension (K := ⊥) (fun c => ?_) (fun w hw γ ⟨E, f⟩ z hz => h z hz E.p E.e γ.1
      (hn.trans_eq ((Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 (Int.natCast_dvd_natCast.1
        ((axiom_bundle.padic_data.divisibility_iff_dvd ⟨E.p, E.e, E.above⟩ _).1 hw))).symm) f) (Int.natCast_dvd.1 c)
    rw [discr_eq_discr_of_algEquiv _ (botEquiv ℚ algebraic_closure_Q_galois_stabilizer_arithmetic), discr_rat] at c
    exact hp.not_dvd_one c
  obtain ⟨i, hi⟩ := nontrivial_aut_gives_large_norm_diff (h p hp.out hn) ι hz ne
  exact hi.not_gt (by simpa using f _ (norm_embedding_le_one (ι.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic)) _))

private theorem posdef_matrix_cholesky [hp : Fact p.Prime] (h : (p : ℤ) ∣ discr L) : ∃ (x y : 𝓞 L) (k : ℕ)
    (ι : L →+* PadicAlgCl p), y * p = x ^ (k + 1) ∧ ‖(p : PadicAlgCl p)‖ < ‖ι x‖ := by
  by_contra! c
  have hu : galois_stabilizer_arithmetic.euler_product_convergence L p := fun ι z hz => by
    have le : (Ideal.span {(p : 𝓞 L)}).radical ≤ (height_one_ideal ι).asIdeal := (height_one_ideal ι).isPrime.isRadical.radical_le_iff.2
      ((Ideal.span_singleton_le_iff_mem _).2 ((nat_mem_height_one_ideal_iff_dvd ι).2 dvd_rfl))
    obtain ⟨x, ⟨k, hk⟩, hx⟩ := SetLike.not_le_iff_exists.1 fun s : (Ideal.span {(p : 𝓞 L)}).radical ≤
        (height_one_ideal ι).asIdeal ^ 2 => by
      obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 s
      have I₀ : I ≠ 0 := by
        rintro rfl
        simpa [hp.out.ne_zero] using Ideal.le_radical.trans hI.le
      have : (height_one_ideal ι).asIdeal * I ≤ (height_one_ideal ι).asIdeal ^ 2 * I := hI ▸ fun a ha => Ideal.mem_radical_of_pow_mem
        (hI ▸ Ideal.mul_mono_right (Ideal.pow_le_self two_ne_zero) (mul_pow _ I 2 ▸ Ideal.pow_mem_pow ha 2))
      rw [← Ideal.dvd_iff_le, mul_dvd_mul_iff_right I₀, sq] at this
      exact (height_one_ideal ι).irreducible.not_isUnit ((height_one_ideal ι).irreducible.squarefree _ this)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.pow_mem_of_pow_mem _ hk k.le_succ)
    have bool_generator := uniformizer_valuation_is_exp_neg_one (le ⟨k, hk⟩) hx
    have lt : ‖ι x‖ < 1 := le ⟨k, hk⟩
    have pos : 0 < ‖ι x‖ := norm_pos_iff.2 fun e => hx (by
      rw [map_eq_zero, RingOfIntegers.coe_eq_zero_iff] at e
      exact e ▸ zero_mem _)
    have e := norm_formula_via_valuation ι bool_generator (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : L) ≠ 0)
    rw [map_natCast] at e
    have up : ‖(p : PadicAlgCl p)‖ ≤ ‖ι x‖ := e.trans_le ((zpow_le_zpow_right_of_le_one₀ pos lt.le
      ((zpow_lt_one_iff_right_of_lt_one₀ pos lt).1 (e ▸ norm_nat_lt_one_iff_dvd.2 dvd_rfl))).trans_eq (zpow_one _))
    exact ⟨_, by rw [norm_formula_via_valuation ι bool_generator hz, le_antisymm (c x y k ι hy) up, norm_p_eq_inv_p_padic_norm_bounds_and_embeddings, inv_zpow']⟩
  have h2 := discriminant_separation_bound le_rfl (embedding_separation_unit hu)
  rw [one_pow, one_mul, ← norm_natAbs] at h2
  exact absurd (norm_nat_lt_one_iff_dvd.2 (Int.natCast_dvd.1 h)) (not_lt.2 h2)

private theorem property_n_iff_large_primes_undivided {z : algebraic_closure_Q_galois_stabilizer_arithmetic} [NumberField ℚ⟮z⟯] :
    p_adic_galois_invariance n z ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr ℚ⟮z⟯ :=
  Iff.trans ⟨fun h x hx p hp ι γ hn f => number_field_discriminant_height_bounds.prime_ideal_containment_set.mem_stab_iff_fixes.2 (@h p hp ι γ hn f) x hx,
    fun h => h z (mem_adjoin_simple_self ℚ z)⟩ (p_adic_invariance_discriminant_criterion_result _ n)

private theorem adjoins_number_field (z : algebraic_closure_Q_galois_stabilizer_arithmetic) : NumberField ℚ⟮z⟯ :=
  have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z).isIntegral
  {}

private theorem property_n_iff_aut_orbit_condition {z : algebraic_closure_Q_galois_stabilizer_arithmetic} : p_adic_galois_invariance n z ↔ ∃ l : List algebraic_closure_Q_galois_stabilizer_arithmetic,
    (∀ x ∈ l, valuation_bound_def n x {w | w ∈ [1]}) ∧
      ∀ γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, γ z = z ∨ valuation_bound_def n 1 {w | w ∈ l.map fun x => γ x - x} := by
  have := adjoins_number_field z
  refine ⟨fun h => ⟨Finset.univ.toList.map fun i => (RingOfIntegers.basis ℚ⟮z⟯ i : ℚ⟮z⟯), fun x hx p _ ι _ => ?_,
    fun γ => or_iff_not_imp_left.2 fun ne p hp ι hn => ?_⟩, fun ⟨l, int, h⟩ p _ ι γ hn f =>
      (h γ).resolve_right fun d => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨1, by simp, one_ne_zero, by simpa using norm_embedding_le_one (ι.comp (algebraMap ℚ⟮z⟯ algebraic_closure_Q_galois_stabilizer_arithmetic)) _⟩
  · obtain ⟨i, hi⟩ := nontrivial_aut_gives_large_norm_diff (property_n_iff_large_primes_undivided.1 h p hp.out hn) ι (mem_adjoin_simple_self ℚ z) ne
    exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))),
      fun e => hi.not_gt (by simp [e]), by rwa [map_one, norm_one]⟩
  obtain ⟨_, m, -, le⟩ := d p ι hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
  exact le.not_gt (by simpa using f x (by simpa using int x hx p ι hn))

private theorem not_property_n_iff_prime_power_condition {z : algebraic_closure_Q_galois_stabilizer_arithmetic} : ¬ p_adic_galois_invariance n z ↔ ∃ w : algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ, w.2.1.Prime ∧
    w.1 ∈ ℚ⟮z⟯ ∧ valuation_bound_def n (w.1 ^ (w.2.2 + 1)) {v | v ∈ [(w.2.1 : algebraic_closure_Q_galois_stabilizer_arithmetic)]} ∧
      ¬ valuation_bound_def n w.1 {v | v ∈ [(w.2.1 : algebraic_closure_Q_galois_stabilizer_arithmetic)]} := by
  have := adjoins_number_field z
  rw [property_n_iff_large_primes_undivided]
  refine ⟨fun h => ?_, fun ⟨⟨x, p, k⟩, hp, hx, d, d'⟩ h => d' fun q hq ι hn =>
    ⟨p, by simp, Nat.cast_ne_zero.2 hp.ne_zero, ?_⟩⟩
  · push Not at h
    obtain ⟨p, hp, hn, h⟩ := h
    have := Fact.mk hp
    obtain ⟨x, y, k, ι, e, lt⟩ := posdef_matrix_cholesky h
    refine ⟨⟨(x : ℚ⟮z⟯), p, k⟩, hp, Subtype.prop _, fun q _ τ _ =>
      ⟨p, by simp, Nat.cast_ne_zero.2 hp.ne_zero, ?_⟩, fun d => ?_⟩
    · have := congrArg (algebraMap _ algebraic_closure_Q_galois_stabilizer_arithmetic) e
      rw [map_mul, map_pow, map_natCast] at this
      refine (congrArg (‖τ ·‖) this).ge.trans ?_
      rw [map_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_embedding_le_one (τ.comp (algebraMap ℚ⟮z⟯ algebraic_closure_Q_galois_stabilizer_arithmetic)) y)
    let _ := ι.toAlgebra
    have : Algebra.IsAlgebraic ℚ⟮z⟯ algebraic_closure_Q_galois_stabilizer_arithmetic := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let τ : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ⟮z⟯] PadicAlgCl p := IsAlgClosed.lift
    obtain ⟨_, m, -, le⟩ := d p τ.toRingHom hn
    rw [List.mem_singleton.1 m, map_natCast] at le
    exact lt.not_ge ((congrArg norm (τ.commutes _)).ge.trans le)
  obtain ⟨_, m, -, le⟩ := d q ι hn
  rw [List.mem_singleton.1 m, map_pow, norm_pow, map_natCast] at le
  rw [map_natCast]
  by_cases c : q ∣ p
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq.out hp).1 c
    rcases eq_or_ne x 0 with rfl | x₀
    · simp
    obtain ⟨a, ha⟩ := p_not_div_discr_implies (h q hp hn) (ι.comp (algebraMap ℚ⟮z⟯ algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟨x, hx⟩ (mt Subtype.ext_iff.1 x₀)
    have lt := (pow_lt_one_iff_of_nonneg (norm_nonneg _) k.succ_ne_zero).1 (le.trans_lt (norm_nat_lt_one_iff_dvd.2 c))
    rw [show ‖ι x‖ = _ from ha] at lt ⊢
    rw [norm_p_eq_inv_p_padic_norm_bounds_and_embeddings, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ base_greater_than_one.le (Int.le_sub_one_of_lt ((zpow_lt_one_iff_right₀ base_greater_than_one).1 lt))
  exact ((pow_le_one_iff_of_nonneg (norm_nonneg _) k.succ_ne_zero).1
    (le.trans (IsUltrametricDist.norm_natCast_le_one _ _))).trans (not_lt.1 (mt norm_nat_lt_one_iff_dvd.1 c))

open number_field_discriminant_height_bounds.prime_ideal_containment_set

attribute [local irreducible] Computable ComputablePred REPred valuation_bound_def p_adic_galois_invariance lookup_at_index

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic]
  (valuation_subring_contains_local_ring : ComputablePred fun x : ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic => valuation_bound_def x.1 x.2.1 {z | z ∈ x.2.2})
include valuation_subring_contains_local_ring

private theorem computable_predicate {α : Type} [Primcodable α] {f : α → ℕ} {u : α → algebraic_closure_Q_galois_stabilizer_arithmetic} {l : α → List algebraic_closure_Q_galois_stabilizer_arithmetic}
    (hf : Computable f) (hu : Computable u) (hl : Computable l) :
    ComputablePred fun a => valuation_bound_def (f a) (u a) {z | z ∈ l a} :=
  (computable_pred_comp_computable_function_closure_5 valuation_subring_contains_local_ring (hf.pair (hu.pair hl))).of_eq fun _ => Iff.rfl

section
variable [computable_ring]

private theorem computable_list_aut_orbit_predicate {I : List algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic → List (List algebraic_closure_Q_galois_stabilizer_arithmetic)} (hI : Computable I) :
    ComputablePred fun a : (ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic) × List algebraic_closure_Q_galois_stabilizer_arithmetic => (∀ x ∈ a.2, valuation_bound_def a.1.1 x {w | w ∈ [1]}) ∧
    ∀ t ∈ I ([], a.1.2 :: a.2), lookup_at_index (a.1.2 :: a.2) t a.1.2 = a.1.2 ∨
      valuation_bound_def a.1.1 1 {w | w ∈ a.2.map fun x => lookup_at_index (a.1.2 :: a.2) t x - x} := by
  refine computable_pred_and_computable_function_closure_5 ?_ ?_
  · refine computable_pred_forall_mem_list_computable_function_closure_5 ?_ (by fun_prop)
    exact computable_predicate valuation_subring_contains_local_ring (by fun_prop) .snd (.const _)
  refine computable_pred_forall_mem_list_computable_function_closure_5 ?_ (by fun_prop)
  exact computable_pred_or_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) (computable_predicate valuation_subring_contains_local_ring (by fun_prop) (.const _) (by fun_prop))

private theorem computable_prime_power_negation_predicate : ComputablePred fun b : (ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic) × algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ => b.2.2.1.Prime ∧ b.2.1 ∈ ℚ⟮b.1.2⟯ ∧
    valuation_bound_def b.1.1 (b.2.1 ^ (b.2.2.2 + 1)) {v | v ∈ [(b.2.2.1 : algebraic_closure_Q_galois_stabilizer_arithmetic)]} ∧
      ¬ valuation_bound_def b.1.1 b.2.1 {v | v ∈ [(b.2.2.1 : algebraic_closure_Q_galois_stabilizer_arithmetic)]} := by
  have h₁ : Computable fun b : (ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic) × algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ => b.1.1 := by fun_prop
  have h₂ : Computable fun b : (ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic) × algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ => b.2.1 := by fun_prop
  have h₃ : Computable fun b : (ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic) × algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ => b.2.2.1 := by fun_prop
  have h₄ : Computable fun b : (ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic) × algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ => [(b.2.2.1 : algebraic_closure_Q_galois_stabilizer_arithmetic)] := by fun_prop
  have h₅ : Computable fun b : (ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic) × algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ => b.2.2.2 + 1 := by fun_prop
  have h₆ := computable_pred_comp_computable_function_closure_5 (number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms.computable_gen_membership number_field_discriminant_height_bounds.list_aut_equiv_computable_pred_main) ((Computable.snd.comp (Computable.fst)).pair h₂)
  exact computable_pred_and_computable_function_closure_5 (computable_pred_prime h₃) (computable_pred_and_computable_function_closure_5 h₆ (computable_pred_and_computable_function_closure_5 
    (computable_predicate valuation_subring_contains_local_ring h₁ (computable_pow_computable_function_closure_2_3 h₂ h₅) h₄) 
    (computable_predicate valuation_subring_contains_local_ring h₁ h₂ h₄).not))

end

theorem computable_ratio_condition (field : computable_add_mul_on_algebraic_closure) :
    ComputablePred fun x : ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic => p_adic_galois_invariance x.1 x.2 := by
  have : computable_ring := ⟨field.1, field.2⟩
  obtain ⟨I, hI, image⟩ := number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms.computable_fixed_point_aut_image number_field_discriminant_height_bounds.list_aut_equiv_computable_pred_main
  have yes := number_field_discriminant_height_bounds.recursively_enumerable_predicates_2.exists_computable_B_is_repred (computable_list_aut_orbit_predicate valuation_subring_contains_local_ring hI)
  have no := number_field_discriminant_height_bounds.recursively_enumerable_predicates_2.exists_computable_B_is_repred (computable_prime_power_negation_predicate valuation_subring_contains_local_ring)
  simp only [← not_property_n_iff_prime_power_condition] at no
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨yes.of_eq fun a => ?_, no⟩
  rw [property_n_iff_aut_orbit_condition]
  dsimp only
  refine exists_congr fun l => and_congr_right' ?_
  have key (γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) : lookup_at_index (a.2 :: l) ((a.2 :: l).map γ) a.2 = γ a.2 ∧
      (l.map fun x => lookup_at_index (a.2 :: l) ((a.2 :: l).map γ) x - x) = l.map fun x => γ x - x :=
    ⟨lookup_map_eq_apply γ List.mem_cons_self, List.map_congr_left fun x hx => by rw [lookup_map_eq_apply γ (List.mem_cons_of_mem _ hx)]⟩
  refine ⟨fun h γ => ?_, fun h t ht => ?_⟩
  · rw [← (key γ).1, ← (key γ).2]
    exact h _ ((image _ _ _).2 ⟨γ, nofun, rfl⟩)
  obtain ⟨γ, -, rfl⟩ := (image _ _ _).1 ht
  rw [(key γ).1, (key γ).2]
  exact h γ

end matrix_quadratic_forms_2

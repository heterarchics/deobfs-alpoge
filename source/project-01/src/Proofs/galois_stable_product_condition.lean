import Proofs.computable_galois_enumeration

namespace number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms

open prime_ideal_containment_set Polynomial
open recursively_enumerable_predicates_2

theorem rational_in_set_has_numerator_denominator {b : ℕ} {q : ℚ} (h : (q : algebraic_closure_Q_galois_stabilizer_arithmetic) ∈ noncontracting_embedding b) :
    ∃ n ∈ homogeneous_prime_annihilator.int_interval_list b, ∃ d ∈ homogeneous_prime_annihilator.int_interval_list b, (q : algebraic_closure_Q_galois_stabilizer_arithmetic) = (n : algebraic_closure_Q_galois_stabilizer_arithmetic) / d := by
  obtain ⟨g, h0, -, h2, h3⟩ := h
  by_cases hq : q = 0
  · exact ⟨0, homogeneous_prime_annihilator.mem_bounded_set_iff_natAbs_le.2 (by simp), 0, homogeneous_prime_annihilator.mem_bounded_set_iff_natAbs_le.2 (by simp), by simp [hq]⟩
  have h4 : aeval q g = 0 := by
    apply (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic).injective
    rw [← aeval_algebraMap_apply, map_zero]
    exact h3
  obtain ⟨f, hf, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g h0 0
  generalize rootMultiplicity 0 g = k at hf
  simp only [map_zero, sub_zero, X_dvd_iff] at hf hn
  have h5 : aeval q f = 0 := by simpa [hf, hq] using h4
  have e1 : f.coeff 0 = g.coeff k := by simpa [hf] using (coeff_X_pow_mul f k 0).symm
  refine ⟨IsFractionRing.num ℤ q, homogeneous_prime_annihilator.mem_bounded_set_iff_natAbs_le.2 ?_, IsFractionRing.den ℤ q, homogeneous_prime_annihilator.mem_bounded_set_iff_natAbs_le.2 ?_, ?_⟩
  · exact (Int.natAbs_le_of_dvd_ne_zero (num_dvd_of_is_root h5) hn).trans (e1 ▸ h2 k)
  · exact (Int.natAbs_le_of_dvd_ne_zero (den_dvd_of_is_root h4)
      (leadingCoeff_ne_zero.2 h0)).trans (h2 _)
  · have := congrArg (Rat.cast : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (IsFractionRing.mk'_num_den' ℤ q)
    simpa using this.symm

theorem rational_iff_ring_aut_fixed (z : algebraic_closure_Q_galois_stabilizer_arithmetic) : (∃ q : ℚ, (q : algebraic_closure_Q_galois_stabilizer_arithmetic) = z) ↔ ∀ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, g z = z := by
  have : IsAlgClosure ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosure.isGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic
  refine ⟨?_, fun h => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).2
    fun g => h g.toRingEquiv⟩
  rintro ⟨q, rfl⟩ g
  simp

def filter_structure_shift_lift_convexity (S : List algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∀ i ∈ List.range S.length.succ, ∃ q : ℚ, (q : algebraic_closure_Q_galois_stabilizer_arithmetic) = (S.map fun w => (i : algebraic_closure_Q_galois_stabilizer_arithmetic) - w).prod

theorem ring_aut_commutes_with_shifted_product (g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) (S : List algebraic_closure_Q_galois_stabilizer_arithmetic) (i : ℕ) :
    g (S.map fun w => (i : algebraic_closure_Q_galois_stabilizer_arithmetic) - w).prod = ((S.map g).map fun w => (i : algebraic_closure_Q_galois_stabilizer_arithmetic) - w).prod := by
  simp [map_list_prod, Function.comp_def]

theorem filter_structure_shift_lift_convexity.mem_2 {S : List algebraic_closure_Q_galois_stabilizer_arithmetic} (h : filter_structure_shift_lift_convexity S) (g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) {z : algebraic_closure_Q_galois_stabilizer_arithmetic} (hz : z ∈ S) :
    g z ∈ S := by
  have d : ∀ L : List algebraic_closure_Q_galois_stabilizer_arithmetic, (C 1 * (L.map fun w => X - C w).prod).natDegree ≤ L.length := fun L => by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_list_prod_le _).trans ?_)
    simp [Function.comp_def]
  have : C 1 * (S.map fun w => X - C w).prod = C 1 * ((S.map g).map fun w => X - C w).prod := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range (S.length + 1))
      (v := fun i : ℕ => (i : algebraic_closure_Q_galois_stabilizer_arithmetic)) Nat.cast_injective.injOn ?_ fun i hi => ?_
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := natDegree_sub_le (C 1 * (S.map fun w => X - C w).prod)
        (C 1 * ((S.map g).map fun w => X - C w).prod)
      have := d S
      have := d (S.map g)
      rw [List.length_map] at this
      rw [Finset.card_range, Nat.cast_lt]
      omega
    · rw [eval_C_mul_prod_X_sub_C, eval_C_mul_prod_X_sub_C, ← ring_aut_commutes_with_shifted_product,
        (rational_iff_ring_aut_fixed _).1 (h i (by simpa using hi))]
  have e := congrArg (eval (g z)) this
  rw [eval_C_mul_prod_X_sub_C, eval_C_mul_prod_X_sub_C, one_mul, one_mul,
    List.prod_eq_zero (l := (S.map g).map fun w => g z - w)
      (List.mem_map.2 ⟨g z, List.mem_map_of_mem hz, sub_self _⟩), List.prod_eq_zero_iff] at e
  obtain ⟨w, hw, e⟩ := List.mem_map.1 e
  rwa [sub_eq_zero.1 e]

theorem aut_invariant_nodup_list_satisfies_product_condition {S : List algebraic_closure_Q_galois_stabilizer_arithmetic} (hn : S.Nodup) (h : ∀ (g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic), ∀ z ∈ S, g z ∈ S) :
    filter_structure_shift_lift_convexity S := fun i _ => (rational_iff_ring_aut_fixed _).2 fun g => by
  rw [ring_aut_commutes_with_shifted_product]
  refine (List.Perm.map _ ((List.perm_ext_iff_of_nodup (hn.map g.injective) hn).2
    fun z => ⟨fun hz => ?_, fun hz => ?_⟩)).prod_eq
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact h g w hw
  · exact List.mem_map.2 ⟨g.symm z, h g.symm z hz, g.apply_symm_apply z⟩

theorem adjoin_dim_equiv_theta_condition {L : List algebraic_closure_Q_galois_stabilizer_arithmetic} (h : ∀ (g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic), ∀ z ∈ L, g z ∈ L) {x : algebraic_closure_Q_galois_stabilizer_arithmetic} (hx : x ∈ L)
    (y : algebraic_closure_Q_galois_stabilizer_arithmetic) : (∀ S ∈ L.sublists', filter_structure_shift_lift_convexity S → x ∈ S → y ∈ S) ↔ ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, g x = y := by
  classical
  constructor
  · intro H
    have m : ∀ z, z ∈ L.dedup.filter (fun z => decide (∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, g x = z)) ↔
        ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, g x = z := fun z => by
      simp only [List.mem_filter, List.mem_dedup, decide_eq_true_eq]
      exact and_iff_right_of_imp fun ⟨g, hg⟩ => hg ▸ h g x hx
    refine (m y).1 (H _ (List.mem_sublists'.2 (List.filter_sublist.trans L.dedup_sublist))
      (aut_invariant_nodup_list_satisfies_product_condition (L.nodup_dedup.filter _) fun g z hz => ?_) ((m x).2 ⟨1, rfl⟩))
    obtain ⟨g', rfl⟩ := (m z).1 hz
    exact (m _).2 ⟨g * g', rfl⟩
  · rintro ⟨g, rfl⟩ S - hS hx
    exact hS.mem_2 g hx

theorem eval_comp_ring_hom (g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) (f : List algebraic_closure_Q_galois_stabilizer_arithmetic) (N : ℕ) : ev (f.map g) N = g (ev f N) := by
  simp only [ev, list_sum_eq_finset_sum_recursively_enumerable_predicates_3, map_sum, List.length_map, map_mul, map_pow, map_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.1 hi]

theorem separation_two_valuations (T : List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) (Y_sum_component : List algebraic_closure_Q_galois_stabilizer_arithmetic) :
    ∃ N : ℕ, ∀ t ∈ T, t.length = Y_sum_component.length → ev t N = ev Y_sum_component N → t = Y_sum_component := by
  have : ∀ t : List algebraic_closure_Q_galois_stabilizer_arithmetic, {N : ℕ | t.length = Y_sum_component.length ∧ ev t N = ev Y_sum_component N ∧ t ≠ Y_sum_component}.Finite := by
    intro t
    by_cases h : map_aeval_2 t - map_aeval_2 Y_sum_component = 0
    · refine Set.finite_empty.subset fun N ⟨h1, _, h3⟩ => h3 ?_
      refine List.ext_getElem h1 fun i a b => ?_
      rw [← List.getD_eq_getElem _ 0 a, ← List.getD_eq_getElem _ 0 b, ← dual_finsupp_coeff_eq_phi, ← dual_finsupp_coeff_eq_phi,
        sub_eq_zero.1 h]
    · refine ((finite_setOfPred_isRoot h).preimage
        (f := fun N : ℕ => (N : algebraic_closure_Q_galois_stabilizer_arithmetic)) Nat.cast_injective.injOn).subset fun N ⟨_, h2, _⟩ => ?_
      simp [poly_eval_factorization, h2]
  obtain ⟨N, hN⟩ := ((List.finite_toSet T).biUnion fun t _ => this t).exists_notMem
  refine ⟨N, fun t ht h1 h2 => by_contra fun h3 => hN (Set.mem_biUnion ht ⟨h1, h2, h3⟩)⟩

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] {A : Type} [Primcodable A]

theorem computable_pred_rational_valued {z : A → algebraic_closure_Q_galois_stabilizer_arithmetic} (hz : Computable z) : ComputablePred fun a => ∃ q : ℚ, (q : algebraic_closure_Q_galois_stabilizer_arithmetic) = z a := by
  obtain ⟨S, h1, h2⟩ := computable_sublist_and_membership
  refine computable_pred_comp_computable_function_closure_5 (p := fun z : algebraic_closure_Q_galois_stabilizer_arithmetic => ∃ q : ℚ, (q : algebraic_closure_Q_galois_stabilizer_arithmetic) = z) (ComputablePred.of_eq
    (p := fun z : algebraic_closure_Q_galois_stabilizer_arithmetic => ∃ n ∈ homogeneous_prime_annihilator.int_interval_list (S [z]).2, ∃ d ∈ homogeneous_prime_annihilator.int_interval_list (S [z]).2, z = (n : algebraic_closure_Q_galois_stabilizer_arithmetic) / d)
    (by h_aux_7) fun z => ⟨?_, ?_⟩) hz
  · rintro ⟨n, -, d, -, rfl⟩
    exact ⟨n / d, by simp⟩
  · rintro ⟨q, rfl⟩
    exact rational_in_set_has_numerator_denominator (((h2 _).2 _).1 ((h2 _).1 _ (by simp)))

theorem computable_pred_galois_stable_product {S : A → List algebraic_closure_Q_galois_stabilizer_arithmetic} (hS : Computable S) : ComputablePred fun a => filter_structure_shift_lift_convexity (S a) := by
  refine computable_pred_forall_mem_list_computable_function_closure_5 ?_ (computable_list_range_computable_function_closure_5 (computable_succ_computable_function_closure_5 (computable_list_length_computable_function_closure_5 hS)))
  refine computable_pred_rational_valued ?_
  fun_prop

theorem computable_pred_orbit_membership {x y : A → algebraic_closure_Q_galois_stabilizer_arithmetic} (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, g (x a) = y a := by
  obtain ⟨S, h1, h2⟩ := computable_sublist_and_membership
  refine ComputablePred.of_eq
    (p := fun a => ∀ T ∈ (S [x a]).1.sublists', filter_structure_shift_lift_convexity T → x a ∈ T → y a ∈ T) ?_ fun a =>
    adjoin_dim_equiv_theta_condition (fun g z hz => ((h2 _).2 _).2 (bound_set_stable_under_aut g (((h2 _).2 _).1 hz)))
      ((h2 _).1 _ (by simp)) _
  refine computable_pred_forall_mem_list_computable_function_closure_5 ?_ (by fun_prop)
  refine computable_pred_imp_computable_function_closure_5 (computable_pred_galois_stable_product ?_) ?_
  all_goals h_aux_7

theorem list_aut_equiv_computable_pred_main : list_aut_equiv_computable_pred := by
  obtain ⟨S, h1, h2⟩ := computable_sublist_and_membership
  obtain ⟨N, nat_index_eq, pair_two_eq_add⟩ := computable_choice (r := fun (x : List algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic) (N : ℕ) =>
    ∀ t ∈ list_prefixes_n (S x.1).1 x.1.length, t.length = x.2.length → ev t N = ev x.2 N → t = x.2)
    (by h_aux_7) fun x => separation_two_valuations _ _
  refine ComputablePred.of_eq (p := fun x : List algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic => x.1.length = x.2.length ∧
    ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, g (ev x.1 (N x)) = ev x.2 (N x))
    (computable_pred_and_computable_function_closure_5 (by h_aux_7) (computable_pred_orbit_membership (by fun_prop) (by fun_prop))) fun x => ⟨?_, ?_⟩
  · rintro ⟨h, g, hg⟩
    refine ⟨g, pair_two_eq_add x _ (list_prefixes_n_mem_iff.2 ⟨by simp, fun a ha => ?_⟩) (by simpa using h)
      ((eval_comp_ring_hom _ _ _).trans hg)⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    exact ((h2 _).2 _).2 (bound_set_stable_under_aut g (((h2 _).2 _).1 ((h2 _).1 z hz)))
  · rintro ⟨g, hg⟩
    exact ⟨by simp [← hg], g, by rw [← eval_comp_ring_hom, hg]⟩

end number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms

namespace number_field_discriminant_height_bounds

theorem list_aut_equiv_computable_pred_main [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] : list_aut_equiv_computable_pred :=
  galois_stable_sets_ring_automorphisms.list_aut_equiv_computable_pred_main

end number_field_discriminant_height_bounds

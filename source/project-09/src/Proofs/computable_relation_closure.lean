import Proofs.clause_reindex_encoding

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial V.extended_scheme_height_properties Encodable

namespace implication_to

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem computable_relation_composition {R : β → (ℕ → ℂ) → Prop} {f : α → β} {v : α × ℕ → ℕ} (hR : arithmetically_definable_computable_polynomial_axioms_and_schanuel R)
    (hf : Computable f) (boolean_component_weight : Computable v) : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => R (f a) fun i => x (v (a, i)) := by
  obtain ⟨E, hE, h_taylor_eq⟩ := hR
  refine ⟨fun a => (E (f a)).map (reindex_chain (even_interleave_x fun i => v (a, i))),
    computable_map_reindex_list (ρ := fun p : α × ℕ => even_interleave_x (fun i => v (p.1, i)) p.2) (computable_curried_pair_evaluation boolean_component_weight)
      (hE.comp hf), fun a x => ?_⟩
  dsimp only
  rw [h_taylor_eq]
  refine exists_congr fun y => ?_
  show truncation_cone_approximation _ _ ↔ truncation_cone_approximation _ _
  rw [vanishes_map_reindex, eval_compose_even_interleave]

theorem computable_pred_ignores_sequence {P : α → Prop} (hP : ComputablePred P) : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a (_ : ℕ → ℂ) => P a := by
  obtain ⟨inst, hP⟩ := hP
  refine ⟨fun a => bif decide (P a) then [] else [multiset_nil], Computable.cond hP (Computable.const _)
    (Computable.const _), fun a x => ?_⟩
  by_cases h : P a
  · simp only [h, decide_true, Bool.cond_true, true_iff]
    exact ⟨0, vanishes_empty_list _⟩
  · simp only [h, decide_false, Bool.cond_false, false_iff]
    rintro ⟨y, hy⟩
    have h1 := hy multiset_nil (List.mem_singleton_self _)
    rw [valuation_one_height_bound_algebraic_independence] at h1
    exact one_ne_zero h1

theorem computable_mv_poly_zero_set {p : α → MvPolynomial ℕ ℤ} (hp : computable_function_closure_2 p) : bi_arithmetically_definable fun a x => aeval x (p a) = 0 := by
  obtain ⟨c, hc, h_s_c_ne_zero⟩ := hp
  have key : ∀ a (x y : ℕ → ℂ), (reindex_chain (fun j => 2 * j) (c a)).val (matrix_patch x y) = aeval x (p a) := by
    intro a x y
    rw [reindex_chain_eval, ← h_s_c_ne_zero, aeval_X_eq_val]
    congr 1
    funext j
    exact interleave_even_index_computable_relations_and_chain_vanishing x y j
  have hr : Computable fun a => reindex_chain (fun j => 2 * j) (c a) :=
    computable_reindex_single (ρ := fun p : α × ℕ => 2 * p.2) (by fun_prop) hc
  refine ⟨⟨fun a => [reindex_chain (fun j => 2 * j) (c a)], number_field_discriminant_height_bounds.computable_function_closure_3.cons_nat (Computable.const []) hr, fun a x => ?_⟩,
    ⟨fun a => [pre 1 (reindex_chain (fun j => 2 * j) (c a)) ++ [(true, [])]],
      number_field_discriminant_height_bounds.computable_function_closure_3.cons_nat (Computable.const []) (number_field_discriminant_height_bounds.computable_function_closure_3.equivalent_non_top_append (computable_pre hr) (Computable.const _)), fun a x => ?_⟩⟩
  · show _ ↔ ∃ y, truncation_cone_approximation _ _
    simp only [vanishes_singleton, key, exists_const]
  · show _ ↔ ∃ y, truncation_cone_approximation _ _
    simp only [vanishes_singleton, val_append, prepend_chain_eval, key, poly_val_neg_one, eval_at_one_gives_y0]
    constructor
    · intro h
      exact ⟨fun _ => (aeval x (p a))⁻¹, by simp [h]⟩
    · rintro ⟨y, hy⟩ h
      rw [h, mul_zero, zero_add] at hy
      exact absurd hy (by norm_num)

theorem computable_invariant_under_ring_endomorphism {R : α → (ℕ → ℂ) → Prop} (hR : arithmetically_definable_computable_polynomial_axioms_and_schanuel R) :
    ∀ a x (σ : ℂ →+* ℂ), R a x → R a (σ ∘ x) := by
  obtain ⟨E, -, h_taylor_eq⟩ := hR
  intro a x σ h
  obtain ⟨y, hy⟩ := (h_taylor_eq a x).1 h
  refine (h_taylor_eq a _).2 ⟨σ ∘ y, fun c hc => ?_⟩
  rw [interleave_ring_hom_commute, ← poly_val_map_commute, hy c hc, map_zero]

theorem computable_interlacing_existential {R : α → (ℕ → ℂ) → (ℕ → ℂ) → Prop}
    (hR : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a z => R a (fun i => z (2 * i)) fun i => z (2 * i + 1)) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ∃ y, R a x y := by
  obtain ⟨E, hE, h_taylor_eq⟩ := hR
  refine ⟨fun a => (E a).map (reindex_chain mod4_reindex), computable_map_reindex_list (ρ := fun p : α × ℕ => mod4_reindex p.2) computable_second_component_operation hE,
    fun a x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw⟩ := (h_taylor_eq a (matrix_patch x y)).1 (by simpa only [interleave_even_index_computable_relations_and_chain_vanishing, interleave_odd_index_computable_relations_and_chain_vanishing] using hy)
    refine ⟨matrix_patch y w, ?_⟩
    show truncation_cone_approximation _ _
    rw [vanishes_map_reindex, eval_nested_compose_mod4]
    exact hw
  · rintro ⟨u, hu⟩
    refine ⟨fun i => u (2 * i), ?_⟩
    have hu' : truncation_cone_approximation (E a) (matrix_patch (matrix_patch x fun i => u (2 * i)) fun i => u (2 * i + 1)) := by
      rw [← eval_nested_compose_mod4, interleave_deinterleave_inv]
      exact (vanishes_map_reindex _ _ _).1 hu
    simpa only [interleave_even_index_computable_relations_and_chain_vanishing, interleave_odd_index_computable_relations_and_chain_vanishing] using (h_taylor_eq a _).2 ⟨_, hu'⟩

theorem computable_bounded_universal {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : arithmetically_definable_computable_polynomial_axioms_and_schanuel R) (hl : Computable l) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ∀ b ∈ l a, R (a, b) x := by
  classical
  obtain ⟨E, hE, h_taylor_eq⟩ := hR
  refine ⟨fun a => (l a).flatMap fun b => (E (a, b)).map (reindex_chain (odd_pair_encode (encode b))),
    number_field_discriminant_height_bounds.computable_function_closure_3.computable_list_flatMap hl (h := fun a b => (E (a, b)).map (reindex_chain (odd_pair_encode (encode b))))
      (computable_map_reindex_list (ρ := fun p : (α × β) × ℕ => odd_pair_encode (encode p.1.2) p.2)
        (computable_key_indexed_pair_operation (k := fun p : α × β => encode p.2) (Computable.encode.comp Computable.snd)) hE),
    fun a x => ?_⟩
  simp only [h_taylor_eq]
  show (∀ b ∈ l a, ∃ y, truncation_cone_approximation (E (a, b)) (matrix_patch x y)) ↔ ∃ y, truncation_cone_approximation _ (matrix_patch x y)
  simp only [vanishes_flatMap, vanishes_map_reindex, eval_compose_odd_pair]
  constructor
  · intro h
    choose! Y hY using h
    refine ⟨fun n => (decode (α := β) n.unpair.1).elim 0 fun b => Y b n.unpair.2, fun b hb => ?_⟩
    simpa [Nat.unpair_pair, encodek] using hY b hb
  · rintro ⟨y, hy⟩ b hb
    exact ⟨_, hy b hb⟩

theorem pair_root_index_is_computable : Computable pair_root_index :=
  (by fun_prop : Computable fun e : ℕ => 2 * (1 + Nat.pair e 0) + 1)

theorem computable_pre_composition {γ : Type} [Primcodable γ] {t : γ → ℕ} {c : γ → signed_nat_list} (ht : Computable t)
    (hc : Computable c) : Computable fun a => pre (t a) (c a) := by
  unfold pre
  exact number_field_discriminant_height_bounds.computable_function_closure_3.map hc (h := fun a m => (m.1, t a :: m.2))
    ((Computable.fst.comp Computable.snd).pair
      (number_field_discriminant_height_bounds.computable_function_closure_3.cons_nat (Computable.snd.comp Computable.snd) (ht.comp Computable.fst)))

theorem computable_list_lookup_with_encode {E : α × β → List signed_nat_list} (hE : Computable E) :
    Computable fun p : α × β => map_constraints_at_root (E p) (encode p.2) := by
  have h1 : Computable fun q : (α × β) × signed_nat_list => reindex_chain (fun j => odd_pair_encode_shifted (encode q.1.2) j) q.2 :=
    computable_reindex_single (ρ := fun q : ((α × β) × signed_nat_list) × ℕ => odd_pair_encode_shifted (encode q.1.1.2) q.2)
      (computable_key_indexed_pair_operation_shifted (k := fun q : (α × β) × signed_nat_list => encode q.1.2)
        (Computable.encode.comp (Computable.snd.comp Computable.fst))) Computable.snd
  have h2 : Computable fun q : (α × β) × signed_nat_list =>
      pre (pair_root_index (encode q.1.2)) (reindex_chain (odd_pair_encode_shifted (encode q.1.2)) q.2) :=
    computable_pre_composition (pair_root_index_is_computable.comp (Computable.encode.comp (Computable.snd.comp Computable.fst))) h1
  unfold map_constraints_at_root
  exact number_field_discriminant_height_bounds.computable_function_closure_3.map hE (h := fun p c => pre (pair_root_index (encode p.2)) (reindex_chain (odd_pair_encode_shifted (encode p.2)) c)) h2

theorem computable_map_encode_list {l : α → List β} (hl : Computable l) :
    Computable fun a => build_polynomial_clause ((l a).map encode) := by
  unfold build_polynomial_clause
  exact number_field_discriminant_height_bounds.computable_function_closure_3.equivalent_non_top_append (number_field_discriminant_height_bounds.computable_function_closure_3.map (number_field_discriminant_height_bounds.computable_function_closure_3.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
      (h := fun _ e => (false, [1, pair_root_index e]))
      ((Computable.const false).pair (number_field_discriminant_height_bounds.computable_function_closure_3.cons_nat (number_field_discriminant_height_bounds.computable_function_closure_3.cons_nat (Computable.const [])
        (pair_root_index_is_computable.comp Computable.snd)) (Computable.const 1)))) (Computable.const _)

theorem computable_bounded_existential {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : arithmetically_definable_computable_polynomial_axioms_and_schanuel R) (hl : Computable l) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ∃ b ∈ l a, R (a, b) x := by
  classical
  obtain ⟨E, hE, h_taylor_eq⟩ := hR
  refine ⟨fun a => build_polynomial_clause ((l a).map encode) :: (l a).flatMap fun b => map_constraints_at_root (E (a, b)) (encode b),
    number_field_discriminant_height_bounds.computable_function_closure_3.cons_nat (number_field_discriminant_height_bounds.computable_function_closure_3.computable_list_flatMap hl (h := fun a b => map_constraints_at_root (E (a, b)) (encode b)) (computable_list_lookup_with_encode hE))
      (computable_map_encode_list hl), fun a x => ?_⟩
  simp only [h_taylor_eq]
  show (∃ b ∈ l a, ∃ y, truncation_cone_approximation (E (a, b)) (matrix_patch x y)) ↔ ∃ y, truncation_cone_approximation _ (matrix_patch x y)
  simp only [vanishes_cons, polynomial_clause_evaluation, vanishes_flatMap, constraint_list_iff, eval_at_one_gives_y0, eval_at_pair_root, eval_compose_odd_pair_shifted]
  simp only [List.map_map, Function.comp_def]
  constructor
  · rintro ⟨b, hb, residual_vector, hy0⟩
    let Y : ℕ → ℂ := fun i => if i = 0 then (((l a).filter fun b' => decide (b' = b)).length : ℂ)⁻¹ else
      if (i - 1).unpair.1 = encode b then (if (i - 1).unpair.2 = 0 then 1 else residual_vector ((i - 1).unpair.2 - 1)) else 0
    have hY : ∀ e j, Y (1 + Nat.pair e j) = if e = encode b then (if j = 0 then 1 else residual_vector (j - 1)) else 0 := by
      intro e j
      simp [Y, Nat.unpair_pair]
    have hlen : (((l a).filter fun b' => decide (b' = b)).length : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (List.length_pos_of_mem (List.mem_filter.2 ⟨hb, by simp⟩)).ne'
    refine ⟨Y, ?_, fun b' hb' c hc => ?_⟩
    · simp only [hY, encode_inj, ↓reduceIte]
      rw [ite_indicator_sum]
      simp [Y, hlen]
    · by_cases h : b' = b
      · subst h
        have hy : (fun j => Y (1 + Nat.pair (encode b') (j + 1))) = residual_vector := by
          funext j
          simp [hY]
        rw [hy, hy0 c hc, mul_zero]
      · simp [hY, h]
  · rintro ⟨y, h1, h2⟩
    have hS : ((l a).map fun b => y (1 + Nat.pair (encode b) 0)).sum ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_sub] at h1
      exact neg_ne_zero.2 one_ne_zero h1
    obtain ⟨b, hb, kernel_nonzero⟩ : ∃ b ∈ l a, y (1 + Nat.pair (encode b) 0) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, ne_eq, not_not] at hc
      exact hS (List.sum_eq_zero (by simpa using hc))
    exact ⟨b, hb, fun j => y (1 + Nat.pair (encode b) (j + 1)), fun c hc => (mul_eq_zero.1 (h2 b hb c hc)).resolve_left kernel_nonzero⟩

theorem computable_bool_conditional {R S : α → (ℕ → ℂ) → Prop} (hR : arithmetically_definable_computable_polynomial_axioms_and_schanuel R) (hS : arithmetically_definable_computable_polynomial_axioms_and_schanuel S) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (p : α × Bool) x => bif p.2 then R p.1 x else S p.1 x := by
  obtain ⟨E, hE, h_taylor_eq⟩ := hR
  obtain ⟨F, hF, formally_smooth_4⟩ := hS
  refine ⟨fun p => bif p.2 then E p.1 else F p.1,
    Computable.cond Computable.snd (hE.comp Computable.fst) (hF.comp Computable.fst), fun p x => ?_⟩
  obtain ⟨a, _ | _⟩ := p <;> simp [h_taylor_eq, formally_smooth_4]

theorem computable_conjunction {R S : α → (ℕ → ℂ) → Prop} (hR : arithmetically_definable_computable_polynomial_axioms_and_schanuel R) (hS : arithmetically_definable_computable_polynomial_axioms_and_schanuel S) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => R a x ∧ S a x :=
  congr_number_field_bounds_and_homogeneous_components_2 (computable_bounded_universal (l := fun _ => [true, false]) (computable_bool_conditional hR hS) (Computable.const _)) fun a x => by simp [and_comm]

theorem computable_disjunction {R S : α → (ℕ → ℂ) → Prop} (hR : arithmetically_definable_computable_polynomial_axioms_and_schanuel R) (hS : arithmetically_definable_computable_polynomial_axioms_and_schanuel S) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => R a x ∨ S a x :=
  congr_number_field_bounds_and_homogeneous_components_2 (computable_bounded_existential (l := fun _ => [true, false]) (computable_bool_conditional hR hS) (Computable.const _)) fun a x => by simp [or_comm]

end implication_to

theorem computable_namespace_instance_computable_polynomial_axioms_and_schanuel : implication_to := fun _ _ =>
  { comp := fun hR hf boolean_component_weight => implication_to.computable_relation_composition hR hf boolean_component_weight
    pure := fun hP => implication_to.computable_pred_ignores_sequence hP
    zero := fun hp => implication_to.computable_mv_poly_zero_set hp
    and := fun hR hS => implication_to.computable_conjunction hR hS
    or := fun hR hS => implication_to.computable_disjunction hR hS
    all := fun hR hl => implication_to.computable_bounded_universal hR hl
    any := fun hR hl => implication_to.computable_bounded_existential hR hl
    ex := fun hR => implication_to.computable_interlacing_existential hR
    map := fun hR => implication_to.computable_invariant_under_ring_endomorphism hR }

end bounded_height_framework.computable_polynomial_axioms_and_schanuel

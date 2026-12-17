import Proofs.definability_transfer

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.arith_definability_transfer

open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable

@[reducible] def local_approx_transfer (x : ℕ → ℂ) (t : ℂ) : Prop := Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t

theorem valuation_val_mul (C : eval_ring_homomorphism_properties) (p q : signed_nat_list) (u : ℕ → ℂ) : (p.mul q).val u = p.val u * q.val u := by
  have h1 := (C (p.mul q) q).2.2.2.2.2.1 ℂ u
  have h2 := (C p q).2.2.1
  have h3 := (C p q).2.2.2.2.2.1 ℂ u
  have h4 := (C q p).2.2.2.2.2.1 ℂ u
  rw [h1, h2, map_mul, ← h3, ← h4]

def list_prod_val (l : List signed_nat_list) : signed_nat_list := l.foldr signed_nat_list.mul [(false, [])]

theorem val_preserves_finite_product (C : eval_ring_homomorphism_properties) (l : List signed_nat_list) (u : ℕ → ℂ) :
    (list_prod_val l).val u = (l.map fun p => p.val u).prod := by
  induction l with
  | nil => simp [list_prod_val, signed_nat_list.val]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact valuation_val_mul C p _ u

theorem val_zero_equiv_under_shift (C : eval_ring_homomorphism_properties) {u u' : ℕ → ℂ} (h : equivalent_characters u u') (p : signed_nat_list) : p.val u = 0 ↔ p.val u' = 0 := by
  rw [(C p p).2.2.2.2.2.1 ℂ u, (C p p).2.2.2.2.2.1 ℂ u']
  exact h _

theorem nonvanishing_under_transcendental_shift (tower_monotone_upper : model_theory_axioms) {p : signed_nat_list} {x : ℕ → ℂ} {t : ℂ} (ht : local_approx_transfer x t)
    (hp : ∃ t', p.val (cons_nat t' x) ≠ 0) : p.val (cons_nat t x) ≠ 0 :=
  fun h => ht ((tower_monotone_upper.relation x t).2 ⟨p, h, hp⟩)

theorem transfer (tower_monotone_upper : model_theory_axioms) (C : eval_ring_homomorphism_properties) {x x' : ℕ → ℂ} (hs : equivalent_characters x x') {p : signed_nat_list}
    (hp : ∃ t, p.val (cons_nat t x) ≠ 0) : ∃ t, p.val (cons_nat t x') ≠ 0 := by
  obtain ⟨t, -, ht⟩ := tower_monotone_upper.avoid ℕ x ∅ Set.countable_empty
  obtain ⟨t', -, ht'⟩ := tower_monotone_upper.avoid ℕ x' ∅ Set.countable_empty
  exact ⟨t', fun h => nonvanishing_under_transcendental_shift tower_monotone_upper ht hp ((val_zero_equiv_under_shift C (tower_monotone_upper.free x x' t t' hs ht ht') p).2 h)⟩

theorem index_type_constructor (T : hypotheses) (tower_monotone_upper : model_theory_axioms) (hK : countable_compactness_principle) (G : List signed_nat_list) (x : ℕ → ℂ) (t₁ : ℂ)
    (ht₁ : local_approx_transfer x t₁) (hG : ¬satisfiable_by_interleave G (cons_nat t₁ x)) :
    ∃ p : signed_nat_list, (∃ t, p.val (cons_nat t x) ≠ 0) ∧ ∀ t, satisfiable_by_interleave G (cons_nat t x) → p.val (cons_nat t x) = 0 := by
  classical
  by_contra hno
  push Not at hno
  have C := T.code
  obtain ⟨polynomial_closure, -, morphism_evaluation_at_points⟩ := (zero_2 T (computable_shift_is T (c := fun q : signed_nat_list => q) Computable.id)).1
  obtain ⟨h_zero_exists, -, nonvanishing_period⟩ := (zero_2 T (computable_shift_is T (c := fun q : signed_nat_list => q) Computable.id)).2
  obtain ⟨integral_valuation_subring, -, scalar_point_eq_zero⟩ := (zero_2 T (computable_val_is T (c := fun q : signed_nat_list => q) Computable.id)).2
  let nz : signed_nat_list → Prop := fun p => ∃ t, p.val (cons_nat t x) ≠ 0
  let F : signed_nat_list ⊕ signed_nat_list ⊕ Unit → List signed_nat_list := Sum.elim (fun q => if q.val x = 0 then polynomial_closure q else h_zero_exists q)
    (Sum.elim (fun p => if nz p then integral_valuation_subring p else []) fun _ => G)
  let E' : ℕ → List signed_nat_list := fun i => (decode (α := signed_nat_list ⊕ signed_nat_list ⊕ Unit) i).elim [] F
  have h_k_exists : ∀ s, E' (encode s) = F s := fun s => by
    show Option.elim (decode (α := signed_nat_list ⊕ signed_nat_list ⊕ Unit) (encode s)) [] F = F s
    rw [encodek]
    rfl
  have triv : ∀ u, satisfiable_by_interleave [] u := fun u => ⟨u, by simp⟩
  have bilinear_form_sub_left : ∀ N, ∃ u, ∀ i ≤ N, satisfiable_by_interleave (E' i) u := by
    intro N
    let Ps : List signed_nat_list := ((List.range (N + 1)).filterMap fun i =>
      (decode (α := signed_nat_list ⊕ signed_nat_list ⊕ Unit) i).bind fun s => s.elim (fun _ => none) (Sum.elim some fun _ => none)).filter
        fun p => decide (nz p)
    have hPs : ∀ p ∈ Ps, nz p := fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
    obtain ⟨t₀, -, ht₀⟩ := tower_monotone_upper.avoid ℕ x ∅ Set.countable_empty
    have hnz : nz (list_prod_val Ps) := ⟨t₀, by
      rw [val_preserves_finite_product C]
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨p, hp, hp0⟩ := List.mem_map.1 h0
      exact nonvanishing_under_transcendental_shift tower_monotone_upper ht₀ (hPs p hp) hp0⟩
    obtain ⟨t, h_aeval_ne_zero_3, h_bound_56⟩ := hno _ hnz
    rw [val_preserves_finite_product C] at h_bound_56
    refine ⟨cons_nat t x, fun i hi => ?_⟩
    cases hd : decode (α := signed_nat_list ⊕ signed_nat_list ⊕ Unit) i with
    | none =>
      have e : E' i = [] := by
        show Option.elim (decode (α := signed_nat_list ⊕ signed_nat_list ⊕ Unit) i) [] F = _
        rw [hd]
        rfl
      rw [e]
      exact triv _
    | some s =>
      have e : E' i = F s := by
        show Option.elim (decode (α := signed_nat_list ⊕ signed_nat_list ⊕ Unit) i) [] F = _
        rw [hd]
        rfl
      rw [e]
      rcases s with q | p | _
      · by_cases hq : q.val x = 0
        · show satisfiable_by_interleave (if q.val x = 0 then polynomial_closure q else h_zero_exists q) _
          rw [ite_eq_left hq]
          exact (morphism_evaluation_at_points q _).1 hq
        · show satisfiable_by_interleave (if q.val x = 0 then polynomial_closure q else h_zero_exists q) _
          rw [ite_eq_right hq]
          exact (nonvanishing_period q _).1 hq
      · by_cases hp : nz p
        · show satisfiable_by_interleave (if nz p then integral_valuation_subring p else []) _
          rw [ite_eq_left hp]
          refine (scalar_point_eq_zero p _).1 fun h0 => h_bound_56 (List.prod_eq_zero (List.mem_map.2 ⟨p, ?_, h0⟩))
          exact List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi),
            by rw [hd]; rfl⟩, decide_eq_true hp⟩
        · show satisfiable_by_interleave (if nz p then integral_valuation_subring p else []) _
          rw [ite_eq_right hp]
          exact triv _
      · exact h_aeval_ne_zero_3
  obtain ⟨u, hu⟩ := hK E' bilinear_form_sub_left
  have h_c_prime_3 : equivalent_characters x fun i => u (i + 1) := by
    intro P
    obtain ⟨r, hr, -⟩ := (C [] []).2.2.2.2.2.2 P
    have e1 : aeval x P = r.val x := by rw [← hr, (C r r).2.2.2.2.2.1 ℂ x]
    have e2 : aeval (fun i => u (i + 1)) P = r.val fun i => u (i + 1) := by
      rw [← hr, (C r r).2.2.2.2.2.1 ℂ (fun i => u (i + 1))]
    rw [e1, e2]
    have hF := hu (encode (Sum.inl r : signed_nat_list ⊕ signed_nat_list ⊕ Unit))
    rw [h_k_exists] at hF
    change satisfiable_by_interleave (if r.val x = 0 then polynomial_closure r else h_zero_exists r) u at hF
    by_cases hr0 : r.val x = 0
    · rw [ite_eq_left hr0] at hF
      exact ⟨fun _ => (morphism_evaluation_at_points r u).2 hF, fun _ => hr0⟩
    · rw [ite_eq_right hr0] at hF
      exact ⟨fun h => absurd h hr0, fun h => absurd h ((nonvanishing_period r u).2 hF)⟩
  have ht' : local_approx_transfer (fun i => u (i + 1)) (u 0) := by
    intro halg
    obtain ⟨p, hp0, hp⟩ := (tower_monotone_upper.relation _ _).1 halg
    have nz_transfer : nz p := transfer tower_monotone_upper C (fun P => (h_c_prime_3 P).symm) hp
    have hF := hu (encode (Sum.inr (Sum.inl p) : signed_nat_list ⊕ signed_nat_list ⊕ Unit))
    rw [h_k_exists] at hF
    change satisfiable_by_interleave (if nz p then integral_valuation_subring p else []) u at hF
    rw [ite_eq_left nz_transfer] at hF
    rw [cons_tail_eq_self] at hp0
    exact (scalar_point_eq_zero p u).2 hF hp0
  have h_approx_cond_2 : satisfiable_by_interleave G (cons_nat (u 0) fun i => u (i + 1)) := by
    rw [cons_tail_eq_self]
    have hF := hu (encode (Sum.inr (Sum.inr ()) : signed_nat_list ⊕ signed_nat_list ⊕ Unit))
    rwa [h_k_exists] at hF
  exact hG (tower_monotone_upper.shadow G _ _ (tower_monotone_upper.free _ x _ _ (fun P => (h_c_prime_3 P).symm) ht' ht₁) h_approx_cond_2)

end bounded_height_framework.algebraic_independence_bounding.arith_definability_transfer

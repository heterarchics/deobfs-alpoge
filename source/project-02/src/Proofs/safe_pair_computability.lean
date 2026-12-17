import Proofs.arithmetically_definable_preservation

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.mv_poly_degree_monotonicity

open V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable

variable {α : Type} [Primcodable α]

@[reducible] def good_function_structure_probabilistic_independence_bounds (E : α → List signed_nat_list) (a : α) (c : step_case) : Prop :=
  (∀ p ∈ c.1, ∀ z, ¬axiomatic_witness_structure E (a, p) z) ∧ (∀ o ∈ c.2, ∀ x, ¬(is_rational_over o x ∧ satisfiable_by_interleave (E a) x)) ∧
    ∀ x, ¬((∀ p ∈ c.1, ¬is_rational_over (p.1, p.2.2.2.1) x) ∧ ∀ o ∈ c.2, ¬is_rational_over o x)

@[reducible] def frame_K_nonzero : involution_structure ⊕ main_conjunction_structure → main_conjunction_structure := Sum.elim (fun p => (p.1, p.2.2.2.1)) id

@[reducible] def good_hypotheses (E : α → List signed_nat_list) (a : α) : involution_structure ⊕ main_conjunction_structure → Prop :=
  Sum.elim (fun p => ∀ z, ¬axiomatic_witness_structure E (a, p) z) fun o => ∀ x, ¬(is_rational_over o x ∧ satisfiable_by_interleave (E a) x)

theorem safe_pair_repred (T : hypotheses) {E : α → List signed_nat_list} (hE : Computable E) :
    REPred fun b : α × step_case => good_function_structure_probabilistic_independence_bounds E b.1 b.2 := by
  have hB := (T.empty _ _ (is_good_pair_is_computable T hE)).1
  have h_intro_133 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : α) x => satisfiable_by_interleave (E a) x := ⟨E, hE, fun a x => Iff.rfl⟩
  have psi_maps_into_b : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (q : α × main_conjunction_structure) x => is_rational_over q.2 x ∧ satisfiable_by_interleave (E q.1) x :=
    T.arith_def_axioms.and (T.arith_def_axioms.comp (zero_set_condition_is_relation T).1 Computable.snd Computable.snd)
      (T.arith_def_axioms.comp h_intro_133 Computable.fst Computable.snd)
  have hO := (T.empty _ _ psi_maps_into_b).1
  have h_jacobian_bound : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (q : (α × step_case) × involution_structure) x => ¬is_rational_over (q.2.1, q.2.2.2.2.1) x :=
    T.arith_def_axioms.comp (zero_set_condition_is_relation T).2 ((first_projection_computable.comp Computable.snd).pair (computable_snd_snd_snd_fst_projection.comp Computable.snd))
      Computable.snd
  have hNO : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (q : (α × step_case) × main_conjunction_structure) x => ¬is_rational_over q.2 x :=
    T.arith_def_axioms.comp (zero_set_condition_is_relation T).2 Computable.snd Computable.snd
  have h_intro_22 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (b : α × step_case) x =>
      (∀ p ∈ b.2.1, ¬is_rational_over (p.1, p.2.2.2.1) x) ∧ ∀ o ∈ b.2.2, ¬is_rational_over o x :=
    T.arith_def_axioms.and (T.arith_def_axioms.all h_jacobian_bound (Computable.fst.comp Computable.snd))
      (T.arith_def_axioms.all hNO (Computable.snd.comp Computable.snd))
  have hC := (T.empty _ _ h_intro_22).1
  refine (T.enum.and
    (T.enum.all (P := fun bp : (α × step_case) × involution_structure => ∀ z, ¬axiomatic_witness_structure E (bp.1.1, bp.2) z)
      (T.enum.comp hB ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (Computable.fst.comp Computable.snd))
    (T.enum.and
      (T.enum.all (P := fun full_witness_property : (α × step_case) × main_conjunction_structure => ∀ x, ¬(is_rational_over full_witness_property.2 x ∧ satisfiable_by_interleave (E full_witness_property.1.1) x))
        (T.enum.comp hO ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (Computable.snd.comp Computable.snd)) hC)).of_eq fun b => Iff.rfl

omit [Primcodable α] in
theorem safe_pair_exists (T : hypotheses) (hK : countable_compactness_principle) (exponential_over_theta : local_nonvanishing_witness) (h_ideal_6 : theta_map_rational_linear) (E : α → List signed_nat_list)
    (a : α) : ∃ c, good_function_structure_probabilistic_independence_bounds E a c := by
  classical
  obtain ⟨G, -, hG⟩ := (zero_set_condition_is_relation T).2
  have hcov : ∀ x, ∃ s, good_hypotheses E a s ∧ is_rational_over (frame_K_nonzero s) x := by
    intro x
    by_cases hx : satisfiable_by_interleave (E a) x
    · obtain ⟨A, w', r, d, n, hA, hd, cone_witt_cond⟩ := h_ideal_6 (E a) x hx
      refine ⟨Sum.inl (A, w', r, d, n), ?_, And.intro hA hd⟩
      rintro z ⟨⟨hA', hd'⟩, bounded_integral_power_and_root, c, hc, kernel_nonzero⟩
      apply kernel_nonzero
      have := cone_witt_cond (fun i => z (i + 1)) hA' hd' (z 0) bounded_integral_power_and_root c hc
      rwa [cons_tail_eq_self] at this
    · obtain ⟨A, d, hA, hd, hout⟩ := exponential_over_theta (E a) x hx
      exact ⟨Sum.inr (A, d), fun x' h => hout x' h.1.1 h.1.2 h.2, And.intro hA hd⟩
  let E' : ℕ → List signed_nat_list := fun i =>
    (decode (α := involution_structure ⊕ main_conjunction_structure) i).elim [] fun s => if good_hypotheses E a s then G (frame_K_nonzero s) else []
  have triv : ∀ x, satisfiable_by_interleave [] x := fun x => ⟨x, by simp⟩
  have h_encode_eq_2 : ∀ s, good_hypotheses E a s → E' (encode s) = G (frame_K_nonzero s) := fun s hs => by
    show Option.elim (decode (α := involution_structure ⊕ main_conjunction_structure) (encode s)) [] _ = _
    rw [encodek]
    exact ite_eq_left hs
  have no_height_bound : ∀ i x, ¬satisfiable_by_interleave (E' i) x →
      ∃ s, decode (α := involution_structure ⊕ main_conjunction_structure) i = some s ∧ good_hypotheses E a s ∧ is_rational_over (frame_K_nonzero s) x := by
    intro i x h
    cases hd : decode (α := involution_structure ⊕ main_conjunction_structure) i with
    | none =>
      have e : E' i = [] := by
        show Option.elim (decode (α := involution_structure ⊕ main_conjunction_structure) i) [] _ = _
        rw [hd]
        rfl
      exact (h (e ▸ triv x)).elim
    | some s =>
      by_cases hs : good_hypotheses E a s
      · refine ⟨s, rfl, hs, ?_⟩
        have e : E' i = G (frame_K_nonzero s) := by
          show Option.elim (decode (α := involution_structure ⊕ main_conjunction_structure) i) [] _ = _
          rw [hd]
          exact ite_eq_left hs
        by_contra hn
        exact h (e ▸ (hG _ x).1 hn)
      · have e : E' i = [] := by
          show Option.elim (decode (α := involution_structure ⊕ main_conjunction_structure) i) [] _ = _
          rw [hd]
          exact ite_eq_right hs
        exact (h (e ▸ triv x)).elim
  have hfin : ∃ N, ∀ x, ∃ i ≤ N, ¬satisfiable_by_interleave (E' i) x := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := hK E' h
    obtain ⟨s, hs, hxs⟩ := hcov x
    have := hx (encode s)
    rw [h_encode_eq_2 s hs] at this
    exact (hG _ x).2 this hxs
  obtain ⟨N, hN⟩ := hfin
  let L : List (involution_structure ⊕ main_conjunction_structure) :=
    ((List.range (N + 1)).filterMap fun i => decode (α := involution_structure ⊕ main_conjunction_structure) i).filter fun s => decide (good_hypotheses E a s)
  have hL : ∀ s ∈ L, good_hypotheses E a s := fun s hs => of_decide_eq_true (List.mem_filter.1 hs).2
  refine ⟨(L.filterMap Sum.getLeft?, L.filterMap Sum.getRight?), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨s, hsL, hs⟩ := List.mem_filterMap.1 hp
    cases s with
    | inl p' => cases hs; exact hL _ hsL
    | inr o => cases hs
  · intro o ho
    obtain ⟨s, hsL, hs⟩ := List.mem_filterMap.1 ho
    cases s with
    | inl p => cases hs
    | inr o' => cases hs; exact hL _ hsL
  · rintro x ⟨h1, h2⟩
    obtain ⟨i, hi, h_approx_cond_2⟩ := hN x
    obtain ⟨s, hd, hs, opaque_X_property_from_group_data⟩ := no_height_bound i x h_approx_cond_2
    have hsL : s ∈ L := List.mem_filter.2
      ⟨List.mem_filterMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi), hd⟩, decide_eq_true hs⟩
    cases s with
    | inl p => exact h1 p (List.mem_filterMap.2 ⟨_, hsL, rfl⟩) opaque_X_property_from_group_data
    | inr o => exact h2 o (List.mem_filterMap.2 ⟨_, hsL, rfl⟩) opaque_X_property_from_group_data

end bounded_height_framework.algebraic_independence_bounding.mv_poly_degree_monotonicity

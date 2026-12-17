import Proofs.rational_function_bounds

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial NumberField Module Height diophantine_approximation_height_bounds V.extended_scheme_height_properties V.algebraic_independence_bounding

namespace rational_function_pair_decomposition

theorem val_eq_aeval_val_X (hL : eval_ring_homomorphism_properties) {R : Type} [CommRing R] (p : signed_nat_list) (z : ℕ → R) :
    p.val z = aeval z (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) p) :=
  (hL p p).2.2.2.2.2.1 R z

theorem logheight_cons_bound {F : Type} [Field F] [NumberField F] {N M : ℕ} (y : Fin N → F)
    (y' : Fin (M + 1) → F) (h0 : y' 0 = 1) (h : ∀ k, y k = 0 ∨ ∃ j, y k = y' j) :
    logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ logHeight y' := by
  have h1 : ∀ k, ∃ o : Fin (M + 1) ⊕ Fin 1, y k = Sum.elim y' (0 : Fin 1 → F) o := fun k =>
    (h k).elim (fun e => ⟨.inr 0, by simp [e]⟩) fun ⟨j, e⟩ => ⟨.inl j, by simp [e]⟩
  choose φ hφ using h1
  have e : (Fin.cons 1 y : Fin (N + 1) → F) =
      Sum.elim y' (0 : Fin 1 → F) ∘ (Fin.cons (Sum.inl 0) φ : Fin (N + 1) → Fin (M + 1) ⊕ Fin 1) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [h0]
    · simp [hφ]
  rw [e]
  exact (logHeight_comp_le _ _).trans (logHeight_sumElim_zero_eq y').le

end rational_function_pair_decomposition

open rational_function_pair_decomposition in
theorem implication_chain_to_computable_bound_holds : rational_function_pair_decomposition := by
  intro hL hB hC h_val_bound_5 h_intro_var2
  refine ⟨complex_bound_fn, primrec_complex_bound_fn.to_comp, fun G hG N T c η x s hT hg boolean_component_weight hbelow hs => ?_⟩
  have log_height_upper_bound_height_bounds_and_monotonicity : complex_bound_fn (T, c) ≤ s := hs
  simp only [complex_bound_fn] at log_height_upper_bound_height_bounds_and_monotonicity
  have hlen := second_component_nonempty boolean_component_weight
  by_cases hD : c.1.val (indicator_fin2 T x) = 0
  · exact Or.inl (vanishing_transfer_to_index hC hB boolean_component_weight (by omega) hD)
  by_cases hR : indexed_height_bound (G s + s) T x
  · exact Or.inl hR
  right
  obtain ⟨⟨δ, hδ⟩, -⟩ := h_intro_var2 (intermediate_field_rational_function_pair_decomposition c N T η) T.length (eta_T_in_field boolean_component_weight hT) (is_transcendence_basis_rational_function_pair_decomposition boolean_component_weight hT hL hg)
  choose T' hT' using finite_set_injection_to_nat boolean_component_weight hT δ hg
  intro F _ _ i y hy
  let complex_exponential_at_rational : ℕ → ℂ := cons_nat (1 / c.1.val (indicator_fin2 T η)) (indicator_fin2 (List.range N) η)
  let canonical_lift_to_function : ℕ → F := cons_nat (1 / c.1.val (indicator_fin2 T (def_zero_pad_extension y))) (def_zero_pad_extension y)
  have pred_trace := aeval_equality_transfer boolean_component_weight hT hbelow hD i hy
  let y' : Fin ((shifted_pair boolean_component_weight δ).M + 1) → F := fun j => (c.2.1.getD j []).val canonical_lift_to_function
  have hypothesis_name : ∀ j, aeval complex_exponential_at_rational (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) = c.mv_polynomial_var_image N T η j := fun j =>
    (val_eq_aeval_val_X hL _ complex_exponential_at_rational).symm
  have hy' : ∀ j : Fin ((shifted_pair boolean_component_weight δ).M + 1), aeval canonical_lift_to_function (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) = y' j := fun j =>
    (val_eq_aeval_val_X hL _ canonical_lift_to_function).symm
  have hX : ∀ k < N, aeval complex_exponential_at_rational (X (k + 1) : MvPolynomial ℕ ℤ) = η k := fun k hk => by
    simp [complex_exponential_at_rational, range_eq_ite, hk]
  have h_homogeneous_mul : ∀ k (hk : k < N), aeval canonical_lift_to_function (X (k + 1) : MvPolynomial ℕ ℤ) = y ⟨k, hk⟩ := fun k hk => by
    simp [canonical_lift_to_function, def_zero_pad_extension, hk]
  have hQs : ∀ b : Fin ((shifted_pair boolean_component_weight δ).M + 1), size (c.2.2.1.getD b []) ≤ s := fun b =>
    (getD_le_sum_map _ [] size rfl b).trans (by omega)
  have height_with_unity_prepended : ∀ k : ℕ, size (c.2.2.2.2.1.getD k ([], [])).1 + size (c.2.2.2.2.1.getD k ([], [])).2 ≤
      (c.2.2.2.2.1.map fun u => size u.1 + size u.2).sum := fun k =>
    getD_le_sum_map _ ([], []) (fun u => size u.1 + size u.2) rfl k
  have theta_in_nonunits := hG s (shifted_pair boolean_component_weight δ) T' c.2.2.2.1 (fun k => rational_function_eval_rational_function_pair_decomposition c N T η k)
    (by show c.2.1.length - 1 + 1 ≤ s; omega)
    (by convert algebraic_independent_of_generators boolean_component_weight hT hg using 1; funext l; exact hT' l)
    (fun b => composed_evaluation_predicate boolean_component_weight hT δ T' hT' hL hC hB b (hQs b))
    (fun _ => degree_bound_of_one_degree_valuation_growth_lemmas hB s)
    (by show c.2.2.2.1 + (T.length + 1) ≤ s; omega)
    (fun k => indexed_rational_function_bound boolean_component_weight hT δ hδ T' hT' hC hB hg k (by have := height_with_unity_prepended k; omega)
      (by have := height_with_unity_prepended k; omega))
    ⟨0, rfl⟩
    (fun k => pair_holds boolean_component_weight hT δ hδ hL h_val_bound_5 k.2)
    (by simpa [Fin.val_succ] using algebraic_independence_ratios boolean_component_weight hT hL hg)
    F y' ?_
  · rcases theta_in_nonunits with hE | hH
    · refine absurd ?_ hR
      have hu : ∀ l, i ((y' ∘ T') l) = x (T.get l) := by
        intro l
        have hl : T.get l < N := hT _ (List.get_mem _ _)
        have e := pred_trace (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD (T' l) [])) (X (T.get l + 1))
          (by rw [hypothesis_name, hX _ hl]; exact congrArg Subtype.val (hT' l))
        rw [hy', h_homogeneous_mul _ hl] at e
        show i (y' (T' l)) = _
        rw [e, hy]
      obtain ⟨H, h_alg_indep_apply, hb, h0⟩ := witness_transfer_via_ring_hom i (y' ∘ T') hu hE
      exact ⟨H, h_alg_indep_apply, poly_degree_monotone_algebraic_independence_bounding hB (by omega) hb, h0⟩
    · have h0 : y' 0 = 1 := by
        have e := pred_trace (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD 0 [])) 1
          (by rw [hypothesis_name, map_one]; exact boolean_component_weight.2.1)
        rw [map_one] at e
        rw [← hy' 0]
        simp only [Fin.val_zero]
        exact e
      have hk : ∀ k, y k = 0 ∨ ∃ j, y k = y' j := by
        intro k
        rcases boolean_component_weight.2.2.2.2.1 k k.2 with h | ⟨j, hj, h⟩
        · left
          have e := pred_trace (X (k + 1)) 0 (by rw [hX _ k.2, map_zero]; exact h)
          rw [map_zero, h_homogeneous_mul _ k.2] at e
          exact e
        · right
          have hj' : j < (shifted_pair boolean_component_weight δ).M + 1 := by show j < c.2.1.length - 1 + 1; omega
          refine ⟨⟨j, hj'⟩, ?_⟩
          have e := pred_trace (X (k + 1)) (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j []))
            (by rw [hX _ k.2, hypothesis_name]; exact h)
          rw [h_homogeneous_mul _ k.2] at e
          exact e.trans (hy' ⟨j, hj'⟩)
      have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      have h3 := (div_le_iff₀ hd).1 hH
      calc logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ logHeight y' := logheight_cons_bound y y' h0 hk
        _ ≤ G (s + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F := h3
        _ = _ := by push_cast; ring
  · intro f hf
    have h1 : aeval complex_exponential_at_rational (aeval (fun j : Fin ((shifted_pair boolean_component_weight δ).M + 1) =>
        signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) f) = 0 := by
      rw [aeval_aeval_composition_derivation_valuation_fundamentals]
      simp only [hypothesis_name]
      have h4 := congrArg (pair_shift c N T η) hf
      rw [map_zero, aeval_ring_hom_commute_rational_function_pair_decomposition] at h4
      exact h4
    have h2 := transfer boolean_component_weight hT hbelow hD i hy _ h1
    rw [aeval_aeval_composition_derivation_valuation_fundamentals] at h2
    convert h2 using 3
    funext j
    exact (hy' j).symm

end bounded_height_framework.computable_polynomial_axioms_and_schanuel


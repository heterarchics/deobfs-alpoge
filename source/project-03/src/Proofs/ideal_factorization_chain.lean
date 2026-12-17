module
public import Proofs.polynomial_reduction_system

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

private theorem ideal_list_factorization_lemma (hC : check_function_completeness) (n : ℕ) (ρ : List sparse_poly_ops) :
    ∀ (J : Ideal (MvPolynomial (Fin n) ℤ)) (opaque_composition_as_main_hypothesis : List sparse_poly_ops),
      Ideal.ofList ((ρ ++ opaque_composition_as_main_hypothesis).map (sparse_poly_ops.mv_to_poly_equiv n)) = J →
      ∃ l : List system_state,
        (∀ t < l.length, (l.getD t default).check n ρ
          (opaque_composition_as_main_hypothesis ++ (l.map (system_state.delta_expansion n)).take t) = true) ∧
        ∃ c : ℤ, c ≠ 0 ∧ C c ∈ Ideal.ofList
          ((ρ ++ opaque_composition_as_main_hypothesis ++ l.map (system_state.delta_expansion n)).map (sparse_poly_ops.mv_to_poly_equiv n)) := by
  intro J
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro opaque_composition_as_main_hypothesis left_kernel_of_one_minus_eps
  by_cases h : ∃ c : ℤ, c ≠ 0 ∧ C c ∈ Ideal.ofList ((ρ ++ opaque_composition_as_main_hypothesis).map (sparse_poly_ops.mv_to_poly_equiv n))
  · refine ⟨[], fun t ht => absurd ht (Nat.not_lt_zero _), ?_⟩
    simpa using h
  · simp only [not_exists, not_and] at h
    obtain ⟨s, hs, hnot⟩ := hC n ρ opaque_composition_as_main_hypothesis fun c hc => by
      by_contra hc0
      exact h c hc0 hc
    have hlt : J < Ideal.ofList
        ((ρ ++ (opaque_composition_as_main_hypothesis ++ [s.delta_expansion n])).map (sparse_poly_ops.mv_to_poly_equiv n)) := by
      rw [← left_kernel_of_one_minus_eps]
      refine lt_of_le_of_ne ?_ ?_
      · apply Ideal.span_mono
        intro x hx
        simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_append] at hx ⊢
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨a, by tauto, rfl⟩
      · intro heq
        apply hnot
        rw [heq]
        apply Ideal.subset_span
        simp
    obtain ⟨l', hl', c, hc, hmem⟩ := ih _ hlt (opaque_composition_as_main_hypothesis ++ [s.delta_expansion n]) rfl
    refine ⟨s :: l', ?_, c, hc, ?_⟩
    · intro t ht
      cases t with
      | zero => simpa using hs
      | succ t =>
        have := hl' t (by simpa using ht)
        simpa [List.take_succ_cons, List.append_assoc] using this
    · simpa [List.append_assoc] using hmem

theorem implication_chain_five_holds_gaussian_theta_transformations : implication_chain_five_gaussian_theta_transformations := by
  intro hS hN hC n ρ
  obtain ⟨bound_add_diophantine_approximation_bounds_7, -, -, -, hconst, -, -, -, -, hsum, h_sum_bound_17, -⟩ := id hS
  obtain ⟨l, hl, c, hc, hmem⟩ := ideal_list_factorization_lemma hC n ρ _ [] rfl
  simp only [List.append_nil] at hmem
  obtain ⟨cs, hlen, hcs⟩ := (hN hS).2 n (ρ ++ l.map (system_state.delta_expansion n)) (C c) hmem
  have take_length_eq : (cs.take ρ.length).length = ρ.length := by
    simp [hlen]
  have h_drop_len : (cs.drop ρ.length).length = l.length := by
    simp [hlen]
  have hsplit : cs.zip (ρ ++ l.map (system_state.delta_expansion n)) =
      (cs.take ρ.length).zip ρ ++
        (cs.drop ρ.length).zip (l.map (system_state.delta_expansion n)) := by
    rw [← List.zip_append take_length_eq, List.take_append_drop]
  rw [hsplit, hsum, List.map_append, List.sum_append] at hcs
  have heq : sparse_poly_ops.equal_on_prefix n (sparse_poly_ops.add (sparse_poly_ops.sparse_poly_sum_products ((cs.take ρ.length).zip ρ))
      (sparse_poly_ops.sparse_poly_sum_products ((cs.drop ρ.length).zip (l.map (system_state.delta_expansion n)))))
      (sparse_poly_ops.const c) = true := by
    rw [h_sum_bound_17, bound_add_diophantine_approximation_bounds_7, hsum, hsum, hconst]
    exact hcs
  have cubic_diophantine_bound_for_helper_fn : ((List.range l.length).all fun t =>
      (l.getD t default).check n ρ ((l.map (system_state.delta_expansion n)).take t)) = true := by
    rw [List.all_eq_true]
    intro t ht
    rw [List.mem_range] at ht
    simpa using hl t ht
  refine ⟨(l, cs.take ρ.length, cs.drop ρ.length, c), ?_⟩
  simp only [config_valid_gaussian_theta_transformations, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨hc, take_length_eq⟩, h_drop_len⟩, heq⟩, cubic_diophantine_bound_for_helper_fn⟩

end bounded_height_framework.gaussian_theta_transformations

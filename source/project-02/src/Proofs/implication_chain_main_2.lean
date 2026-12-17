import Proofs.shifted_poly_transcendence
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable shift_sequence_poly_valuation

theorem main_result_imp_chain_i : braid_monodromy_implication_chain := by
  intro _T S L dominates_level h_data h_dominates P _ V κ a R hκ hR
  obtain ⟨G, identity_germ, dominates_level⟩ := dominates_level
  obtain ⟨W, scaled_product_as_nonneg_real, hL⟩ := L
  obtain ⟨B, tower_height_base, power_bound_formula, hB⟩ := scaled_product_as_nonneg_real
  obtain ⟨c, matrix_product_identity_implication, hc⟩ := hR
  have pairwise_sup_bound := hκ.2
  have auxiliary_expr_a23 := admissible_growth.computable_nat_implies tower_height_base
  refine ⟨fun π => 2 * B (G (G (G (c π + G (Nat.card (κ π) + G (2 * encode test_poly_diff)) + G (2 * encode test_poly_diff) + 3))
    + Nat.card (κ π))), by fun_prop, fun π y v hy h_factorization_11 => ?_⟩
  have := hκ.1 π
  obtain ⟨R', hd, hR'⟩ := hc π
  have r_eq_aeval_ratio : ∀ y' : V π → ℂ, R π y' ↔ R' (Sum.elim Empty.elim y') := fun y' =>
    hR' (PUnit.unit, y') (Sum.elim Empty.elim y') ⟨trivial, by rw [Sum.elim_comp_inr]⟩
  have hA : bounded_complexity_transcendence_main_implications (c π) fun z : Option (κ π) ⊕ V π → ℂ => R π (z ∘ Sum.inr) := by
    refine bounded_complexity_transcendence_main_implications.congr' (bounded_complexity_transcendence_main_implications.reindex_chain hd (Sum.elim Empty.elim Sum.inr : Empty ⊕ V π → Option (κ π) ⊕ V π)) fun z => ?_
    rw [r_eq_aeval_ratio]
    have : (Sum.elim Empty.elim (z ∘ Sum.inr) : Empty ⊕ V π → ℂ) = z ∘ Sum.elim Empty.elim Sum.inr :=
      funext fun o => by rcases o with e | u; exact e.elim; rfl
    rw [this]
  have q_exists : bounded_complexity_transcendence_main_implications (G (Nat.card (κ π) + G (2 * encode test_poly_diff)))
      fun z : Option (κ π) ⊕ V π → ℂ => ∀ k, z (Sum.inr (a π k)) = z (Sum.inl (some k)) :=
    dominates_level.all _ (κ π) (fun k z => z (Sum.inr (a π k)) = z (Sum.inl (some k))) _ (by omega)
      fun k => bounded_complexity_transcendence_main_implications.mono' (coordinate_equality_measurable_set S dominates_level _ _) (by omega)
  have hV : bounded_complexity_transcendence_main_implications (G (2 * encode test_poly_diff)) fun z : Option (κ π) ⊕ V π → ℂ => z (Sum.inr v) = z (Sum.inl none) :=
    coordinate_equality_measurable_set S dominates_level _ _
  let upper_endpoint_nnreal : Fin 3 → (Option (κ π) ⊕ V π → ℂ) → Prop := ![fun z => R π (z ∘ Sum.inr),
    fun z => ∀ k, z (Sum.inr (a π k)) = z (Sum.inl (some k)), fun z => z (Sum.inr v) = z (Sum.inl none)]
  have h3 := dominates_level.all _ (Fin 3) upper_endpoint_nnreal (c π + G (Nat.card (κ π) + G (2 * encode test_poly_diff)) + G (2 * encode test_poly_diff) + 3)
    (by simp) fun j => by
      fin_cases j
      · exact bounded_complexity_transcendence_main_implications.mono' hA (by omega)
      · exact bounded_complexity_transcendence_main_implications.mono' q_exists (by omega)
      · exact bounded_complexity_transcendence_main_implications.mono' hV (by omega)
  have hQ := dominates_level.ex (Option (κ π)) (V π) (fun z => ∀ j, upper_endpoint_nnreal j z) _ h3
  let enum : κ π ≃ Fin (Nat.card (κ π)) := Finite.equivFin (κ π)
  let e : Option (κ π) → ℕ := fun o => o.elim 0 fun k => (enum k : ℕ) + 1
  obtain ⟨E', h_k_exists, hO⟩ := dominates_level.order (Option (κ π)) _ e (G (G (c π + G (Nat.card (κ π) + G (2 * encode test_poly_diff)) + G (2 * encode test_poly_diff) + 3)) + Nat.card (κ π))
    (bounded_complexity_transcendence_main_implications.mono' hQ (Nat.le_add_right _ (Nat.card (κ π))))
    fun o => by rcases o with _ | k <;> simp [e]; have := (enum k).2; omega
  let x' : ℕ → ℂ := fun k => if h : k < Nat.card (κ π) then y (a π (enum.symm ⟨k, h⟩)) else 0
  have hce : ∀ t, cons_nat t x' ∘ e = fun o => o.elim t (y ∘ a π) := fun t => funext fun o => by
    rcases o with _ | k
    · rfl
    · simp [e, x', shift_sequence_succ]
  have key : ∀ t, (∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t) ↔ satisfiable_by_interleave E' (cons_nat t x') := by
    intro t
    rw [← hO, hce]
    constructor
    · rintro ⟨y', h1, h2, h3⟩
      refine ⟨y', fun j => ?_⟩
      fin_cases j
      · exact h1
      · exact fun k => congrFun h2 k
      · exact h3
    · rintro ⟨y', h⟩
      exact ⟨y', h 0, funext fun k => h 1 k, h 2⟩
  obtain ⟨p, hp, kernel_nonzero, p_j_eq_two_false⟩ := hL E' x'
  have h_not_in_ball : encode p ≤ B (G (G (G (c π + G (Nat.card (κ π) + G (2 * encode test_poly_diff)) + G (2 * encode test_poly_diff) + 3))
      + Nat.card (κ π))) := hp.trans ((hB _ : W _ ≤ B _).trans (power_bound_formula h_k_exists))
  obtain ⟨hfin, -⟩ := zero_set_finite_bounded S p x' kernel_nonzero
  rcases p_j_eq_two_false with h1 | h1
  · let v₀ : ℕ → Option (Option (κ π)) := cons_nat (some none) fun k =>
      if h : k < Nat.card (κ π) then some (some (enum.symm ⟨k, h⟩)) else none
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ t : ℂ, MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π))
        (signed_nat_list.val (fun i => (v₀ i).elim 0 (MvPolynomial.X : Option (κ π) → MvPolynomial (Option (κ π)) ℤ)) p) =
          p.val (cons_nat t x') := by
      intro t
      rw [show ∀ q : MvPolynomial (Option (κ π)) ℤ, MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π)) q =
        (MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π))).toRingHom q from fun _ => rfl, ring_hom_preserves_interleave_val]
      congr 1
      funext i
      rcases i with _ | k
      · simp [v₀, shift_sequence_zero]
      · simp only [Function.comp, v₀, x', shift_sequence_succ]
        split_ifs <;> simp
    refine ⟨_, (S.mv_poly_size _ p v₀).trans (by beta_reduce; omega), ?_, ?_⟩
    · rw [homogeneous_form_eval_diophantine_approximation_main_2]
      exact h1 _ ((key _).1 ⟨y, hy, rfl, rfl⟩)
    · obtain ⟨t, ht⟩ := kernel_nonzero
      exact ⟨t, by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact ht⟩
  · have hsub : {t | ∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t}ᶜ ⊆ {t | p.val (cons_nat t x') = 0} :=
      fun t ht => h1 t fun h => ht ((key t).2 h)
    exact absurd (by simpa using h_factorization_11.union (hfin.subset hsub).countable) not_countable_complex

end bounded_height_framework.algebraic_independence_bounding

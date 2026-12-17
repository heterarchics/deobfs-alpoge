import Proofs.diophantine_approx_conditions
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable diophantine_approximation_conditions_2
open scoped Classical

theorem main_conjecture_6_holds : main_conjecture_6_implication := by
  intro T tower_monotone_upper strong_regular_det_property group_action_orbit_separation PB theta_functoriality class_zero_characterization E r m x hP hL
  rcases PB r m x hL with hpos | ht_result
  · obtain ⟨n, N, h⟩ := hpos
    exact ⟨n, N, Or.inl h⟩
  simp only [implies_for_all_valuation_extensions, not_forall, not_le] at ht_result
  obtain ⟨L, Ω, iL, h_algebra_instance, iA, τ, hB, x', hS, hlt⟩ := ht_result
  have := hB.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have filtered_set_2 : ∀ j, step_indicator_diff_orthogonal_pair_lattice_steps r x j = 0 ↔ x' j = 0 := fun j => by simpa using hS (X j)
  have hL' : consistency_structure r x' := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hL
    refine ⟨⟨i, hi, fun h => h1 ?_⟩, ⟨j, hj, fun h => h2 ?_⟩⟩
    · have := (filtered_set_2 (2 * i)).2 h
      simpa [step_indicator_diff_orthogonal_pair_lattice_steps, show 2 * i < 2 * r by omega] using this
    · have := (filtered_set_2 (2 * j + 1)).2 h
      simpa [step_indicator_diff_orthogonal_pair_lattice_steps, show 2 * j + 1 < 2 * r by omega] using this
  obtain ⟨n, N, γ, f, hf, hneg⟩ := theta_functoriality L Ω τ hB r x' hL' hlt
  obtain ⟨w', hw'⟩ := tower_monotone_upper.embed (ℕ ⊕ ℕ ⊕ Bool) Ω
    (Sum.elim x' (Sum.elim (fun i => algebraMap L Ω (γ i)) fun b => cond b τ f))
  obtain ⟨K0, _, φ, ψ, g, hφ, hψ⟩ := common_field_for_sequences _ w' hw'
  have ha : φ ∘ (fun i => g (.inl i)) = x' := funext fun i => congrFun hφ (.inl i)
  have hg : φ ∘ (fun i => g (.inr (.inl i))) = fun i => algebraMap L Ω (γ i) :=
    funext fun i => congrFun hφ (.inr (.inl i))
  have ht : φ (g (.inr (.inr true))) = τ := congrFun hφ (.inr (.inr true))
  have rational_in_zmultiples_implies_zero : φ (g (.inr (.inr false))) = f := congrFun hφ (.inr (.inr false))
  have hB0 : corrected_point r n N (fun i => g (.inl i)) (fun i => g (.inr (.inl i))) (g (.inr (.inr true)))
      (g (.inr (.inr false))) := by
    rw [← field_hom_preserves_proj_condition group_action_orbit_separation φ, ha, hg, ht, rational_in_zmultiples_implies_zero]
    exact hneg
  have h_diophantine_approx : diophantine_approximation_condition_transcendence_main_implications r (ψ ∘ fun i => g (.inl i)) n N (ψ ∘ fun i => g (.inr (.inl i))) (ψ (g (.inr (.inr true)))) := by
    refine ⟨ψ (g (.inr (.inr false))), fun h => hf ?_, (field_hom_preserves_proj_condition group_action_orbit_separation ψ _ _ _ _ _ _ _).2 hB0⟩
    rw [← rational_in_zmultiples_implies_zero, (map_eq_zero ψ).1 h, map_zero]
  have hz : ∀ j, (ψ ∘ fun i => g (.inl i)) j = 0 ↔ x' j = 0 := fun j => by
    rw [← ha]
    simp only [Function.comp_apply, map_eq_zero]
  have hS'' : equivalent_characters (step_indicator_diff_orthogonal_pair_lattice_steps r x) (ψ ∘ fun i => g (.inl i)) := fun q => by
    rw [hS q, ← ha, aeval_z_map_alpha_eq_val, aeval_z_map_alpha_eq_val, map_eq_zero φ, map_eq_zero ψ]
  obtain ⟨schwarz_vanishing_approximation, -, h_conjugation⟩ := class_zero_characterization.proj
  have hP'' : Proj E r (ψ ∘ fun i => g (.inl i)) := by
    have h1 : satisfiable_by_interleave (schwarz_vanishing_approximation (E, r)) (step_indicator_diff_orthogonal_pair_lattice_steps r x) := (h_conjugation (E, r) _).1 ((proj_partial_sum_equivalence E r x).2 hP)
    exact (h_conjugation (E, r) _).2 (tower_monotone_upper.shadow _ _ _ hS'' h1)
  have h_lattice_ext : consistency_structure r (ψ ∘ fun i => g (.inl i)) := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hL'
    exact ⟨⟨i, hi, fun h => h1 ((hz _).1 h)⟩, ⟨j, hj, fun h => h2 ((hz _).1 h)⟩⟩
  obtain ⟨EN, -, h_nonneg_13⟩ := class_zero_characterization.neg
  obtain ⟨W, -, hW⟩ := strong_regular_det_property
  obtain ⟨p, hpW, ⟨t0, height_of_finite_family_nonneg⟩, p_j_eq_two_false⟩ := hW (EN (E, r, n, N)) (ψ ∘ fun i => g (.inr (.inl i)))
  have opaque_X_property_from_group_data : satisfiable_by_interleave (EN (E, r, n, N)) (cons_nat (ψ (g (.inr (.inr true)))) (ψ ∘ fun i => g (.inr (.inl i)))) :=
    (h_nonneg_13 (E, r, n, N) _).1 ⟨_, hP'', h_lattice_ext, h_diophantine_approx⟩
  have kernel_nonzero : p.val (cons_nat (ψ (g (.inr (.inr true)))) (ψ ∘ fun i => g (.inr (.inl i)))) ≠ 0 := by
    intro h0
    have e1 : p.val (cons_nat (g (.inr (.inr true))) fun i => g (.inr (.inl i))) = 0 := by
      apply (map_eq_zero ψ).1
      rw [ring_hom_preserves_interleave_val, scaled_sequence_commutes_with_map]
      exact h0
    have e2 : (Polynomial.aeval τ).toRingHom (p.val (cons_nat Polynomial.X fun i => Polynomial.C (γ i))) = 0 := by
      have e : (Polynomial.aeval τ).toRingHom (p.val (cons_nat Polynomial.X fun i => Polynomial.C (γ i))) =
          φ (p.val (cons_nat (g (.inr (.inr true))) fun i => g (.inr (.inl i)))) := by
        rw [ring_hom_preserves_interleave_val, ring_hom_preserves_interleave_val, scaled_sequence_commutes_with_map, scaled_sequence_commutes_with_map, ht, hg]
        congr 2
        · simp
        · funext i
          simp
      rw [e, e1, map_zero]
    have eval_one_neg_three_sum_twelve : p.val (cons_nat Polynomial.X fun i => Polynomial.C (γ i)) = 0 := by
      by_contra hP0
      exact hB.trans ⟨_, hP0, e2⟩
    have eval_one_plus_three_sum_twelve : p.val (cons_nat Polynomial.X fun i => Polynomial.C (g (.inr (.inl i)))) = 0 := by
      have e : Polynomial.mapRingHom φ (p.val (cons_nat Polynomial.X fun i => Polynomial.C (g (.inr (.inl i))))) =
          Polynomial.mapRingHom (algebraMap L Ω) (p.val (cons_nat Polynomial.X fun i => Polynomial.C (γ i))) := by
        rw [ring_hom_preserves_interleave_val, ring_hom_preserves_interleave_val, scaled_sequence_commutes_with_map, scaled_sequence_commutes_with_map]
        congr 2
        · simp
        · funext i
          simp only [Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
          exact congrArg Polynomial.C (congrFun hg i)
      rw [eval_one_neg_three_sum_twelve, map_zero, Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff φ.injective] at e
      exact e
    apply height_of_finite_family_nonneg
    have eval_zero_neg_poly_eq_t_minus_three_sq : ((Polynomial.evalRingHom t0).comp (Polynomial.mapRingHom ψ))
        (p.val (cons_nat Polynomial.X fun i => Polynomial.C (g (.inr (.inl i))))) =
          p.val (cons_nat t0 (ψ ∘ fun i => g (.inr (.inl i)))) := by
      rw [ring_hom_preserves_interleave_val, scaled_sequence_commutes_with_map]
      congr 2
      · simp
      · funext i
        simp
    rw [← eval_zero_neg_poly_eq_t_minus_three_sq, eval_one_plus_three_sum_twelve, map_zero]
  rcases p_j_eq_two_false with hA | hB'
  · exact absurd (hA _ opaque_X_property_from_group_data) kernel_nonzero
  refine ⟨n, max N (W (encode (EN (E, r, n, N)))), Or.inr ⟨ψ ∘ fun i => g (.inr (.inl i)), p,
    le_max_of_le_right hpW, ⟨t0, height_of_finite_family_nonneg⟩, fun s hs => ?_⟩⟩
  have h_approx_cond_2 : satisfiable_by_interleave (EN (E, r, n, N)) (cons_nat s (ψ ∘ fun i => g (.inr (.inl i)))) := by
    by_contra hc
    exact hs (hB' s hc)
  obtain ⟨n0_cubed_le_n, h1, h2, h3⟩ := (h_nonneg_13 (E, r, n, N) _).2 h_approx_cond_2
  exact ⟨n0_cubed_le_n, h1, h2, diophantine_condition_monotone_in_N group_action_orbit_separation (le_max_left _ _) h3⟩

end bounded_height_framework.algebraic_independence_bounding

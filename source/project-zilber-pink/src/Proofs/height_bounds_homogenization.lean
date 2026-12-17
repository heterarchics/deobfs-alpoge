import Proofs.bounded_degree_approximable

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra Filter Topology
open MvPolynomial (aeval)
open approximation_growth_bounds (growth_param_conditions iterated_power_tower_bounded_height_finiteness)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions algebraic_structure_data_centralizer_adjoin_approximation poly_size_bound coercion_difference two_pow_d_le_D)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open good_triples_height.H (sqrt_trace_subharmonic unit_conjugate)

theorem valuation_derivation_degree.add {ι : Type} {y : ℂ → ι → ℂ} {Y : ℕ} {h h' : ℂ → ℂ} (a : valuation_derivation_degree y Y h) (b : valuation_derivation_degree y Y h') :
    valuation_derivation_degree y (Y + 1) fun s => h s + h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, integer_matrix_properties.mono (integer_matrix_properties.add p q) (Nat.le_succ _) (by rw [pow_succ, mul_two]), fun s => by rw [map_add, e, e']⟩

section
variable {g r M N : ℕ} {k : vector_field_and_frame_conditions} {X α : Type} [Fintype X] [Fintype α] {D : bound_predicate g r M k X α} {δ : D.combined_index_type_admissible_pair_data_bundle → k} {Δ : triplet_structure (g + r)}

theorem bound_predicate.base_change_data.evaluation_expansion_formula (ok : D.base_change_data N) (t : D.topologically_nilpotent_approx δ Δ) (φ : D.Φ → k) (c : congruent_mod_n M D.T) (χ : X) : (D.commutation_with δ φ c χ : ℂ) = φ (c, χ) -
    ∑ o, D.e χ o * (two_pow_d_le_D M (delta_i D.T) (c.1 o) (cross_block_apply D.T o) (cross_block_apply Δ o) - two_pow_d_le_D M (delta_i D.T) (D.c₀.1 none) 0 (cross_block_apply Δ o)) := by
  refine congrArg ((φ (c, χ) : ℂ) - ·) ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun o _ => ?_))
  rw [map_mul, map_intCast, (ok.cons_vector_def _ _ (cross_block_apply Δ o) (ok.nonzero_iff_co_nonzero c o)).2, ← funext (ok.bilin_form_eq_matvec t o), ← funext (ok.x_inl_formula c o),
    ← ok.zeta_compatibility, ← MvPolynomial.aeval_algebraMap_apply]
  rfl

theorem bound_predicate.base_change_data.multiplication_identity (ok : D.base_change_data N) (δ : D.combined_index_type_admissible_pair_data_bundle → k) (c : congruent_mod_n M D.T) (χ : X) :
    (D.x (c, .inr χ) : ℂ) * D.d_dx2 δ (c, χ) = δ (c, .inr χ) := mul_inv_cancel_left₀ (ok.dx_nonzero_iff_co_nonzero c χ) _

theorem bound_predicate.base_change_data.vanishing_by_norm_decay (ok : D.base_change_data N) (t : D.topologically_nilpotent_approx δ Δ) (h : ∀ j, (δ (D.c₀, j) : ℂ) = 0) : δ = 0 := by
  have z0 : ∀ o, cross_block_apply D.T o + (0 : ℂ) • cross_block_apply Δ o = cross_block_apply D.T o := fun o => by rw [zero_smul, add_zero]
  have a : ∀ o b, coercion_difference M (delta_i D.T) (D.c₀.1 o) (cross_block_apply D.T o) (cross_block_apply Δ o) b = 0 := fun o b => ((t.2.2 D.c₀).1 (o, b)).symm.trans (h _)
  funext ⟨c, j⟩
  refine Subtype.ext (show (δ (c, j) : ℂ) = 0 from ?_)
  rcases j with ⟨o, b⟩ | χ
  · rw [(t.2.2 c).1, (ok.cons_vector_def _ _ (cross_block_apply Δ o) (ok.nonzero_iff_co_nonzero c o)).1]
    simp only [ok.A o, a, mul_zero, Finset.sum_const_zero]
  · have b := (mul_eq_zero.1 ((ok.multiplication_identity δ D.c₀ χ).trans (h _))).resolve_left (ok.dx_nonzero_iff_co_nonzero _ χ)
    rw [(t.2.2 _).2] at b
    rw [← ok.multiplication_identity, (t.2.2 c).2, Eq.trans (Finset.sum_congr rfl fun o _ => ?_) b, mul_zero]
    have := difference_of_log_derivatives (τ := delta_i D.T) ok.mem.2 _ _ ((z0 o).symm ▸ ok.nonzero_iff_co_nonzero D.c₀ o) ((z0 o).symm ▸ ok.nonzero_iff_co_nonzero c o)
    rw [z0, a, mul_zero] at this
    rw [bracket_scaled, bracket_scaled, sub_eq_zero.1 this.symm]
end

theorem main_theorem_implication_chain_one_restated (flow : deformation_preserves_zeros_under_ode) : uniqueness_claim := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ Z Y δ Δ φ one_point_weighted_sum_probabilistic_independence_bounds st t hκ' hφ
  have τ : delta_i D.T ∈ symm_implies g := ok.mem.2
  have f_preserves_bound : 65536 ≤ N := ok.tower_one_lower_bound
  have c_in_o := ok.dimension_count_bounded_by_A.2.2
  have hY : ∀ {a}, a ≤ 99 * N → a ≤ Y := fun l => (digit_bound_le_power ok.tower_one_lower_bound l).trans (one_point_weighted_sum_probabilistic_independence_bounds.trans ((approximation_growth_bounds.iterate_extensive 4 Z).trans st.le))
  obtain ⟨S, s1, s2⟩ := logarithmic_derivative_correction_identity g r M k X α γ D N κ ok hκ δ Δ φ t (Set.subset_union_left.trans hκ')
    (membership_via_inclusion.2 (mem_set_monotone (one_point_weighted_sum_probabilistic_independence_bounds.trans (approximation_growth_bounds.iterate_extensive 4 Z)) (membership_via_inclusion.1 hφ)))
  have hΔ : Δ.IsSymm ∧ delta_i Δ = 0 := ⟨t.1, t.2.1⟩
  have z0 : ∀ o, cross_block_apply D.T o + (0 : ℂ) • cross_block_apply Δ o = cross_block_apply D.T o := fun o => by rw [zero_smul, add_zero]
  have n0 : ∀ o, poly_size_bound M (delta_i D.T) (D.c₀.1 o) (cross_block_apply D.T o + (0 : ℂ) • cross_block_apply Δ o) ≠ 0 := fun o => (z0 o).symm ▸ ok.nonzero_iff_co_nonzero D.c₀ o
  have ci := evaluation_composition_identity_ultrametric_germ_davenport D.c₀.1 D.e ok.mem hΔ s1
  let y : ℂ → α ⊕ has_base_supp g r M X → ℂ := fun s => Sum.elim (unit_conjugate D.a) (matrix_map_subtype D.c₀.1 D.e D.T Δ S s)
  have f_i_nonzero : ∀ χ, ∑ o, D.e χ o * bracket_scaled M D.T Δ (D.c₀.1 o) o (imag_det_def S o) 0 = D.d_dx2 δ (D.c₀, χ) := fun χ => by
    simp only [(t.2.2 _).2, bracket_scaled, mul_zero, zero_mul]
  have standard_derivative_on_ratfunc : ∀ j, y 0 (.inr (inv_apply_2 j)) = D.x (D.c₀, j) ∧ HasDerivAt (y · (.inr (inv_apply_2 j))) (δ (D.c₀, j)) 0 := fun j => by
    have a : combined_gauge_map D.c₀.1 D.e (perturbed_matrix D.T Δ S 0) j = D.x (D.c₀, j) := by rw [perturbed_at_zero_s, ok.x]
    refine ⟨(congrFun (ci 0) j).trans a, ?_⟩
    rcases j with ⟨o, b⟩ | χ
    · exact (theta_quotient_has_deriv_at_point τ _ _ (n0 o) b).congr_deriv (by rw [z0]; exact ((t.2.2 _).1 (o, b)).symm)
    · exact (has_deriv_at_character_sum _ _ ok.mem hΔ s1 n0 χ).congr_deriv (by rw [a, f_i_nonzero, ok.multiplication_identity])
  have transfer_taylor_bound := congrFun (ok.zeta_compatibility 0 0)
  have ring_hom_agreement_on_vanishing_elements : ∀ {j} {a : k}, a ∈ Set.range κ → (∀ s, y s j = a) → ∃ i, y 0 j = Sum.elim κ (Sum.elim D.x (D.d_dx2 δ)) i ∧
      HasDerivAt (y · j) (Sum.elim (0 : γ → k) (Sum.elim δ φ) i : k) 0 := fun ⟨i, e⟩ h =>
    ⟨.inl i, (h 0).trans (congrArg Subtype.val e).symm, by rw [funext h]; exact hasDerivAt_const _ _⟩
  have E : ∀ j, ∃ i, y 0 j = Sum.elim κ (Sum.elim D.x (D.d_dx2 δ)) i ∧
      HasDerivAt (y · j) (Sum.elim (0 : γ → k) (Sum.elim δ φ) i : k) 0 := by
    rintro (a | ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ)
    · exact ring_hom_agreement_on_vanishing_elements (hκ ⟨.inl a, rfl⟩) fun _ => rfl
    · exact ring_hom_agreement_on_vanishing_elements (hκ ⟨.inr none, rfl⟩) fun _ => (transfer_taylor_bound none).symm
    · fin_cases i
      · exact ring_hom_agreement_on_vanishing_elements (hκ ⟨.inr (some (0, c)), rfl⟩) fun _ => (transfer_taylor_bound (some (0, c))).symm
      · exact ring_hom_agreement_on_vanishing_elements (hκ ⟨.inr (some (1, c)), rfl⟩) fun _ => (transfer_taylor_bound (some (1, c))).symm
      · cases b
        · exact ring_hom_agreement_on_vanishing_elements (hκ ⟨.inr (some (2, c)), rfl⟩) fun _ => rfl
        · exact ring_hom_agreement_on_vanishing_elements (hκ' (.inl ⟨(o, c), rfl⟩)) fun _ => (ok.bilin_form_eq_matvec t o c).symm
      · exact ⟨.inr (.inl (D.c₀, .inl (o, c))), standard_derivative_on_ratfunc (.inl (o, c))⟩
    · exact ⟨.inr (.inl (D.c₀, .inr χ)), standard_derivative_on_ratfunc (.inr χ)⟩
    · refine ⟨.inr (.inr (D.c₀, χ)), f_i_nonzero χ, (HasDerivAt.fun_sum fun o _ => (has_deriv_at_single_term ok.mem (n0 o) _).const_mul _).congr_deriv ?_⟩
      have a := (ok.evaluation_expansion_formula t φ D.c₀ χ).symm.trans (s2 _ χ)
      simp only [z0, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Sum.elim_inr] at a ⊢
      linear_combination -a
    · exact ring_hom_agreement_on_vanishing_elements (hκ' (.inr ⟨χ, rfl⟩)) fun _ => (s2 _ χ).symm
  have p2 : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
  have V : ∀ j, valuation_derivation_degree y 1 (y · j) := fun j => valuation_derivation_degree.projection_2 ⟨j, fun _ => rfl⟩
  have F : ∀ j, ∃ h, valuation_derivation_degree y Y h ∧ ∀ s, (∀ o, poly_size_bound M (delta_i D.T) (D.c₀.1 o) (cross_block_apply D.T o + s • cross_block_apply Δ o) ≠ 0) →
      HasDerivAt (y · j) ((2 ^ N)⁻¹ * h s) s := by
    have c0 : ∀ a : ℂ, ∃ h, valuation_derivation_degree y Y h ∧ ∀ s, (∀ o, poly_size_bound M (delta_i D.T) (D.c₀.1 o) (cross_block_apply D.T o + s • cross_block_apply Δ o) ≠ 0) →
        HasDerivAt (fun _ => a) ((2 ^ N)⁻¹ * h s) s := fun a =>
      ⟨_, valuation_derivation_degree.pair_snd_has_int_bound (n := 0) (Nat.zero_le _), fun s _ => (hasDerivAt_const s a).congr_deriv (by simp)⟩
    rintro (a | ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ)
    · exact c0 _
    · exact c0 _
    · fin_cases i
      iterate 3 exact c0 _
      obtain ⟨h, a1, a2⟩ := ok.cons_vector t (y := y) (by
          rintro (a | _ | ⟨i, c⟩)
          · exact ⟨.inl a, fun _ => rfl⟩
          · exact ⟨.inr (.inl (none, false, none)), fun _ => (transfer_taylor_bound none).symm⟩
          · fin_cases i
            exacts [⟨.inr (.inl (none, false, some (0, c))), fun _ => (transfer_taylor_bound (some (0, c))).symm⟩,
              ⟨.inr (.inl (none, false, some (1, c))), fun _ => (transfer_taylor_bound (some (1, c))).symm⟩,
              ⟨.inr (.inl (none, false, some (2, c))), fun _ => rfl⟩, ⟨.inr (.inl (none, false, some (2, c))), fun _ => rfl⟩])
        (fun p => ⟨.inr (.inl (p.1, true, some (2, p.2))), fun _ => (ok.bilin_form_eq_matvec t p.1 p.2).symm⟩) o (D.c₀.1 o) c
        (z := fun s => cross_block_apply D.T o + s • cross_block_apply Δ o) fun e => ⟨.inr (.inl (o, false, some (3, e))), fun _ => rfl⟩
      exact ⟨h, a1.mono (hY (by omega)), fun s hs => (theta_quotient_has_deriv_at_point τ _ _ (hs o) c).congr_deriv (by
        rw [a2 s (hs o), inv_mul_cancel_left₀ p2])⟩
    · exact ⟨_, ((valuation_derivation_degree.iterate_R_ge_two (Y := N)).mul ((V (.inr (.inr (.inl χ)))).mul (V (.inr (.inr (.inr (.inl χ))))))).mono (hY (by omega)),
        fun s hs => (has_deriv_at_character_sum _ _ ok.mem hΔ s1 hs χ).congr_deriv (inv_mul_cancel_left₀ p2 _).symm⟩
    · refine ⟨_, (((valuation_derivation_degree.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun o => (valuation_derivation_degree.pair_snd_has_int_bound ((ok.e χ).2 o)).mul (valuation_derivation_degree.e_is_idempotent (y := y)
        (w := fun s j => y s (.inr (.inl (o, true, j)))) (fun i => ⟨_, fun _ => rfl⟩) (ok.sq (D.c₀.1 o)).1)).mono
          (show _ ≤ 9 * N by rw [Finset.card_univ]; omega)).add
        (((valuation_derivation_degree.iterate_R_ge_two (Y := N)).mul (V (.inr (.inr (.inr (.inr χ)))))).mono (by omega))).mono (hY (by omega)),
        fun s hs => (ode_submodule_invariance _ _ ok.mem hΔ s1 ok.cons_vector_def hs (.inr (.inr (.inl χ)))).congr_deriv ?_⟩
      simp only [mul_left_comm _ ((2 : ℂ) ^ N), ← Finset.mul_sum, ← mul_add]
      rw [mul_inv_cancel_left₀ p2]
      refine (map_add _ _ _).trans ?_
      rw [MvPolynomial.aeval_X, map_sum]
      simp only [map_mul, map_intCast, MvPolynomial.aeval_rename]
      rfl
    · exact c0 _
  choose e e1 e2 using E
  choose h h1 h2 using F
  choose P p1 two_pow_le_ack_three using h1
  have y0_in_domain_X : y 0 = algebraMap k ℂ ∘ (Sum.elim κ (Sum.elim D.x (D.d_dx2 δ)) ∘ e) := funext e1
  have ev : ∀ f, algebraMap k ℂ (aeval (Sum.elim κ (Sum.elim D.x (D.d_dx2 δ)) ∘ e) f) = aeval (y 0) f := fun f =>
    y0_in_domain_X ▸ (derivative_ring_hom_compatibility (v := 0) (algebraMap k ℂ) f).1
  have K := flow _ k Z Y _ P (2 ^ N)⁻¹ (st.comp e ((Nat.le_add_left _ _).trans (ok.card.trans ((approximation_growth_bounds.iterate_extensive 9 N).trans one_point_weighted_sum_probabilistic_independence_bounds)))) p1
    (Set.mem_of_eq_of_mem (funext fun j => (algebraMap k ℂ).injective (by
      rw [ev, two_pow_le_ack_three, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat]
      exact (mul_inv_cancel_left₀ p2 _).symm.trans (congrArg _ ((h2 j 0 n0).unique (e2 j)))))
      (Submodule.smul_mem _ ((2 : k) ^ N) (mem_set_precompose (membership_via_inclusion.1 hφ) e))) y y0_in_domain_X
    ((eventually_all.2 fun o => unit_eigenvalue_nonzero τ _ (cross_block_apply Δ o) (ok.nonzero_iff_co_nonzero D.c₀ o)).mono fun s hs => hasDerivAt_pi.2 fun j => by
      simp only [two_pow_le_ack_three]; exact h2 j s hs)
  have fin_n_vector : ∀ s f, aeval (y s) (MvPolynomial.rename (Sum.map id inv_apply_2) f) =
      aeval (R := ℤ) (Sum.elim (unit_conjugate D.a) (combined_gauge_map D.c₀.1 D.e (perturbed_matrix D.T Δ S s))) f := fun s f => by
    rw [MvPolynomial.aeval_rename, ← ci]
    exact congrArg (aeval · f) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  have Q := ok.par Δ S t.1 t.2.1 s1 fun f sf f_i_nonzero => by
    simp only [← fin_n_vector]
    exact K _ (theta_function_properties_trace_identities_and_valuation_bounds.mono (rank_preserved_under_injective_rename sf _) (hY (by omega))) ((map_eq_zero _).1 ((ev _).trans (by rw [fin_n_vector, perturbed_at_zero_s, f_i_nonzero])))
  exact ok.vanishing_by_norm_decay t fun j => (standard_derivative_on_ratfunc j).2.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    ((Q j).mono fun s hs => (congrFun (ci s) j).trans hs))

end good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7

import Proofs.bounded_degree_definability

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_ideal_dimension_bounds
open matrix_quadratic_form_bounds Matrix MvPolynomial good_triples_height
open approximation_growth_bounds (growth_param_conditions E definable_set_via_polynomials complex_structure_matrix Le approximate_function le_one_of_le_enum E_geq_R_monotone_lower_bound E_mono_left E_add_cancel)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] theta_series_lie_algebra.co approximation_growth_bounds.E
variable (h_mu_property : ideal_extension_sum) (g_at_base : F.nullstellensatz_over_countable_field) (p1 : linear_recurrence_and_polynomial_bounds.poly_q) {j M M' R v : ℕ} (h_block_diag_support : approximation_growth_bounds.growth_param_conditions R) (hM : 0 < M') (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M' (all_valid_partitions_finset g M'))
  (eq : polynomial_surjectivity_property g r M' R) (c0 : 8 * M' ^ 2 ≤ R) {π : Fin j → coefficient_sum_type (g * j) (r * j) M' → coefficient_sum_type g r M'}
  (hπ : ∀ p : Fin j → triplet_structure (g + r), (∀ i, p i ∈ extended_siegel_domain g r) →
    reindex_family_via_equiv_structure_transfer_via_reindexing j p ∈ extended_siegel_domain (g * j) (r * j) ∧ ∀ k, co M' (reindex_family_via_equiv_structure_transfer_via_reindexing j p) k = ∏ i, co M' (p i) (π i k))
  {ι : coefficient_sum_type g r M → coefficient_sum_type g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {c₀ : coefficient_sum_type g r M} {I : Fin v → coefficient_sum_type g r M}
include hπ in
theorem coefficient_product_formula_lie_ideal_dimension_bounds {p : Fin j → triplet_structure (g + r)} {c : coefficient_sum_type g r M'} (hp : ∀ i, p i ∈ extended_siegel_domain g r ∧ co M' (p i) c ≠ 0) :
    co M' (reindex_family_via_equiv_structure_transfer_via_reindexing j p) = (∏ i, co M' (p i) c) • fun k => ∏ i, F.proportional_entries_from (co M') c (p i) (π i k) := funext fun k => by
  rw [(hπ p fun i => (hp i).1).2, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).2).symm
theorem bounded_degree_multivariate_poly (p1 : linear_recurrence_and_polynomial_bounds.poly_q) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {Z : ℕ} (h : integer_matrix_properties f Z (2 ^ Z)) : bounded_strip_region Z f :=
  ⟨(p1 σ f _ _ h).1, fun m => by exact_mod_cast (p1 σ f _ _ h).2 m⟩
include h_mu_property g_at_base p1 h_block_diag_support hM graded_alg_hom_iterated eq c0 hπ hι
theorem elim {δ R₀ : ℕ} {V : Set (triplet_structure (g + r))} {W : Set (triplet_structure (g * j + r * j))} (base_exp_two_b_pow_b : definable_set_via_polynomials (extended_siegel_domain g r) (co M) Set.univ δ V)
    (W_divisibility_four : definable_set_via_polynomials (extended_siegel_domain (g * j) (r * j)) (co M') Set.univ δ W) (bound_iterated : δ + 1 ≤ R₀) (k_leq_R_bound : (δ + 1) ^ Fintype.card (coefficient_sum_type g r M) ≤ R₀)
    (card_le_two_pow_T : (δ + 1) ^ Fintype.card (coefficient_sum_type (g * j) (r * j) M') ≤ R₀) (c1 : R₀ * R₀ + R₀ * R₀ + j * v ≤ R)
    (c2 : j * Fintype.card (coefficient_sum_type g r M') + 1 ≤ R) (abs_le_one_cases : (j + 1) * R₀ ≤ R) (K : Subfield ℂ) [Countable K] [IsAlgClosed K]
    (star_pair_index : ∀ p : Fin j → triplet_structure (g + r), (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) → reindex_family_via_equiv_structure_transfer_via_reindexing j p ∈ W →
      ¬ AlgebraicIndependent K fun x : Fin j × Fin v => F.proportional_entries_from (co M) c₀ (p x.1) (I x.2)) :
    ∃ Φ, (matrix_entries_are_polynomials_of_degree_le ((2 ^ E 2 R + 2 ^ E 2 R + 1) ^ (E 2 R + 1) ^ R * E 2 R) Φ ∧ ∃ y, Φ y ≠ 0) ∧ ∀ p : Fin j → triplet_structure (g + r),
      (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) → reindex_family_via_equiv_structure_transfer_via_reindexing j p ∈ W → Φ (fun x : Fin j × Fin v => F.proportional_entries_from (co M) c₀ (p x.1) (I x.2)) = 0 := by
  classical
  have scaling_factor_existence : ∀ T k, F.proportional_entries_from (co M) c₀ T k = F.proportional_entries_from (co M') (ι c₀) T (ι k) := fun T k => by simp only [F.proportional_entries_from, hι]
  have sV : V ⊆ extended_siegel_domain g r := by obtain ⟨_, -, rfl⟩ := base_exp_two_b_pow_b; exact fun _ h => h.1
  obtain ⟨μ, m1, n, e, a, 𝒢, g1, g2⟩ := bounded_degree_definability base_exp_two_b_pow_b bound_iterated k_leq_R_bound
  obtain ⟨μ', h_mem_lattice_2, n', e', a', 𝒢', modular_existence_of_good_triple, h_mul_le_mul_20⟩ := bounded_degree_definability W_divisibility_four bound_iterated card_le_two_pow_T
  have cd : Fintype.card ((Fin μ ⊕ Fin μ') ⊕ Fin j × Fin v) ≤ R := by simp; omega
  obtain ⟨s, s1, s2⟩ := finite_bounded_integer_polynomial_set ((Fin μ ⊕ Fin μ') ⊕ Fin j × Fin v) (E 2 R)
  obtain ⟨⟨P, x1, c0_prime_bound⟩, n0_times_c0_cubed_bound⟩ := product_preserves_degree_and_nonvanishing (d := E 2 R)
    (s.filter fun f => bounded_strip_region (E 2 R) f ∧ ∃ y, aeval (Sum.elim (Sum.elim a a') y) f ≠ 0)
    (f := fun f y => aeval (Sum.elim (Sum.elim a a') y) f) fun f h => ⟨by
      convert aeval_is_polynomial_function (Finset.mem_filter.1 h).2.1.1 (Sum.map (Sum.elim a a') id) using 4 with y k
      ext k; cases k <;> rfl, (Finset.mem_filter.1 h).2.2⟩
  refine ⟨_, ⟨⟨P, x1.trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (s1.trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by positivity) cd))))), c0_prime_bound⟩, n0_times_c0_cubed_bound⟩, fun p hp hW => ?_⟩
  have hp' : ∀ i, p i ∈ extended_siegel_domain g r ∧ co M' (p i) (ι c₀) ≠ 0 := fun i => ⟨sV (hp i).1, hι _ _ ▸ (hp i).2⟩
  have pair_relation_def : R₀ ≤ R := le_trans (by nlinarith) abs_le_one_cases
  have pr : ∀ {q : Fin j → triplet_structure (g + r)}, (∀ i, q i ∈ extended_siegel_domain g r ∧ co M' (q i) (ι c₀) ≠ 0) →
      valid_params_probabilistic_independence_bounds (co M' (reindex_family_via_equiv_structure_transfer_via_reindexing j q)) fun k => ∏ i, F.proportional_entries_from (co M') (ι c₀) (q i) (π i k) := fun {q} h =>
    have := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => (h i).2
    ⟨_, inv_ne_zero this, by rw [coefficient_product_formula_lie_ideal_dimension_bounds hπ h, smul_smul, inv_mul_cancel₀ this, one_smul]⟩
  rcases schwarz_lemma_for_polynomials h_mu_property g_at_base h_block_diag_support hM graded_alg_hom_iterated eq c0 (β := Empty) cd (by simpa using c2) K (ι c₀) (Sum.elim a a')
    (fun x : Fin j × Fin v => F.proportional_entries_from (co M) c₀ (p x.1) (I x.2)) Empty.elim hp' with ⟨F, f1, f2, l_fixes_vector_c⟩ | ⟨y, b', p', h1, h2, h3, -⟩
  · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨s2 F (bounded_degree_multivariate_poly p1 f1), bounded_degree_multivariate_poly p1 f1, l_fixes_vector_c⟩) f2
  have n0 : ∀ i, co M (p' i) c₀ ≠ 0 := fun i => hι _ _ ▸ (h2 i).2
  refine absurd ?_ (star_pair_index p' (fun i => ⟨(g2 _ (h2 i).1 _ (proportional_ratios _ (n0 i))).2 fun F hF => ?_, n0 i⟩)
    ((h_mul_le_mul_20 _ (hπ p' fun i => (h2 i).1).1 _ (pr h2)).2 fun F hF => ?_))
  · refine Eq.subst (motive := fun y : Fin j × Fin v → ℂ => AlgebraicIndependent K y) (funext fun x => ?_) h1
    have key := (h3 _ (derivation_frame_existence.sub_2 ((degree_d_poly_rep.projection_2 (Sum.inl (Sum.inr x))).mono (by omega))
      ((degree_d_poly_rep.projection_2 (Sum.inr (Sum.inr (x.1, ι (I x.2))))).mono (by omega)) (by omega)))
    simp only [approx_star, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact (sub_eq_zero.1 (key (sub_eq_zero.2 (scaling_factor_existence _ _)))).trans (scaling_factor_existence _ _).symm
  · have := (g2 _ (hp' i).1 _ (proportional_ratios _ (hp i).2)).1 (hp i).1 F hF
    simp only [scaling_factor_existence] at this ⊢
    have key := h3 _ (derivation_frame_existence.comp (d := 1) (g1 F hF) (e := fun x => Sum.elim (fun l => x (Sum.inl (Sum.inl (Sum.inl l))))
      fun l => x (Sum.inr (Sum.inr (i, ι (e l))))) (fun k => by cases k <;> exact degree_d_poly_rep.projection_2 _) (by omega) pair_relation_def)
    simp only [approx_star, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact key this
  · have key := h3 _ (derivation_frame_existence.comp (d := j + 1) (modular_existence_of_good_triple F hF) (e := fun x => Sum.elim (fun l => x (Sum.inl (Sum.inl (Sum.inr l))))
      fun l => ∏ i, x (Sum.inr (Sum.inr (i, π i (e' l))))) (fun k => by
        cases k
        exacts [(degree_d_poly_rep.projection_2 _).mono (by omega), (degree_d_poly_rep.height_prod_le _ fun _ => degree_d_poly_rep.projection_2 _).mono (by simp)]) abs_le_one_cases pair_relation_def)
    simp only [approx_star, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact key ((h_mul_le_mul_20 _ (hπ p fun i => (hp' i).1).1 _ (pr hp')).1 hW F hF)
end theta_series_lie_algebra.lie_ideal_dimension_bounds

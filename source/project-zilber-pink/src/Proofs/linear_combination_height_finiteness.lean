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
theorem coefficient_of_linear_combination {p : Fin j → triplet_structure (g + r)} {c : coefficient_sum_type g r M'} (hp : ∀ i, p i ∈ extended_siegel_domain g r ∧ co M' (p i) c ≠ 0) :
    co M' (reindex_family_via_equiv_structure_transfer_via_reindexing j p) = (∏ i, co M' (p i) c) • fun k => ∏ i, F.proportional_entries_from (co M') c (p i) (π i k) := funext fun k => by
  rw [(hπ p fun i => (hp i).1).2, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).2).symm
theorem height_bound_implies_finiteness (p1 : linear_recurrence_and_polynomial_bounds.poly_q) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {Z : ℕ} (h : integer_matrix_properties f Z (2 ^ Z)) : bounded_strip_region Z f :=
  ⟨(p1 σ f _ _ h).1, fun m => by exact_mod_cast (p1 σ f _ _ h).2 m⟩
include h_mu_property g_at_base p1 h_block_diag_support hM graded_alg_hom_iterated eq c0 hπ hι
theorem theta_proportionality (al : ∀ T ∈ extended_siegel_domain g r, algebraic_dependence_over_subfield_theta_series_lie_algebra F.algebraic_closure_Q_in_C (co M T) (co M' T)) {e w : ℕ} {f : coefficient_sum_type g r M → (Option (Fin v) → ℂ) → ℂ}
    (hf : ∀ c, matrix_entries_are_polynomials_of_degree_le e (f c)) (t : coefficient_sum_type g r M → ℂ) (hw : Fintype.card (coefficient_sum_type g r M) * (e + 1) ^ (v + 1) + j * v ≤ w)
    (c1 : w + 2 + j * Fintype.card (coefficient_sum_type g r M') ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R) (abs_le_one_cases : 1 + (v + 1) * e ≤ R) (main_result_step_three : 1 + j ≤ R)
    {p : Fin j → triplet_structure (g + r)} (hp : ∀ i, p i ∈ extended_siegel_domain g r ∧ co M (p i) c₀ ≠ 0 ∧ ∀ c,
      f c (fun o => o.elim (F.proportional_entries_from (co M) c₀ (p i) c) fun l => F.proportional_entries_from (co M) c₀ (p i) (I l)) = 0 ∧
      f c (fun o => o.elim (t c) fun l => F.proportional_entries_from (co M) c₀ (p i) (I l)) ≠ 0) :
    reindex_family_via_equiv_structure_transfer_via_reindexing j p ∈ construct_step_element (g * j) (r * j) M' w (E 2 R) := by
  classical
  have scaling_factor_existence : ∀ T k, F.proportional_entries_from (co M) c₀ T k = F.proportional_entries_from (co M') (ι c₀) T (ι k) := fun T k => by simp only [F.proportional_entries_from, hι]
  have hp' : ∀ i, p i ∈ extended_siegel_domain g r ∧ co M' (p i) (ι c₀) ≠ 0 := fun i => ⟨(hp i).1, hι _ _ ▸ (hp i).2.1⟩
  refine ⟨(hπ p fun i => (hp i).1).1, fun cc => ?_⟩
  choose P d1 d2 using hf
  choose a ha using fun c => mv_polynomial_coefficient_expansion (d1 c)
  simp only [d2, ha, scaling_factor_existence] at hp
  obtain ⟨u, hu⟩ : ∃ u, u = fun l => ∏ i, F.proportional_entries_from (co M') (ι c₀) (p i) (π i (cc l)) := ⟨_, rfl⟩
  have large_bound_formula := alg_closure_adjoin_countable (K := F.algebraic_closure_Q_in_C) ((Set.countable_range t).union (Set.countable_range u))
  generalize hK : is_alg_closed_of F.algebraic_closure_Q_in_C (Set.range t ∪ Set.range u) = K at large_bound_formula
  have k_le_pred_submodule : IsAlgClosed K := hK ▸ inferInstance
  have gamma_def : ∀ c, t c ∈ K := fun c => hK ▸ alg_closure_adjoin_contains_S (Or.inl ⟨c, rfl⟩)
  have extended_dimension_count : ∀ c, u c ∈ K := fun c => hK ▸ alg_closure_adjoin_contains_S (Or.inr ⟨c, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, s ∉ K := by_contra fun hn => not_countable_complex
    ((Set.countable_coe_iff.1 large_bound_formula).mono fun s _ => not_not.1 fun z => hn ⟨s, z⟩)
  rcases schwarz_lemma_for_polynomials h_mu_property g_at_base h_block_diag_support hM graded_alg_hom_iterated eq c0 (α₀ := Empty) (α := Fin (w + 2)) (β := Option (coefficient_sum_type g r M × (Option (Fin v) → Fin (e + 1))))
    (by simp; omega) (by simp only [Fintype.card_option, Fintype.card_prod (coefficient_sum_type g r M), Fintype.card_fun, Fintype.card_fin]; omega)
    K (ι c₀) Empty.elim (s • u) (fun o => o.elim s fun x => a x.1 x.2) hp' with ⟨F, f1, f2, y, l_fixes_vector_c⟩ | ⟨a', b', p', h1, h2, h3, h4⟩
  · have ev : ∀ x : Fin (w + 2) → ℂ, aeval x (rename (Sum.elim Empty.elim id) F) = aeval (Sum.elim Empty.elim x) F :=
      fun x => by rw [aeval_rename]; congr 2; ext (i | i); exacts [i.elim, rfl]
    obtain ⟨F', x⟩ := homogeneous_component_vanishing_lie_ideal_dimension_bounds (f := rename (Sum.elim Empty.elim id) F) (fun z => l_fixes_vector_c (by rw [← ev, z, map_zero]))
      (height_bound_implies_finiteness p1 fun x ρ one_le_y_x y2 => by rw [ev]; exact f1 _ ρ one_le_y_x (by rintro (i | i); exacts [i.elim, y2 i])) (u := u)
      (fun x => by_contra fun z => hs (alg_elem_in_alg_closed_subfield (algebraic_element_from_polynomial_root (is_bounded_degree_poly_eval.ev (K := K)
        (P := MvPolynomial.map (Int.castRingHom ℂ) (rename (Sum.elim Empty.elim id) F)) (fun m => by
          rw [coeff_map]; exact intCast_mem K _) (e := fun x l => x none * x (some l)) fun _ => (is_bounded_degree_poly_eval.projection_2 _).mul (is_bounded_degree_poly_eval.projection_2 _))
        extended_dimension_count (t := x) ((eval_eq_aeval_int _ _).trans ((ev _).trans f2)) fun y => z ((eval_eq_aeval_int _ _).symm.trans y))))
      (∏ i, co M' (p i) (ι c₀))
    exact ⟨F', by rw [coefficient_of_linear_combination hπ hp']; rw [hu] at x; exact x⟩
  exfalso
  generalize hL : is_alg_closed_of K (Set.range (Sum.elim b' fun x : Fin j × Fin v => F.proportional_entries_from (co M') (ι c₀) (p' x.1) (ι (I x.2)))) = L
  have false_paired_element_from_galois : IsAlgClosed L := hL ▸ inferInstance
  have bL : ∀ o, b' o ∈ L := fun o => hL ▸ alg_closure_adjoin_contains_S ⟨.inl o, rfl⟩
  have half_deriv_weierstrass_p_weierstrass_curve_parametrization : ∀ i c, co M (p' i) c / co M (p' i) c₀ ∈ L := fun i c => by
    rw [hι, hι]
    refine alg_elem_in_alg_closed_subfield (algebraic_element_from_polynomial_root (is_bounded_degree_poly_eval.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun m => (is_bounded_degree_poly_eval.const (bL (some (c, m)))).mul
      (is_bounded_degree_poly_eval.height_prod_le Finset.univ fun o => power_preserves_polynomial_property (is_bounded_degree_poly_eval.projection_2 o) (m o))) (x := fun l => F.proportional_entries_from (co M') (ι c₀) (p' i) (ι (I l)))
      (fun l => hL ▸ alg_closure_adjoin_contains_S ⟨.inr (i, l), rfl⟩) (t := t c) ?_ fun z => ((hp i).2.2 c).2 ?_)
    · have key := h3 _ (derivation_frame_existence.height_sum_le_bounded_arithmetic_instances_3 Finset.univ (fun m : Option (Fin v) → Fin (e + 1) => ((degree_d_poly_rep.projection_2 (Sum.inr (Sum.inl (some (c, m))))).mul
        (degree_d_poly_rep.height_prod_le Finset.univ fun o : Option (Fin v) => (degree_d_poly_rep.pow (f := fun x => o.elim (x (Sum.inr (Sum.inr (i, ι c))))
          fun l => x (Sum.inr (Sum.inr (i, ι (I l))))) (by cases o <;> exact degree_d_poly_rep.projection_2 _) (m o)).mono
          (Nat.le_of_lt_succ (m o).2))).mono (by simpa using abs_le_one_cases)) (by simpa using c2))
      simp only [approx_star, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key ((hp i).2.2 c).1
    · have key := h4 _ (is_bounded_degree_poly_eval.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun m : Option (Fin v) → Fin (e + 1) => (is_bounded_degree_poly_eval.projection_2 (Sum.inr (Sum.inl (some (c, m))))).mul
        (is_bounded_degree_poly_eval.height_prod_le Finset.univ fun o : Option (Fin v) => power_preserves_polynomial_property (f := fun x => o.elim (t c)
          fun l => x (Sum.inr (Sum.inr (i, ι (I l))))) (by cases o; exacts [is_bounded_degree_poly_eval.const (gamma_def c), is_bounded_degree_poly_eval.projection_2 _]) (m o)))
      simp only [approx_star, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key z
  have mem : ∀ l, a' l ∈ L := fun l => by
    have key := h3 _ (derivation_frame_existence.sub_2 ((degree_d_poly_rep.projection_2 (Sum.inl (Sum.inr l))).mono (by omega)) (((degree_d_poly_rep.projection_2 (Sum.inr (Sum.inl none))).mul
        (degree_d_poly_rep.height_prod_le Finset.univ fun i => degree_d_poly_rep.projection_2 (Sum.inr (Sum.inr (i, π i (cc l)))))).mono (by simpa using main_result_step_three)) (by omega))
    simp only [approx_star, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    rw [sub_eq_zero.1 (key (by rw [hu]; exact sub_self _))]
    refine mul_mem (bL _) (prod_mem fun i _ => alg_elem_in_alg_closed_subfield (is_algebraic_monotone_subfield (ratio_field_extension_bound (algebraic_closure_le_intermediate L) fun c c' => ?_) (al _ (h2 i).1 _ _)))
    rw [← div_div_div_cancel_right₀ (hι _ _ ▸ (h2 i).2 : co M (p' i) c₀ ≠ 0)]
    exact div_mem (half_deriv_weierstrass_p_weierstrass_curve_parametrization i _) (half_deriv_weierstrass_p_weierstrass_curve_parametrization i _)
  rw [← hL] at mem
  have := nat_exp_growth_bound h1 mem
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod (coefficient_sum_type g r M), Fintype.card_prod (Fin j),
    Fintype.card_fun, Fintype.card_fin] at this
  omega

end theta_series_lie_algebra.lie_ideal_dimension_bounds

import Proofs.bounded_degree_definability

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.factorization_condition_graded_factorization_step
open matrix_quadratic_form_bounds theta_series_lie_algebra theta_series_lie_algebra.lie_ideal_dimension_bounds MvPolynomial good_triples_height
open approximation_growth_bounds (E)
attribute [local irreducible] approximation_growth_bounds.E

theorem theta_proportionality (h_mu_property : ideal_extension_sum) (g_at_base : F.nullstellensatz_over_countable_field) (p1 : linear_recurrence_and_polynomial_bounds.poly_q) {κ : Type} [Fintype κ] {j R v e w : ℕ} (h_block_diag_support : approximation_growth_bounds.growth_param_conditions R)
    {f : κ → (Option (Fin v) → ℂ) → ℂ} (hf : ∀ c, matrix_entries_are_polynomials_of_degree_le e (f c)) (t : κ → ℂ) (I : Fin v → κ)
    (hw : Fintype.card κ * (e + 1) ^ (v + 1) + j * v ≤ w) (c1 : w + 2 + j * Fintype.card κ ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R)
    (abs_le_one_cases : 1 + (v + 1) * e ≤ R) (main_result_step_three : 1 + j ≤ R) {y : Fin j → κ → ℂ}
    (hp : ∀ i c, f c (fun o => o.elim (y i c) fun l => y i (I l)) = 0 ∧ f c (fun o => o.elim (t c) fun l => y i (I l)) ≠ 0)
    (cc : Fin (w + 2) → Fin j → κ) (s₀ : ℂ) : ∃ G : MvPolynomial (Fin (w + 2)) ℤ, G ≠ 0 ∧ bounded_strip_region (E 2 R) G ∧
      (∃ k, G.IsHomogeneous k) ∧ aeval (s₀ • fun l => ∏ i, y i (cc l i)) G = 0 := by
  classical
  choose P d1 d2 using hf
  choose a ha using fun c => mv_polynomial_coefficient_expansion (d1 c)
  simp only [d2, ha] at hp
  generalize hu : (fun l => ∏ i, y i (cc l i)) = u
  have large_bound_formula := alg_closure_adjoin_countable (K := F.algebraic_closure_Q_in_C) ((Set.countable_range t).union (Set.countable_range u))
  generalize hK : is_alg_closed_of F.algebraic_closure_Q_in_C (Set.range t ∪ Set.range u) = K at large_bound_formula
  have k_le_pred_submodule : IsAlgClosed K := hK ▸ inferInstance
  have gamma_def : ∀ c, t c ∈ K := fun c => hK ▸ alg_closure_adjoin_contains_S (Or.inl ⟨c, rfl⟩)
  have extended_dimension_count : ∀ c, u c ∈ K := fun c => hK ▸ alg_closure_adjoin_contains_S (Or.inr ⟨c, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, s ∉ K := by_contra fun hn => not_countable_complex
    ((Set.countable_coe_iff.1 large_bound_formula).mono fun s _ => not_not.1 fun z => hn ⟨s, z⟩)
  rcases algebraic_dependence_or_transfer h_mu_property g_at_base h_block_diag_support (α₀ := Empty) (α := Fin (w + 2)) (β := Option (κ × (Option (Fin v) → Fin (e + 1))) ⊕ Fin j × κ)
    (by simp; omega) (by
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; omega)
    K Empty.elim (s • u) (Sum.elim (fun o => o.elim s fun x => a x.1 x.2) fun x => y x.1 x.2) with
    ⟨G, f1, f2, x₀, l_fixes_vector_c⟩ | ⟨a', b', h1, h3, h4⟩
  · have ev : ∀ x : Fin (w + 2) → ℂ, aeval x (rename (Sum.elim Empty.elim id) G) = aeval (Sum.elim Empty.elim x) G :=
      fun x => by rw [aeval_rename]; congr 2; ext (i | i); exacts [i.elim, rfl]
    have embed_to_r_vector := p1 _ (rename (Sum.elim Empty.elim id) G) (E 2 R) (2 ^ E 2 R) fun x ρ one_le_y_x y2 => by
      rw [ev]; exact f1 _ ρ one_le_y_x (by rintro (i | i); exacts [i.elim, y2 i])
    exact homogeneous_component_vanishing_lie_ideal_dimension_bounds (f := rename (Sum.elim Empty.elim id) G) (fun z => l_fixes_vector_c (by rw [← ev, z, map_zero]))
      ⟨embed_to_r_vector.1, fun m => by exact_mod_cast embed_to_r_vector.2 m⟩ (u := u)
      (fun x => by_contra fun z => hs (alg_elem_in_alg_closed_subfield (algebraic_element_from_polynomial_root (is_bounded_degree_poly_eval.ev (K := K)
        (P := MvPolynomial.map (Int.castRingHom ℂ) (rename (Sum.elim Empty.elim id) G)) (fun m => by
          rw [coeff_map]; exact intCast_mem K _) (e := fun x l => x none * x (some l)) fun _ => (is_bounded_degree_poly_eval.projection_2 _).mul (is_bounded_degree_poly_eval.projection_2 _))
        extended_dimension_count (t := x) ((eval_eq_aeval_int _ _).trans ((ev _).trans f2)) fun y => z ((eval_eq_aeval_int _ _).symm.trans y)))) s₀
  exfalso
  generalize hL : is_alg_closed_of K (Set.range (Sum.elim (fun o => b' (.inl o)) fun x : Fin j × Fin v => b' (.inr (x.1, I x.2)))) = L
  have false_paired_element_from_galois : IsAlgClosed L := hL ▸ inferInstance
  have bL : ∀ o, b' (.inl o) ∈ L := fun o => hL ▸ alg_closure_adjoin_contains_S ⟨.inl o, rfl⟩
  have half_deriv_weierstrass_p_weierstrass_curve_parametrization : ∀ i c, b' (.inr (i, c)) ∈ L := fun i c => by
    refine alg_elem_in_alg_closed_subfield (algebraic_element_from_polynomial_root (is_bounded_degree_poly_eval.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun m => (is_bounded_degree_poly_eval.const (bL (some (c, m)))).mul
      (is_bounded_degree_poly_eval.height_prod_le Finset.univ fun o => power_preserves_polynomial_property (is_bounded_degree_poly_eval.projection_2 o) (m o))) (x := fun l => b' (.inr (i, I l)))
      (fun l => hL ▸ alg_closure_adjoin_contains_S ⟨.inr (i, l), rfl⟩) (t := t c) ?_ fun z => (hp i c).2 ?_)
    · have key := h3 _ (derivation_frame_existence.height_sum_le_bounded_arithmetic_instances_3 Finset.univ (fun m : Option (Fin v) → Fin (e + 1) => ((degree_d_poly_rep.projection_2 (Sum.inr (Sum.inl (some (c, m))))).mul
        (degree_d_poly_rep.height_prod_le Finset.univ fun o : Option (Fin v) => (degree_d_poly_rep.pow (f := fun x => o.elim (x (Sum.inr (Sum.inr (i, c))))
          fun l => x (Sum.inr (Sum.inr (i, I l)))) (by cases o <;> exact degree_d_poly_rep.projection_2 _) (m o)).mono
          (Nat.le_of_lt_succ (m o).2))).mono (by simpa using abs_le_one_cases)) (by simpa using c2))
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key (hp i c).1
    · have key := h4 _ (is_bounded_degree_poly_eval.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun m : Option (Fin v) → Fin (e + 1) => (is_bounded_degree_poly_eval.projection_2 (Sum.inr (Sum.inl (some (c, m))))).mul
        (is_bounded_degree_poly_eval.height_prod_le Finset.univ fun o : Option (Fin v) => power_preserves_polynomial_property (f := fun x => o.elim (t c)
          fun l => x (Sum.inr (Sum.inr (i, I l)))) (by cases o; exacts [is_bounded_degree_poly_eval.const (gamma_def c), is_bounded_degree_poly_eval.projection_2 _]) (m o)))
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key z
  have mem : ∀ l, a' l ∈ L := fun l => by
    have key := h3 _ (derivation_frame_existence.sub_2 ((degree_d_poly_rep.projection_2 (Sum.inl (Sum.inr l))).mono (by omega)) (((degree_d_poly_rep.projection_2 (Sum.inr (Sum.inl none))).mul
        (degree_d_poly_rep.height_prod_le Finset.univ fun i => degree_d_poly_rep.projection_2 (Sum.inr (Sum.inr (i, cc l i))))).mono (by simpa using main_result_step_three)) (by omega))
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    rw [sub_eq_zero.1 (key (by rw [← hu]; exact sub_self _))]
    exact mul_mem (bL _) (prod_mem fun i _ => half_deriv_weierstrass_p_weierstrass_curve_parametrization i _)
  rw [← hL] at mem
  have := nat_exp_growth_bound h1 mem
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at this
  omega
end diophantine_approximation_bounds_7.factorization_condition_graded_factorization_step

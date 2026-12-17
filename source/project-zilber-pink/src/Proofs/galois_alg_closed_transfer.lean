import Proofs.maximal_subset_finiteness

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.prime_ideal_covering_property
open MvPolynomial Set matrix_quadratic_form_bounds.algebraic_closure_countability
open matrix_quadratic_form_bounds.F hiding ring_like_structure_on_relation is_irreducible_component_irreducible_component_dimension_3 dim codimension_irreducible_component_dimension_3 is_maximal_irreducible_in irreducible_chain_indices
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open automorphic_forms.complex_factorization (separation_iff_pointwise)

def finite_set_under_growth_bound : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_toric_image_set sp bound_predicate ζ, presentation_data_descent_data_frobenius_lifting X θ 𝒯 → Spec X θ is_toric_image_set sp bound_predicate ζ →
  orbit_height_growth X θ sp bound_predicate → ∀ V, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) V → (∃ c k : ℕ, ∀ S, algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set V S → ∀ d, ∀ x ∈ S, bounded_field_degree ⊥ d (θ x) → ∃ N ≤ c * d ^ k, bound_predicate S N) →
    {S | algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set V S}.Finite
theorem countable_alg_closed : Countable algebraic_closure_Q_in_C ∧ IsAlgClosed algebraic_closure_Q_in_C := ⟨((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype,
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)⟩

section
variable {A κ : Type} [Fintype κ] {X V W S : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {is_toric_image_set : Set A → Prop} {sp : A → Set A}
  {bound_predicate : Set A → ℕ → Prop} {ζ : ℂ} {σ : ℂ ≃+* ℂ} {p q : A} (p2 : lie_adjoint_and_bilinear_forms) (two_pow_le_ack_three : gaussian_sum_period_domain) (m : presentation_data_descent_data_frobenius_lifting X θ 𝒯) (s : Spec X θ is_toric_image_set sp bound_predicate ζ)
include p2 two_pow_le_ack_three m s
theorem gen {K : Subfield ℂ} (k : Countable K ∧ IsAlgClosed K) (h : is_toric_image_set S) : ∃ p ∈ S, unit_avoidance_subset X θ K p = S ∧ sp p = S := by
  obtain ⟨p, u, l⟩ := (p2 _ _ X θ 𝒯 m).1 S K (s.sub S h).1 (countable_coe_iff.1 k.1)
  have x := (separation_iff_pointwise.1 (s.sub S h).1.1).1 u
  have b := ((two_pow_le_ack_three _ _ X θ 𝒯 _ _ _ _ m s).2.1 K k.2 p x).1
  have d : sp p ⊆ S := (s.least p x).2 ⟨h, u⟩
  exact ⟨p, u, (b.trans d).antisymm l, d.antisymm (l.trans b)⟩
theorem ring_hom_common_zero (s2 : bounded_degree_nonvanishing_point) (matrix_left_inverse : subharmonic_constancy) (t : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ p ∈ X, bounded_field_degree (Subfield.closure (t : Set ℂ)) d (θ p) →
    ∃ x ∈ sp p, bounded_field_degree ⊥ (e * d) (θ x) := by
  refine (s2 t).imp fun e he d p x g => ?_
  obtain ⟨c₀, c : θ p c₀ ≠ 0⟩ := Function.ne_iff.1 (m.ne p x)
  obtain ⟨T, t1, t2⟩ := m.Z_F_family p x
  obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := he κ _ c₀ d (map algebraic_closure_Q_in_C.subtype (∏ i ∈ T, MvPolynomial.X i)) (div_self c) (relation_preserves_property_bounded_degree_galois_centralizer g (proportional_ratios c))
    (fun μ => by rw [coeff_map]; exact Subtype.prop _) (by
      simpa [proportional_entries_from, Finset.prod_eq_zero_iff, c] using t2)
  obtain ⟨z, integer_matrix_one, total_scale, rfl⟩ := (((matrix_left_inverse _ _ X θ 𝒯 m).2 c₀).2 _ (le_trans (vanishingIdeal_anti_mono (image_mono fun τ h => ⟨h.1.1, h.2⟩))
    (((p2 _ _ X θ 𝒯 m).2 (s.sub X s.top).2 algebraic_closure_Q_in_C countable_alg_closed.2 p x).2 c₀ c).1.le)).1 y one_le_y_x ⟨T, t1, by simpa using y2⟩
  refine ⟨z, ((two_pow_le_ack_three _ _ X θ 𝒯 _ _ _ _ m s).2.1 algebraic_closure_Q_in_C countable_alg_closed.2 p x).1 ⟨integer_matrix_one.1, ?_⟩, relation_preserves_property_bounded_degree_galois_centralizer h_zero_set_cover (frac_ring_poly_relation_is_symmetric (proportional_ratios total_scale))⟩
  rintro _ ⟨k, P, a, b, rfl⟩ w
  exact integer_matrix_one.2 P (Ideal.subset_span ⟨b, (eval_vanishes_iff_under_equivalence (proportional_ratios c) a).2 w⟩) k a
variable (n1 : height_bound_implications) (tr : lie_algebra_padic_definitions) (proj_second_component : domain_regular_axiom)
include n1 tr proj_second_component
theorem galois_action_preserves_dim (z : σ ζ = ζ) (h : is_toric_image_set S) : is_toric_image_set (g_S_bound (filtered_module_data X θ σ) S) ∧ matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) (g_S_bound (filtered_module_data X θ σ) S) = matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) S := by
  obtain ⟨p, u, e1, e2⟩ := gen p2 two_pow_le_ack_three m s countable_alg_closed h
  obtain ⟨q, c, d⟩ := s.p_adic_main_theorem σ z p ((separation_iff_pointwise.1 (s.sub S h).1.1).1 u)
  obtain ⟨-, -, -, t1, t2⟩ := (tr _ _ _ _ ((two_pow_le_ack_three _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ z).1).2 S (s.sub S h).1.1
  have sum_bounded_by_next_growth : matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) (g_S_bound (filtered_module_data X θ σ) S) = matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) S := congrArg sSup t2
  have w := (s.least q c.2.1).1.1
  refine ⟨(eq_construction n1 (proj_second_component _ _ X θ 𝒯 m).1 (t1 (s.sub S h).1) (s.sub _ w).1 ?_ (by rw [d, e2, sum_bounded_by_next_growth])).symm ▸ w, sum_bounded_by_next_growth⟩
  rintro y ⟨x, a, b⟩
  exact ((two_pow_le_ack_three _ _ X θ 𝒯 _ _ _ _ m s).2.1 algebraic_closure_Q_in_C countable_alg_closed.2 q c.2.1).1 (membership_preserved_under_relation c b (e1.ge a))
theorem galois_transfer {K : Set ℂ} (v : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) V) (z : ζ ∈ K) (k : ∀ y ∈ K, σ y = y) (c : filtered_module_data X θ σ p q)
    (h : algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set V (sp p)) : algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set V (sp q) := by
  have block_extract_lower_right : ∀ {σ : ℂ ≃+* ℂ}, (∀ y ∈ K, σ y = y) → ∀ T ⊆ V, g_S_bound (filtered_module_data X θ σ) T ⊆ V := fun {σ} k T l y ⟨x, a, b⟩ =>
    (((((two_pow_le_ack_three _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ (k ζ z)).2 x y b).2 K k).2 V v).1.1 (l a)
  have k' : ∀ y ∈ K, σ.symm y = y := fun y a => σ.symm_apply_eq.2 (k y a).symm
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := galois_action_preserves_dim p2 two_pow_le_ack_three m s n1 tr proj_second_component (k ζ z) h.1.1
  rw [eq_construction n1 (proj_second_component _ _ X θ 𝒯 m).1 (s.sub _ (s.least q c.2.1).1.1).1 (s.sub _ i_two_ge_one).1
    ((s.least q c.2.1).2 ⟨i_two_ge_one, p, (s.least p c.1).1.2, c⟩)
    (inv_gamma_mul_eq_one.trans (((two_pow_le_ack_three _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ (k ζ z)).2 p q c).1.symm).le]
  refine ⟨⟨i_two_ge_one, block_extract_lower_right k _ h.1.2⟩, fun T t l y a => ?_⟩
  obtain ⟨x, b, -⟩ := s.p_adic_main_theorem _ (k' ζ z) y ((separation_iff_pointwise.1 v).1 (t.2 a))
  refine ⟨x, h.2 ⟨(galois_action_preserves_dim p2 two_pow_le_ack_three m s n1 tr proj_second_component (k' ζ z) t.1).1, block_extract_lower_right k' _ t.2⟩ (fun x' u => ?_) ⟨y, a, b⟩, conj_symm_conj_is_id b⟩
  obtain ⟨y', b', -⟩ := s.p_adic_main_theorem σ (k ζ z) x' ((separation_iff_pointwise.1 v).1 (h.1.2 u))
  exact ⟨y', l ⟨x', u, b'⟩, conj_symm_conj_is_id b'⟩
theorem ad_H_is_diagonalizable (a2 : countable_subfield_galois_property_irreducible_component_dimension_3) (o : orbit_height_growth X θ sp bound_predicate) {E : Subfield ℂ} (ce : Countable E) (z : ζ ∈ E) (v : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ E) V)
    (w : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ E) W) {c k : ℕ} (h : ∀ d, ∀ p ∈ X, algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set V (sp p) → bounded_field_degree E d (θ p) → ∃ N ≤ c * d ^ k, bound_predicate (sp p) N) :
    {S | ∃ p ∈ W, (∀ c₀ c, IsAlgebraic E (proportional_entries_from θ c₀ p c)) ∧ ¬ level_relation X θ sp W p ∧ algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set V (sp p) ∧ S = sp p}.Finite := by
  classical
  obtain ⟨C, hC⟩ := o W (filter_monotone_in_family (image_set_monotone θ (subset_univ _)) w) ((k + 1 + 1 : ℕ) : ℝ)⁻¹ (by positivity)
  obtain ⟨D, hD⟩ := property_C_monotone C c k
  refine ((finite_le_nat (c * D ^ k)).biUnion fun N _ => s.fin N).subset ?_
  rintro _ ⟨p, u, al, excluded_index, max_bound_bounded_arithmetic_instances_3_2, rfl⟩
  have x := (separation_iff_pointwise.1 w).1 u
  obtain ⟨d, σ, e, d1, d2, d3⟩ := (a2 E ce).2.2 κ (θ p) (m.ne p x) al
  choose q hq dq using fun i => s.p_adic_main_theorem (σ i) (e i ζ z) p x
  have t := fun i => ((((two_pow_le_ack_three _ _ X θ 𝒯 _ _ _ _ m s).2.2 _ (e i ζ z)).2 p _ (hq i)).2 E (e i)).2 W w
  have inj : ∀ i j, valid_params_probabilistic_independence_bounds (θ (q i)) (θ (q j)) → i = j := fun i j a =>
    d3 i j (relation_trans_bounded_dependence_structure (relation_trans_bounded_dependence_structure (hq i).2.2 a) (frac_ring_poly_relation_is_symmetric (hq j).2.2))
  have : d ≤ D := hD d (not_lt.1 fun l => by
    obtain ⟨_, a, b⟩ := hC _ (c * d ^ k + 1) (Finset.univ.image q) (Nat.le_add_left 1 _) (Finset.forall_mem_image.2 fun i _ =>
      ⟨(t i).1.1 u, dq i, (h d _ (hq i).2.1 (galois_transfer p2 two_pow_le_ack_three m s n1 tr proj_second_component v z (e i) (hq i) max_bound_bounded_arithmetic_instances_3_2) (relation_preserves_property_bounded_degree_galois_centralizer (d1 i) (hq i).2.2)).imp
        fun N a => ⟨a.1.trans (Nat.le_succ _), a.2⟩⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun j _ a => congrArg q (inj i j a)) (by
        rwa [Finset.card_image_of_injective _ fun i j a => inj i j ⟨1, one_ne_zero, by rw [a, one_smul]⟩, Finset.card_univ,
          Fintype.card_fin])
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 a
    exact excluded_index ((t i).2 b))
  obtain ⟨N, a, b⟩ := h D p x max_bound_bounded_arithmetic_instances_3_2 (d2.imp fun L a => ⟨a.1, a.2.1.trans this, a.2.2⟩)
  exact mem_biUnion a ⟨max_bound_bounded_arithmetic_instances_3_2.1.1, b⟩
end

theorem opaque_conclusion_under_growth_bound (property_N : structural_axioms) (a2 : countable_subfield_galois_property_irreducible_component_dimension_3) (s2 : bounded_degree_nonvanishing_point) (n1 : height_bound_implications) (tr : lie_algebra_padic_definitions) (matrix_left_inverse : subharmonic_constancy) (proj_second_component : domain_regular_axiom) (unit_shift_lemma : base_case_prop) (p2 : lie_adjoint_and_bilinear_forms) (two_pow_le_ack_three : gaussian_sum_period_domain) (hecke_Hv_satisfies_condition : main_quantitative_result) :
    finite_set_under_growth_bound := by
  intro A κ _ X θ 𝒯 is_toric_image_set sp bound_predicate ζ m s o V v ⟨c, k, h⟩
  classical
  have n := (proj_second_component A κ X θ 𝒯 m).1
  have gaussian_sum_period_domain := two_pow_le_ack_three _ _ X θ 𝒯 _ _ _ _ m s
  obtain ⟨r, hr⟩ := ((unit_shift_lemma A κ X θ).1 V v).1
  let E₀ : Subfield ℂ := Subfield.closure ((insert ζ r : Finset ℂ) : Set ℂ)
  have : Countable E₀ := subfield_closure_countable_algebraic_closure_countability_3 _
  let K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield
  have ceil_t_pow : Countable K ∧ IsAlgClosed K := ⟨algebraic_closure_countable_algebraic_closure_countability_3 E₀, algebraic_closure_is_alg_closed_algebraic_closure_countability_3 E₀⟩
  have eval_poly_mv_at : (E₀ : Set ℂ) ⊆ K := fun x a => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, a⟩ : E₀))
  have v0 : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ E₀) V := filter_monotone_in_family (image_set_monotone θ (Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))) hr
  have z0 : ζ ∈ E₀ := Subfield.subset_closure (by simp)
  have lie_adjoint_and_bilinear_forms := (p2 A κ X θ 𝒯 m).2 (s.sub X s.top).2 K ceil_t_pow.2
  choose t ht using (property_N K ceil_t_pow.1).2
  let E : ℕ → Subfield ℂ := fun w => Subfield.closure ((insert ζ r ∪ Finset.univ.image (t w) : Finset ℂ) : Set ℂ)
  have e0 : ∀ w, E₀ ≤ E w := fun w => Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have cartan_element_bracket_action : ∀ w i, t w i ∈ E w := fun w i => Subfield.subset_closure (by simp)
  choose e he using ring_hom_common_zero p2 two_pow_le_ack_three m s s2 matrix_left_inverse
  refine ((finite_Iic (matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) X)).biUnion fun w _ => finite_iUnion fun c₀ : κ => finite_iUnion fun j : Fin w → κ =>
    ad_H_is_diagonalizable p2 two_pow_le_ack_three m s n1 tr proj_second_component a2 o (E := E w) (subfield_closure_countable_algebraic_closure_countability_3 _) (e0 w z0) (filter_monotone_in_family (image_set_monotone θ (e0 w)) v0)
      (lead_from_matrix (filter_monotone_in_family (image_set_monotone θ (e0 w)) v0) c₀ j (cartan_element_bracket_action w)) (c := c * e _ ^ k) (k := k) fun d p x a g =>
        let ⟨y, one_le_y_x, y2⟩ := he _ d p x g
        (h _ a _ y one_le_y_x y2).imp fun N b => ⟨b.1.trans_eq (by rw [mul_pow, mul_assoc]), b.2⟩).subset fun S a => ?_
  obtain ⟨p, u, e1, e2⟩ := gen p2 two_pow_le_ack_three m s ceil_t_pow a.1.1
  have x := (separation_iff_pointwise.1 v).1 (a.1.2 u)
  obtain ⟨c₀, hc : θ p c₀ ≠ 0⟩ := Function.ne_iff.1 (m.ne p x)
  obtain ⟨j, hj⟩ := (((lie_adjoint_and_bilinear_forms p x).2 c₀ hc).2 (matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) S)).1 (by rw [e1])
  obtain ⟨σ, σ1, σ2⟩ := (a2 K ceil_t_pow.1).1 _ (proportional_entries_from θ c₀ p ∘ j) (t _) hj (ht _)
  obtain ⟨q, matrix_conjugate, -⟩ := s.p_adic_main_theorem σ (σ1 ζ (eval_poly_mv_at z0)) p x
  have lq : unit_avoidance_subset X θ K q = S := (((gaussian_sum_period_domain.2.2 σ (σ1 ζ (eval_poly_mv_at z0))).2 p q matrix_conjugate).2 K σ1).1.trans e1
  obtain ⟨-, x', b, index_three, g_inverse_lipschitz⟩ := matrix_conjugate
  have hc' : θ q c₀ ≠ 0 := by rw [g_inverse_lipschitz]; exact mul_ne_zero index_three ((map_ne_zero σ).2 hc)
  have sc_inv_lam_pow_c : proportional_entries_from θ c₀ q ∘ j = t _ := funext fun i => by
    rw [← σ2]
    simp only [proportional_entries_from, g_inverse_lipschitz, map_div₀, Function.comp_apply]
    exact mul_div_mul_left _ _ index_three
  have qs : q ∈ S := lq.le ⟨x', fun _ _ h => h⟩
  have sq : sp q = S := ((s.least q x').2 ⟨a.1.1, qs⟩).antisymm (lq.ge.trans (gaussian_sum_period_domain.2.1 K ceil_t_pow.2 q x').1)
  have al : ∀ c, proportional_entries_from θ c₀ q c ∈ algebraicClosure (E (matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) S)) ℂ := fun c =>
    dependent_element_in_algebraic_closure (t _)
      (fun k b => algebraic_preserved_under_extension_algebraic_closure_countability_3 (e0 _) (mem_algebraicClosure_iff.1 b)) (cartan_element_bracket_action _) (ht _) _ fun i => by
      have := (((lie_adjoint_and_bilinear_forms q x').2 c₀ hc').2 (matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) S + 1)).2 ⟨Fin.cons c j, by rw [Fin.comp_cons, sc_inv_lam_pow_c]; exact i⟩
      rw [lq] at this
      omega
  refine mem_biUnion (x := matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) S) ((n1 _ _ _ n).2.2.2.1 _ _ (a.1.2.trans (separation_iff_pointwise.1 v).1)) (mem_iUnion.2 ⟨c₀,
    mem_iUnion.2 ⟨j, q, ⟨a.1.2 qs, fun i => by rw [← sc_inv_lam_pow_c]; exact (div_mul_cancel₀ _ hc').symm⟩, fun c₁ c => ?_, ?_,
      sq.symm ▸ a, sq.symm⟩⟩)
  · rw [show proportional_entries_from θ c₁ q c = proportional_entries_from θ c₀ q c / proportional_entries_from θ c₀ q c₁ from (div_div_div_cancel_right₀ hc' _ _).symm]
    exact mem_algebraicClosure_iff.1 (div_mem (al c) (al c₁))
  · rw [← sc_inv_lam_pow_c]
    subst lq
    exact hecke_Hv_satisfies_condition A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ m s K ceil_t_pow.1 ceil_t_pow.2 V (filter_monotone_in_family (image_set_monotone θ eval_poly_mv_at) v0) q x' (maximal_subset_satisfies_property n1 n gaussian_sum_period_domain.1 a) c₀ j hc' (sc_inv_lam_pow_c ▸ ht _)
end almost_complex_lattice_automorphic.prime_ideal_covering_property

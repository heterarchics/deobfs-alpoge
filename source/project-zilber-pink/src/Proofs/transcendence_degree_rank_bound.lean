import Proofs.exp_algebraic_monomials

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem bounded_complexity_by_dimension (hR : vanishing_limit_property) {n : ℕ} {κ : Fin n → ℂ} (h : AlgebraicIndependent ℚ κ) :
    rank_in_subset F.algebraic_closure_Q_in_C (fun o : Option (Fin n) => o.elim 1 κ) = n := by
  have y0_in_domain_X : (fun o : Option (Fin n) => o.elim 1 κ) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have f := (hR _ _ F.algebraic_closure_Q_in_C _ _ y0_in_domain_X y0_in_domain_X).1 none one_ne_zero
  refine le_antisymm ?_ ((f n).2 ⟨some, ?_⟩)
  · by_contra hn
    obtain ⟨j, hj⟩ := (f (n + 1)).1 (by omega)
    have i_two_ge_one : Function.Injective j := fun a b e => hj.injective (by simp only [e])
    obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card j).2 ⟨i_two_ge_one, by simp⟩).2 none
    exact hj.transcendental i (by simp only [hi, Option.elim, div_one]; exact isAlgebraic_one)
  · have : AlgebraicIndependent F.algebraic_closure_Q_in_C κ := h.algebraicClosure
    simpa using this

theorem spanning_implies_rank_bound_from_parameters (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) : extension_rank_statement := by
  intro g
  refine chain_threshold_structure.mono (b.base_data_prop g) ?_
  rintro M hM ⟨c, 𝒯, hg⟩ r 𝔲 D n h_sub D' κ hu matrix_right_inverse K w matrix_left_inverse pair_four_eq_neg_2 K_difference_in_span hw
  choose ρ hρ using restrict_to_castAdd_range (r := r) (n := n)
  choose ι division_algebra_bound ι2 using evaluation_map_disjoint_extension (r := r) n
  have tm : ∀ (E : Subfield ℂ), (∀ j, κ j ∈ E) → ∀ (k : ℕ) (o : optional_ordered_pair (r + n)),
      ∏ j, ex ((fin_enum_to_poly_ring o (Fin.natAdd r j) : ℂ) * (w k j * fin_enum_to_poly_ring o (Fin.natAdd r j)) / 2) ∈ E := fun E hE k o =>
    prod_mem fun j _ => by
      rcases binary_valued_entries o (Fin.natAdd r j) with h | h
      · simp [h, ex]
      · simp only [h, Rat.cast_one, one_mul, mul_one, hw]; exact add_mem (hE j) (natCast_mem E k)
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ T ∈ extended_siegel_domain g r, ∀ w : Fin n → ℂ, pair_shift T w ∈ extended_siegel_domain g (r + n) := fun T hT w =>
    (add_symmetric_preserves_properties l (pull_transforms_invariants l (zero_linear_map r n) hT).1 (isSymm_diagonal _)).1
  refine ⟨fun k => ⟨fun i => (ρ i.1, i.2), _, fun i => tm K pair_four_eq_neg_2 k i.1, fun T hT => ⟨max_bound_bounded_arithmetic_instances_3_2 T hT _, fun i =>
    co_extension_product_formula l b.hB1 hT (w k) (hρ i.1) i.2⟩⟩, fun T hT => ?_⟩
  let E : Fin n → neighborhood_structure (r + n) ℚ := fun j => single (Fin.natAdd r j) (Fin.natAdd r j) 1
  have lifted_point_value : ∀ w : Fin n → ℂ, diagonal (Fin.addCases (fun _ => 0) w) = ∑ j, w j • real_cast_bound_at_level (map_to_real_x (E j)) := fun w => by
    ext a a'
    simp only [E, real_cast_bound_at_level, map_to_real_x, Matrix.sum_apply, Matrix.smul_apply, map_apply, single_apply, diagonal_apply, smul_eq_mul]
    induction a using Fin.addCases with
    | left a => simp [(castAdd_ne_natAdd_theta_series_lie_algebra _ _).symm]
    | right a =>
      rw [Finset.sum_eq_single a (fun j _ h => by simp [h]) (by simp)]
      by_cases h : Fin.natAdd r a = a'
      · subst h; simp
      · simp [h]
  have lift_to_zmod_p_pow : Module.finrank ℚ (Submodule.span ℚ (Set.range E)) = n := by
    rw [finrank_span_eq_card, Fintype.card_fin]
    refine Fintype.linearIndependent_iff.2 fun a e i => ?_
    have := congrFun (congrFun e (Fin.natAdd r i)) (Fin.natAdd r i)
    simpa [E, Matrix.sum_apply, single_apply] using this
  have norm_estimate_quadratic_remainder : ∀ S ∈ Submodule.span ℚ (Set.range E), S.IsSymm ∧ zero_linear_map r n * S * (zero_linear_map r n)ᵀ = 0 := fun S hS => by
    refine Submodule.span_induction (p := fun S _ => S.IsSymm ∧ zero_linear_map r n * S * (zero_linear_map r n)ᵀ = 0) ?_ (by simp)
      (fun _ _ _ _ x y => ⟨x.1.add y.1, by rw [Matrix.mul_add, Matrix.add_mul, x.2, y.2, add_zero]⟩)
      (fun a _ _ x => ⟨x.1.smul a, by rw [Matrix.mul_smul, Matrix.smul_mul, x.2, smul_zero]⟩) hS
    rintro _ ⟨j, rfl⟩
    refine ⟨transpose_single _ _ _, ?_⟩
    rw [frobenius_subtractive (embedding_matrix_entry n)]; ext a a'; simp [E, single_apply, (castAdd_ne_natAdd_theta_series_lie_algebra _ _).symm]
  obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := pull_transforms_invariants l (zero_linear_map r n) hT
  have mem_A_zero_iff := (((l.orbit_stabilizer_axioms_2 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1
  refine ⟨fun k' => ⟨?_, ?_⟩, ?_⟩
  · have hX := max_bound_bounded_arithmetic_instances_3_2 T hT (w k')
    obtain ⟨c₀, h₀⟩ := ((b.ps_val_galois g r M c 𝒯 hg).off T hT).2 none
    have y0_in_domain_X : (fun o : Option (Fin n) => o.elim 1 κ) ≠ 0 := fun e => one_ne_zero (congrFun e none)
    have h_kappa_in_gen : ∀ j, κ j ∈ pair_action_identity F.algebraic_closure_Q_in_C (D'.θ (pair_shift T (w k'))) := fun j => by
      let o : optional_ordered_pair (r + n) := some ⟨(Fin.natAdd r j, Fin.natAdd r j), le_rfl⟩
      have v1 : ∀ i, fin_enum_to_poly_ring o (Fin.castAdd n i) = fin_enum_to_poly_ring none i := fun i => by simp [o, fin_enum_to_poly_ring, castAdd_ne_natAdd_theta_series_lie_algebra]
      have := ratio_of_evaluations_in_subfield D' F.algebraic_closure_Q_in_C hX (β := Finsupp.single (o, c₀) 1) (β' := Finsupp.single (none, c₀) 1)
        ⟨by simp, fun S' hS' => by
          obtain ⟨S, -, rfl⟩ := (hu S').1 hS'
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), quadratic_form_A_transpose_S_A (embedding_matrix_entry n), quadratic_form_A_transpose_S_A (embedding_matrix_entry n)]
          simp only [v1]; rfl⟩
      simp only [basis_product, Finsupp.prod_single_index, pow_zero, pow_one] at this
      rw [co_extension_product_formula l b.hB1 hT _ v1, co_extension_product_formula l b.hB1 hT _ (o₁ := none) (fun _ => rfl), mul_div_mul_left _ _ h₀,
        Finset.prod_eq_single j (fun j' _ h => by simp [o, fin_enum_to_poly_ring, h, ex]) (by simp)] at this
      have e1 : fin_enum_to_poly_ring o (Fin.natAdd r j) = 1 := by simp [o, fin_enum_to_poly_ring]
      simp only [e1, Rat.cast_one, one_mul, mul_one, hw] at this
      simp only [fin_enum_to_poly_ring, Option.elim, Rat.cast_zero, zero_mul, zero_div, ex, mul_zero, Complex.exp_zero,
        Finset.prod_const_one, div_one] at this
      simpa using sub_mem this (natCast_mem _ k')
    have monomial_product_foundations : ∀ E : Subfield ℂ, (∀ j, κ j ∈ E) → ∀ o o' : Option (Fin n), (o.elim 1 κ / o'.elim 1 κ : ℂ) ∈ E :=
      fun E hE o o' => div_mem (by cases o; exacts [one_mem E, hE _]) (by cases o'; exacts [one_mem E, hE _])
    generalize hK₀ : pair_action_identity F.algebraic_closure_Q_in_C (fun o : Option (Fin n) => o.elim 1 κ) = K₀
    have kappa_witness : ∀ j, κ j ∈ K₀ := fun j => by
      have := ratio_in_multiplicative_set F.algebraic_closure_Q_in_C (fun o : Option (Fin n) => o.elim 1 κ) none (some j)
      rw [hK₀] at this; simpa using this
    have weight_le_of_val_zero_le : K₀ ≤ K := by
      rw [← hK₀]
      exact sup_le (algebraic_closure_le_intermediate K) (Subfield.closure_le.2 (by rintro _ ⟨o, o', rfl⟩; exact monomial_product_foundations K pair_four_eq_neg_2 _ _))
    have r1 := (k.hRK _ _ F.algebraic_closure_Q_in_C _ _ y0_in_domain_X (D'.spectrum_ncard hX)).2.1
    have r2 := (k.hRK _ _ F.algebraic_closure_Q_in_C _ _ (D'.spectrum_ncard hX) y0_in_domain_X).2.2.1.1 fun o o' => element_of_subfield_is_algebraic (monomial_product_foundations _ h_kappa_in_gen _ _)
    have minimum_exponential_sum_implies_zero_derivative : rank_in_subset K₀ (D.θ T) ≤ rank_in_subset K₀ (D'.θ (pair_shift T (w k'))) := valuation_inequality_under_relation k.hRK (D'.spectrum_ncard hX) (D.spectrum_ncard hT) fun i i' => by
      have := ratio_of_evaluations_in_subfield D' K₀ hX (relation_preserved_under_map_domain (fun x => (ι x.1, x.2)) (fun S' hS' => by
        obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
        exact ⟨S, hS, fun x => by rw [quadratic_form_A_transpose_S_A (embedding_matrix_entry n)]; simp only [division_algebra_bound]⟩) (D.hom i' i))
      have e : ∀ x : coefficient_sum_type g r M, co M (pair_shift T (w k')) (ι x.1, x.2) = co M T x := fun x => by
        rw [co_extension_product_formula l b.hB1 hT _ (division_algebra_bound x.1)]; simp [ι2, ex]
      simp only [map_castSucc, e] at this
      exact element_of_subfield_is_algebraic this
    have fin24_to_fin4_integer_table : rank_in_subset K₀ (D'.θ (pair_shift T (w k'))) ≤ rank_in_subset K₀ (D.θ T) := valuation_inequality_under_relation k.hRK (D.spectrum_ncard hT) (D'.spectrum_ncard hX) fun i i' => by
      have := ratio_of_evaluations_in_subfield D K₀ hT (relation_preserved_under_map_domain (fun x => (ρ x.1, x.2)) (fun S hS =>
        ⟨_, (hu _).2 ⟨S, hS, rfl⟩, fun x => by rw [quadratic_form_A_transpose_S_A (embedding_matrix_entry n)]; simp only [hρ]⟩) (D'.hom i' i))
      have e : co M (pair_shift T (w k')) = fun x => co M T (ρ x.1, x.2) * _ := funext fun x => co_extension_product_formula l b.hB1 hT _ (hρ x.1) x.2
      have gamma_def : ∀ β, basis_product (fun x : coefficient_sum_type g (r + n) M => ∏ j, ex ((fin_enum_to_poly_ring x.1 (Fin.natAdd r j) : ℂ) *
          (w k' j * fin_enum_to_poly_ring x.1 (Fin.natAdd r j)) / 2)) β ∈ pair_action_identity K₀ (D.θ T) := fun β =>
        prod_mem fun x _ => pow_mem ((le_sup_left : _ ≤ pair_action_identity K₀ _) (tm K₀ kappa_witness k' x.1)) _
      simp only [map_castSucc] at this
      refine element_of_subfield_is_algebraic ?_
      change basis_product _ _ / basis_product _ _ ∈ _
      rw [e, monomial_pointwise_product, monomial_pointwise_product, mul_div_mul_comm]
      exact mul_mem this (div_mem (gamma_def _) (gamma_def _))
    have etale_lifting_2 := ((k.hRK _ _ K₀ _ _ (D.spectrum_ncard hT) (D.spectrum_ncard hT)).2.2.2 K weight_le_of_val_zero_le).2 fun t ht =>
      is_algebraic_monotone_subfield (Subfield.closure_le.2 (Set.range_subset_iff.2 kappa_witness)) (K_difference_in_span t ht)
    have invariant_poly_extension : D'.height_of_evaluation (pair_shift T (w k')) = rank_in_subset F.algebraic_closure_Q_in_C (D'.θ (pair_shift T (w k'))) :=
      (((b.transc_rank_props g (r + n) M c 𝒯 hg h_sub D').2.1 F.algebraic_closure_Q_in_C).2.2 _ hX).2.2.1 inferInstance
    rw [bounded_complexity_by_dimension k.hRK matrix_right_inverse, hK₀] at r1
    omega
  · obtain ⟨-, q_bracket_bound, -, -, pm_identity⟩ := (l.rational_pullback_bounds g r (r + n) (zero_linear_map r n)).1 T hT
    obtain ⟨ev_negation_identity, -, four_arg_typed_product⟩ := pm_identity _ (mem_A_zero_iff.top_divides_y0 l)
    have field_extension_rational_function_closure := four_arg_typed_product ⊥ ((property_monotone_finset bot_le).trans le_sup_right) (by simp)
    obtain ⟨-, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := ((l.orbit_stabilizer_axioms_2 g (r + n)).2.2 _ p1).2.2.2.2.2 _ fun S hS => (norm_estimate_quadratic_remainder S hS).1
    obtain ⟨s1, s2⟩ := ((l.orbit_topology g (r + n) _ _ u1).2.2.2.1 _ ev_negation_identity).2.2.2.2 fun A hA => lie_subalgebra_in_normalizer l _ (ev_negation_identity.2.1 A hA)
    have germ_valuation_axioms : good_sequence_properties (pair_well_formed g (Submodule.span ℚ (Set.range E)) ⊔ filter_add_step (zero_linear_map r n) (combined_lie_algebra 𝔲 T)) (pull (zero_linear_map r n) T) :=
      ((l.orbit_stabilizer_axioms_2 g (r + n)).2.2 _ p1).1.up (q_bracket_bound.le.trans ((project_lie_subalgebra_monotone _ le_sup_left).trans le_sup_right)) s1.2.1
    have etale_lifting : good_sequence_properties _ (pair_shift T (w k')) := germ_valuation_axioms.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset le_sup_left _ (by
      rw [triple_product_of_t_minus_one_is_zero]
      refine ⟨_, ?_, rfl⟩
      rw [lifted_point_value]
      exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨E j, Submodule.subset_span ⟨j, rfl⟩, by ext; simp [real_cast_bound_at_level, map_to_real_x]⟩)))
    have m1 := lie_ideal_monotone (sup_le (etale_lifting.point_stabilizer_le_submodule l) (le_trans (fun A hA => by
      obtain ⟨S', hS', rfl⟩ := ((l.seminorm_axioms_2 g (r + n)).2.2.1 h_sub A).1 hA
      obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
      exact LieSubalgebra.subset_lieSpan ⟨0, 0, 0, S, (le_sup_right : _ ≤ combined_lie_algebra 𝔲 T)
        (((l.seminorm_axioms_2 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩), by rw [Matrix.zero_mul]⟩) le_sup_right) :
          combined_lie_algebra h_sub (pair_shift T (w k')) ≤ _) (pair_shift T (w k'))
    have double_poly_map := germ_valuation_axioms.rank_formula_two_times_dim l etale_lifting
    rw [double_submodule_via_product, lift_to_zmod_p_pow] at s2
    exact m1.trans (double_poly_map.le.trans (by omega))
  · obtain ⟨k', hk⟩ := normalized_transfer_map G l p1 D'.symm E (linear_independent_from_algebraic_independent matrix_right_inverse hw) fun k => by rw [← lifted_point_value]; exact isSymm_diagonal _
    rw [← lifted_point_value] at hk
    have hX := max_bound_bounded_arithmetic_instances_3_2 T hT (w k')
    obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three⟩ := add_symmetric_preserves_properties l p1 (isSymm_diagonal (Fin.addCases (fun _ => 0) (w k')))
    have back : pull (zero_linear_map r n)ᵀ (pair_shift T (w k')) = T := by
      have e1 : map_to_real_x (zero_linear_map r n)ᵀ = (map_to_real_x (zero_linear_map r n))ᵀ := rfl
      have e2 : real_cast_bound_at_level (map_to_real_x (zero_linear_map r n))ᵀ = (real_cast_bound_at_level (map_to_real_x (zero_linear_map r n)))ᵀ := rfl
      have g_inverse_lipschitz : (diagonal (Fin.addCases (fun _ => 0) (w k')) : triplet_structure (r + n)).submatrix (Fin.castAdd n) (Fin.castAdd n) = 0 := by
        ext a a'; simp [diagonal_apply]
      rw [pull, pair_shift, c2, abs_le_one_cases, main_result_step_three, p2, two_pow_le_ack_three, pow_four_le_two_pow, e1, e2, transpose_transpose, Matrix.mul_assoc (abs_ev T), A_A_transpose_eq_one (embedding_matrix_entry_alt n),
        Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, A_A_transpose_S_A_A_transpose_eq_S (embedding_matrix_entry_transpose n), frobenius_subtractive (embedding_matrix_entry_transpose n), g_inverse_lipschitz, add_zero]
      exact ((l.orbit_decomposition_axioms_2 g r).1 T hT).1
    obtain ⟨-, q_bracket_bound, -, -, pm_identity⟩ := (l.rational_pullback_bounds g (r + n) r (zero_linear_map r n)ᵀ).1 _ hX
    have four_arg_typed_product := (pm_identity _ ((((l.orbit_stabilizer_axioms_2 g (r + n)).2.2 _ hX).2.2.2.2.2 h_sub D'.symm).1.top_divides_y0 l)).2.2 _ hk fun S hS => (norm_estimate_quadratic_remainder S hS).2
    rw [back] at q_bracket_bound four_arg_typed_product
    have m1 := lie_ideal_monotone (sup_le (q_bracket_bound.le.trans (project_lie_subalgebra_monotone _ le_sup_left)) (fun A hA => by
      obtain ⟨S, hS, rfl⟩ := ((l.seminorm_axioms_2 g r).2.2.1 𝔲 A).1 hA
      exact LieSubalgebra.subset_lieSpan ⟨0, 0, 0, _, (le_sup_right : _ ≤ combined_lie_algebra h_sub _)
        (((l.seminorm_axioms_2 g (r + n)).2.2.1 h_sub _).2 ⟨_, (hu _).2 ⟨S, hS, rfl⟩, rfl⟩), by
          rw [Matrix.zero_mul, transpose_transpose, A_A_transpose_S_A_A_transpose_eq_S (embedding_matrix_entry n)]⟩) :
          combined_lie_algebra 𝔲 T ≤ filter_add_step (zero_linear_map r n)ᵀ (combined_lie_algebra h_sub (pair_shift T (w k')))) T
    rw [lift_to_zmod_p_pow] at four_arg_typed_product
    exact ⟨k', (Nat.add_le_add_right m1 n).trans four_arg_typed_product⟩
end theta_series_lie_algebra

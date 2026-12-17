import Proofs.valuation_order_transfer

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.growth_degree_bounds_2
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation Matrix MvPolynomial tower_exp_and_integral_bounds
attribute [local irreducible] nat_poly_bound_growth_bound_predicates
variable {F : ℕ → ℕ} (g : fast_growing_structure F) {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {R : ℕ}
include g
theorem annihilator_is_zero (fl : matrix_vector_solution_existence F) (ne : h_prime_avoidance_finite_basis F) (h : galois_analytic_division_framework m R) (o : m.integrality_expansion ⊤) : Ab (F (F (F R))) fun _ V => m.integrality_expansion V := fun p a b V c i => by
  classical
  have l : R ≤ F R := bound_A_by_F g 0 R
  have bound_iterated : 65536 ≤ F R := le_trans h.1 l
  have monomial_to_poly : ∀ c, aeval m.z (monomial c (1 : algebraic_closure_Q_in_C)) = m.monomial_two_var c := fun c => by rw [aeval_monomial, map_one, one_mul]; rfl
  obtain ⟨G, g1, g2⟩ : ∃ G : Finset (MvPolynomial m.κ algebraic_closure_Q_in_C), G.card ≤ F (F R) ∧
      ∀ P, P ∈ G ↔ analytic_path_structure (F R) P ∧ (aeval m.z P = 0 ∨ ∃ c ∈ m.χ, monomial c 1 = P) := by
    obtain ⟨f, n⟩ := arithmetical_definability.product_type_countable (σ := m.κ) (arithmetical_definability.root_set_finite_in_char_zero (K := algebraic_closure_Q_in_C) (F R)) (F R)
    exact ⟨f.toFinset.filter _, (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ f).ge.trans (n.trans ((two_pow_q_leq_C ((arithmetical_definability.cardinality_bound_cubically_iterated _).trans
      (Nat.le_add_right _ 2)) ((two_pow_q_leq_C (x := F R) (by omega) (h.2.1.trans (by omega))).trans ((R_le_iterated_F 2 _).trans (Nat.le_add_right _ 2)))).trans
        ((iterated_map_bound_bounded_k (k := 4) bound_iterated).trans (bound_A_by_F g 1 _))))), fun P => Finset.mem_filter.trans (and_congr_left' f.mem_toFinset)⟩
  obtain ⟨N, u, e⟩ := o i
  choose P q using fun c => m.infl_bound_via_A (S := (aeval m.z : _ →ₐ[algebraic_closure_Q_in_C] T.R).range.toSubring) (fun c _ => Subalgebra.algebraMap_mem _ c)
    (fun i => ⟨X i, aeval_X _ i⟩) (u c).2
  replace q : ∀ c, aeval m.z (P c) = u c := q
  obtain ⟨x, hx⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show X i ^ N ∈ Ideal.span (Set.range (Subtype.val : G → _)) by
    rw [← sub_add_cancel (X i ^ N) (∑ c ∈ m.χ, P c * monomial c 1)]
    refine add_mem (((ne T m R h).1.trans_le (Ideal.span_mono (t := .range (Subtype.val : G → _)) fun P k =>
      ⟨⟨P, (g2 P).2 ⟨k.1, .inl k.2⟩⟩, rfl⟩)) (RingHom.mem_ker.2 (by
      simp only [map_sub, map_pow, map_sum, map_mul, aeval_X, q, monomial_to_poly, e, sub_self]))) (sum_mem fun c k => Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨⟨_, (g2 _).2 ⟨⟨(totalDegree_monomial_le _ _).trans (((m.degree_eq_e.2 c k).trans_le h.2.2.1).trans l), fun d => ?_⟩,
          .inr ⟨c, k, rfl⟩⟩⟩, rfl⟩))
    rw [coeff_monomial]
    split_ifs
    exacts [by simpa using alpha_k_is_integer (K := algebraic_closure_Q_in_C) (R := F R) (c := 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega), zero_bounded_tower_exp_and_integral_bounds (by omega)])
  replace hx : ∀ j, ((of fun (_ : Unit) (j : G) => j.1) *ᵥ x) j = X i ^ N := fun _ => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hx
  obtain ⟨y, one_le_y_x, y2⟩ := fl m.κ Unit G _ (of fun _ j => j.1) (bound_iterated.trans (bound_A_by_F g 0 _)) (h.2.1.trans (l.trans (bound_A_by_F g 0 _)))
    ((Fintype.card_coe G).trans_le g1) (fun _ j => mv_poly_height_bound_mono ((g2 _).1 j.2).1 (bound_A_by_F g 0 _)) p a b V c ⊤ le_top x fun j d => ⟨by
      rw [hx, X_pow_eq_monomial, coeff_monomial]; split_ifs; exacts [one_mem _, zero_mem _], trivial⟩
  have : m.z i ^ N ∈ Submodule.span (m.A V ⊤) (m.monomial_two_var '' m.χ) := by
    rw [← aeval_X (R := algebraic_closure_Q_in_C) m.z i, ← map_pow, ← hx (), ← one_le_y_x, mulVec, dotProduct, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_mul, mul_comm]
    refine Submodule.smul_mem _ (⟨aeval m.z (y j), ?_⟩ : m.A V ⊤) (?_ : aeval m.z j.1 ∈ _)
    · rw [aeval_def, eval₂_eq]
      exact sum_mem fun d _ => mul_mem (m.coeq_mem_span (y2 j d).1) (m.aeval_monomial_in_V V d)
    obtain k | ⟨c, k, k'⟩ := ((g2 _).1 j.2).2
    · rw [k]; exact zero_mem _
    · rw [← k', monomial_to_poly]; exact Submodule.subset_span ⟨c, k, rfl⟩
  exact ⟨N, ((Submodule.mem_span_image_finset_iff_exists_fun' _).1 this).imp fun _ => Eq.symm⟩
omit g in
theorem relation_swap_symmetry {α β : Type} [derivation_basis_structure ℂ α] [derivation_basis_structure ℂ β] {S : β × α → Prop} (h : complex_invariance R S) : complex_invariance R fun w : α × β => S w.swap := fun _ a _ a' e =>
  have k : ∀ (a : α × β) (P : MvPolynomial (derivation_basis_structure.ι ℂ (β × α)) ℂ), fast_growing_bounds_algebraic.ev a (rename Sum.swap P) = fast_growing_bounds_algebraic.ev a.swap P := fun a P =>
    (eval_rename _ _ P).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  h () a.swap () a'.swap fun P Q p q => by
    rw [← k a P, ← k a Q, ← k a' P, ← k a' Q]
    exact e _ _ (rank_preserved_under_injective_rename Sum.swap_leftInverse.injective p) (rank_preserved_under_injective_rename Sum.swap_leftInverse.injective q)
theorem log2_color_count (en : main_conclusion_algebraic_characterization F) (product_at_index_definition : evaluation_range_property F) (h : galois_analytic_division_framework m R) {m' : T.main_structure_graded_algebra_evaluation_complex} (h' : galois_analytic_division_framework m' R) {γ : T.G} {ξ : T.X} (j : field_data ξ) (s : quadratic_form_bound_span m R m' γ) :
    quadratic_form_bound_span m' (F (F (F R))) m γ⁻¹ := fun i => by
  have l : R ≤ F R := bound_A_by_F g 0 R
  have w := K.holds_free_lattice_evaluation.main_K_tensor_ranking_instance (m'.κ → ℂ) (m.κ → ℂ) (F R) (le_trans h.1 l) (cardinality_of_function_space.trans_le (h'.2.1.trans l)) (cardinality_of_function_space.trans_le (h.2.1.trans l)) _
    (relation_swap_symmetry (product_at_index_definition T m R h _ _ h'.2.1 s)) () (variable_radius_two m' (γ • ξ)) (variable_radius_two m ξ) ⟨ξ, Prod.ext rfl (funext fun i => evaluation_equivariance γ ξ (m'.z i))⟩
  have proper_subgroup_existence := Set.Finite.pi' fun i => box_sum_over_finite_set m' (T.ρ γ (m.z i)) (γ • ξ)
  replace w := boundedness_monotone_in_radius (w.2 (proper_subgroup_existence.countable.mono (by
    rintro b ⟨x, e⟩ i
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact ⟨γ • x, (funext fun i => (evaluation_equivariance γ x (m'.z i)).symm).trans e, T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action γ (m.z i) x⟩))).1 (bound_A_by_F g 2 (F R))
  refine (en T m' _ (monotone_in_ring_extension h' (l.trans (bound_A_by_F g 0 (F R)))) _).1 (γ • ξ) (fun _ _ e => (T.ρ γ⁻¹).injective (j (by rw [evaluation_equivariance, evaluation_equivariance]; exact e))) ?_
  rw [evaluation_equivariance, inv_smul_smul]
  exact fun _ => w (i, ())
theorem transfer_prop_b (group_span_via_action : almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability.universal_equivalence_and_implication_subgroup_valuation_equivalence) (r1 : closure_under_transitivity F) (fl : matrix_vector_solution_existence F) (ne : h_prime_avoidance_finite_basis F) (en : main_conclusion_algebraic_characterization F) (product_at_index_definition : evaluation_range_property F) : M.universal_equivalence_and_implication_subgroup_valuation_equivalence (iterate_99 F) := fun T m R h => by
  have x : ∀ j, j ≤ 99 → F^[j] R ≤ iterate_99 F R := fun j h => of_lb_and g j h
  refine ⟨fun m' γ h' s => ?_, fun x k p a b V c => membership_char_equivalence.2 ⟨fun i => ?_, ((m.special_mu_set _).1 ⟨x, rfl⟩).1.imp fun _ => .imp_right fun u i w => ?_⟩,
    fun o => algebraic_closedness_monotone (annihilator_is_zero g fl ne h o) (x 3 (by omega))⟩
  rotate_left
  · exact (matrix_group_action_vanishing.valuation_of_integers_is_discrete (z := variable_radius_two m x i) K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality a b c (k (i, ()))).trans_le (by split_ifs <;> simp)
  · exact (map_one _).trans_le ((matrix_group_action_vanishing.valuation_of_integers_is_discrete (z := variable_radius_two m x i) K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality a b c (k (i, ()))).trans (if_neg (u i w))).ge
  have l : R ≤ F R := bound_A_by_F g 0 R
  have choice_q_H_pi_bound : R ≤ F (F R) := l.trans (bound_A_by_F g 0 (F R))
  have n0_times_c0_cubed_bound : F (F (F R)) ≤ iterate_99 F R := x 3 (by omega)
  have c0_prime_bound : F (F R) ≤ iterate_99 F R := x 2 (by omega)
  have bound_iterated : growth_param_conditions (F R) := le_trans h.1 l
  have c := cardinality_of_function_space.trans_le (h.2.1.trans l)
  have c' := cardinality_of_function_space.trans_le (h'.2.1.trans l)
  obtain ⟨-, ⟨ξ, j⟩, -⟩ := ne T m R h
  have scaling_factor_existence : ∀ x, triangular_group_structure ℂ (F R) (variable_radius_two m x) (variable_radius_two m' (γ • x)) := fun x i => by
    have := ((en T m R h _).2 (s i.1)).1 x
    rw [evaluation_equivariance] at this
    exact this ()
  have s' := log2_color_count g en product_at_index_definition h h' j s
  refine ⟨fun i => property_monotone_in_R_weight_approximation_proportionality_4 (s' i) n0_times_c0_cubed_bound, fun f k => property_monotone_in_R_weight_approximation_proportionality_4 ((en T m _ (monotone_in_ring_extension h choice_q_H_pi_bound) _).1 ξ j ?_) n0_times_c0_cubed_bound, fun x k i => denominator_monotone
    (K.holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 _ _ _ bound_iterated c c' (variable_radius_two m x) (variable_radius_two m' (γ • x)) (fun i => denominator_monotone (k i) l) (scaling_factor_existence x) i) ((bound_A_by_F g 1 (F R)).trans c0_prime_bound),
    fun p a b V d => ⟨fun f => ⟨fun k => ?_, fun k => ?_⟩, fun x => ?_⟩⟩
  · rw [evaluation_equivariance]
    exact r1 _ _ _ bound_iterated c c' _ _ _ (scaling_factor_existence ξ) (relation_pair_intro (((en T m' R h' f).2 k).1 (γ • ξ)))
  · rw [← threshold_count γ⁻¹ f, inv_inv]
    exact alg_hom_preserves_ideal_membership (T.ρ γ⁻¹).toAlgHom (fun i => algebraic_closedness_monotone ((en T m R h _).2 (s i)).2.1 (choice_q_H_pi_bound.trans c0_prime_bound) p a b V d) k
  · rw [← inv_inv γ]
    exact alg_hom_preserves_ideal_membership (T.ρ γ⁻¹⁻¹).toAlgHom (fun i => algebraic_closedness_monotone ((en T m' _ (monotone_in_ring_extension h' (choice_q_H_pi_bound.trans (bound_A_by_F g 0 (F (F R))))) _).2 (s' i)).2.1 n0_times_c0_cubed_bound p a b V d) k
  have e : ∀ V x, (m'.triplet_structure V (γ • x) ↔ m.triplet_structure V x) ↔ (domain_conditions m'.χ V (fun i => T.ev x (T.ρ γ⁻¹ (m'.z i))) ↔ domain_conditions m.χ V (variable_radius_two m x)) := fun V x => by
    simp only [evaluation_equivariance, membership_char_equivalence]; rfl
  exact (e V x).2 (algebraic_closedness_monotone (to_onnf_abbrev g product_at_index_definition h _ h'.2.1 s (fun V w => domain_conditions m'.χ V w.2 ↔ domain_conditions m.χ V w.1) (fun _ _ _ _ k u =>
    (k.approx_const _ fun i => .inr (i, ())).symm.trans (u.trans (k.approx_const _ fun i => .inl (i, ())))) (galois_descent_valuation.generic_point_transfer ((group_span_via_action T m m').1 γ)
      fun _ V k x => (e V x).1 (k.2 x))) c0_prime_bound p a b V d x)
end fast_growing_bounds_algebraic.M.growth_degree_bounds_2

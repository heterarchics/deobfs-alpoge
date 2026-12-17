import Proofs.submatrix_restriction
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_iff_map mem_extension_implies_mem commutator_preserves_extension lie_subalgebra_of_predicate ad_real_span_closure normalizer_iff_bracket_in_subalgebra indicator_vec imag_det_def pp good_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem centralizer_join_subset (pair_descent : orbit_topology_axioms) {𝔫 𝔪 : Lie (g + r)} {T : triplet_structure (g + r)} (a : theta_series_lie_algebra.compatible_tau_lie 𝔫 T) (b : theta_series_lie_algebra.compatible_tau_lie 𝔪 T) (c : 𝔪 ≤ 𝔫.normalizer)
    (d : theta_series_lie_algebra.shifted_set 𝔫 T ⊆ theta_series_lie_algebra.shifted_set 𝔪 T) : theta_series_lie_algebra.shifted_set (𝔫 ⊔ 𝔪) T ⊆ theta_series_lie_algebra.shifted_set 𝔪 T := by
  obtain ⟨-, -, -, e, f⟩ := (pair_descent g r 𝔫 T a).2.2.2.1 𝔪 b
  refine ((pair_descent g r _ T (f c).1).2.2.2.1 𝔪 b).2.2.2.1.2 ?_
  have := (f c).2
  have := e.1 d
  rw [inf_eq_right.2 le_sup_right]
  omega

theorem bracket_closure_under_ideal {𝔞 𝔟 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔟) {Y Z : matrix_over g ℂ} (y : Y ∈ theta_series_lie_algebra.cons_bit 𝔞)
    (z : Z ∈ theta_series_lie_algebra.cons_bit 𝔟) : Y * Z - Z * Y ∈ theta_series_lie_algebra.cons_bit 𝔟 :=
  commutator_preserves_extension (U := 𝔞.toSubmodule) (V := 𝔟.toSubmodule) (W := 𝔟.toSubmodule) h Y y Z z
theorem pullback_lie_subalgebra_along_injection {f : Fin g₀ → Fin g} (hf : Function.Injective f) (𝔩 : Lie g) :
    ∃ 𝔠 : Lie g₀, (∀ x, x ∈ 𝔠 ↔ up f x ∈ 𝔩) ∧ ∀ x, x ∈ theta_series_lie_algebra.cons_bit 𝔠 ↔ up f x ∈ theta_series_lie_algebra.cons_bit 𝔩 := by
  obtain ⟨𝔠, hc⟩ : ∃ 𝔠 : Lie g₀, ∀ x, x ∈ 𝔠 ↔ up f x ∈ 𝔩 :=
    ⟨lie_subalgebra_of_predicate (fun x => up f x ∈ 𝔩) (by rw [scale_zero_id]; exact zero_mem _) (fun x y a b => by rw [update_add_decomposition]; exact add_mem a b)
      (fun c x a => by rw [up_smul]; exact 𝔩.smul_mem c a)
      (fun x y a b => by rw [up_sub, ← up_mul_of_injective hf, ← up_mul_of_injective hf]; exact ad_real_span_closure a b), fun _ => Iff.rfl⟩
  exact ⟨𝔠, hc, fun x => by simp only [lie_complex_extension_criterion, hc, map_commutes_with_up]⟩
theorem nilpotent_element_off_diagonal_vanishing {f : Fin g₀ → Fin g} {𝔫 : Lie (g + r)} (nil : nilpotent_triple_condition f 𝔫) {n : matrix_over (g + r) ℂ} (h : n ∈ theta_series_lie_algebra.cons_bit 𝔫) (x y) :
    n (Sum.map (Fin.castAdd r ∘ f) (Fin.castAdd r ∘ f) x) y = 0 ∧ n y (Sum.map (Fin.castAdd r ∘ f) (Fin.castAdd r ∘ f) x) = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨A, a, rfl⟩ := h
    obtain ⟨-, -, b, c⟩ := nil A a
    rw [transpose_vandermonde_submatrix] at b
    rw [vandermonde_mul_submatrix] at c
    exact ⟨Rat.cast_eq_zero.2 (congrFun (congrFun b x) y), Rat.cast_eq_zero.2 (congrFun (congrFun c y) x)⟩
  | zero => exact ⟨rfl, rfl⟩
  | add _ _ _ _ a b => simp [a, b]
  | smul _ _ _ a => simp [a]
theorem disjoint_support_matrix_product_vanishing {R : Type} [CommRing R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, h a ≠ f b) (A : matrix_over g₀ R)
    (x y) : up f A (Sum.map h h x) y = 0 ∧ up f A y (Sum.map h h x) = 0 := by
  have a : (core_morphism_map R h)ᵀ * up f A = 0 := by simp [up, ← Matrix.mul_assoc, vandermonde_transpose_mul_disjoint_eq_zero d]
  have b : up f A * core_morphism_map R h = 0 := by simp [up, Matrix.mul_assoc, vandermonde_transpose_mul_disjoint_eq_zero fun x y => (d y x).symm]
  rw [transpose_vandermonde_submatrix] at a
  rw [vandermonde_mul_submatrix] at b
  exact ⟨congrFun (congrFun a x) y, congrFun (congrFun b y) x⟩
theorem eliminate_unipotent_factors {R : Type} [CommRing R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} {X : matrix_over g R}
    (z : ∀ x y, X (Sum.map f f x) (Sum.map h h y) = 0) : up f 1 * X * up h 1 = 0 := by
  have : (core_morphism_map R f)ᵀ * (X * core_morphism_map R h) = 0 := by rw [vandermonde_mul_submatrix, transpose_vandermonde_submatrix]; exact Matrix.ext z
  rw [up, up, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc _ X, Matrix.mul_assoc (core_morphism_map R f), this,
    Matrix.mul_zero, Matrix.zero_mul]
theorem commutator_with_nilpotent_commutator (E : Ext) {𝔫 : Lie ((g₀ + g₁) + r)} (nil : nilpotent_triple_condition (Fin.castAdd g₁) 𝔫) {W : triplet_structure ((g₀ + g₁) + r)}
    (mem_sup_iff_sub_mul : W ∈ extended_siegel_domain (g₀ + g₁) r) {A : matrix_over (g₀ + r) ℂ} (n : to_onnf_abbrev W - up (ih r (Fin.castAdd g₁)) A ∈ theta_series_lie_algebra.cons_bit 𝔫) :
    cast_to_complex (delta_i W) * up (Fin.natAdd g₀) 1 = up (Fin.natAdd g₀) 1 * cast_to_complex (delta_i W) := by
  obtain ⟨v, S, -, e, -⟩ := decomposition_of_quadratic_form_identity E mem_sup_iff_sub_mul
  have pu : ∀ x y, to_onnf_abbrev W (Sum.map (Fin.castAdd r) (Fin.castAdd r) x) (Sum.map (Fin.castAdd r) (Fin.castAdd r) y) =
      cast_to_complex (delta_i W) x y := fun x y => congrFun (congrFun
    ((congrArg submatrix_top_left_sum_type e).trans ((E.weight_div_mul_left.1 _ r).1 ℂ I 0 0 _ 0 v 0 S 0).2.2.1) x) y
  have d := disjoint_support_matrix_product_vanishing (castAdd_comp_ne_ih (r := r) fun (x : Fin g₁) (y : Fin g₀) => (small_nats_distinct_mod_p y x).symm) A
  have z : ∀ x y, cast_to_complex (delta_i W) (Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁) x) (Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀) y) = 0 ∧
      cast_to_complex (delta_i W) (Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀) y) (Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁) x) = 0 :=
    fun x y => by
      have := nilpotent_element_off_diagonal_vanishing nil n x (Sum.map (Fin.castAdd r ∘ Fin.natAdd g₀) (Fin.castAdd r ∘ Fin.natAdd g₀) y)
      rw [Matrix.sub_apply, Matrix.sub_apply, (d y _).1, (d y _).2, sub_zero, sub_zero, ← Sum.map_map, ← Sum.map_map, pu,
        pu] at this
      exact_mod_cast this
  have one_le_y_x := eliminate_unipotent_factors fun x y => (z x y).1
  have y2 := eliminate_unipotent_factors fun x y => (z y x).2
  have o := eq_sub_of_add_eq (up_one_add_up_one_eq_one (R := ℝ) g₀ g₁)
  rw [o] at one_le_y_x y2
  linear_combination (norm := noncomm_ring) one_le_y_x - y2

theorem prop_ext_implies_main_result_structure_compatibility_and_submodule_decomposition : ext_implies_filtration_pair_compatibility_chain := by
  intro E pair_descent card_bound_2 _ hD g₀ g₁ r T₀ union_finset T₁ T₁' N Y 𝔨 B h_finite_sub B' L 𝔲 t t' a a' hu ins ⟨𝔞, N₀, hN, ad, sz, fib⟩
  have hf := Fin.castAdd_injective g₀ g₁
  have hh := Fin.natAdd_injective g₁ g₀
  have hi := ih_preserves_injective (r := r) hf
  have transfer_integral_closure := E.weight_div_mul_left.2.2.2.2.1
  have max_bound_bounded_arithmetic_instances_3_2 := ((card_bound_2 g₀ r g₀ r).1 union_finset T₀).1.1 ad.1
  have nil := from_disjoint_injective E t.1 hh small_nats_distinct_mod_p
  have base : ∀ X₀ ∈ extended_siegel_domain g₀ r, ∀ X₁ ∈ extended_siegel_domain g₁ r, to_onnf_abbrev (combine_tori X₀ X₁) - up (ih r (Fin.castAdd g₁)) (to_onnf_abbrev X₀) =
      up (ih r (Fin.natAdd g₀)) (to_onnf_abbrev X₁ - I • theta_series_lie_algebra.toC (central_element g₁ r)) := fun X₀ x X₁ y => by
    rw [((hD g₀ g₁ r).1 X₀ x X₁ y).2.2.2.2.1, up_sub, up_smul, ← toC_commutes_with_up, central_element, central_element, up_induction_compat, scale_zero_id, Matrix.mul_zero]
    abel
  have le_add_dup := (mem_complexification_lifted_iff_image (ih_preserves_injective hh)).2 ⟨_, mk_true_residual_in_complexification E t.1 a, base _ max_bound_bounded_arithmetic_instances_3_2.2 _ a.1⟩
  have na' := (mem_complexification_lifted_iff_image (ih_preserves_injective hh)).2 ⟨_, mk_true_residual_in_complexification E t'.1 a', base _ max_bound_bounded_arithmetic_instances_3_2.1 _ a'.1⟩
  have admissible_from_relation := ((hD g₀ g₁ r).1 _ max_bound_bounded_arithmetic_instances_3_2.2 _ a.1).1
  have ma' := ((hD g₀ g₁ r).1 _ max_bound_bounded_arithmetic_instances_3_2.1 _ a'.1).1
  have gb : ∀ {G : ℕ} {X X' : triplet_structure (G + r)}, X ∈ extended_siegel_domain G r → X' ∈ extended_siegel_domain G r →
      combine_integrals X X' ∈ extended_siegel_domain _ _ ∧ to_onnf_abbrev (combine_integrals X X') = map_finset_sum_matrix (to_onnf_abbrev X) (to_onnf_abbrev X') := fun x y =>
    ⟨((card_bound_2 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((card_bound_2 _ r _ r).1 _ _).2.2 (((card_bound_2 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  obtain ⟨𝔮, par, z, int_to_rat_coe⟩ := existence_of_lifted_lie_algebra hf nil (from_disjoint_injective E t'.1 hh small_nats_distinct_mod_p) ad.2.1 (counting_function_monotone_in_k sz (Nat.le_add_left N₀ N))
    (bound_matrix_monotone (nilpotency_preserved_under_embedding (ih_preserves_injective hh) (element_in_submodule E t)) (Nat.le_add_right N N₀))
    (bound_matrix_monotone (nilpotency_preserved_under_embedding (ih_preserves_injective hh) (element_in_submodule E t')) (Nat.le_add_right N N₀))
  refine ⟨𝔮, N + N₀, by push_cast; linarith, ⟨(gb ma' admissible_from_relation).1, par, (gb ma' admissible_from_relation).2 ▸ (int_to_rat_coe _ _).2
    ⟨_, _, (gb max_bound_bounded_arithmetic_instances_3_2.1 max_bound_bounded_arithmetic_instances_3_2.2).2 ▸ ad.2.2, na', le_add_dup⟩⟩, z, fun U ⟨mU, hU⟩ W mem_sup_iff_sub_mul mem_A_j_div_mem_A_j => ?_⟩
  obtain ⟨A', A, hA, n', n⟩ := (int_to_rat_coe _ _).1 ((gb mU mem_sup_iff_sub_mul).2 ▸ mem_A_j_div_mem_A_j.2.2)
  have witt_trunc_lift := property_closed_under_sup hu t.1.2.1
  have h_basis_ext_2 : pair_well_formed g₀ L ≤ pair_well_formed g₀ (𝔲 ⊔ L) := fun _ x =>
    ((isunit_equiv_mod_p E).1 x).elim fun S s => (isunit_equiv_mod_p E).2 ⟨S, Submodule.mem_sup_right s.1, s.2⟩
  obtain ⟨X', mX', rfl, h_bound_75⟩ : ∃ X' ∈ extended_siegel_domain g₀ r, to_onnf_abbrev X' = A' ∧ to_onnf_abbrev X' - to_onnf_abbrev union_finset ∈ theta_series_lie_algebra.cons_bit (pair_well_formed g₀ (𝔲 ⊔ L)) := by
    obtain ⟨S, s, e⟩ := (mem_iff_structure_compatibility_and_submodule_decomposition_3 E).1 hU
    have x : A' - to_onnf_abbrev union_finset ∈ theta_series_lie_algebra.cons_bit (pair_well_formed g₀ (𝔲 ⊔ L)) := by
      have := add_mem ((mem_iff_structure_compatibility_and_submodule_decomposition_3 E (g := g₀)).2 ⟨S, monotone_bounded_integer_lifts_and_rational_submodules le_sup_left s, rfl⟩)
        (orthogonal_antitone h_basis_ext_2 (injective_map_preserves_membership E t'.1 hh small_nats_distinct_mod_p (sub_mem na' n')))
      have e' := congrArg (bounded_of_succ (ih r (Fin.castAdd g₁))) e
      rw [restriction_commutes_with_construction, map_zero, Matrix.mul_zero] at e'
      rw [← e'] at this
      simp only [map_sub, restriction_of_up_is_identity hi] at this
      convert this using 1
      abel
    obtain ⟨S', s', e'⟩ := (mem_iff_structure_compatibility_and_submodule_decomposition_3 E).1 x
    obtain ⟨X', y, w⟩ := exists_shift_adjusting E max_bound_bounded_arithmetic_instances_3_2.1 (symm_from_span_membership witt_trunc_lift s')
    have : to_onnf_abbrev X' = A' := by rw [w, ← e', add_sub_cancel]
    exact ⟨X', y, this, this ▸ x⟩
  obtain ⟨X, extended_sum_with_sigma, rfl⟩ : ∃ X ∈ extended_siegel_domain g₀ r, to_onnf_abbrev X = A := by
    obtain ⟨X₀, x₀, X₁, x₁, rfl⟩ := (hD g₀ g₁ r).2 W mem_sup_iff_sub_mul (commutator_with_nilpotent_commutator E nil mem_sup_iff_sub_mul n)
    obtain ⟨v₁, S₁, s₁, -, e₁⟩ := decomposition_of_quadratic_form_identity E x₁
    obtain ⟨S₂, s₂, e₂⟩ := (mem_iff_structure_compatibility_and_submodule_decomposition_3 E).1 (injective_map_preserves_membership E t.1 hh small_nats_distinct_mod_p n)
    obtain ⟨X, x, w⟩ := exists_shift_adjusting E x₀ (s₁.sub (symm_from_span_membership t.1.2.1 s₂))
    have g_inverse_lipschitz := congrArg (bounded_of_succ (ih r (Fin.castAdd g₁))) (base _ x₀ _ x₁)
    rw [e₁, restriction_disjoint_lifts_vanish small_nats_distinct_mod_p] at g_inverse_lipschitz
    rw [map_sub, restriction_of_up_is_identity hi] at e₂ g_inverse_lipschitz
    refine ⟨X, x, w.trans ?_⟩
    have := tuple_sub (0 : ℂ) 0 0 0 (0 : theta_series_lie_algebra.is_product_function g₀ r ℂ) 0 S₁ S₂ E.weight_div_mul_left.1
    simp only [sub_self] at this
    rw [← this, ← e₂, ← g_inverse_lipschitz]
    abel
  have h_approx_bound_25 := (fib X' ⟨mX', h_bound_75⟩ X extended_sum_with_sigma ⟨(gb mX' extended_sum_with_sigma).1, ad.2.1, (gb mX' extended_sum_with_sigma).2 ▸ hA⟩).2
  obtain ⟨p1, p2, -, -, -, two_pow_le_ack_three⟩ := (transfer_integral_closure g₀ r).2.2 T₀ max_bound_bounded_arithmetic_instances_3_2.2
  obtain ⟨q_bracket_bound, -, pm_identity, ev_negation_identity, -, four_arg_typed_product⟩ := (transfer_integral_closure _ r).2.2 _ admissible_from_relation
  have sum_of_coefficients : ∀ x ∈ pushforward_lie_algebra (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L), is_block_upper_triangular x := fun x y => height_bounds_and_theta_series_approximation.G.iff_decomposition.2 ⟨0, (nil x y).1⟩
  have top_divides_y0 : theta_series_lie_algebra.compatible_tau_lie (pushforward_lie_algebra (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L)) (combine_tori T₀ T₁) := ⟨admissible_from_relation, sum_of_coefficients, fun x y => by
    have := add_mem (bracket_closure_under_ideal (nilpotent_Y_from_commutator hf nil p1.2.1) ((mem_complexification_lifted_iff_image hi).2 ⟨_, p1.2.2, rfl⟩) (complexification_of_lie_element y))
      (bracket_closure_under_ideal (fun _ a _ b => ad_real_span_closure a b) le_add_dup (complexification_of_lie_element y))
    convert this using 1
    noncomm_ring⟩
  have exists_derivative_operator : ∀ S : neighborhood_structure r ℚ, up (ih r (Fin.castAdd g₁)) (submodule_of_sub 0 0 (0 : theta_series_lie_algebra.is_product_function g₀ r ℚ) S) = submodule_of_sub 0 0 0 S := fun S => by
    rw [up_induction_compat, scale_zero_id, Matrix.mul_zero]
  refine centralizer_join_subset pair_descent top_divides_y0 (pm_identity _ (four_arg_typed_product 𝔲 hu).1).1 (sup_le ((ev_negation_identity _ sum_of_coefficients).1 top_divides_y0) fun x y => normalizer_iff_bracket_in_subalgebra.2 ?_)
    (fun x y => ⟨y.1, orthogonal_antitone le_sup_left (ins y).2⟩) ⟨mem_sup_iff_sub_mul, ?_⟩
  · obtain ⟨S, s, rfl⟩ := (isunit_equiv_mod_p E).1 y
    exact nilpotent_Y_from_commutator hf nil (two_pow_le_ack_three 𝔲 hu).2.1.2.1 _ ((mem_lifted_lie_iff_image hi).2 ⟨_, (isunit_equiv_mod_p E).2 ⟨S, s, rfl⟩, (exists_derivative_operator S).symm⟩)
  obtain ⟨𝔠, hc, cc⟩ := pullback_lie_subalgebra_along_injection hi (pushforward_lie_algebra (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ⊔ combined_lie_algebra 𝔲 (combine_tori T₀ T₁))
  have l1 : pushforward_lie_algebra (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ≤ _ ⊔ combined_lie_algebra 𝔲 (combine_tori T₀ T₁) := le_sup_left
  have choice_q_H_pi_bound : combined_lie_algebra 𝔲 (combine_tori T₀ T₁) ≤ pushforward_lie_algebra (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ⊔ _ := le_sup_right
  have m_divisible_by_three : pair_well_formed (g₀ + g₁) 𝔲 ≤ combined_lie_algebra 𝔲 (combine_tori T₀ T₁) := le_sup_right
  have le : combined_lie_algebra (𝔲 ⊔ L) T₀ ≤ 𝔠 := sup_le (p2 _ ((cc _).2 (by
    simpa using sub_mem (orthogonal_antitone choice_q_H_pi_bound (four_arg_typed_product 𝔲 hu).1.2.2) (orthogonal_antitone l1 le_add_dup)))) fun x y => by
    obtain ⟨_, s0, rfl⟩ := (isunit_equiv_mod_p E).1 y
    obtain ⟨S, s, S', s', rfl⟩ := Submodule.mem_sup.1 s0
    have := tuple_add (0 : ℚ) 0 0 0 (0 : theta_series_lie_algebra.is_product_function (g₀ + g₁) r ℚ) 0 S S' E.weight_div_mul_left.1
    simp only [add_zero] at this
    refine (hc _).2 ?_
    rw [exists_derivative_operator, ← this]
    exact add_mem (choice_q_H_pi_bound (m_divisible_by_three ((isunit_equiv_mod_p E).2 ⟨S, s, rfl⟩))) (l1
      ((mem_lifted_lie_iff_image (ih_preserves_injective hh)).2 ⟨_, (mk_false_characterization E t.1).2 ⟨0, zero_mem _, 0, zero_mem _, S', s', rfl⟩, by
        rw [up_induction_compat, scale_zero_id, Matrix.mul_zero]⟩))
  have := add_mem ((cc _).1 (orthogonal_antitone le h_approx_bound_25)) (orthogonal_antitone l1 (sub_mem n le_add_dup))
  convert this using 1
  rw [up_sub]
  abel
end theta_series_lie_algebra.derivation_eval_structure

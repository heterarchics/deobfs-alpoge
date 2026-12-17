import Proofs.iterated_convergence_bound
import Proofs.matrix_filtration_bottom
import Proofs.homogeneous_poly_separation_2

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.galois_root_adjoin
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure MvPolynomial
open matrix_quadratic_form_bounds.F (theta_specialization)
open good_triples_height (valuation_matrix_data approximation_structure_probabilistic_independence_bounds)
open fast_growing_bounds_algebraic (A)

theorem constant_factor_removal {P κ : Type} {Y : Set P} {θ : P → κ → ℂ} {R : ℕ} {𝒢 : Set (MvPolynomial (Fin 0 ⊕ κ) ℤ)} (h : valuation_matrix_data R 𝒢) :
    matrix_quadratic_form_bounds.F.ring_like_structure_on_relation Y (theta_specialization θ) (approximation_structure_probabilistic_independence_bounds Y θ 𝒢 0) := by
  refine ⟨(fun F p => aeval (Sum.elim 0 (θ p)) F) '' 𝒢, Set.forall_mem_image.2 fun F m => ?_,
    Set.ext fun p => and_congr_right' ⟨fun i _ ⟨F, m, e⟩ => (congrFun e p).symm.trans (i F m), fun i F m => i _ ⟨F, m, rfl⟩⟩⟩
  obtain ⟨k, i⟩ := (h F m).2
  rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ κ → ℕ) = 1 from funext (Sum.rec (·.elim0) fun _ => rfl)] at i
  refine ⟨k, _, ((show F.IsHomogeneous k from i).rename_isHomogeneous (f := Sum.elim Fin.elim0 id)).map (algebraMap ℤ ℂ), fun _ => trivial,
    funext fun p => ?_⟩
  rw [eval_map, eval₂_rename, aeval_def]
  exact congrArg (F.eval₂ _ ·) (funext (Sum.rec (·.elim0) fun _ => rfl))
theorem large_hypothesis_monotone_bound_existence (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (t : local_contractibility) (l1 : dimension_and_lattice_properties) (am : existence_of_structure_for_D) (fx : approximation_growth_bounds.symplectic_structure) (p1 : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.poly_q) (nat_poly_bound_growth_bound_predicates : fast_growing_bounds_algebraic.U.matrix_transform_vanishing) (iterated_power_tower_bounded_height_finiteness : product_variety_transfer_property) (lm : good_params_divisible_by_three_diophantine_approximation_bounds_8) (one_point_to_k : product_schmidt_property)
    (period_domain_implies_product_expansion : degree_growth_transfer) (S : zeta_measure_structure) (zp : property_finiteness S) : monotone_bound_existence_diophantine_approximation_bounds_8_2 S := fun g r M B h => by
  obtain ⟨𝒯, monomial_to_poly⟩ := h.mod
  obtain ⟨b₀, d⟩ := exists_dimension_bound fx monomial_to_poly (top a t l1 h)
  have k : ∀ j, ∃ nullstellensatz_hyp derivation_expansion, product_dimension_structure (B.X r) (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M)) (is_toric_image_set M ⊥) (exists_bounded_solution_with_divisibility M ⊥) j ((g + r) ^ 2 + B.E.n) nullstellensatz_hyp derivation_expansion ∧ ∀ R, ∃ c,
      ∀ 𝒢, valuation_matrix_data R 𝒢 → finite_bounded_covering (factorization_condition_graded_factorization_step.pi_type_subset j (B.X r)) (factorization_condition_graded_factorization_step.nat_poly_bound_growth_bound_predicates (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M))) nullstellensatz_hyp c
        (approximation_structure_probabilistic_independence_bounds (factorization_condition_graded_factorization_step.pi_type_subset j (B.X r)) (factorization_condition_graded_factorization_step.nat_poly_bound_growth_bound_predicates (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M))) 𝒢 (0 : Fin 0 → ℂ)) := fun j => by
    obtain ⟨E, e, p, -⟩ := nat_poly_bound_growth_bound_predicates B.D j
    obtain ⟨B', rfl⟩ := am (g * j) E
    obtain ⟨M₀, m0, z⟩ := theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (lm (g * j)) (zp (g * j))
    have m := Nat.mul_pos h.tag_of.1 m0
    have ad_J_is_idempotent_cubed := h.tag_of.2.1.mul_right M₀
    obtain ⟨h', z⟩ := z (M * M₀) m (dvd_mul_left _ _)
    replace h' := h' ad_J_is_idempotent_cubed (r * j) B' _ _ _ ((S.C B'.D).base _ m ad_J_is_idempotent_cubed).1
    obtain ⟨c, h_main_conditions, h_mu_property⟩ := h'.tag_of.2.2.1
    obtain ⟨⟨b_element, product_height⟩, -⟩ := a.b.exists_reduction_family_2 _ (r * j) _ c h_main_conditions h_mu_property
    obtain ⟨𝒟, ε, -, q⟩ := good_triples_height.siegel_parabolic_covering.diagonalization_with_degree_one a.l.orbit_stabilizer_axioms_2 (a.b.ps_val_galois _ _ _ c h_main_conditions h_mu_property) product_height
    have u : theta_specialization (slice_by_index (B := B') 𝒟.θ ((S.C B'.D).θ (M * M₀))) = theta_specialization (slice_by_index (theta_series_lie_algebra.co (M * M₀)) ((S.C B'.D).θ (M * M₀))) :=
      theta_series_lie_algebra.lie_ideal_dimension_bounds.invariant_under_reindexing_lie_ideal_dimension_bounds (ε.prodCongr (.refl _)) (fun x i => congrArg (· * (S.C B'.D).θ (M * M₀) x.2 i.2) (q x.1 i.1)) _
    replace z : matrix_quadratic_form_bounds.F.finite_witness_set (B'.X (r * j)) (theta_specialization (slice_by_index 𝒟.θ ((S.C B'.D).θ (M * M₀)))) (is_toric_image_set (M * M₀) ⊥) := z (r * j) ⊥ 𝒟 ad_J_is_idempotent_cubed B'
    rw [u] at z
    obtain ⟨mod_result, h_exists_13⟩ := h'.mod
    obtain ⟨h_shifted, three_p_pow_j_pos⟩ := factorization_condition_graded_factorization_step.exists_shifted monomial_to_poly j
    obtain ⟨x1, c0_prime_bound⟩ := one_point_to_k g r j B B' e p M _ _ _ _ _ (dvd_mul_right M M₀) h h'
    refine ⟨_, _, x1, fun R => ?_⟩
    choose! ω o using fun 𝒢 (i : valuation_matrix_data R 𝒢) => exists_finite_index (is_toric_image_set := is_special_set_diophantine_approximation_bounds_8 e M) fx three_p_pow_j_pos (((finiteness_from fx h_exists_13 z
      ((iterated_power_tower_bounded_height_finiteness g r j B B' e p M _ _ _ _ _ (dvd_mul_right M M₀) h h').1 _ (constant_factor_removal i))).image (bounded_of_succ e M)).subset fun W w =>
        (c0_prime_bound _ W (constant_factor_removal i) w).imp fun _ v => ⟨v.1, v.2.symm⟩)
    obtain ⟨s, -, v⟩ := theta_series_lie_algebra.lie_ideal_dimension_bounds.box (Fin 0 ⊕ (Fin j → theta_series_lie_algebra.coefficient_sum_type g r M × Fin ((S.C B.D).r M))) R
    obtain ⟨c, l⟩ := (s.finite_toSet.finite_subsets.image ω).bddAbove
    exact ⟨c, fun 𝒢 i => monotone_in_omega (o 𝒢 i) (l ⟨𝒢, fun F m => v F ⟨(p1 _ F R _ (i F m).1).1, fun μ => by
      exact_mod_cast (p1 _ F R _ (i F m).1).2 μ⟩, rfl⟩)⟩
  choose nullstellensatz_hyp derivation_expansion k c k' using k
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ : ∃ b, fast_growing_bounds_algebraic.growth_param_conditions b ∧ Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M × Fin ((S.C B.D).r M)) ≤ b ∧ b₀ ≤ b ∧ (g + r) ^ 2 + B.E.n ≤ b :=
    (((Filter.eventually_ge_atTop 65536).and ((Filter.eventually_ge_atTop _).and ((Filter.eventually_ge_atTop _).and
      (Filter.eventually_ge_atTop _))))).exists
  obtain ⟨C, c1, c2⟩ : ∃ C : ℕ → ℕ, Monotone C ∧ ∀ R j, j ≤ R → c j R ≤ C R := ⟨_, (partialSups fun R => partialSups (c · R) R).monotone,
    fun R j l => (le_partialSups_of_le (c · R) l).trans (le_partialSups (fun R => partialSups (c · R) R) R)⟩
  have am : ∀ k, Monotone (A k) := (ack_mono_right 6).iterate
  have f1 : Monotone fun d => A 3 (C (A 3 (d + b)) + d + b) := fun x z l =>
    am 3 (Nat.add_le_add_right (Nat.add_le_add (c1 (am 3 (Nat.add_le_add_right l b))) l) b)
  refine ⟨_, fun x z l => f1.iterate _ (Nat.add_le_add_right l b), main_convergence_proved fx _ _ _ _ 𝒯 _ b _ monomial_to_poly (top a t l1 h) bound_iterated k_leq_R_bound (good_triples_height.A.parametric_algebraic_dependence.mono d card_le_two_pow_T) f1
    (fun x => (ackermann_level_ordering (by decide) x).trans (am 3 (le_add_self.trans le_self_add))) (period_domain_implies_product_expansion _ _ _ _ 𝒯 _ _ b C monomial_to_poly (filter_at_zero_least_witness a t l1 h) (filter_at_bottom_least_witness a y t l1 h)
      (fun Z ⟨l, x, n, e⟩ => ⟨l, x, (((l1 g r B).2 l x).1 n).1, e⟩) bound_iterated k_leq_R_bound c1 fun R j l => ⟨nullstellensatz_hyp j, derivation_expansion j, ⟨(k j).sub, (k j).finsupp_of_tuple,
        fun Y Z p i_two_ge_one inv_gamma_mul_eq_one T iterate_three_eq_compose iterate_four_eq_compose => ((k j).up Y Z p i_two_ge_one inv_gamma_mul_eq_one T iterate_three_eq_compose iterate_four_eq_compose).imp fun _ v => ⟨v.1, v.2.trans (add_le_add (Nat.cast_le.2 block_matrix_assembly) le_rfl)⟩,
          (k j).low⟩, fun 𝒢 i => monotone_in_omega (k' j R 𝒢 i) (c2 R j l)⟩)⟩
end diophantine_approximation_bounds_7.galois_root_adjoin

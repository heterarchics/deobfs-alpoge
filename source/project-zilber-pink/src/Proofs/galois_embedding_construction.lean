import Proofs.ackermann_growth_bound_2
import Proofs.cluster_set_specialization
import Proofs.approximation_degree_bounds

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.P
open matrix_quadratic_form_bounds theta_series_lie_algebra MvPolynomial good_triples_height good_triples_height.P automorphic_transfer_framework automorphic_transfer_framework.diophantine_approximation_structure_automorphic_transfer_framework
open approximation_growth_bounds (growth_param_conditions E Le)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht scaling_factor_existence quotient_ker_one_minus_sigma_mod_range)
open fast_growing_bounds_algebraic (fast_growing_structure iterate_99 one_le_pow_2 vanishing_ideal_cone_geometry)
attribute [local irreducible] approximation_growth_bounds.E
variable {R : ℕ}

structure full_setup_structure (R : ℕ) where
  (S S' : diophantine_approximation_structure_automorphic_transfer_framework)
  respects_quadratic_scaling : S.projection_pair_data S'
  p : S.A
  q : S'.A
  (m m' : ℕ)
  𝒢 : Set (MvPolynomial (Fin m ⊕ S.κ) ℤ)
  a : Fin m' → ℂ
  e₁ : Fin m → Fin m'
  e₃ : Fin m'
  i : S.κ
  i' : S'.κ
  G : composite_prop_bundle
  k : transcendence_rank_axioms_bundle
  pos : 1 ≤ R
  pr : e7_structure respects_quadratic_scaling (a e₃) R
  h𝒢 : valuation_matrix_data R 𝒢
  of_symm_c : respects_quadratic_scaling.R p q
  full : S'.sd q + respects_quadratic_scaling.lam ≤ S.sd p
  alg : ∀ i, a i ∈ F.algebraic_closure_Q_in_C
  mem : p ∈ approximation_structure_probabilistic_independence_bounds S.X S.θ 𝒢 (a ∘ e₁)
  excluded_index : ¬ F.level_relation S.X S.θ S.sp (approximation_structure_probabilistic_independence_bounds S.X S.θ 𝒢 (a ∘ e₁)) p
  ne : S.θ p i ≠ 0 ∧ S'.θ q i' ≠ 0

namespace full_setup_structure
variable (s : full_setup_structure R)
def y : s.S.κ → ℂ := F.proportional_entries_from s.S.θ s.i s.p
def y' : s.S'.κ → ℂ := F.proportional_entries_from s.S'.θ s.i' s.q

theorem index_type_constructor {T T'} (h : s.respects_quadratic_scaling.R T T') (v : T ∈ approximation_structure_probabilistic_independence_bounds s.S.X s.S.θ s.𝒢 (s.a ∘ s.e₁)) (lo : s.p ∈ s.S.cluster_set_def F.algebraic_closure_Q_in_C T)
    (sd : s.S'.sd T' ≤ s.S'.sd s.q + s.S'.height_of_evaluation T') : s.S.height_of_evaluation T = 0 ∧ s.S'.height_of_evaluation T' = 0 := by
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, -⟩ := s.respects_quadratic_scaling.mem _ _ h
  have r1 : s.S'.height_of_evaluation T' ≤ s.S.height_of_evaluation T := valuation_inequality_under_relation s.k.hRK (s.S.model.ne _ a1) (s.S'.model.ne _ a2) a3
  have e : s.S.good_dim (s.S.cluster_set_def F.algebraic_closure_Q_in_C T) = s.S.height_of_evaluation T := specialization_measure_eq_theta_val s.G s.k a1
  suffices z : s.S.height_of_evaluation T = 0 from ⟨z, by omega⟩
  by_contra z
  refine s.excluded_index ⟨_, theta_in_specialization_locus s.G a1, lo, trunc_sub_x ((good_set_preservation _ s.S.θ s.h𝒢 le_rfl (a := s.a ∘ s.e₁) fun i => s.alg _).root_map_closed_map subset_rfl) v,
    e.ge.trans' (Nat.one_le_iff_ne_zero.2 z), fun τ hτ => (sd_and_monotone_specialization s.G s.k a1 hτ).1.trans ?_⟩
  have := s.full
  show _ ≤ s.S.sd s.p + s.S.good_dim (s.S.cluster_set_def F.algebraic_closure_Q_in_C T)
  omega

theorem gen {σ : Type} [Fintype σ] {S : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : bounded_prime_ideal R S I) (ia : Fin s.m' → σ) (alg_independent_y : s.S.κ → σ)
    (h_approx_bounded : s.S'.κ → σ) (ha : S ∘ ia = s.a) (hy : S ∘ alg_independent_y = s.y) (hy' : S ∘ h_approx_bounded = s.y') (ring_hom_agreement_on_vanishing_elements : ∀ i, X (ia i) - C (s.a i) ∈ I) :
    ∃ (ξ : σ → ℂ) (T : _) (T' : _), (∀ P ∈ I, eval ξ P = 0) ∧ (∀ P, Over F.algebraic_closure_Q_in_C P → eval ξ P = 0 → P ∈ I) ∧ s.respects_quadratic_scaling.R T T' ∧
      T ∈ approximation_structure_probabilistic_independence_bounds s.S.X s.S.θ s.𝒢 (s.a ∘ s.e₁) ∧ s.p ∈ s.S.cluster_set_def F.algebraic_closure_Q_in_C T ∧ valid_params_probabilistic_independence_bounds (s.S.θ T) (ξ ∘ alg_independent_y) ∧ valid_params_probabilistic_independence_bounds (s.S'.θ T') (ξ ∘ h_approx_bounded) ∧
      ξ (alg_independent_y s.i) = 1 ∧ ξ (h_approx_bounded s.i') = 1 := by
  obtain ⟨ξ, z, combined_gauge_map⟩ := s.G.f.nullstellensatz_field σ I F.algebraic_closure_Q_in_C hI.1 alg_closure_countable
  replace z : ∀ P ∈ I, eval ξ P = 0 := fun P h => (mem_zeroLocus_iff.1 z P h :)
  have rel : ∀ f : MvPolynomial σ ℤ, linear_recurrence_and_polynomial_bounds.integer_matrix_properties f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0 := fun f a b =>
    (eval_map_eq_aeval_lie_module_parameters ξ f).symm.trans (z _ (hI.2.2 f a b))
  have ne : ∀ i, S i ≠ 0 → ξ i ≠ 0 := fun i h k =>
    h ((eval_X i).symm.trans (hI.2.1 _ (combined_gauge_map _ (over_X _ i) ((eval_X i).trans k))))
  have idempotent_commutes_with_a : ξ ∘ ia = s.a := funext fun i => by simpa [sub_eq_zero] using z _ (ring_hom_agreement_on_vanishing_elements i)
  have four_arg_typed_product : valid_params_probabilistic_independence_bounds (s.S.θ s.p) (S ∘ alg_independent_y) := by rw [hy]; exact theta_ratio_equality s.ne.1
  have ev : ∀ (t : σ → ℂ) (f : MvPolynomial (Unit ⊕ s.S.κ ⊕ s.S'.κ) ℤ), aeval t (rename (Sum.elim (fun _ => ia s.e₃) (Sum.elim alg_independent_y h_approx_bounded)) f) =
      aeval (Sum.elim (fun _ => (t ∘ ia) s.e₃) (Sum.elim (t ∘ alg_independent_y) (t ∘ h_approx_bounded))) f := fun t f => by
    rw [aeval_rename, Sum.comp_elim, Sum.comp_elim]; rfl
  obtain ⟨T, T', r, q_bracket_bound, pm_identity⟩ := s.pr _ _ (S ∘ alg_independent_y) (S ∘ h_approx_bounded) (ξ ∘ alg_independent_y) (ξ ∘ h_approx_bounded) s.of_symm_c four_arg_typed_product (by rw [hy']; exact theta_ratio_equality s.ne.2)
    (fun f a b => by rw [← idempotent_commutes_with_a, ← ev]; exact rel _ (rename_preserves_coeff_bound a _) (by rwa [ev, ha])) (fun _ => ne _) fun _ => ne _
  have one : ∀ j, S j = 1 → 1 ≤ R → ξ j = 1 := fun j e l => by
    simpa [sub_eq_zero] using rel (X j - monomial 0 1) (((linear_recurrence_and_polynomial_bounds.integer_matrix_properties.X j).sub_2 ((monomial_integral_element_bounds 0).mono (by simp) le_rfl)).mono l (by
      have := le_self_pow₀ (one_le_two (α := ℝ)) (show R ≠ 0 by omega)
      linarith)) (by simp [e])
  refine ⟨ξ, T, T', z, combined_gauge_map, r, ⟨(s.respects_quadratic_scaling.mem _ _ r).1, fun P hP => ?_⟩, ⟨s.mem.1, ?_⟩, q_bracket_bound, pm_identity,
    one _ ((congrFun hy _).trans (div_self s.ne.1)) s.pos, one _ ((congrFun hy' _).trans (div_self s.ne.2)) s.pos⟩
  · obtain ⟨embed_to_r_vector, k, hk⟩ := s.h𝒢 P hP
    have ev : ∀ t : σ → ℂ, aeval t (rename (Sum.elim (ia ∘ s.e₁) alg_independent_y) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₁) (t ∘ alg_independent_y)) P := fun t => by
      rw [aeval_rename, Sum.comp_elim]
      rfl
    rw [← vanishing_independent_of_kappa_vars _ hk q_bracket_bound, ← idempotent_commutes_with_a, ← ev]
    refine rel _ (rename_preserves_coeff_bound embed_to_r_vector _) ?_
    rw [ev, ha, vanishing_independent_of_kappa_vars _ hk four_arg_typed_product]
    exact s.mem.2 P hP
  · rintro _ ⟨k, P, hk, o, rfl⟩ h
    have := hI.2.1 _ (combined_gauge_map _ (over_rename_preserves o alg_independent_y) (by rw [eval_rename, homogeneous_eval_vanishing_equiv_lie_module_parameters hk q_bracket_bound]; exact h))
    rwa [eval_rename, homogeneous_eval_vanishing_equiv_lie_module_parameters hk four_arg_typed_product] at this

theorem countable_alg_closed {κ : Type} {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) {i : κ} (e : y i = 1) (k : ∀ c j, x j / x c ∈ F.algebraic_closure_Q_in_C) (j : κ) : y j ∈ F.algebraic_closure_Q_in_C := by
  have := congrFun (conj_implies_same_norm h) (j, i)
  rw [← div_one (y j), ← e]
  exact this.symm.subst (motive := (· ∈ F.algebraic_closure_Q_in_C)) (k i j)

theorem y_generator_in_ideal {I} (hI : bounded_prime_ideal R (Sum.elim (Sum.elim s.a s.y') s.y) I) (ring_hom_agreement_on_vanishing_elements : ∀ i, X (.inl i) - C (Sum.elim s.a s.y' i) ∈ I) (j : s.S.κ) :
    X (.inr j) - C (s.y j) ∈ I := by
  obtain ⟨ξ, T, T', z, combined_gauge_map, a1, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, iterated_ackermann_bound_galois_descent_iterated_bounds, o, -⟩ := s.gen hI (fun i => .inl (.inl i)) .inr (fun i => .inl (.inr i))
    rfl rfl rfl fun i => ring_hom_agreement_on_vanishing_elements (.inl i)
  obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := s.respects_quadratic_scaling.mem _ _ a1
  rw [show (ξ ∘ fun i => .inl (.inr i)) = s.y' from funext fun i => by simpa [sub_eq_zero] using z _ (ring_hom_agreement_on_vanishing_elements (.inr i))] at iterated_ackermann_bound_galois_descent_iterated_bounds
  have k := (s.index_type_constructor a1 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A (le_add_right (sd_and_monotone_specialization s.G s.k (s.respects_quadratic_scaling.mem _ _ s.of_symm_c).2.1 ⟨k_leq_R_bound, by
    rintro _ ⟨k, P, hk, -, rfl⟩ h
    exact (homogeneous_eval_vanishing_equiv_lie_module_parameters hk iterated_ackermann_bound_galois_descent_iterated_bounds).1 ((homogeneous_eval_vanishing_equiv_lie_module_parameters hk (theta_ratio_equality s.ne.2)).2 h)⟩).1)).1
  exact good_triples_height.P.full_setup_structure.linear_form_in_ideal hI combined_gauge_map (j := .inr j) (countable_alg_closed iterate_ack_four_le_ack_six o ((valuation_zero_iff_ratios_in_subfield s.k.hRK (s.S.model.ne _ bound_iterated)).1 k) j)

theorem ideal_membership_inr_alt (def_delta_applied_term : ∀ j, s.y j ∈ F.algebraic_closure_Q_in_C) {I} (hI : bounded_prime_ideal R (Sum.elim (Sum.elim s.a s.y) s.y') I)
    (ring_hom_agreement_on_vanishing_elements : ∀ i, X (.inl i) - C (Sum.elim s.a s.y i) ∈ I) (j : s.S'.κ) : X (.inr j) - C (s.y' j) ∈ I := by
  obtain ⟨ξ, T, T', z, combined_gauge_map, a1, -, -, iterate_ack_four_le_ack_six, iterated_ackermann_bound_galois_descent_iterated_bounds, -, o⟩ := s.gen hI (fun i => .inl (.inl i)) (fun i => .inl (.inr i)) .inr
    rfl rfl rfl fun i => ring_hom_agreement_on_vanishing_elements (.inl i)
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, -⟩ := s.respects_quadratic_scaling.mem _ _ a1
  rw [show (ξ ∘ fun i => .inl (.inr i)) = s.y from funext fun i => by simpa [sub_eq_zero] using z _ (ring_hom_agreement_on_vanishing_elements (.inr i))] at iterate_ack_four_le_ack_six
  have k := valuation_inequality_under_relation s.k.hRK (s.S.model.ne _ bound_iterated) (s.S'.model.ne _ k_leq_R_bound) card_le_two_pow_T
  rw [(valuation_zero_iff_ratios_in_subfield s.k.hRK (s.S.model.ne _ bound_iterated)).2 fun c i => (congrFun (conj_implies_same_norm iterate_ack_four_le_ack_six) (i, c)).subst
    (motive := (· ∈ F.algebraic_closure_Q_in_C)) (div_mem (def_delta_applied_term i) (def_delta_applied_term c)), Nat.le_zero, valuation_zero_iff_ratios_in_subfield s.k.hRK (s.S'.model.ne _ k_leq_R_bound)] at k
  exact good_triples_height.P.full_setup_structure.linear_form_in_ideal hI combined_gauge_map (j := .inr j) (countable_alg_closed iterated_ackermann_bound_galois_descent_iterated_bounds o k j)

def lift_polynomial_set (R' : ℕ) : Set (MvPolynomial (Fin s.m' ⊕ s.S'.κ) ℤ) := {P | (linear_recurrence_and_polynomial_bounds.integer_matrix_properties P R' (2 ^ R') ∧
  ∃ k : ℕ, P.IsWeightedHomogeneous (wt _ _) k) ∧ aeval (Sum.elim s.a (s.S'.θ s.q)) P = 0}

theorem lift (h_mu_property : ideal_extension_sum) (hR : growth_param_conditions R) (c1 : Fintype.card (Fin s.m' ⊕ s.S'.κ) ≤ R) (c2 : Fintype.card s.S.κ ≤ R) :
    ¬ F.level_relation s.S'.X s.S'.θ s.S'.sp (approximation_structure_probabilistic_independence_bounds s.S'.X s.S'.θ (s.lift_polynomial_set (E 3 R)) s.a) s.q := by
  rintro ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen, h_val_eq_max⟩
  obtain ⟨pr, hz, -⟩ := ((s.G.f.clifford_identities _ _ _ s.S'.θ s.S'.𝒯 s.S'.model).2 s.i').1 W w_of_EE_identity ⟨_, w_of_WEx_identity, s.ne.2⟩
  have admissible_from_relation : ∀ P, P ∈ F.affine_substitution s.S'.θ s.i' W ↔ ∀ τ ∈ W, s.S'.θ τ s.i' ≠ 0 → eval (F.proportional_entries_from s.S'.θ s.i' τ) P = 0 := fun P =>
    ⟨fun h τ a b => (mem_vanishingIdeal_iff.1 h _ ⟨τ, ⟨a, b⟩, rfl⟩ :),
      fun h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, ⟨a, b⟩, rfl⟩; exact h τ a b)⟩
  obtain ⟨I, hI, bounded_of_succ⟩ := h_mu_property _ _ R hR c1 c2 (Sum.elim s.a s.y') s.y
    ((F.affine_substitution s.S'.θ s.i' W).comap (e2_matrix_product s.a)) ⟨Ideal.comap_isPrime _ _, fun P h =>
      (eval_substitute_mu_vars _ _ P).symm.trans ((admissible_from_relation _).1 (Ideal.mem_comap.1 h) _ w_of_WEx_identity s.ne.2),
      fun f a b => Ideal.mem_comap.2 <| (admissible_from_relation _).2 fun τ t1 t2 => by
        obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := exists_weighted_homogeneous_approximant linear_recurrence_and_polynomial_bounds.form_preservation_diophantine.p_ne_two_jet_integral_uniqueness a s.i'
        have cyclic_shift_option : Le 0 (E 2 R) (E 2 R) := Le.le_of_le_R le_rfl
        rw [eval_substitute_mu_vars, eval_map_eq_aeval_lie_module_parameters, ← two_pow_le_ack_three _ _ (div_self t2), vanishing_independent_of_kappa_vars _ p2 (theta_ratio_equality t2)]
        refine (W_cubed_zero t1).2 P ⟨⟨p1.mono (approximation_growth_bounds.approximate_function hR (cyclic_shift_option.add cyclic_shift_option).mono) ?_, _, p2⟩, ?_⟩
        · refine (Nat.cast_le.2 (le_trans (approximation_growth_bounds.approximate_function (k := 2) hR (Le.mono (j := 5) ?_))
            Nat.lt_two_pow_self.le)).trans_eq (by push_cast; rfl)
          exact Le.mul (Le.add (Le.le_of_le_R le_rfl) Le.rational_num_bound) (Le.mul (Le.pow (cyclic_shift_option.add Le.rational_num_bound) (Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 2 c1)))
            (Le.pow Le.rational_num_bound (Le.le_of_le_R le_rfl)))
        · rw [← vanishing_independent_of_kappa_vars _ p2 (theta_ratio_equality s.ne.2), two_pow_le_ack_three _ _ (div_self s.ne.2)]
          exact b⟩
  obtain ⟨ξ, T, T', z, combined_gauge_map, a1, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, -, iterated_ackermann_bound_galois_descent_iterated_bounds, -⟩ := s.gen hI (fun i => .inl (.inl i)) .inr (fun i => .inl (.inr i))
    rfl rfl rfl fun i => by
      have := (bounded_of_succ (X (.inl i) - C (s.a i))).2 (by simp [Ideal.mem_comap, e2_matrix_product])
      rwa [map_sub, rename_X, rename_C] at this
  have a2 := (s.respects_quadratic_scaling.mem _ _ a1).2.1
  have up : ∀ Q, rename (fun i => Sum.inl (Sum.inr i)) Q ∈ I ↔ Q ∈ F.affine_substitution s.S'.θ s.i' W := fun Q => by
    have := bounded_of_succ (rename Sum.inr Q)
    rw [rename_rename, Ideal.mem_comap, e2_matrix_product, bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] at this
    exact this
  have m1 : T' ∈ W := hz.subset ⟨a2, fun Q hQ k hk => (homogeneous_eval_vanishing_equiv_lie_module_parameters hk iterated_ackermann_bound_galois_descent_iterated_bounds).1 (by rw [← eval_rename]; exact z _ ((up Q).2 hQ))⟩
  have double_poly_map : s.S'.good_dim W ≤ s.S'.height_of_evaluation T' := (mono (W' := s.S'.cluster_set_def F.algebraic_closure_Q_in_C T') s.G fun τ t => ⟨(hz.superset t).1, by
    rintro _ ⟨k, Q, hk, o, rfl⟩ h
    exact (hz.superset t).2 Q ((up Q).1 (combined_gauge_map _ (over_rename_preserves o _) (by
      rw [eval_rename]; exact (homogeneous_eval_vanishing_equiv_lie_module_parameters hk iterated_ackermann_bound_galois_descent_iterated_bounds).2 h))) k hk⟩).trans (specialization_measure_eq_theta_val (K := F.algebraic_closure_Q_in_C) s.G s.k a2).le
  have := (s.index_type_constructor a1 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A ((h_val_eq_max T' m1).trans (Nat.add_le_add_left double_poly_map _))).2
  exact absurd (W_Ex_zero_if_EE_eigen.trans double_poly_map) (by omega)
end full_setup_structure

theorem compose_single (G : composite_prop_bundle) (S : diophantine_approximation_structure_automorphic_transfer_framework) {μ : ℕ} {𝒢 : Set (MvPolynomial (Fin μ ⊕ S.κ) ℤ)} (h : valuation_matrix_data R 𝒢) {a : Fin μ → ℂ} {σ : ℂ ≃+* ℂ}
    (s1 : ∀ i, σ (a i) = a i) (s2 : σ S.ζ = S.ζ) {p p'} (c : F.filtered_module_data S.X S.θ σ p p') (m : p ∈ approximation_structure_probabilistic_independence_bounds S.X S.θ 𝒢 a)
    (excluded_index : ¬ F.level_relation S.X S.θ S.sp (approximation_structure_probabilistic_independence_bounds S.X S.θ 𝒢 a) p) : S.sd p' = S.sd p ∧ p' ∈ approximation_structure_probabilistic_independence_bounds S.X S.θ 𝒢 a ∧
      ¬ F.level_relation S.X S.θ S.sp (approximation_structure_probabilistic_independence_bounds S.X S.θ 𝒢 a) p' ∧ scaling_factor_existence (S.θ p') = fun i => σ (scaling_factor_existence (S.θ p) i) := by
  obtain ⟨delta_x_expansion_sum, delta_eq_difference⟩ := ((G.f.gaussian_sum_period_domain_2 _ _ _ S.θ S.𝒯 _ _ _ _ S.model S.spec).2.2 σ s2).2 p p' c
  obtain ⟨h_main_implication, commutator_prop_imp⟩ := (delta_eq_difference ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
    ((good_set_preservation _ _ h le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s1).root_map_closed_map subset_rfl)
  exact ⟨delta_x_expansion_sum, h_main_implication.1 m, fun k => excluded_index (commutator_prop_imp k), (conj_implies_same_norm c.2.2).trans (funext fun i => (map_div₀ σ _ _).symm)⟩

theorem scaled_y0 (G₀ : composite_prop_bundle) (k₀ : transcendence_rank_axioms_bundle) (h0 : quotient_ker_one_minus_sigma_mod_range) (h_mu_property : ideal_extension_sum) (iso : def_conjecture_hypothesis_coercions_4) (projected_sym_set : main_conjunction_property_diophantine_approximation_bounds_8) : embedding_existence_property := by
  rintro Φ S R g tower_one_lower_bound cn ⟨J, S', respects_quadratic_scaling, G, n, z, st, left_kernel_of_one_minus_eps⟩ μ hμ 𝒢 h𝒢 a d t t' p hp ar local_trivialization excluded_index
  obtain ⟨-, ha, t0⟩ := bounded_pred_decompose h0 ar
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have span_of_pair : (2 : ℝ) ≤ d + t + 2 := by linarith
  have cl : ∀ s j b p p', R < n j + s → z j ≤ b → R ≤ b → G j p p' → p ∈ approximation_structure_probabilistic_independence_bounds S.X S.θ 𝒢 a → cyclic_vector_property_cartan_subalgebra_spectral (Sum.elim a (scaling_factor_existence (S.θ p))) d →
      ¬ F.level_relation S.X S.θ S.sp (approximation_structure_probabilistic_independence_bounds S.X S.θ 𝒢 a) p → height_bound_condition_valuation_equivalence_asymptotics (scaling_factor_existence (S.θ p)) ((d + t + 2) ^ Φ^[s * 7] b) := fun s => by
    induction s with
    | zero => exact fun j _ _ _ h => absurd (left_kernel_of_one_minus_eps j).1 (not_le.2 h)
    | succ s ih =>
    intro j b₀ p q lt map_to_V obtain_divisibility gj hp dg excluded_index
    obtain ⟨-, h_char_coeff, fin_n_vector, arithmetic_condition_from_level_orbit_closure_and_subspace_codimension, g1, g2, eta2_over_eta3_cubed⟩ := left_kernel_of_one_minus_eps j
    have index_three : growth_param_conditions b₀ := le_trans tower_one_lower_bound obtain_divisibility
    obtain ⟨ρ, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := projected_sym_set b₀ index_three
    obtain ⟨b, hb⟩ : ∃ b, b = fast_growing_bounds_algebraic.A 20 b₀ := ⟨_, rfl⟩
    have lb : b₀ ≤ b := (ackermann_level_ordering (m := 0) (by norm_num) b₀).trans hb.ge
    have ub : b ≤ Φ^[3] b₀ := (hb.le.trans (ackermann_level_ordering (by norm_num) b₀)).trans (A_9i_le_iterated_F g 3 b₀)
    replace minimum_exponential_sum_implies_zero_derivative := minimum_exponential_sum_implies_zero_derivative S _ (respects_quadratic_scaling j) (cn.1.trans obtain_divisibility) (h_char_coeff.1.trans map_to_V) fun w x w' x' e => fin_n_vector w x w' x' fun P Q u v =>
      e P Q ⟨u.1.trans map_to_V, fun m => integral_element_ring_monotone (u.2 m) map_to_V⟩ ⟨v.1.trans map_to_V, fun m => integral_element_ring_monotone (v.2 m) map_to_V⟩
    rw [← hb] at r1 minimum_exponential_sum_implies_zero_derivative
    have sign_form := index_three.mono lb
    obtain ⟨U, hU⟩ : ∃ U, U = Φ^[5] b₀ := ⟨_, rfl⟩
    have scaled_composite_construction : ∀ {x}, x ≤ E 6 b → x ≤ U := fun h => (h.trans ((iterate_bound_step_diophantine_approximation_bounds_8 g sign_form ub).trans (iterate_F_monotone_diophantine_approximation_bounds_8 g (by norm_num) _))).trans_eq hU.symm
    have param_bound : Φ (E 3 (E 1 b)) ≤ U := (iterate_F_succ_bound g ((approximation_growth_bounds.E_add_cancel 3 1 b).le.trans (iterate_bound_step_diophantine_approximation_bounds_8 g sign_form ub))).trans_eq hU.symm
    have h_shift_le_out : b ≤ U := scaled_composite_construction (approximation_growth_bounds.E_geq_R_monotone_lower_bound _ _)
    have h_eq_4 : (b : ℝ) ≤ U := Nat.cast_le.2 h_shift_le_out
    have prob_ind_bounds := sign_form.mono h_shift_le_out
    have double_submodule_via_product : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) prob_ind_bounds
    obtain ⟨product_triple_le, rho_eq_s_on_G2, -⟩ := bounded_pred_decompose h0 r1
    obtain ⟨of_symm_c, full⟩ := g1 _ _ gj
    have le_self_pow_one := ((respects_quadratic_scaling j).mem _ _ of_symm_c).2.1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (S.model.ne _ hp.1)
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 ((S' j).model.ne _ le_self_pow_one)
    have cyclic_shift_option : Le 0 b b := Le.le_of_le_R le_rfl
    have block_matrix_assembly : 4 * b ≤ E 1 b := approximation_growth_bounds.le_one_of_le_enum sign_form (Le.mul Le.rational_num_bound cyclic_shift_option).mono
    have h_lower_bound_13 : 65536 ≤ b := sign_form
    have n0 := cn.1
    have h_nonzero_cond := h_char_coeff.1
    have block_to_move_alt : ∀ P : ℂ → Prop, (∀ i, P (a i)) → P ρ → ∀ i, P ((Fin.cons ρ a : Fin (μ + 1) → ℂ) i) := fun P h1 h2 i => Fin.cases h2 h1 i
    let T : full_setup_structure (E 1 b) :=
      { S := S, S' := S' j, respects_quadratic_scaling := respects_quadratic_scaling j, p := p, q := q, m := μ, m' := μ + 1, 𝒢 := 𝒢, a := Fin.cons ρ a, e₁ := Fin.succ, e₃ := 0, i := i, i' := i'
        G := G₀, k := k₀, pos := by omega
        pr := fun p p' u u' x x' v1 v2 v3 bound_g_by_beta_J => minimum_exponential_sum_implies_zero_derivative p p' u u' x x' v1 v2 v3 fun f w => bound_g_by_beta_J f (bound_monotone_in_R w (by omega) (by omega))
        h𝒢 := fun P h => ⟨bound_monotone_in_R (h𝒢 P h).1 (by omega) (by omega), (h𝒢 P h).2⟩
        of_symm_c := of_symm_c, full := full, alg := block_to_move_alt (· ∈ F.algebraic_closure_Q_in_C) (fun j => dg.integrality_transfer_through_injective_map (.inl j)) (product_triple_le.integrality_transfer_through_injective_map ()), mem := hp, excluded_index := excluded_index, ne := ⟨hi, hi'⟩ }
    have h_block_diag_support := sign_form.E 1
    have c1 : Fintype.card (Fin (μ + 1) ⊕ S.κ) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have c2 : Fintype.card (Fin (μ + 1) ⊕ (S' j).κ) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have abs_le_one_cases : Fintype.card S.κ ≤ E 1 b := by omega
    have main_result_step_three : Fintype.card (S' j).κ ≤ E 1 b := by omega
    have D1 : cyclic_vector_property_cartan_subalgebra_spectral (Sum.elim T.a T.y) (d * b) := (dg.elim product_triple_le).of_exists_and_bound le_rfl fun k h => by
      rintro (j | j)
      exacts [block_to_move_alt (· ∈ k) (fun j => h (.inl (.inl j))) (h (.inr ())) j, h (.inl (.inr (j, i)))]
    have bounded_height_and_index_main_implication : E 4 (E 1 b) = E 5 b := approximation_growth_bounds.E_add_cancel 4 1 b
    have D2 : cyclic_vector_property_cartan_subalgebra_spectral (Sum.elim T.a T.y') (U * d) := (bounded_pred_decompose h0 (iso _ _ _ _ h_block_diag_support c1 main_result_step_three main_result_step_three (Sum.elim T.a T.y) T.y' id _ _ (bounded_pred_from_number_field h0 D1)
      fun I hI ring_hom_agreement_on_vanishing_elements j => T.ideal_membership_inr_alt (fun j => D1.integrality_transfer_through_injective_map (.inr j)) hI ring_hom_agreement_on_vanishing_elements j)).1.of_exists_and_bound (by
        have : E 5 b * b ≤ U := scaled_composite_construction (approximation_growth_bounds.approximate_function sign_form (Le.mono (j := 1) (Le.mul (Le.le_of_le_R le_rfl) (Le.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound 5 b)))))
        rw [bounded_height_and_index_main_implication]
        exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d this)) fun k h => by
      rintro (j | j)
      exacts [h (.inl (.inl j)), h (.inr j)]
    have H1 : height_bound_condition_valuation_equivalence_asymptotics T.a (t + b) := block_to_move_alt (h_lift_zmod · ≤ t + b) (fun j => (ha j).trans (by linarith [Nat.cast_nonneg (α := ℝ) b]))
      ((rho_eq_s_on_G2 ()).trans (by linarith))
    have ring_hom_valuation_descend : cyclic_vector_property_cartan_subalgebra_spectral (Sum.elim T.a (scaling_factor_existence ((S' j).θ q))) (U * d) := D2.of_exists_and_bound le_rfl fun k h => by
      rintro (j | j)
      · exact h (.inl j)
      · exact (congrFun (conj_implies_same_norm (theta_ratio_equality hi')) j).subst (motive := (· ∈ k)) (div_mem (h (.inr j.1)) (h (.inr j.2)))
    have h_z_mem_e : z j ≤ E 3 (E 1 b) := approximation_growth_bounds.le_R_implies_le_E 3 (by omega)
    have trace_of_triple_product : ((E 1 b * b + 2 : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (scaled_composite_construction (approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 1) sign_form
      (Le.mono (j := 2) (Le.add (Le.mul (Le.le_of_le_R le_rfl) (Le.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 b))) Le.rational_num_bound)))))
    have S_maps_basis_into_U : ((E 1 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (scaled_composite_construction (approximation_growth_bounds.up le_rfl))
    rw [add_mul, one_mul, Function.iterate_add_apply]
    rcases arithmetic_condition_from_level_orbit_closure_and_subspace_codimension _ h_z_mem_e (μ + 1) (approximation_growth_bounds.le_R_implies_le_E 3 (by omega)) (T.lift_polynomial_set _) (fun _ h => h.1) T.a (U * d) (E 1 b * (t + b)) _ q ⟨le_self_pow_one, fun _ h => h.2⟩
      (bounded_pred_scaled h0 (D2.of_exists_and_bound le_rfl fun k h i => h (.inl i)) H1 (by positivity) (by rw [Fintype.card_fin]; show μ + 1 ≤ _; omega)) (bounded_pred_from_number_field h0 ring_hom_valuation_descend)
      (T.lift h_mu_property h_block_diag_support c2 abs_le_one_cases) with h | ⟨σ, q₁, s1, matrix_conjugate, id⟩
    · have H2 := (bounded_pred_decompose h0 h).2.1
      have w : (((U * d : ℕ) : ℝ) + E 1 b * (t + b) + 2) ^ Φ (E 3 (E 1 b)) ≤ (U * (d + t + 2)) ^ U :=
        nat_poly_bound_growth_bound_predicates prob_ind_bounds span_of_pair (by positivity) (by push_cast at trace_of_triple_product ⊢; nlinarith) param_bound
      have ideal_generation_bounds : height_bound_condition_valuation_equivalence_asymptotics (Sum.elim T.a T.y') ((U * (d + t + 2)) ^ U) := by
        rintro (j | j)
        exacts [(H2 (.inl j)).trans w, (H2 (.inr (j, i'))).trans w]
      obtain ⟨germ_valuation_axioms, etale_lifting, -⟩ := bounded_pred_decompose h0 (iso _ _ _ _ h_block_diag_support c2 abs_le_one_cases abs_le_one_cases (Sum.elim T.a T.y') T.y id _ _
        (bounded_pred_scaled h0 D2 ideal_generation_bounds (by positivity) (scaled_composite_construction (approximation_growth_bounds.up c2))) fun I hI ring_hom_agreement_on_vanishing_elements j => T.y_generator_in_ideal hI ring_hom_agreement_on_vanishing_elements j)
      have general_block_matrix := height_bounded_conjugates h0 (x := T.y) (germ_valuation_axioms.of_exists_and_bound le_rfl fun k h j => h (.inr j)) fun j => etale_lifting (.inr j)
      rw [show scaling_factor_existence T.y = _ from conj_implies_same_norm (theta_ratio_equality hi), bounded_height_and_index_main_implication] at general_block_matrix
      have nonzero_weight_existence_main_implication_chains_2 : ((E 5 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (scaled_composite_construction (approximation_growth_bounds.up le_rfl))
      exact fun j => (rational_num_bound prob_ind_bounds span_of_pair ((general_block_matrix j).trans (by gcongr))).trans (pow_le_pow_right₀ (by linarith)
        (((iterate_bound_step_diophantine_approximation_bounds_8 g prob_ind_bounds hU.le).trans (iterate_F_monotone_diophantine_approximation_bounds_8 (n := 7) g (by norm_num) _)).trans (iterate_F_monotone_diophantine_approximation_bounds_8 (m := 0) g (Nat.zero_le _) _)))
    · have fx := r2 σ (s1 0)
      have h_loc_nested := fx _ (integral_element_ring_monotone cn.2.1 obtain_divisibility)
      obtain ⟨p₁, c, -⟩ := S.spec.p_adic_main_theorem σ h_loc_nested p hp.1
      obtain ⟨-, delta_eq_difference, h_main_implication, h_galois_result⟩ := compose_single G₀ S h𝒢 (fun i => s1 i.succ) h_loc_nested c hp excluded_index
      obtain ⟨j', q', l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := eta2_over_eta3_cubed _ (h_z_mem_e.trans (F_strictly_exceeds_identity g _).le) _ _ (g2 σ (fun x u => fx x (integral_element_ring_monotone u map_to_V)) _ _ _ _ gj c matrix_conjugate) id
      have := ih j' (Φ^[7] b₀) p₁ q' (by omega) (choice_q_H_pi_bound.trans ((iterate_F_succ_bound g (param_bound.trans hU.le)).trans (iterate_F_monotone_diophantine_approximation_bounds_8 g (by norm_num) _)))
        (obtain_divisibility.trans (iterate_F_monotone_diophantine_approximation_bounds_8 (m := 0) (n := 7) g (by norm_num) _)) m_divisible_by_three delta_eq_difference ((dg.map σ).of_exists_and_bound le_rfl fun k h => by
          rintro (i | i)
          · have : σ (a i) ∈ k := h (.inl i)
            rwa [show σ (a i) = a i from s1 i.succ] at this
          · rw [h_galois_result]; exact h (.inr i)) h_main_implication
      rw [h_galois_result] at this
      exact fun j => (height_automorphism_invariant h0 σ _).ge.trans (this j)
  obtain ⟨j, q, integer_matrix_one, total_scale⟩ := st p hp.1
  have dg := (bounded_pred_decompose h0 local_trivialization).1
  have hb := cl (R + 1) j R p q (by omega) integer_matrix_one le_rfl total_scale hp dg excluded_index
  obtain ⟨U, hU⟩ : ∃ U, U = Φ^[(R + 1) * 7] R := ⟨_, rfl⟩
  rw [← hU] at hb
  have S_maps_basis_into_U : E 1 R ≤ U := ((iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) g tower_one_lower_bound le_rfl).trans (iterate_F_monotone_diophantine_approximation_bounds_8 g (by omega) _)).trans hU.ge
  have prob_ind_bounds : growth_param_conditions U := (approximation_growth_bounds.growth_param_conditions.E tower_one_lower_bound 1).mono S_maps_basis_into_U
  have u1 : (1 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) prob_ind_bounds
  have w := fun e (h : e ≤ U) => nat_poly_bound_growth_bound_predicates prob_ind_bounds span_of_pair (by linarith) (le_mul_of_one_le_left (by linarith) u1) h
  obtain ⟨k, product_sum_eval, y, one_le_y_x, y2, h_zero_set_cover⟩ := bounded_pred_scaled h0 (U := U) (t := (U * (d + t + 2)) ^ U) dg (by
      rintro (i | i)
      · exact (ha i).trans (le_trans (by rw [pow_one]; linarith) (w 1 (by exact_mod_cast u1)))
      · exact (hb i).trans (w U le_rfl)) (by positivity) (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
      exact (approximation_growth_bounds.le_one_of_le_enum tower_one_lower_bound (Le.mono (j := 2) (Le.add (Le.le_of_le_R hμ) (Le.mul (Le.le_of_le_R cn.1) (Le.le_of_le_R cn.1))))).trans S_maps_basis_into_U)
  exact ⟨k, product_sum_eval, y, one_le_y_x, y2, (iterated_bound_simplification prob_ind_bounds span_of_pair h_zero_set_cover).trans (pow_le_pow_right₀ (by linarith) ((iterate_bound_step_diophantine_approximation_bounds_8 g prob_ind_bounds hU.le).trans (iterate_le_fixed_point g (by omega))))⟩
theorem constant_sequence_satisfies_condition {z : ℂ} (h : vanishing_ideal_cone_geometry R z) : cyclic_vector_property_cartan_subalgebra_spectral (fun _ : Unit => z) R := by
  obtain ⟨P, a, b, -, c⟩ := h
  have p0 : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 a
  have p1 : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 := by rwa [Polynomial.aeval_map_algebraMap]
  have i : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨_, p0, p1⟩
  have := IntermediateField.adjoin.finiteDimensional i
  exact ⟨IntermediateField.adjoin ℚ {z}, ⟨⟩, (IntermediateField.adjoin.finrank i).le.trans ((Polynomial.natDegree_le_natDegree
    (minpoly.degree_le_of_ne_zero ℚ z p0 p1)).trans (Polynomial.natDegree_map_le.trans b)), fun _ => IntermediateField.mem_adjoin_simple_self ℚ z⟩

theorem global_result_from_h0 (G₀ : composite_prop_bundle) (h0 : quotient_ker_one_minus_sigma_mod_range) : diophantine_approximation_bounds_7.auxiliary_growth_bound_statement := by
  intro Φ S R U g tower_one_lower_bound dense_approximation_module_transfer cn htp main_nilpotency_result jet_universe_contains_special_set μ hμ 𝒢 h𝒢 a d t ar p hp h_lie_preserved excluded_index
  classical
  obtain ⟨a1, -, t0⟩ := bounded_pred_decompose h0 ar
  obtain ⟨k, _, matrix_right_inverse, matrix_left_inverse⟩ := a1.elim (constant_sequence_satisfies_condition cn.2.1)
  have := height_bounds_and_theta_series_approximation.adjoin_preserves_number_field k h_lie_preserved
  have fin := (height_bounds_and_theta_series_approximation.conjugates_finite_bounded_by_finrank k _ (height_bounds_and_theta_series_approximation.eta_in_adjoin_extension k (scaling_factor_existence (S.θ p)))).1
  obtain ⟨n, hn⟩ : ∃ n, n = (height_bounds_and_theta_series_approximation.compatible_data k (scaling_factor_existence (S.θ p))).ncard := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Set.ncard_pos fin).2 ⟨_, RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩
  have dg : cyclic_vector_property_cartan_subalgebra_spectral (Sum.elim a (scaling_factor_existence (S.θ p))) (n * (d * R)) := ⟨_, this, (height_bounds_and_theta_series_approximation.adjoin_finrank_bounded_by_conjugate_count
    (fun L c => (G₀.f.subfield_automorphism_ext L c).1) k h_lie_preserved hn.ge).trans (Nat.mul_le_mul_left n matrix_right_inverse), by
      rintro (i | i)
      exacts [le_sup_left (a := k) (matrix_left_inverse (.inl i)), height_bounds_and_theta_series_approximation.eta_in_adjoin_extension k _ i]⟩
  have h_lower_bound_13 : 65536 ≤ R := tower_one_lower_bound
  have hb := (bounded_pred_decompose h0 (htp μ hμ 𝒢 h𝒢 a _ t _ p hp (by
    obtain ⟨k, product_sum_eval, y, one_le_y_x, y2⟩ := ar
    exact ⟨k, product_sum_eval, y, one_le_y_x.trans ((Nat.le_mul_of_pos_right d (by omega)).trans (Nat.le_mul_of_pos_left _ n1)), y2⟩) (bounded_pred_from_number_field h0 dg) excluded_index)).2.1
  have prob_ind_bounds : growth_param_conditions U := le_trans tower_one_lower_bound dense_approximation_module_transfer
  have g1 := prob_ind_bounds.E 1
  have double_submodule_via_product : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) prob_ind_bounds
  have mU : (R : ℝ) ≤ U := Nat.cast_le.2 dense_approximation_module_transfer
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n * (d * R) : ℕ) + t + 2 := ⟨_, rfl⟩
  rw [← hY] at hb
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_self_of_nhds : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have span_of_pair : (2 : ℝ) ≤ d + t + 2 := by linarith
  have eigenvalue_condition_pullback : ((n * (d * R) : ℕ) : ℝ) + 2 ≤ Y := by linarith
  have homogeneous_valuation_norm_bounds : 2 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (n * (d * R))]
  have algebra_tower_analytic_eval : Y ≤ n * (U * (d + t + 2)) := by
    have bound_iterated : 1 ≤ (n : ℝ) * U := by nlinarith
    rw [hY, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left mU (mul_nonneg (by linarith : (0 : ℝ) ≤ n) d0),
      mul_le_mul_of_nonneg_right bound_iterated (show 0 ≤ t + 2 by linarith)]
  have cast_to_complex : ∀ (σ : ℂ ≃+* ℂ), ∀ p' ∈ S.X, (scaling_factor_existence (S.θ p') = fun i => σ (scaling_factor_existence (S.θ p) i)) →
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 2 U * U) ∧ S.bound_predicate (S.sp p') N := fun σ p' m e => by
    have v2 : (2 : ℝ) ≤ (E 1 U : ℕ) := by exact_mod_cast le_trans (by norm_num) g1
    have w := nat_poly_bound_growth_bound_predicates g1 homogeneous_valuation_norm_bounds (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 U)
    have w_of_EE_identity := nat_poly_bound_growth_bound_predicates (y := Y) (e := 1) g1 homogeneous_valuation_norm_bounds (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (le_trans (by norm_num) g1)
    obtain ⟨N, bound_iterated, k_leq_R_bound⟩ := main_nilpotency_result p' m _ _ (bounded_pred_scaled h0 (U := E 1 U)
      ((dg.map σ).of_exists_and_bound le_rfl fun k h i => by rw [e]; exact h (.inr i))
      (fun i => by rw [e]; exact (height_automorphism_invariant h0 σ _).trans_le ((hb (.inr i)).trans w)) (by positivity) (by
        rw [Fintype.card_prod]
        exact approximation_growth_bounds.le_one_of_le_enum prob_ind_bounds (Le.mono (j := 1) (Le.mul (Le.le_of_le_R (cn.1.trans dense_approximation_module_transfer)) (Le.le_of_le_R (cn.1.trans dense_approximation_module_transfer))))))
    refine ⟨N, bound_iterated.trans ?_, k_leq_R_bound⟩
    rw [pow_mul, ← approximation_growth_bounds.E_add_cancel 1 1 U]
    refine pow_le_pow_left₀ (by positivity) (rational_num_bound g1 homogeneous_valuation_norm_bounds ?_) _
    generalize ((E 1 U : ℕ) * Y) ^ E 1 U = W at w_of_EE_identity ⊢
    have w_of_WEx_identity : W ≤ (E 1 U : ℕ) * W := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right v2 (show 0 ≤ (E 1 U : ℕ) * W by linarith)]
  have ch : ∀ ξ ∈ height_bounds_and_theta_series_approximation.compatible_data k (scaling_factor_existence (S.θ p)), ∃ p', scaling_factor_existence (S.θ p') = ξ ∧ S.sd p' = S.sd p ∧ p' ∈ approximation_structure_probabilistic_independence_bounds S.X S.θ 𝒢 a ∧
      ¬ F.level_relation S.X S.θ S.sp (approximation_structure_probabilistic_independence_bounds S.X S.θ 𝒢 a) p' ∧ ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 2 U * U) ∧ S.bound_predicate (S.sp p') N := by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨p', c, -⟩ := S.spec.p_adic_main_theorem σ (s _ (matrix_left_inverse (.inr ()))) p hp.1
    obtain ⟨delta_x_expansion_sum, delta_eq_difference, h_main_implication, commutator_prop_imp⟩ := compose_single G₀ S h𝒢 (fun i => s _ (matrix_left_inverse (.inl i))) (s _ (matrix_left_inverse (.inr ()))) c hp excluded_index
    exact ⟨p', commutator_prop_imp, delta_x_expansion_sum, delta_eq_difference, h_main_implication, cast_to_complex σ p' delta_eq_difference.1 commutator_prop_imp⟩
  have : Nonempty S.A := ⟨p⟩
  choose! f f1 f2 l_fixes_vector_c bracket_mul_vec_commute_phi bracket_c_a_zero using ch
  have c0 : 0 < E 2 U * U := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (prob_ind_bounds.E 2)) (lt_of_lt_of_le (by norm_num) prob_ind_bounds)
  have c1 : 2 * (E 2 U * U) ≤ E 3 U :=
    approximation_growth_bounds.approximate_function prob_ind_bounds (Le.mono (j := 2) (Le.mul Le.rational_num_bound (Le.mul (Le.le_of_le_R le_rfl) (Le.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound 2 U)))))
  have y0_in_domain_X : 1 ≤ Y ^ (E 2 U * U) := one_le_pow₀ (by linarith)
  have key : (n : ℝ) ≤ Φ (E 3 U) * (⌊Y ^ (E 2 U * U)⌋₊ : ℝ) ^ (1 / ((2 * (E 2 U * U) : ℕ) : ℝ)) := by
    by_contra hc
    obtain ⟨q, m, j⟩ := jet_universe_contains_special_set _ (approximation_growth_bounds.le_R_implies_le_E 3 dense_approximation_module_transfer) _ _ (by omega) c1 (good_set_preservation _ _ h𝒢 (approximation_growth_bounds.le_R_implies_le_E 3 dense_approximation_module_transfer) (a := a) (K := ⊤) fun _ => trivial) (S.sd p)
      ⌊Y ^ (E 2 U * U)⌋₊ (fin.toFinset.image f) (Nat.le_floor (by rwa [Nat.cast_one])) (fun q m => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        replace x := fin.mem_toFinset.1 x
        obtain ⟨N, bound_iterated, k_leq_R_bound⟩ := bracket_c_a_zero ξ x
        exact ⟨l_fixes_vector_c ξ x, f2 ξ x, N, Nat.le_floor bound_iterated, k_leq_R_bound⟩) (fun q m q' m' e => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        obtain ⟨index_map_2, x', rfl⟩ := Finset.mem_image.1 m'
        exact congrArg f ((f1 ξ (fin.mem_toFinset.1 x)).symm.trans ((conj_implies_same_norm e).symm.trans
          (f1 index_map_2 (fin.mem_toFinset.1 x'))))) (by
        rw [Finset.card_image_of_injOn (f := f) fun ξ x index_map_2 x' e => (f1 ξ (fin.mem_toFinset.1 x)).symm.trans
          (by rw [e]; exact f1 index_map_2 (fin.mem_toFinset.1 x')), ← Set.ncard_eq_toFinset_card _ fin, ← hn]
        exact lt_of_not_ge hc)
    obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
    exact bracket_mul_vec_commute_phi ξ (fin.mem_toFinset.1 x) j
  have unique_solution_bound := solve c0 h_self_of_nhds (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith)) key algebra_tower_analytic_eval
  obtain ⟨N, bound_iterated, k_leq_R_bound⟩ := cast_to_complex (RingEquiv.refl ℂ) p hp.1 rfl
  have m_divisible_by_three := (F_strictly_exceeds_identity g (E 3 U)).le
  have h_char_coeff_range : growth_param_conditions (Φ (E 3 U)) := (prob_ind_bounds.E 3).mono m_divisible_by_three
  have e_at_33 := h_char_coeff_range.E 1
  have c2 : ((Φ (E 3 U) : ℕ) : ℝ) * U ≤ E 1 (Φ (E 3 U)) := by
    exact_mod_cast approximation_growth_bounds.le_one_of_le_enum h_char_coeff_range (Le.mono (j := 1) (Le.mul (Le.le_of_le_R le_rfl) (Le.le_of_le_R ((approximation_growth_bounds.E_geq_R_monotone_lower_bound 3 U).trans m_divisible_by_three))))
  have abs_le_one_cases : Y ≤ (E 1 (Φ (E 3 U)) * (d + t + 2)) ^ 2 := (algebra_tower_analytic_eval.trans (mul_le_mul_of_nonneg_right unique_solution_bound (by positivity))).trans
    (le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right c2 (show 0 ≤ d + t + 2 by linarith)) 2))
  refine ⟨N, (iterated_bound_simplification e_at_33 span_of_pair ?_).trans (pow_le_pow_right₀ (by linarith) ?_), k_leq_R_bound⟩
  · refine ((bound_iterated.trans (pow_le_pow_left₀ (by linarith) abs_le_one_cases _)).trans ((pow_mul _ _ _).ge.trans
      (nat_poly_bound_growth_bound_predicates e_at_33 span_of_pair (by positivity) le_rfl (approximation_growth_bounds.le_R_implies_le_E 1 (c1.trans m_divisible_by_three))))).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Nat.one_le_cast.2 (le_trans (by norm_num) e_at_33)
  · exact (iterate_bound_step_diophantine_approximation_bounds_8 g e_at_33 (iterate_bound_step_diophantine_approximation_bounds_8 g h_char_coeff_range (iterate_F_succ_bound g (iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) g prob_ind_bounds le_rfl)))).trans (iterate_F_monotone_diophantine_approximation_bounds_8 g (by norm_num) _)
end diophantine_approximation_bounds_7.P

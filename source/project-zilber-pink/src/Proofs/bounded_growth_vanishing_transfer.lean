import Proofs.orbit_decomposition_hypotheses
import Proofs.ackermann_growth_bound_2
import Proofs.ackermann_valuation_transfer
import Proofs.number_field_height_bounds_2
import Proofs.parameter_relation_monotone
import Proofs.archimedean_height_extension

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace diophantine_approximation_bounds_7.H.growth_vanishing_transfer
open MvPolynomial fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.K.P fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open fast_growing_bounds_algebraic (growth_param_conditions A complex_invariance vanishing_ideal_cone_geometry analytic_path_structure derivation_basis_structure to_lex_ordering base_scale_factor)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties)
open Fintype (card)
attribute [local irreducible] approximation_growth_bounds.E
variable {R : ℕ}
theorem localization_at_prime_derivation_existence_localization (i j R : ℕ) : A i (A j R) = A (i + j) R := (Function.iterate_add_apply _ i j R).symm
theorem matrix_entrywise_analytic_analytic_matrix_implicit_function (i : ℕ) : Monotone (A i) := (ack_mono_right 6).iterate i
attribute [local irreducible] fast_growing_bounds_algebraic.A
theorem state_sequence_satisfies_at_complex_exponential {n : ℕ} (h : 0 < n) : vanishing_ideal_cone_geometry n (matrix_quadratic_form_bounds.ex (1 / n)) := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero h 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp <;> omega
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, matrix_quadratic_form_bounds.ex, ← Complex.exp_nat_mul, sub_eq_zero]
    exact (congrArg Complex.exp (by field_simp)).trans Complex.exp_two_pi_mul_I
theorem coordinate_membership (al : fast_growing_bounds_algebraic.approximation_valuation_bounds.intermediate_field_bound_approximation_valuation_bounds_2_3) (b : growth_param_conditions R) {ι : Type} [Fintype ι] {x : ι → ℂ} (h : good_triples_height.is_compatible_galois_descent_and_valuation_bounds x R R) (i : ι) : vanishing_ideal_cone_geometry (A 5 R) (x i) := by
  obtain ⟨k, _, y, d, e, t⟩ := h
  have p : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have t2 : Height.mulHeight₁ (y i) ≤ Real.exp (R * R : ℕ) := (Real.log_le_iff_le_exp (Height.mulHeight₁_pos _)).1
    ((Finset.single_le_sum (f := fun j => Height.logHeight₁ (y j)) (fun j _ => Height.zero_le_logHeight₁ (y j)) (Finset.mem_univ i)).trans
      (((div_le_iff₀ p).1 t).trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.2 d) R.cast_nonneg).trans (Nat.cast_mul R R).ge)))
  obtain ⟨s, s0, s1, s2⟩ := NumberField.exists_nat_le_mulHeight₁ (y i)
  have cancellation_mod_three : s ≤ 3 ^ (R * R) := by
    have : Real.exp (R * R : ℕ) ≤ 3 ^ (R * R) := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    exact_mod_cast s1.trans (t2.trans this)
  have l1 : R * R + R * R ≤ A 1 R := ackermann_bound_index_leq_A1 b _
  have choice_q_H_pi_bound : 3 ^ (R * R) ≤ A 1 R := ackermann_bound_index_leq_A1 b _
  have a := al (A 1 R) k (s * x i) (b.trans (bound_A_monotone 1 R)) inferInstance (d.trans (bound_A_monotone 1 R)) (e i ▸ mul_mem (natCast_mem k s) (y i).2)
    ⟨by
      have := map_isIntegral_int (algebraMap k ℂ) s2
      rw [map_mul, map_natCast] at this
      exact e i ▸ this, fun σ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, ← e i]
      refine (mul_le_mul (s1.trans t2) ((almost_complex_lattice_automorphic.lie_adjugation_intertwining.contraction_like_map.norm_le_mulHeight_one (σ.toRingHom.comp (algebraMap k ℂ)) (y i)).trans t2) (norm_nonneg _)
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Nat.cast_add]
      exact Real.exp_le_exp.2 (Nat.cast_le.2 l1)⟩
  have b' : growth_param_conditions (A 3 (A 1 R)) := b.trans ((bound_A_monotone 1 R).trans (bound_A_monotone 3 _))
  have c : vanishing_ideal_cone_geometry (A 3 (A 1 R)) ((s : ℤ) : ℂ) := alpha_k_is_integer (by rw [Nat.abs_cast]; exact Int.ofNat_le.2 (cancellation_mod_three.trans (choice_q_H_pi_bound.trans (bound_A_monotone 3 _)))) (iterate_R_ge_two b')
  have := denominator_monotone (set_closed_under_mul_representation_galois_scaled_hom (property_preserved_under_inverse c) a (iterate_R_ge_two b')) (iterated_map_bound_bounded_k b')
  rwa [Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 s0), localization_at_prime_derivation_existence_localization, localization_at_prime_derivation_existence_localization] at this
theorem injective_map_reflects {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {D : ℕ} (h : integer_matrix_properties P D (2 ^ D)) : analytic_path_structure (2 ^ D) (map (Int.castRingHom ℂ) P) :=
  ⟨le_trans (Finset.sup_mono (support_map_subset _ _)) ((matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.form_preservation_diophantine.poly_q_is σ P D _ h).1.trans Nat.lt_two_pow_self.le), fun m => by
    rw [coeff_map]
    exact alpha_k_is_integer (c := P.coeff m) (by exact_mod_cast (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.form_preservation_diophantine.poly_q_is σ P D _ h).2 m) Nat.one_le_two_pow⟩
theorem span_inclusion {s : fast_growing_bounds_algebraic.K.Sc} {α σ : Type} [derivation_basis_structure ℂ α] [Fintype σ] (f : α → σ → ℂ) {i j k D : ℕ} [h : strong_transcendental_witness ℂ s f i] [sc_reaches_class s (card σ) k] [sc_reaches_class s D j]
    {𝒢 : Set (MvPolynomial σ ℤ)} (g : ∀ P ∈ 𝒢, integer_matrix_properties P D (2 ^ D)) :
    class_bounded_equivalence base_scale_factor s (fun _ a => ∀ P ∈ 𝒢, aeval (f a) P = 0) (max i (max j k) + 20) := by
  classical
  have : sc_reaches_class s (to_lex_ordering ℂ α) i := ⟨h.p.c⟩
  refine ⟨count_in_set s _ _, fun _ a _ a' e u P m => ?_⟩
  have q : class_bounded_equivalence base_scale_factor s _ (max i (max j k) + 20) := (class_bounded_equivalence.rel (T := base_scale_factor) (h := transcendental_witness.mv_polynomial_eval (s := s) (injective_map_reflects (g P m)) α f i) (g := fun _ => 0)).up
  exact (good_triples_height.P.eval_map_eq_aeval_lie_module_parameters _ _).symm.trans (q.h _ _ _ _ e ((good_triples_height.P.eval_map_eq_aeval_lie_module_parameters _ _).trans (u P m)))
theorem col_dot_symm {κ μ : Type} [Fintype κ] [Fintype μ] (b : growth_param_conditions R) (n : card κ ≤ R) (m : card μ ≤ R) {ζ : ℂ} (a : vanishing_ideal_cone_geometry R ζ) {ρ : μ → ℂ}
    (a' : ∀ i, vanishing_ideal_cone_geometry R (ρ i)) {D D' : ℕ} (d : D ≤ R) (d' : D' ≤ R) {𝓔 : Set (MvPolynomial (Option κ) ℤ)} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)}
    (e : ∀ f ∈ 𝓔, integer_matrix_properties f D (2 ^ D)) (g : ∀ f ∈ 𝒢, integer_matrix_properties f D' (2 ^ D')) (N : Set κ) : complex_invariance (A 1 R) fun z : κ → ℂ => ∃ t : ℂ,
      (∀ f ∈ 𝓔, aeval (fun o : Option κ => o.elim ζ (t • z)) f = 0) ∧ (∀ f ∈ 𝒢, aeval (Sum.elim ρ z) f = 0) ∧ ∀ k ∈ N, t * z k ≠ 0 := by
  have : sc_reaches_class (iterated_ack_right_bound b) (card κ) 0 := ⟨n⟩
  have : sc_reaches_class (iterated_ack_right_bound b) (card μ) 0 := ⟨m⟩
  have : sc_reaches_class (iterated_ack_right_bound b) D 0 := ⟨d⟩
  have : sc_reaches_class (iterated_ack_right_bound b) D' 0 := ⟨d'⟩
  have : algebraic_element ℂ (iterated_ack_right_bound b) ζ 0 := ⟨fun _ => a⟩
  have : algebraic_element ℂ (iterated_ack_right_bound b) ρ 0 := ⟨fun x => a' x.1⟩
  have p : ∀ o : Option κ, strong_transcendental_witness ℂ (iterated_ack_right_bound b) (fun p : (κ → ℂ) × ℂ => (o.elim ζ (p.2 • p.1) : ℂ)) 9 := fun o => by
    rcases o with _ | k
    exacts [⟨⟨count_in_set _ _ _, filter_add_step _ _ (f := fun _ : (κ → ℂ) × ℂ => ζ)⟩⟩, ⟨⟨count_in_set _ _ _, filter_add_step _ _ (f := fun p : (κ → ℂ) × ℂ => p.2 * p.1 k)⟩⟩]
  have h1 := span_inclusion (s := iterated_ack_right_bound b) (fun (p : (κ → ℂ) × ℂ) (o : Option κ) => o.elim ζ (p.2 • p.1)) (h := strong_transcendental_witness.iInf_mem_x (h := p)) e
  have h2 := span_inclusion (s := iterated_ack_right_bound b) (fun p : (κ → ℂ) × ℂ => Sum.elim ρ p.1) g
  have h3 : class_bounded_equivalence base_scale_factor (iterated_ack_right_bound b) (fun _ (p : (κ → ℂ) × ℂ) => ∀ k ∈ N, p.2 * p.1 k ≠ 0) 20 := ⟨count_in_set _ _ _, bounded_equivalence_monotone _ _⟩
  exact valuation_bound_implies_coverage b (h := class_bounded_equivalence.ex (h := class_bounded_equivalence.tower_le_prod (h := h1) (h' := class_bounded_equivalence.tower_le_prod (h := h2) (h' := h3))))
theorem nonvanishing_transfer_along_implication {g r M : ℕ} {𝒯} {x y : theta_series_lie_algebra.coefficient_sum_type g r M → ℂ} (h : ∀ k, x k ≠ 0 → y k ≠ 0) (o : theta_series_lie_algebra.bounded_prime_predicate 𝒯 x) : theta_series_lie_algebra.bounded_prime_predicate 𝒯 y :=
  ⟨o.1.imp fun _ u => ⟨u.1, Finset.prod_ne_zero_iff.2 fun c m => h _ (Finset.prod_ne_zero_iff.1 u.2 c m)⟩, fun i => (o.2 i).imp fun _ => h _⟩
theorem derivation_image (graded_alg_hom_iterated : theta_series_lie_algebra.measurable_bounded_measurable_bounded_integrability) (gl_int_to_matrix_R : good_triples_height.main_prop_statement_good_triples_height) (eq : good_triples_height.finite_ideal_generator_completeness_good_triples_height) (ht : good_triples_height.existence_of_polynomial_representation) (al : fast_growing_bounds_algebraic.approximation_valuation_bounds.intermediate_field_bound_approximation_valuation_bounds_2_3) : stability_implies_membership := fun g M lv r R amf_construction 𝔥 T ad sz => by
  have choice_H_plus_one_le_2_b : good_triples_height.OpSubgroupStructure 6 g M := lv.mono (by norm_num) le_rfl
  have m1 : M ≤ R := (approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1
  have b : growth_param_conditions R := ((good_triples_height.OpSubgroupStructure.tower_one_lower_bound g).E 8).mono (lv.le.trans m1)
  have index_three : 65536 ≤ R := b
  have e1 : ∀ k ≤ 999, approximation_growth_bounds.E k R ≤ A 1 R := fun k l => (ekR_bound_by_ackermann6 (by omega) (by omega)).trans_eq (by unfold fast_growing_bounds_algebraic.A; rfl)
  have l1 : A 1 R ≤ A 6 R := ackermann_level_ordering (by norm_num) R
  obtain ⟨μ, μ1, ρ, 𝒢, pr, ar, fb⟩ := ht g M lv r R amf_construction 𝔥 T ad sz
  rw [fb]
  rintro _ _ _ z' e ⟨T', ⟨t1, t2⟩, s, s0, rfl⟩
  have o := (graded_alg_hom_iterated g r M _ _ (gl_int_to_matrix_R g M choice_H_plus_one_le_2_b).good).off T' t1
  obtain ⟨c, c0⟩ := o.2 none
  obtain ⟨𝓔, q_bracket_bound, pm_identity⟩ := eq g M choice_H_plus_one_le_2_b r R amf_construction (none, c)
  have : sc_reaches_class (iterated_ack_right_bound b) M 0 := ⟨m1⟩
  have : sc_reaches_class (iterated_ack_right_bound b) g 0 := ⟨le_of_add_le_left amf_construction.2⟩
  have : sc_reaches_class (iterated_ack_right_bound b) r 0 := ⟨le_of_add_le_right amf_construction.2⟩
  have n1 : card (theta_series_lie_algebra.coefficient_sum_type g r M) ≤ A 1 R := ackermann_bound_index_leq_A1 b _
  have shift_two : 8 * M ^ 2 ≤ A 1 R := ackermann_bound_index_leq_A1 b _
  have a : vanishing_ideal_cone_geometry (A 6 R) (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.epsilon_M M) := by
    have := denominator_monotone (state_sequence_satisfies_at_complex_exponential (n := 8 * M ^ 2) (by have := lv.1; positivity)) (shift_two.trans l1)
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have w : (s * theta_series_lie_algebra.co M T' (none, c))⁻¹ • s • theta_series_lie_algebra.co M T' = matrix_quadratic_form_bounds.F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c) T' := funext fun k => by
    simp only [matrix_quadratic_form_bounds.F.proportional_entries_from, Pi.smul_apply, smul_eq_mul]; field_simp
  obtain ⟨t, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := col_dot_symm (b.trans (bound_A_monotone 6 R)) (n1.trans l1) ((Fintype.card_fin μ).trans_le (μ1.trans ((e1 _ (by norm_num)).trans l1))) a
    (fun i => denominator_monotone (coordinate_membership al (b.trans (approximation_growth_bounds.E_geq_R_monotone_lower_bound 180 R)) ar i) ((matrix_entrywise_analytic_analytic_matrix_implicit_function 5 (e1 _ (by norm_num))).trans_eq (localization_at_prime_derivation_existence_localization 5 1 R)))
    ((e1 9 (by norm_num)).trans l1) ((e1 180 (by norm_num)).trans l1) (𝓔 := 𝓔) (fun f m => (q_bracket_bound f m).1) (fun f m => (pr f m).1)
    {k | theta_series_lie_algebra.co M T' k ≠ 0} _ _ _ _ (equiv_monotone_scale e ((localization_at_prime_derivation_existence_localization 1 6 R).trans_le (ackermann_level_ordering (by norm_num) R)))
    ⟨(s * theta_series_lie_algebra.co M T' (none, c))⁻¹, fun f m => w ▸ (q_bracket_bound f m).2 T' t1 c0,
      fun f m => (pr f m).2.elim fun _ h => (good_triples_height.P.vanishing_independent_of_kappa_vars ρ h ⟨s, s0, rfl⟩).2 (t2 f m),
      fun k u => mul_ne_zero (inv_ne_zero (mul_ne_zero s0 c0)) (mul_ne_zero s0 u)⟩
  obtain ⟨T'', v1, v2, v3⟩ := pm_identity (t • z') u1 (nonvanishing_transfer_along_implication triple_product_of_t_minus_one_is_zero o)
  have t0 := left_ne_zero_of_mul (triple_product_of_t_minus_one_is_zero _ c0)
  have pa : valid_params_probabilistic_independence_bounds (theta_series_lie_algebra.co M T'') z' := ⟨t⁻¹ * (theta_series_lie_algebra.co M T'' (none, c))⁻¹, mul_ne_zero (inv_ne_zero t0) (inv_ne_zero v2), funext fun k => by
    have : _ / _ = t * z' k := congrFun v3 k
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← div_eq_inv_mul (theta_series_lie_algebra.co M T'' k), this, inv_mul_cancel_left₀ t0]⟩
  exact ⟨T'', ⟨v1, fun f m => (pr f m).2.elim fun _ h => (good_triples_height.P.vanishing_independent_of_kappa_vars ρ h pa).1 (double_submodule_via_product f m)⟩, pa⟩
end diophantine_approximation_bounds_7.H.growth_vanishing_transfer

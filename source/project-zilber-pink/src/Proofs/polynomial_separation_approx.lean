import Proofs.analytic_continuation_framework
import Proofs.ackermann_valuation_transfer
import Proofs.invariant_set_trichotomy
import Proofs.ackermann_function_growth

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.jacobian_criterion_structure
open MvPolynomial fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.K.P Metric fast_growing_bounds_algebraic.irreducible_triple_structure
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
variable {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] {k d R : ℕ} {Y : Set (κ → ℂ)} {Y' : Set (μ → ℂ)}

def approx_const (c : μ × monic_weighted_homogeneous_structure κ k → ℂ) (m : μ) : MvPolynomial κ ℂ := perm_cond_apply fun w => c (m, w)
def dvd_map (g : monic_weighted_homogeneous_structure κ d → ℂ) (q : (κ → ℂ) × (κ → ℂ)) : ℂ :=
  ∑ i, (∑ w, g w * ((w i).1 : ℂ) * ∏ l, q.1 l ^ ((w l).1 - (Finsupp.single i 1 : κ →₀ ℕ) l)) * q.2 i
theorem weight_pn_formula (g : monic_weighted_homogeneous_structure κ d → ℂ) (x v : κ → ℂ) : ∑ i, eval x (pderiv i (perm_cond_apply g)) * v i = dvd_map g (x, v) :=
  Finset.sum_congr rfl fun i _ => by simp [perm_cond_apply, monomial_to_poly, pderiv_monomial, eval_monomial, Finsupp.prod_fintype]
theorem homogeneous_iff_support_degree (g : monic_weighted_homogeneous_structure κ d → ℂ) : (perm_cond_apply g).IsHomogeneous k ↔ ∀ w, (monomial_to_poly w).degree ≠ k → g w = 0 := by
  refine ⟨fun h w n => (mv_polynomial_coeff_extraction_bounded_complex_field_properties g w).symm.trans (h.coeff_eq_zero n), fun h m n => ?_⟩
  by_cases q : m ∈ Set.range (monomial_to_poly : monic_weighted_homogeneous_structure κ d → _)
  · obtain ⟨w, rfl⟩ := q
    exact by_contra fun e => n ((mv_polynomial_coeff_extraction_bounded_complex_field_properties g w).trans (h w fun q => e (by rw [Finsupp.degree_eq_weight_one] at q; exact q)))
  · exact (n (coeff_of_truncation_vanishes g q)).elim
theorem tangent_space_bounded_degree (h : vanishingIdeal ℂ Y = Ideal.span {f ∈ vanishingIdeal ℂ Y | f.totalDegree ≤ d}) {x} (m : x ∈ Y) (v : κ → ℂ) :
    (∀ G ∈ vanishingIdeal ℂ Y, ∑ i, eval x (pderiv i G) * v i = 0) ↔
      ∀ g : monic_weighted_homogeneous_structure κ d → ℂ, (∀ y, y ∈ Y → eval y (perm_cond_apply g) = 0) → dvd_map g (x, v) = 0 := by
  refine ⟨fun u g z => (weight_pn_formula g x v).symm.trans (u _ z), fun u G z => ?_⟩
  rw [h] at z
  suffices eval x G = 0 ∧ _ from this.2
  induction z using Submodule.span_induction with
  | mem f t => exact ⟨t.1 x m, truncation_inverse_of_bounded_degree t.2 ▸ (weight_pn_formula _ x v).trans (u _ ((truncation_inverse_of_bounded_degree t.2).symm ▸ t.1))⟩
  | zero => simp
  | add f g _ _ a b => simp only [map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero, and_self]
  | smul f g _ a => simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, a.1, mul_zero, zero_mul, add_zero, mul_assoc,
      ← Finset.mul_sum, a.2, and_self]

theorem separation_by_polynomials (b : growth_param_conditions R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R) (l : k ≤ R) (y : complex_invariance R (· ∈ Y)) (y' : complex_invariance R (· ∈ Y')) :
    complex_invariance (A 6 R) fun c : μ × monic_weighted_homogeneous_structure κ k → ℂ => good_function_structure_probabilistic_independence_bounds Y Y' k (approx_const c) := by
  have bound_iterated : growth_param_conditions (A 1 R) := b.trans (P.bound_A_monotone 1 R)
  have I := by
    have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card κ) 0 := ⟨n⟩
    have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound b) y).comp
    exact ((holds_free_lattice_evaluation.witt_ideal Unit κ (A 1 R) (fun p => p.2 ∈ Y) () bound_iterated (Nat.zero_le _) (n.trans (P.bound_A_monotone 1 R)) (valuation_bound_implies_coverage b)).2 _ (Set.mem_insert _ _)).1
  rw [tower_additivity] at I
  have le_two_pow_T : growth_param_conditions (A 5 R) := b.trans (P.bound_A_monotone 5 R)
  have : sc_reaches_class (iterated_ack_right_bound le_two_pow_T) R 0 := ⟨P.bound_A_monotone 5 R⟩
  have : sc_reaches_class (iterated_ack_right_bound le_two_pow_T) (Fintype.card κ) 0 := ⟨n.trans (P.bound_A_monotone 5 R)⟩
  have : sc_reaches_class (iterated_ack_right_bound le_two_pow_T) (Fintype.card μ) 0 := ⟨n'.trans (P.bound_A_monotone 5 R)⟩
  have : sc_reaches_class (iterated_ack_right_bound le_two_pow_T) k 0 := ⟨l.trans (P.bound_A_monotone 5 R)⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound le_two_pow_T) y).comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound le_two_pow_T) y').comp
  have h1 : transcendental_witness ℂ (iterated_ack_right_bound le_two_pow_T) (fun p : (μ × monic_weighted_homogeneous_structure κ k → ℂ) × (κ → ℂ) => cauchy_approximation (approx_const p.1) p.2) 30 :=
    transcendental_witness.congr_pred (f := fun p m => eval p.2 (perm_cond_apply fun w => p.1 (m, w))) ⟨count_in_set _ _ _, filter_add_step _ _⟩ fun _ => rfl
  have h2 : ∀ d [sc_reaches_class (iterated_ack_right_bound le_two_pow_T) d 0], transcendental_witness ℂ (iterated_ack_right_bound le_two_pow_T) (fun p : (monic_weighted_homogeneous_structure κ d → ℂ) × (κ → ℂ) × (κ → ℂ) => dvd_map p.1 p.2) 30 := fun d _ =>
    ⟨count_in_set _ _ _, by unfold dvd_map; exact filter_add_step _ _⟩
  have := transcendental_witness.comp₂ (g := fun (c : μ × monic_weighted_homogeneous_structure κ k → ℂ) x => cauchy_approximation (approx_const c) x) h1
  have := transcendental_witness.comp₂ (g := fun g (q : (κ → ℂ) × (κ → ℂ)) => dvd_map g q) (h2 k)
  have := transcendental_witness.comp₂ (g := fun g (q : (κ → ℂ) × (κ → ℂ)) => dvd_map g q) (h2 (A 5 R))
  have h3 : class_bounded_equivalence base_scale_factor (iterated_ack_right_bound le_two_pow_T) (fun _ (q : (κ → ℂ) × (κ → ℂ)) => ∀ g : monic_weighted_homogeneous_structure κ (A 5 R) → ℂ, (∀ y, y ∈ Y → eval y (perm_cond_apply g) = 0) →
      dvd_map g q = 0) 60 := ⟨count_in_set _ _ _, bounded_equivalence_monotone _ _⟩
  obtain ⟨T, hT⟩ : ∃ T : (κ → ℂ) × (κ → ℂ) → Prop, ∀ q, T q ↔ ∀ g : monic_weighted_homogeneous_structure κ (A 5 R) → ℂ, (∀ y, y ∈ Y → eval y (perm_cond_apply g) = 0) →
      dvd_map g q = 0 := ⟨_, fun _ => .rfl⟩
  have := (h3.congr_pred (S' := fun _ q => T q) fun _ => hT).comp
  have h4 : class_bounded_equivalence base_scale_factor (iterated_ack_right_bound le_two_pow_T) (fun _ (c : μ × monic_weighted_homogeneous_structure κ k → ℂ) => (∀ m w, (monomial_to_poly w).degree ≠ k → c (m, w) = 0) ∧
      ((∀ x, x ∈ Y → cauchy_approximation (approx_const c) x ∈ Y') ∧ ∀ q, q ∈ Y' → ∃ x, x ∈ Y ∧ cauchy_approximation (approx_const c) x = q) ∧
      (∀ x, x ∈ Y → ∀ x', x' ∈ Y → (∃ s : ℂ, ¬s = 0 ∧ cauchy_approximation (approx_const c) x' = s • cauchy_approximation (approx_const c) x) → ∃ s : ℂ, ¬s = 0 ∧ x' = s • x) ∧
      ∀ q : (κ → ℂ) × (κ → ℂ), q.1 ∈ Y → T q → (∀ m, dvd_map (fun w => c (m, w)) q = 0) → q.2 = 0) 99 := ⟨count_in_set _ _ _, predicate_approximation_truncation _ _⟩
  refine approx_relation_monotone_approximation_and_algebraic_transfer (h4.congr_pred (S' := fun _ c => good_function_structure_probabilistic_independence_bounds Y Y' k (approx_const c)) fun _ c => ⟨fun g => ⟨fun m => (homogeneous_iff_support_degree _).1 (g.hom m), ⟨fun x m => g.im ▸ ⟨x, m, rfl⟩, fun q m => by rwa [← g.im] at m⟩,
    g.inj, fun q m t z => g.derivative_injectivity _ m _ ((tangent_space_bounded_degree I m _).2 ((hT q).1 t)) fun j => (weight_pn_formula _ _ _).trans (z j)⟩, fun ⟨g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ =>
    ⟨fun m => (homogeneous_iff_support_degree _).2 (g1 m), Set.Subset.antisymm (Set.image_subset_iff.2 g2.1) g2.2, eta2_over_eta3_cubed, fun x m w t z =>
      analytic_zeta_polynomial_dependence_result (x, w) m ((hT _).2 ((tangent_space_bounded_degree I m _).1 t)) fun j => (weight_pn_formula _ _ _).symm.trans (z j)⟩⟩).h ((iterated_ack_right_bound_bounded_by_A1 le_two_pow_T 99).trans_eq (tower_additivity 1 5 R))

theorem linear_combination_of_evaluations (x : κ → ℂ) (m : μ) : ∃ P : MvPolynomial (μ × monic_weighted_homogeneous_structure κ k) ℂ, ∀ c, eval c P = cauchy_approximation (approx_const c) x m :=
  ⟨∑ w, X (m, w) * C (∏ i, x i ^ (w i).1), fun c => by simp [cauchy_approximation, approx_const, mv_polynomial_eval_formula]⟩

theorem small (perturbed_matrix : lifting_specialization_existence) (bounded_vanishing_extends : vanishing_on_orbit_implies_zero) (b : growth_param_conditions R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R) (l : k ≤ R) (y : complex_invariance R (· ∈ Y))
    (y' : complex_invariance R (· ∈ Y')) (z : 0 ∉ Y') {a₀} (g₀ : good_function_structure_probabilistic_independence_bounds Y Y' k a₀) (t_is_divisible_by_p : ∀ c : ℂ → μ × monic_weighted_homogeneous_structure κ k → ℂ, DifferentiableOn ℂ c (ball 0 1) →
      (∀ t ∈ ball (0 : ℂ) 1, good_function_structure_probabilistic_independence_bounds Y Y' k (approx_const (c t))) → ∀ x ∈ Y, ∃ e : ℂ, HasDerivAt (fun t => cauchy_approximation (approx_const (c t)) x) (e • cauchy_approximation (approx_const (c 0)) x) 0) :
    ∃ a : μ → MvPolynomial κ ℂ, (∀ m, (a m).IsHomogeneous k ∧ analytic_path_structure (A 90 R) (a m)) ∧ ∀ x ∈ Y, valid_params_probabilistic_independence_bounds (cauchy_approximation a₀ x) (cauchy_approximation a x) := by
  have G := separation_by_polynomials b n n' l y y'
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : μ × monic_weighted_homogeneous_structure κ k → ℂ, a₀ = approx_const c₀ :=
    ⟨fun p => (a₀ p.1).coeff (monomial_to_poly p.2), funext fun m => (truncation_inverse_of_bounded_degree (g₀.hom m).totalDegree_le).symm⟩
  have B : ∀ j, growth_param_conditions (A j R) := fun j => b.trans (P.bound_A_monotone j R)
  have normal_basis_exists : ∀ j, 6 ≤ j → class_bounded_equivalence base_scale_factor (iterated_ack_right_bound (B j)) (fun _ (c : μ × monic_weighted_homogeneous_structure κ k → ℂ) => good_function_structure_probabilistic_independence_bounds Y Y' k (approx_const c)) 9 ∧ (∀ m, transcendental_witness ℂ (iterated_ack_right_bound (B j))
      (fun p : (μ × monic_weighted_homogeneous_structure κ k → ℂ) × (κ → ℂ) => cauchy_approximation (approx_const p.1) p.2 m) 30) ∧ sc_reaches_class (iterated_ack_right_bound (B j)) (to_lex_ordering ℂ (μ × monic_weighted_homogeneous_structure κ k → ℂ)) 9 ∧
      sc_reaches_class (iterated_ack_right_bound (B j)) (Fintype.card κ) 0 ∧ sc_reaches_class (iterated_ack_right_bound (B j)) k 0 := fun j o => by
    have : sc_reaches_class (iterated_ack_right_bound (B j)) (Fintype.card κ) 0 := ⟨n.trans (P.bound_A_monotone j R)⟩
    have : sc_reaches_class (iterated_ack_right_bound (B j)) (Fintype.card μ) 0 := ⟨n'.trans (P.bound_A_monotone j R)⟩
    have : sc_reaches_class (iterated_ack_right_bound (B j)) k 0 := ⟨l.trans (P.bound_A_monotone j R)⟩
    exact ⟨⟨count_in_set _ _ _, approx_relation_monotone_approximation_and_algebraic_transfer G ((ackermann_level_ordering o R).trans ((iterated_ack_right_bound (B j)).up (Nat.zero_le 9)))⟩, fun m =>
      transcendental_witness.congr_pred (f := fun p : (μ × monic_weighted_homogeneous_structure κ k → ℂ) × (κ → ℂ) => eval p.2 (perm_cond_apply fun w => p.1 (m, w))) ⟨count_in_set _ _ _, filter_add_step _ _⟩ fun _ => rfl, ⟨count_in_set _ _ _⟩, inferInstance, inferInstance⟩
  have val : ∀ x ∈ Y, coordinate_integrality ℂ (A 16 R) x → ∀ i j, cauchy_approximation (approx_const c₀) x j ≠ 0 → vanishing_ideal_cone_geometry (A 20 R) (cauchy_approximation (approx_const c₀) x i / cauchy_approximation (approx_const c₀) x j) := fun x m s i j e => by
    obtain ⟨matrix_right_inverse, matrix_left_inverse, _, _, _⟩ := normal_basis_exists 16 (by omega)
    have := matrix_right_inverse.comp
    have := transcendental_witness.comp₂ (g := fun (c : μ × monic_weighted_homogeneous_structure κ k → ℂ) x => cauchy_approximation (approx_const c) x i) (matrix_left_inverse i)
    have := transcendental_witness.comp₂ (g := fun (c : μ × monic_weighted_homogeneous_structure κ k → ℂ) x => cauchy_approximation (approx_const c) x j) (matrix_left_inverse j)
    have D : complex_invariance (A 1 (A 16 R)) fun p : (κ → ℂ) × ℂ => ∃ c : μ × monic_weighted_homogeneous_structure κ k → ℂ, good_function_structure_probabilistic_independence_bounds Y Y' k (approx_const c) ∧ ¬cauchy_approximation (approx_const c) p.1 j = 0 ∧
      p.2 * cauchy_approximation (approx_const c) p.1 j = cauchy_approximation (approx_const c) p.1 i := valuation_bound_implies_coverage (B 16)
    have c1 : to_lex_ordering ℂ (κ → ℂ) ≤ A 1 (A 16 R) := ackermann_bound_index_leq_A1 (B 16) _
    have c2 : to_lex_ordering ℂ ℂ ≤ A 1 (A 16 R) := ackermann_bound_index_leq_A1 (B 16) _
    rw [tower_additivity] at D c1 c2
    have := ((holds_free_lattice_evaluation.main_K_tensor_ranking_instance _ _ _ (B _) c1 c2 _ D () x (cauchy_approximation (approx_const c₀) x i / cauchy_approximation (approx_const c₀) x j) ⟨c₀, g₀, e, div_mul_cancel₀ _ e⟩).2 ?_).1
    · rw [tower_additivity] at this
      exact tower_additivity 1 19 R ▸ holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 _ _ _ (B _) (c1.trans (ackermann_level_ordering (by omega) R)) (c2.trans (ackermann_level_ordering (by omega) R)) _ _
        (coordinate_integrality_monotone_in_ring s (ackermann_level_ordering (by omega) R)) this ()
    by_contra t
    obtain ⟨P, p2⟩ := linear_combination_of_evaluations (k := k) x i
    obtain ⟨Q, pm_identity⟩ := linear_combination_of_evaluations (k := k) x j
    obtain ⟨γ, r2, minimum_exponential_sum_implies_zero_derivative, e1, fin24_to_fin4_integer_table⟩ := perturbed_matrix _ _ _ P Q (B _) G (by simpa only [p2, pm_identity] using t)
    obtain ⟨e, h⟩ := t_is_divisible_by_p γ r2 minimum_exponential_sum_implies_zero_derivative x m
    simp only [p2, pm_identity] at fin24_to_fin4_integer_table e1
    exact fin24_to_fin4_integer_table ((((hasDerivAt_pi.1 h i).div (hasDerivAt_pi.1 h j) e1).deriv).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring))
  obtain ⟨matrix_right_inverse, matrix_left_inverse, _, _, _⟩ := normal_basis_exists 20 (by omega)
  have := matrix_right_inverse.comp
  have : ∀ p : {p : (κ → ℂ) × ℂ × μ × μ // coordinate_integrality ℂ (A 20 R) p.1 ∧ vanishing_ideal_cone_geometry (A 20 R) p.2.1 ∧ p.2.1 * cauchy_approximation (approx_const c₀) p.1 p.2.2.2 = cauchy_approximation (approx_const c₀) p.1 p.2.2.1},
      class_bounded_equivalence base_scale_factor (iterated_ack_right_bound (B 20)) (fun _ (c : Unit × (μ × monic_weighted_homogeneous_structure κ k → ℂ)) => p.1.2.1 * cauchy_approximation (approx_const c.2) p.1.1 p.1.2.2.2 = cauchy_approximation (approx_const c.2) p.1.1 p.1.2.2.1) 50 := by
    rintro ⟨⟨x, w, i, j⟩, s1, s2, -⟩
    have : algebraic_element ℂ (iterated_ack_right_bound (B 20)) x 0 := ⟨s1⟩
    have : algebraic_element ℂ (iterated_ack_right_bound (B 20)) w 0 := ⟨fun _ => s2⟩
    have := transcendental_witness.comp₂ (g := fun (c : μ × monic_weighted_homogeneous_structure κ k → ℂ) x => cauchy_approximation (approx_const c) x i) (matrix_left_inverse i)
    have := transcendental_witness.comp₂ (g := fun (c : μ × monic_weighted_homogeneous_structure κ k → ℂ) x => cauchy_approximation (approx_const c) x j) (matrix_left_inverse j)
    exact ⟨count_in_set _ _ _, bounded_equivalence_monotone _ _⟩
  have D := valuation_bound_implies_coverage (B 20) (h := class_bounded_equivalence.tower_le_prod (S := fun _ (c : Unit × (μ × monic_weighted_homogeneous_structure κ k → ℂ)) => good_function_structure_probabilistic_independence_bounds Y Y' k (approx_const c.2)) (h' := class_bounded_equivalence.h_interval_integ (h := this)))
  have c1 : to_lex_ordering ℂ (μ × monic_weighted_homogeneous_structure κ k → ℂ) ≤ A 1 (A 20 R) := ackermann_bound_index_leq_A1 (B 20) _
  have c2 : Fintype.card κ * k ≤ A 1 (A 20 R) := ackermann_bound_index_leq_A1 (B 20) _
  rw [tower_additivity] at D c1 c2
  obtain ⟨c, ⟨g, h⟩, r⟩ := (holds_free_lattice_evaluation.main_K_tensor_ranking_instance Unit _ _ (B _) (Nat.zero_le _) c1 _ D () () c₀ ⟨g₀, fun p => p.2.2.2⟩).1
  rw [tower_additivity] at r
  have s := holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 _ _ _ (B _) (Nat.zero_le _) (c1.trans (ackermann_level_ordering (by omega) R)) _ _ (fun j => Empty.elim j) r
  rw [tower_additivity] at s
  have nz : ∀ {a}, good_function_structure_probabilistic_independence_bounds Y Y' k a → ∀ x ∈ Y, ∃ j, cauchy_approximation a x j ≠ 0 := fun g x m => Function.ne_iff.1 fun e => z (g.im ▸ ⟨x, m, e⟩)
  refine ⟨approx_const c, fun m => ⟨g.hom m, coefficients_bounded_implies_height_bound (fun w => elem_pred_monotone (s ((m, w), ())) (ackermann_level_ordering (by omega) R)) (c2.trans (ackermann_level_ordering (by omega) R))⟩, fun x m => ?_⟩
  have basis_product : ∀ i j, cauchy_approximation (approx_const c₀) x i * cauchy_approximation (approx_const c) x j = cauchy_approximation (approx_const c₀) x j * cauchy_approximation (approx_const c) x i := fun i j => by
    obtain ⟨_, _, _, _, _⟩ := normal_basis_exists 6 le_rfl
    have := bounded_vanishing_extends κ (A 7 R) (· ∈ Y) (approx_const c₀ i * approx_const c j - approx_const c₀ j * approx_const c i) (B _) (n.trans (P.bound_A_monotone _ R)) (rho_fixes_matrix_kappa y (P.bound_A_monotone _ R))
      ((((g₀.hom i).mul (g.hom j)).sub ((g₀.hom j).mul (g.hom i))).totalDegree_le.trans ((ackermann_bound_index_leq_A1 (B 6) _).trans_eq (tower_additivity 1 6 R)))
      (fun x m s => ?_) x m
    · rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
      exact this
    rw [tower_additivity] at s
    obtain ⟨o, e⟩ := nz g₀ x m
    have u := fun i => h ⟨(x, _, i, o), coordinate_integrality_monotone_in_ring s (ackermann_level_ordering (by omega) R), val x m s i o e, div_mul_cancel₀ _ e⟩
    have u1 := u i
    have double_submodule_via_product := u j
    simp only [cauchy_approximation] at u1 double_submodule_via_product e
    rw [map_sub, map_mul, map_mul, ← u1, ← double_submodule_via_product]
    ring
  obtain ⟨o, e⟩ := nz g₀ x m
  obtain ⟨o', e'⟩ := nz g x m
  refine ⟨cauchy_approximation (approx_const c) x o / cauchy_approximation (approx_const c₀) x o, div_ne_zero (fun q => mul_ne_zero e e' ((basis_product o o').trans (by rw [q, mul_zero]))) e, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff e, mul_comm, basis_product, mul_comm]

end fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.jacobian_criterion_structure

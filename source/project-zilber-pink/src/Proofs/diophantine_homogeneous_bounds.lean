import Proofs.product_norm_lower_bound
import Proofs.homogeneous_poly_representation
import Proofs.integrality_symplectic_height

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.diophantine_homogeneous_fraction_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K MvPolynomial Matrix almost_complex_lattice_automorphic.W.weighted_homogeneous_constructions almost_complex_lattice_automorphic.smoothness_elimination_density.A almost_complex_lattice_automorphic.smoothness_elimination_density.K almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open W (Int is_good_basis derivation_as_end)
open matrix_determinant_diophantine_approximation.strong_group_action_data (equivariant_function_characterization_filtered_ring_approximation)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M w r j h Δ N δ : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} {f : vec_2 D.n ℝ → ℂ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ}
  {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ}
theorem constant_function_on_domain (mul_e2_eq_self : divisibility_base_property) (m0 : 0 < M) (ad_J_is_idempotent_cubed : 3 ∣ M) (hf : D.symplectic_change_of_basis M 0 f) : ∃ c, ∀ y ∈ D.X, f y = c := by
  obtain ⟨_, θ, _, b⟩ := mul_e2_eq_self D M m0 ad_J_is_idempotent_cubed
  obtain ⟨k, -, hk⟩ := b.full
  obtain ⟨P, p, e⟩ := (hk 0 f).1 hf
  exact ⟨_, fun y m => by rw [e y m, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 p.totalDegree_le), eval_C]⟩
theorem max_bound_bounded_arithmetic_instances_3_2 {k : ℕ} (inverse_determinant_scalar : ∀ n (f : _ → Fin n → ℂ), (∀ i, D.symplectic_change_of_basis M k (f · i)) → alternating_bilinear_trace_nondegenerate D f → n ≤ N) : ∃ n ≤ N, (∃ η : _ → Fin n → ℂ,
    (∀ i, D.symplectic_change_of_basis M k (η · i)) ∧ alternating_bilinear_trace_nondegenerate D η) ∧ ∀ η : _ → Fin n → ℂ, (∀ i, D.symplectic_change_of_basis M k (η · i)) → alternating_bilinear_trace_nondegenerate D η → ∀ f, D.symplectic_change_of_basis M k f →
      ∃ c : Fin n → ℂ, ∀ y ∈ D.X, f y = ∑ i, c i * η y i := by
  classical
  let P := fun n => ∃ η : _ → Fin n → ℂ, (∀ i, D.symplectic_change_of_basis M k (η · i)) ∧ alternating_bilinear_trace_nondegenerate D η
  refine ⟨_, Nat.findGreatest_le (P := P) N, Nat.findGreatest_spec (P := P) N.zero_le ⟨fun _ => 0, (·.elim0), linearIndependent_empty_type⟩,
    fun η a b f hf => ?_⟩
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := fun i (y : D.X) => η y i) (x := fun y => f y)).1 (by_contra fun n => by
    have p : P (_ + 1) := ⟨fun y => Fin.cons (f y) (η y), fun i => by cases i using Fin.cases; exacts [hf, a _], by
      unfold alternating_bilinear_trace_nondegenerate
      convert LinearIndependent.finCons b n using 1
      funext i
      cases i using Fin.cases <;> rfl⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (p.elim fun g u => inverse_determinant_scalar _ g u.1 u.2) p)
  exact ⟨c, fun y m => by simpa using (congrFun e ⟨y, m⟩).symm⟩
theorem diophantine_approximation_data_diophantine_homogeneous_fraction_bounds.wt (S : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D M w z) (mul_e2_eq_self : divisibility_base_property) {n : ℕ} {η : _ → Fin n → ℂ} (h0 : 0 < h) (a : ∀ i, D.symplectic_change_of_basis M (w * h) (η · i))
    (b : ∀ f, D.symplectic_change_of_basis M (w * h) f → ∃ c : Fin n → ℂ, ∀ y ∈ D.X, f y = ∑ i, c i * η y i)
    (dec : ∀ j f, D.symplectic_change_of_basis M (w * j) f → ∃ (m : ℕ) (d : Fin m → ℕ) (c : Fin m → MvPolynomial (Fin r) ℂ) (φ : Fin m → _ → ℂ),
      (∀ t, d t ≤ h ∧ (c t).IsHomogeneous (j - d t) ∧ D.symplectic_change_of_basis M (w * d t) (φ t)) ∧ ∀ y ∈ D.X, f y = ∑ t, eval (z y) (c t) * φ t y) :
    good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M η (w * h) := by
  have p1 : ∀ f, D.symplectic_change_of_basis M (w * h) f → ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous 1 ∧ ∀ y ∈ D.X, f y = eval (η y) P := fun f hf =>
    (b f hf).elim fun c e => ⟨_, linear_form_is_homogeneous_one_algebraic_dependence_evaluation (fun p : Unit × _ => c p.2) (), fun y m => (e y m).trans (eval_linear_form_eq_linear_form_eval (fun p : Unit × _ => c p.2) (η y) ()).symm⟩
  have k : ∀ d ≤ h, ∀ φ, D.symplectic_change_of_basis M (w * d) φ → ∀ i (c : MvPolynomial (Fin r) ℂ), c.IsHomogeneous (h - d + h * i) →
      ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (i + 1) ∧ ∀ y ∈ D.X, eval (z y) c * φ y = eval (η y) P := fun d l φ q i => by
    induction i with
    | zero => exact fun c u => p1 _ (by simpa only [← mul_add, mul_zero, add_zero, Nat.sub_add_cancel l] using bounded_fn_mul (S.ev u) q)
    | succ i ih =>
      intro c u
      rw [← mem_homogeneousSubmodule, mul_add_one, ← add_assoc, ← homogeneousSubmodule_one_pow, pow_add, homogeneousSubmodule_one_pow,
        homogeneousSubmodule_one_pow] at u
      refine Submodule.mul_induction_on (C := fun c => ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (i + 1 + 1) ∧
        ∀ y ∈ D.X, eval (z y) c * φ y = eval (η y) P) u (fun c u c' u' => ?_) fun c c' ⟨P, u, v⟩ ⟨P', u', v'⟩ =>
          ⟨_, u.add u', fun y m => by rw [map_add, add_mul, v y m, v' y m, map_add]⟩
      obtain ⟨⟨P, u, v⟩, P', u', v'⟩ := And.intro (ih c u) (p1 _ (S.ev u'))
      exact ⟨_, u.mul u', fun y m => by rw [map_mul, mul_right_comm, v y m, map_mul, ← v' y m]⟩
  refine ⟨Nat.mul_pos S.w_is_grade_zero h0, fun j f => ⟨fun hf => ?_, fun ⟨P, p, e⟩ => bounded_fn_congr (bounded_fn_weighted_homogeneous_eval (wt := 1) (by simpa using a) p) e⟩⟩
  obtain _ | j := j
  · exact (constant_function_on_domain mul_e2_eq_self S.m0 S.ad_J_is_idempotent_cubed hf).elim fun c e => ⟨C c, isHomogeneous_C _ c, fun y m => (e y m).trans (eval_C c).symm⟩
  obtain ⟨m, d, c, φ, e1, e2⟩ := dec _ f (mul_assoc w h _ ▸ hf)
  choose P u v using fun t => k _ (e1 t).1 _ (e1 t).2.2 j _ (by
    convert (e1 t).2.1 using 1
    have := (e1 t).1
    rw [mul_add_one]; omega)
  exact ⟨_, IsHomogeneous.sum Finset.univ P _ fun t _ => u t, fun y m => by simp only [e2 y m, v _ y m, map_sum]⟩
variable (c : local_chart_structure_nonvanishing_interpolation D β cd)
include c
theorem diophantine_approximation_data_diophantine_homogeneous_fraction_bounds.exists_nonindep_polynomial (S : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D M w z) {A₀ : Matrix (Fin (derivation_as_end D + 1)) (Fin r) ℂ} (ind : is_good_basis D.X fun y => A₀ *ᵥ z y)
    (it : ∀ k f, D.symplectic_change_of_basis M (w * k) f → Int D.X Set.univ k f fun y => A₀ *ᵥ z y) (hf : D.symplectic_change_of_basis M (w * j) f)
    (dg : filtered_ring_structure_witt_verschiebung_filtration D.X (option_degree_weight j) (fun y o => o.elim (f y) (z y)) (derivation_as_end D) Δ) : ∃ n ≤ Δ * (derivation_as_end D + 1) ^ derivation_as_end D, ∃ p : ℕ → MvPolynomial (Fin r) ℂ,
      (∀ i, (p i).IsHomogeneous ((n - i) * j)) ∧ ∀ y ∈ D.X, f y ^ n + ∑ i : Fin n, eval (z y) (p i) * f y ^ (i : ℕ) = 0 := by
  have witt_trunc_lift := S.witt_trunc_lift hf
  have := c.affine_set witt_trunc_lift.theta_specialization
  let g : Fin (derivation_as_end D + 1) → MvPolynomial (Option (Fin r)) ℂ := fun o => ∑ i, C (A₀ o i) * X (some i)
  have g1 : ∀ o, IsWeightedHomogeneous (option_degree_weight j) (g o) 1 := fun o => IsWeightedHomogeneous.sum _ _ _ fun i _ =>
    (isWeightedHomogeneous_C _ _).mul (isWeightedHomogeneous_X ℂ _ (some i))
  have g2 : (fun y o => eval (fun o : Option _ => o.elim (f y) (z y)) (g o)) = fun y => A₀ *ᵥ z y := by
    funext y o; simp [g, mulVec, dotProduct]
  obtain ⟨-, n, n1, H, monomial_to_poly, dvd_map⟩ := base_case_zero_index dg _ ((alg_indep_iff_poly_vanishes g1).2 (g2 ▸ ind)) j (fun o => o.elim (X none) g)
    (fun o => by cases o; exacts [isWeightedHomogeneous_X ℂ _ none, g1 _]) fun T t s => gen T fun o =>
      special_set_implies_condition (a := 1) (k := option_degree_weight j o) g1 ((one_mul (option_degree_weight j o)).symm ▸ isWeightedHomogeneous_X ℂ _ o) (by
        rw [g2]; simpa only [eval_X] using it _ _ (witt_trunc_lift.theta_specialization o)) t s
  refine ⟨n, n1, fun i => aeval (L fun p => A₀ p.1 p.2) ((optionEquivLeft ℂ _ H).coeff i), fun i => aeval_preserves_homogeneity_algebraic_dependence_evaluation _ (monomial_to_poly.co i), fun y m => ?_⟩
  have := (mv_to_univariate_eval_pointwise H _).trans ((aeval_evaluation_formula _ _ H).symm.trans (cayley_transform_equation.1 ((dvd_map H).2 dvd_rfl) (fun o : Option _ => o.elim (f y) (z y)) ⟨y, m, 1, by simp⟩))
  rw [closure_transfer_across_spans, Polynomial.eval_map, monomial_to_poly.mon.as_sum, monomial_to_poly.deg, show _ ∘ some = _ from congrFun g2 y, Finset.sum_range] at this
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Option.elim, eval_X] at this
  simp only [aeval_linear_form_commutes]
  exact this
theorem predicate_monotone_in_radius_v2 {g : vec_2 D.n ℝ → ℂ} (a : D.smooth_decay_condition f) (b : D.smooth_decay_condition g) (n : ∃ y ∈ D.X, g y ≠ 0) (e : ∀ y ∈ D.X, g y ≠ 0 → f y = 0) : ∀ y ∈ D.X, f y = 0 := by
  exact (c.minimal_primes_degree_bound a b fun y m => mul_eq_zero.2 (or_iff_not_imp_right.2 (e y m))).resolve_right fun k => n.elim fun y m => m.2 (k y m.1)
theorem diophantine_approximation_data_diophantine_homogeneous_fraction_bounds.galois_descent_from_polynomial_parametrization (S : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D M w z) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (reflection_fixes_v : descent_approximation_framework.holomorphic_division_lemma_descent_approximation_framework_2) (mul_e2_eq_self : divisibility_base_property) (f1 : descent_approximation_framework.matrix_interpolation_property_descent_approximation_framework) {F : ℕ → ℕ} (g : fast_growing_structure F) {B m : ℕ}
    (Q : good_bound_structure_approximation_hypotheses_valuation_definitions F D B) (power_bound_formula : M ≤ B) (m0 : 0 < m) (m1 : m ≤ B) (w_of_EE_identity : w ≤ F^[4] B) (r1 : r ≤ F^[4] B) (va : Val F^[9] D B z) :
    ∃ (w r : ℕ) (η : _ → Fin r → ℂ), m ∣ w ∧ w + r ≤ iterate_99 F B ∧ good_eta_pair D M w η ∧ Val (iterate_99 F) D B η := by
  classical
  have f_preserves_bound := Q.sd.1
  have up : ∀ j B', B ≤ B' → B ≤ F^[j] B' := fun j B' b => b.trans (iterate_monotone_in_steps g j.zero_le B')
  have : sc_reaches_class (sc_from_growth g f_preserves_bound) w 4 := ⟨w_of_EE_identity⟩
  have : sc_reaches_class (sc_from_growth g f_preserves_bound) M 0 := ⟨power_bound_formula⟩
  have : sc_reaches_class (sc_from_growth g f_preserves_bound) m 0 := ⟨m1⟩
  have : sc_reaches_class (sc_from_growth g f_preserves_bound) D.n 0 := ⟨Q.sd.2.1.1⟩
  have : sc_reaches_class (sc_from_growth g f_preserves_bound) (derivation_as_end D) 0 := ⟨descent_approximation_framework.filtered_ring_approximation.le_dim.trans Q.sd.2.1.1⟩
  have : sc_reaches_class (sc_from_growth g f_preserves_bound) (F (F^[2] B)) 3 := ⟨le_rfl⟩
  have approximation_condition_torus_fourier_theta_series := descent_approximation_framework.filtered_ring_approximation.compatible_structure_canonical_family (D := D) S.m0 S.ad_J_is_idempotent_cubed
  have inverse_determinant_scalar := fun k n (f : _ → Fin n → ℂ) (a : ∀ i, D.symplectic_change_of_basis M k (f · i)) =>
    Q.dim _ (up 2 B le_rfl) _ k n f (subgroup_index_bound_monotone_in_ring approximation_condition_torus_fourier_theta_series (count_in_set (sc_from_growth g f_preserves_bound) _ 2)) fun i => equivariant_function_characterization_filtered_ring_approximation.2 (a i)
  have dg : ∀ (σ : Type) wt (u : _ → σ → ℂ), (∀ o, D.symplectic_change_of_basis M (w * wt o) (u · o)) → filtered_ring_structure_witt_verschiebung_filtration D.X wt u (derivation_as_end D) (F (F^[2] B) * w ^ derivation_as_end D) :=
    fun σ wt u a j n P p q => (inverse_determinant_scalar _ n (fun y i => eval (u y) (P i)) (fun i => bounded_fn_weighted_homogeneous_eval a (p i)) q).trans (by
      rw [mul_assoc, ← mul_pow, mul_add_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left S.w_is_grade_zero _) _))
  obtain ⟨A₀, ind, it⟩ := f1 D M w r z S.m0 S.ad_J_is_idempotent_cubed S.w_is_grade_zero S.theta_specialization S.extract_witness_from_existential_bounded_field_degree_framework
  replace it := fun k f (a : D.symplectic_change_of_basis M (w * k) f) => it _ _ k f approximation_condition_torus_fourier_theta_series (equivariant_function_characterization_filtered_ring_approximation.2 a)
  obtain ⟨δ, 𝒟, intermediate_field_witness, d1, d0, nm⟩ := seminorm_structure.iterated_ackermann_bound_integral_element_scaling_ackermann _ _ _ _ D.X z (fun j j' P P' a b e => c.minimal_primes_degree_bound (S.ev a).1.1 (S.ev b).1.1 fun y m =>
    (map_mul _ _ _).symm.trans (e y m)) (dg _ 1 z (by simpa using S.theta_specialization)) ⟨A₀, ind⟩
  have eq := fun j f (a : D.symplectic_change_of_basis M (w * j) f) => S.exists_nonindep_polynomial c ind it a (dg _ _ _ (S.witt_trunc_lift a).theta_specialization)
  have main_hypotheses_chain_one_2 : sc_reaches_class (sc_from_growth g f_preserves_bound) (F (F^[2] B) * w ^ derivation_as_end D * (derivation_as_end D + 1) ^ derivation_as_end D) 7 := ⟨count_in_set _ _ 7⟩
  beta_reduce at nm
  generalize F (F^[2] B) * w ^ derivation_as_end D * (derivation_as_end D + 1) ^ derivation_as_end D = n₀ at main_hypotheses_chain_one_2 eq nm intermediate_field_witness
  have h_bound_2 : sc_reaches_class (sc_from_growth g f_preserves_bound) ((ack 5)^[8] (n₀ + derivation_as_end D + 16)) 10 := ⟨((ack_mono_right 6).le_iterate_of_le (fun y => ack_mono_left y
    (by omega : 5 ≤ 6)) 8 _).trans ((ackermann_level_ordering (by omega : 8 ≤ 9) _).trans ((g.le _).trans ((g.mono (count_in_set (sc_from_growth g f_preserves_bound) _ 9)).trans ((sc_from_growth g f_preserves_bound).bounded_succ_instance 9).ge)))⟩
  generalize (ack 5)^[8] (n₀ + derivation_as_end D + 16) = N₀ at h_bound_2 nm
  obtain ⟨h, hh⟩ : ∃ h, h = m * (N₀ + 1) := ⟨_, rfl⟩
  have h1 : N₀ < h := hh ▸ Nat.le_mul_of_pos_left _ m0
  have : sc_reaches_class (sc_from_growth g f_preserves_bound) h 12 := ⟨hh ▸ count_in_set _ _ 12⟩
  have dec : ∀ j f, D.symplectic_change_of_basis M (w * j) f → (∃ (m : ℕ) (d : Fin m → ℕ) (c : Fin m → MvPolynomial (Fin r) ℂ) (φ : Fin m → _ → ℂ),
      (∀ t, d t ≤ h ∧ (c t).IsHomogeneous (j - d t) ∧ D.symplectic_change_of_basis M (w * d t) (φ t)) ∧ ∀ y ∈ D.X, f y = ∑ t, eval (z y) (c t) * φ t y) ∧
      ∃ R : MvPolynomial (Fin r) ℂ, R.IsHomogeneous (δ + j) ∧ ∀ y ∈ D.X, eval (z y) R = f y * eval (z y) 𝒟 := fun j f a => by
    obtain ⟨i, P, P', p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := S.tower_existence_from_integrality c mul_e2_eq_self (fun k f a => matrix_vector_int_bound (it k f a)) a
    obtain ⟨m, d, e, R, e1, e2⟩ := nm j f i P P' (matrix_vector_int_bound (it j f a)) p1 p2 two_pow_le_ack_three pow_four_le_two_pow
    choose φ g_inverse_lipschitz eventually_property_c_at_top using fun t => S.lifted_char_poly_eval c cn h_algebra_closure_prop reflection_fixes_v (e1 t).2.2.2.1 d1 d0 (e1 t).2.2.2.2
    have bounded_height_and_index_main_implication : D.smooth_decay_condition fun y => f y - ∑ t, eval (z y) (e t) * φ t y := (theta_submodule D).sub_mem a.1.1
      (sum_preserves_S _ fun t => (bounded_fn_mul (S.ev (e1 t).2.2.1) (g_inverse_lipschitz t)).1).1
    have nonzero_weight_existence_main_implication_chains_2 := fun y m => sub_eq_zero.1 (predicate_monotone_in_radius_v2 c bounded_height_and_index_main_implication (S.ev d1).1.1 d0 (fun y m n => (mul_eq_zero.1 (predicate_monotone_in_radius_v2 c ((theta_submodule D).mul_mem bounded_height_and_index_main_implication (S.ev d1).1.1)
      (S.ev p2).1.1 two_pow_le_ack_three (fun y m n => by
        simp only [Pi.mul_apply, sub_mul, e2 y m n, Finset.sum_mul, eventually_property_c_at_top _ y m, mul_assoc, sub_self]) y m)).resolve_right n) y m)
    refine ⟨⟨m, d, e, φ, fun t => ⟨(e1 t).1.trans h1.le, (e1 t).2.2.1, g_inverse_lipschitz t⟩, nonzero_weight_existence_main_implication_chains_2⟩, ∑ t, e t * R t, IsHomogeneous.sum _ _ _ fun t _ => ?_,
      fun y m => by simp only [map_sum, map_mul, nonzero_weight_existence_main_implication_chains_2 y m, Finset.sum_mul, eventually_property_c_at_top _ y m, mul_assoc]⟩
    convert (e1 t).2.2.1.mul (e1 t).2.2.2.1 using 1
    have := (e1 t).2.1
    omega
  obtain ⟨r₀, r2, ⟨h_complexity_nn, a1, a2⟩, sp⟩ := max_bound_bounded_arithmetic_instances_3_2 (inverse_determinant_scalar (w * h))
  have : sc_reaches_class (sc_from_growth g f_preserves_bound) r₀ 16 := ⟨r2.trans (count_in_set _ _ 16)⟩
  choose n n1 p p1 p2 using fun t => eq h _ (a1 t)
  choose R bad_reduction_condition galois_root_adjoin using fun t => (dec h _ (a1 t)).2
  obtain ⟨N, hN⟩ : ∃ N, N = (n₀ + h + 1) * (n₀ + 1) := ⟨_, rfl⟩
  have : sc_reaches_class (sc_from_growth g f_preserves_bound) N 15 := ⟨hN ▸ count_in_set _ _ 15⟩
  have height_bound_implications : ∀ t, (δ + h) * n t + (δ + h) + n t < N := fun t => by
    nlinarith [Nat.mul_le_mul (Nat.add_le_add_right intermediate_field_witness h) (n1 t), n1 t]
  have N2 : δ + h < N := by nlinarith [Nat.zero_le ((n₀ + h + 1) * n₀)]
  have l : ∀ t, n t ≤ N := fun t => by have := height_bound_implications t; omega
  obtain ⟨u₁, u1⟩ := homogeneous_poly_representable (N := N) d1 (by omega)
  choose sum_problem_instance_parameters double_submodule_via_product using fun t => homogeneous_poly_representable (bad_reduction_condition t) N2
  choose u₃ triple_product_of_t_minus_one_is_zero using fun t (i : Fin N) => homogeneous_poly_representable (N := N) (p1 t i) (by
    nlinarith [height_bound_implications t, Nat.mul_le_mul_right h (Nat.sub_le (n t) i), Nat.zero_le (δ * n t)])
  choose s s0 s1 using fun y : {y // main_structure_valuation_subgroup_factorization D (F (F^[16] B)) y} => (va _ ((up 16 B le_rfl).trans (eval_le_constant_bound g _)) y y.2).2
  have span_inclusion : ∀ j ≤ N, ∀ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j → ((∀ y : D.X, eval (z y) P = 0) ↔ ∀ y, eval (s y • z y) P = 0) :=
    fun j l P a => ⟨fun e y => by rw [homogeneous_eval_scalar_mul a, e ⟨y, y.2.1.1⟩, mul_zero], fun e y => Q.bounded_vanishing_extends _ (up 16 B le_rfl) _ _
      ((Nat.mul_le_mul_left w l).trans (count_in_set (sc_from_growth g f_preserves_bound) _ 16)) _ (subgroup_index_bound_monotone_in_ring approximation_condition_torus_fourier_theta_series (count_in_set (sc_from_growth g f_preserves_bound) _ 16)) (equivariant_function_characterization_filtered_ring_approximation.2 (S.ev a)) (fun y m =>
        (mul_eq_zero.1 ((homogeneous_eval_scalar_mul a _ _).symm.trans (e ⟨y, m⟩))).resolve_left (pow_ne_zero _ (s0 _))) y y.2⟩
  have t1 := fun t => (le_of_add_le_left (le_of_add_le_left (height_bound_implications t).le))
  obtain ⟨⟨v₁, v₂, v₃⟩, v1, v2⟩ := (polynomial_system_condition.transpose_2 (l := l) (x := fun y : D.X => z y) (p := (u₁, sum_problem_instance_parameters, u₃)) ⟨fun e => d0.elim fun y m => m.2 (u1 ▸ e ⟨y, m.1⟩),
    fun a e => funext (Fintype.linearIndependent_iff.1 a2 a (funext fun y => by
      simpa using predicate_monotone_in_radius_v2 c (bounded_fn_sum Finset.univ fun t _ => bounded_fn_smul (a t) (a1 t)).1.1 (S.ev d1).1.1 d0 (fun y m n => mul_right_cancel₀ n (by
        simpa only [double_submodule_via_product, galois_root_adjoin _ y m, Finset.sum_mul, mul_assoc, zero_mul] using e ⟨y, m⟩)) y y.2)), fun t y => by
      rw [← zero_mul (eval (z y) 𝒟 ^ n t), ← p2 t y y.2, add_mul, Finset.sum_mul]
      simp only [u1, double_submodule_via_product, galois_root_adjoin _ _ y.2, mul_pow]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [show ad_mul_vec_swap_right ((n t - i) * h) _ = p t i from triple_product_of_t_minus_one_is_zero t (i.castLE (l t)), ← pow_mul_pow_sub (eval (z y) 𝒟) i.2.le]
      ring⟩ t1 N2.le span_inclusion).leaf_2 (R := F^[26] B) ((sc_from_growth g f_preserves_bound).f_preserves_bound 26) ((Fintype.card_fin r).le.trans (r1.trans (iterate_monotone_in_steps g (by omega) B)))
    (count_in_set (sc_from_growth g f_preserves_bound) _ 26) (count_in_set (sc_from_growth g f_preserves_bound) _ 26) fun y i => s1 y i.1
  obtain ⟨v3, bound_g_by_beta_J, height_one_spectrum_at_five⟩ := v1.transpose_2 (x' := fun y : D.X => z y) t1 N2.le fun j l P a => (span_inclusion j l P a).symm
  replace v3 : ∃ y ∈ D.X, eval (z y) (ad_mul_vec_swap_right δ v₁) ≠ 0 := by simpa using v3
  have v6 : ∀ t, ∀ y ∈ D.X, ∀ τ, eval (z y) (ad_mul_vec_swap_right δ v₁) ≠ 0 → eval (z y) (ad_mul_vec_swap_right (δ + h) (v₂ t)) = τ * eval (z y) (ad_mul_vec_swap_right δ v₁) →
      τ ^ n t + ∑ i : Fin (n t), eval (z y) (ad_mul_vec_swap_right ((n t - i) * h) (v₃ t (i.castLE (l t)))) * τ ^ (i : ℕ) = 0 := fun t y m τ a e => by
    refine mul_right_cancel₀ (pow_ne_zero (n t) a) ?_
    rw [zero_mul, ← height_one_spectrum_at_five t ⟨y, m⟩, add_mul, Finset.sum_mul]
    simp only [e, mul_pow]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← pow_mul_pow_sub (eval (z y) (ad_mul_vec_swap_right δ v₁)) i.2.le]
    ring
  choose η bound_iterated k_leq_R_bound using fun t => S.lifted_char_poly_eval c cn h_algebra_closure_prop reflection_fixes_v (homogenize_is_homogeneous_homogenize_polynomial_ideal _ (v₂ t)) (homogenize_is_homogeneous_homogenize_polynomial_ideal _ v₁) v3 (cauchy_seq_rat_is_int (fun i => homogenize_is_homogeneous_homogenize_polynomial_ideal _ _) fun y m =>
    v6 t y m.1 _ m.2 (div_mul_cancel₀ _ m.2).symm)
  have card_le_two_pow_T : alternating_bilinear_trace_nondegenerate D fun y t => η t y := Fintype.linearIndependent_iff.2 fun a e => congrFun (bound_g_by_beta_J a fun y => by
    simpa [k_leq_R_bound _ _ y.2, ← mul_assoc, ← Finset.sum_mul] using Or.inl (by simpa using congrFun e y))
  have block_matrix_assembly := sp _ bound_iterated card_le_two_pow_T
  refine ⟨w * h, r₀, fun y t => η t y, (hh ▸ dvd_mul_right m _ : m ∣ h).mul_left w, count_in_set (sc_from_growth g f_preserves_bound) _ 99,
    ⟨card_le_two_pow_T, S.wt mul_e2_eq_self (by omega) bound_iterated block_matrix_assembly fun j f a => (dec j f a).1⟩, fun B' b y k => ?_⟩
  obtain ⟨z0, σ, h_prime_order, σ1⟩ := va B' b y k
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
  obtain ⟨a, e⟩ := block_matrix_assembly _ (mul_comm h w ▸ power_of_bounded_function_q_submodule_and_formal_series (S.theta_specialization i) h)
  have monomial_to_poly : ∀ x j, x ≤ F^[j] B → j ≤ 33 → x ≤ F^[33] B' := fun x j a l => a.trans ((iterate_is_monotone g j b).trans (iterate_monotone_in_steps g l B'))
  refine ⟨fun o => pow_ne_zero h hi (by simp [e y k.1.1, show ∀ t, η t y = 0 from congrFun o]), σ ^ h, pow_ne_zero h h_prime_order, fun t =>
    elem_pred_monotone (factorization_exponent_stability_result (c := fun i : Fin (n t) => v₃ t (i.castLE (l t))) (x := σ • z y) (e := fun i => (n t - i) * h) (le_trans f_preserves_bound (up 33 B' b))
      ((Fintype.card_fin r).le.trans (monomial_to_poly _ 4 r1 (by omega))) (monomial_to_poly _ 15 (count_in_set (sc_from_growth g f_preserves_bound) _ 15) (by omega))
      ((l t).trans (monomial_to_poly _ 15 (count_in_set (sc_from_growth g f_preserves_bound) _ 15) (by omega))) (fun q => elem_pred_monotone (v2 (.inr (.inr (t, q.1.castLE (l t), q.2))))
        (monomial_to_poly _ 33 ((iterate_bound_by_F_independence_tower g 7 _).trans (Function.iterate_add_apply F 7 26 B).ge) le_rfl)) (fun q => elem_pred_monotone (σ1 q.1) (iterate_monotone_in_steps g (by omega) B')) ?_)
      ((iterate_bound_by_F_independence_tower g 3 _).trans ((Function.iterate_add_apply F 3 33 B').ge.trans (iterate_monotone_in_steps g (by omega) B')))⟩
  rw [← mul_zero ((σ ^ h) ^ n t), ← predicate_monotone_in_radius_v2 c ((theta_submodule D).add_mem (power_of_bounded_function_q_submodule_and_formal_series (bound_iterated t) (n t)).1.1 (sum_preserves_S _ fun i => (bounded_fn_mul (S.ev (homogenize_is_homogeneous_homogenize_polynomial_ideal _ _))
    (power_of_bounded_function_q_submodule_and_formal_series (bound_iterated t) _)).1).1) (S.ev (homogenize_is_homogeneous_homogenize_polynomial_ideal δ v₁)).1.1 v3 (fun y m a => v6 t y m _ a (k_leq_R_bound t y m)) y k.1.1, Pi.add_apply, mul_add,
    Finset.mul_sum, mul_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [homogeneous_eval_scalar_mul (homogenize_is_homogeneous_homogenize_polynomial_ideal _ _), mul_comm _ h, pow_mul, ← pow_sub_mul_pow (σ ^ h) i.2.le]
  ring
omit c in
theorem pull (mul_e2_eq_self : divisibility_base_property) (commutator_x : smoothness_elimination_density.m_def_5) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (reflection_fixes_v : descent_approximation_framework.holomorphic_division_lemma_descent_approximation_framework_2) (f1 : descent_approximation_framework.matrix_interpolation_property_descent_approximation_framework) (good_dim : bounded_ratio_property) (algebraicity_transfer : bounded_entry_prop)
    {F : ℕ → ℕ} (g : fast_growing_structure F) : rational_pullback_bounds_axioms F := by
  intro D R Q s B b M m v m0 m1
  obtain ⟨β, hβ⟩ := (commutator_x D).1
  obtain ⟨cd, c⟩ := smoothness_elimination_density.K.ex commutator_x hβ
  obtain ⟨Γ, l, k, r, u, S⟩ := s B b M v
  obtain ⟨w, r, z, S, w_of_EE_identity, r1, va⟩ := conditional_mid cn h_algebra_closure_prop good_dim algebraicity_transfer g (contracted_sum_monotone_in_ring Q.sd b) v (Q.gen B b M v) l S
  exact S.galois_descent_from_polynomial_parametrization c cn h_algebra_closure_prop reflection_fixes_v mul_e2_eq_self f1 g (Q.mono (fun _ => le_rfl) b) v.2.2 m0 m1 w_of_EE_identity r1 va
omit c in
theorem algebraicity_transfer (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) : bounded_entry_prop := by
  exact fun _ _ _ _ _ => trivial_iteration_bounds.algebraic_preserved_under_action lv le_H_plus_one_times_pi action_preserves_subspace_and_rank field_special_element_in_closure

end fast_growing_bounds_algebraic.irreducible_triple_structure.diophantine_homogeneous_fraction_bounds

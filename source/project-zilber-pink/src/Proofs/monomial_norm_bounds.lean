import Proofs.monotone_in_bound
import Proofs.monomial_product_norm
import Proofs.rational_span_characterization
import Proofs.nodal_poly_scaling

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.monomial_products_and_norm_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix Metric K
open H (map_submodule_by_linear)
open group_action_analytic_solution (chart_data_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {R a j r : ℕ} {F : ℕ → ℕ} {S : zeta_measure_structure}

theorem twisted_section (i j R : ℕ) : A i (A j R) = A (i + j) R := (Function.iterate_add_apply _ _ _ _).symm
theorem prop_implies_succ (K : Type) [Field K] [CharZero K] {q : ℚ} (h : vanishing_ideal_cone_geometry a q) : vanishing_ideal_cone_geometry a (q : K) := h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, by
  have := Polynomial.aeval_algHom_apply (Rat.castHom K).toIntAlgHom q P
  rw [k.2.2.2, map_zero] at this
  exact this⟩
theorem main_approximation_step {α : sq_matrix D.n ℚ} {z : vec_2 D.n ℝ} (h : D.matroid_isomorphism D α) (m : z ∈ D.X) (c : D.shift_deriv (D.minimal_sub_object z) = ⊥) :
    D.shift_deriv (D.minimal_sub_object (map_submodule_by_linear D α z)) = ⊥ := by
  have ad_orthogonality : ∀ a ∈ (D.minimal_sub_object z).map α.mulVecLin, ∀ b ∈ (D.minimal_sub_object z).map α.mulVecLin, ad D.L ℚ a *ᵥ b = 0 := by
    rintro _ ⟨a, a1, rfl⟩ _ ⟨b, bound_iterated, rfl⟩
    have : ad D.L ℚ a *ᵥ b = 0 := c.le (Submodule.subset_span ⟨a, a1, b, bound_iterated, rfl⟩)
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← h.2.2.1, ← mulVec_mulVec, this, mulVec_zero]
  have l : D.minimal_sub_object (map_submodule_by_linear D α z) ≤ (D.minimal_sub_object z).map α.mulVecLin := by
    refine sInf_le ⟨fun a ha b hb => ?_, ?_⟩
    · rw [ad_orthogonality a ha b hb]
      exact zero_mem _
    · rw [L.span_map_eq_map_span]
      exact ⟨z, (L.projection_satisfies_relation m).2.2, rfl⟩
  exact Submodule.span_eq_bot.2 fun _ ⟨a, ha, b, hb, e⟩ => e.trans (ad_orthogonality a (l ha) b (l hb))
theorem jet_implies (c : chart_data_structure D) {θ : vec_2 D.n ℝ → Fin r → ℂ} (h : ∀ i, D.smooth_decay_condition (θ · i)) : DifferentiableOn ℂ (fun v => θ (c.pt v)) c.Ω := by
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v m => by rw [← (c.bij.2 _ (c.bij.1 v m).1).2.2, (c.bij.1 v m).2]
  refine differentiableOn_pi.2 fun i => ?_
  obtain ⟨φ, d, k⟩ := h i
  exact (d.comp (LinearMap.toContinuousLinearMap c.B.mulVecLin).differentiable.differentiableOn
    fun v m => ⟨_, (c.bij.1 v m).1, e v m⟩).congr fun v m => (k _ (c.bij.1 v m).1).trans (congrArg φ (e v m))

section
variable (B : growth_param_conditions R)
include B
theorem finite_set_of_roots : {α : sq_matrix D.n ℚ | neighborhood_structure R α}.Finite :=
  Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (((holds_free_lattice_evaluation.pair_action_identity R {z | vanishing_ideal_cone_geometry R z} B fun _ => id).1.preimage
    (Rat.cast_injective (α := ℂ)).injOn).subset (s := _) (t := {q : ℚ | vanishing_ideal_cone_geometry R q}) fun _ => prop_implies_succ ℂ)
theorem root_bound_transfer (n : D.n ≤ R) {α : sq_matrix D.n ℚ} {z : vec_2 D.n ℝ} (h : neighborhood_structure R α) (k : coordinate_integrality ℝ R z) : coordinate_integrality ℝ (A 9 R) (map_submodule_by_linear D α z) := by
  have : sc_reaches_class (sc_from_ack_two B) D.n 0 := ⟨n⟩
  have : K.algebraic_element ℝ (sc_from_ack_two B) z 0 := ⟨k⟩
  have u : K.algebraic_element ℝ (sc_from_ack_two B) (α.map (Rat.cast : ℚ → ℝ)) 0 := ⟨fun y => prop_implies_succ ℝ (h y.1 y.2.1)⟩
  unfold map_submodule_by_linear
  generalize α.map (Rat.cast : ℚ → ℝ) = M at u
  exact cons_bit (sc_from_ack_two B) 9
theorem small (l : r ≤ R) (l' : j ≤ R) {G : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (h : complex_invariance R G) {u : Fin r → ℂ}
    (e : ∀ p, G p → ∃ s : ℂ, p.2 = s • u) {i : Fin r} (n : u i ≠ 0) (x : ∃ v, G (v, (u i)⁻¹ • u)) :
    coordinate_integrality ℂ (A 20 R) (monomial_two_var j ((u i)⁻¹ • u)) := by
  have := holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance.sc_from_ack_two B
  have : sc_reaches_class (sc_from_ack_two B) r 0 := ⟨l⟩
  have : sc_reaches_class (sc_from_ack_two B) j 0 := ⟨l'⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two B) h).comp
  have d : complex_invariance (A 12 R) fun w : Fin r → ℂ => (∃ v, G (v, w)) ∧ w i = 1 := bounded_equivalence_monotone (sc_from_ack_two B) 12
  have k := ((cardinality_bound_complex (gl_scaling_invariance.tower_one_lower_bound B) (count_in_set (sc_from_ack_two B) _ 12) d ⟨x, inv_mul_cancel₀ n⟩).2 ((Set.countable_singleton ((u i)⁻¹ • u)).mono
    fun w ⟨⟨v, p⟩, q⟩ => by
      obtain ⟨s, (rfl : w = _)⟩ := e _ p
      exact congrArg (· • u) (eq_inv_of_mul_eq_one_left q))).1
  rw [twisted_section] at k
  generalize (u i)⁻¹ • u = w at k
  have : K.algebraic_element ℂ (sc_from_ack_two B) w 17 := ⟨k⟩
  exact fun t => cons_bit (sc_from_ack_two B) 20 (b := ∏ l, w (t.1 l)) (by decide) t.2
theorem linear_combination_of_evaluations {μ : Type} [Fintype μ] (l : Fintype.card μ ≤ R) {W : Set (μ → ℂ)} (h : ∀ w ∈ W, coordinate_integrality ℂ R w) {v c : μ → ℂ} {s m : ℝ}
    (boolean_component_weight : ∀ c, (∀ w ∈ W, c ⬝ᵥ w = 0) → c ⬝ᵥ v = 0) (hc : ∀ w ∈ W, ‖c ⬝ᵥ w‖ ≤ s) (hm : ∀ i, ‖v i‖ ≤ m) :
    ∃ n ≤ R, ‖c ⬝ᵥ v‖ ≤ n * (s * (Fintype.card μ * ((A 17 R + 1 : ℕ) * m))) := by
  obtain ⟨n, hn, M, w, ⟨N, e⟩, sp⟩ := ext_galois_basis W
  obtain ⟨t, rfl⟩ := sp v boolean_component_weight
  have : sc_reaches_class (sc_from_ack_two B) (Fintype.card μ) 0 := ⟨l⟩
  have : sc_reaches_class (sc_from_ack_two B) n 0 := ⟨hn.trans l⟩
  have : K.algebraic_element ℂ (sc_from_ack_two B) M 0 := ⟨fun y => h _ (w y.2.1) (y.1, y.2.2)⟩
  have d : complex_invariance (A 12 R) fun N : Matrix (Fin n) μ ℂ => N * M = 1 := bounded_equivalence_monotone (sc_from_ack_two B) 12
  obtain ⟨N', e', k⟩ := (cardinality_bound_complex (gl_scaling_invariance.tower_one_lower_bound B) (count_in_set (sc_from_ack_two B) _ 12) d e).1
  rw [twisted_section] at k
  exact ⟨n, hn.trans l, property_C_monotone e' (fun a i => (holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (k (a, i, ()))).1.trans_eq (Nat.cast_succ _).symm) (fun a => hc _ (w a)) hm⟩
end

theorem swap_sum_components (g : fast_growing_structure F) (N : uniform_filtration_lift_structure F S) (cm : matrix_entrywise_bounded_analytic F) (bounded_vanishing_extends : vanishing_on_orbit_implies_zero F) (chart_data_nonempty : domain_topology_conditions F) : composition_compatibility (iterate_99 F) S := by
  intro D R b sd l j right_mul_is_lie_hom P s hP hs x hx y hy
  have up : ∀ {i k : ℕ}, i ≤ k → F^[i] R ≤ F^[k] R := fun h => J.iterated_ack5_le_ack6 g h R
  have lv : ∀ i, OpSubgroupStructure 3 (F^[i] R) := fun i => ⟨by decide, dvd_rfl, le_trans (by decide) (iterate_preserves_domain g sd i).1⟩
  have nm : seminorm_structure (S.C D) 3 (F^[1] R) := N.nm D 3 R sd (lv 0)
  have to_onnf_abbrev := fun z => N.to_onnf_abbrev D D 0 z 3 3 _ (iterate_preserves_domain g sd 9) (iterate_preserves_domain g sd 9) (lv 9) (lv 9)
    fun _ _ => (K.algebraic_element.integrable_zero_2 (K := ℚ) (s := sc_from_growth g sd.1) (β := ℚ)).up (j := 9) (by decide) ()
  rw [← Function.iterate_succ_apply' F] at to_onnf_abbrev
  obtain ⟨k, hk, -, -, theta_specialization, -⟩ := nm.bs
  have hr := nm.r
  have sc := nm.sc
  generalize (S.C D).θ 3 = θ at *
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have one : ∀ {n : ℕ} {u v : vec_2 D.n ℝ}, ‖u - v‖ ≤ 1 / n → ‖u‖ ≤ ‖v‖ + 1 := fun {n u v} h => by
    linarith [norm_sub_norm_le u v, (one_div (n : ℝ)).trans_le (Nat.cast_inv_le_one n)]
  have : ∀ i, sc_reaches_class (sc_from_growth g sd.1) (F^[i] R) i := fun i => ⟨le_rfl⟩
  have : sc_reaches_class (sc_from_growth g sd.1) j 0 := ⟨right_mul_is_lie_hom⟩
  have : sc_reaches_class (sc_from_growth g sd.1) k 1 := ⟨hk⟩
  have : sc_reaches_class (sc_from_growth g sd.1) ((S.C D).r 3) 1 := ⟨hr⟩
  have conditional_select : ∀ u : vec_2 D.n ℝ, ‖u‖ ≤ (F^[1] R : ℕ) + 2 → filter_add_step (F^[2] R) u ≤ (F^[5] R : ℕ) := fun u h =>
    tower_bounded_by_base_diophantine_approximation_and_covering (a := F^[1] R + 2) (by exact_mod_cast h) (count_in_set (sc_from_growth g sd.1) _ 5)
  have r2 : ∀ {n : ℕ}, F^[2] R ≤ n → ((F^[1] R : ℕ) : ℝ) + 2 ≤ n := fun h => by
    exact_mod_cast (count_in_set (sc_from_growth g sd.1) (F^[1] R + 2) 2).trans h
  obtain ⟨z, map_to_V, complex_norm_bound, zc⟩ := cm.at g sd 0 1
  obtain ⟨c, -, -, ch⟩ := (chart_data_nonempty.at g sd 0 1).1
  obtain ⟨α₁, ⟨a1, a2⟩, max_bound_bounded_arithmetic_instances_3_2⟩ := Set.exists_max_image {α | bounded_rational_scaling D (F^[2] R) α ∧ ‖map_submodule_by_linear D α z - z‖ ≤ 1 / (F^[1] R : ℕ)}
    (fun α => ‖θ (map_submodule_by_linear D α z)‖) ((finite_set_of_roots (iterate_preserves_domain g sd 2).1).subset fun _ h => h.1.2) (by_contra fun n => by
      have := bounded_vanishing_extends.at g sd 1 2 (by decide) _ (Nat.zero_le _) _ (-1) (galois_descent_framework.K.homogeneous_mv_poly_bound theta_specialization (MvPolynomial.isHomogeneous_zero _ _ 0)) z map_to_V
        (fun α p q => (n ⟨α, p, q⟩).elim) z map_to_V.1
      linarith [(norm_nonneg _).trans this, tower_positive_diophantine_approximation_and_covering (b := F^[2] R) (y := z)])
  have h_approx_bound_25 : map_submodule_by_linear D α₁ z ∈ D.X := a1.1.2.2.2 z map_to_V.1
  have omega_matrix_def := main_approximation_step a1.1 map_to_V.1 zc
  have weight_shift_formula_graded_module_commutators : coordinate_integrality ℝ (F^[8] R) (map_submodule_by_linear D α₁ z) :=
    valuation_bound_monotone_in_radius (root_bound_transfer (iterate_preserves_domain g sd 2).1 (iterate_preserves_domain g sd 2).2.1.1 a1.2 (valuation_bound_monotone_in_radius complex_norm_bound (up (by decide)))) (A_9i_le_iterated_F g R)
  have wn : ‖map_submodule_by_linear D α₁ z‖ ≤ (F^[1] R : ℕ) + 1 := by linarith [one a2, map_to_V.2]
  have hb : ∀ u ∈ D.X, ‖θ u‖ ≤ ‖θ (map_submodule_by_linear D α₁ z)‖ * filter_add_step (F^[2] R) u := fun u m =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) tower_positive_diophantine_approximation_and_covering.le)).2 fun i => bounded_vanishing_extends.at g sd 1 2 (by decide) k hk _ _ (theta_specialization i) z map_to_V
      (fun α p q => (norm_le_pi_norm _ i).trans (max_bound_bounded_arithmetic_instances_3_2 α ⟨p, q⟩)) u m
  clear max_bound_bounded_arithmetic_instances_3_2 a2
  generalize map_submodule_by_linear D α₁ z = w at *
  have hb' : ∀ u ∈ D.X, ‖u‖ ≤ (F^[1] R : ℕ) + 2 → ‖θ u‖ ≤ ‖θ w‖ * (F^[5] R : ℕ) := fun u m h =>
    (hb u m).trans (mul_le_mul_of_nonneg_left (conditional_select u h) (norm_nonneg _))
  have s0 : 0 < ‖θ w‖ := (mul_pos_iff_of_pos_right tower_positive_diophantine_approximation_and_covering).1 (one_pos.trans_le (sc.ge.trans (hb _ y0_in_domain_X)))
  obtain ⟨-, c1, c2⟩ := ch w h_approx_bound_25
  have fiber_norm_scaling : ∀ u ∈ D.X, ‖u - w‖ ≤ 1 / (F^[7] R : ℕ) → ∃ i, θ u i ≠ 0 ∧ ‖(θ u i)⁻¹‖ ≤ 4 / ‖θ w‖ := fun u m h => by
    have ad_H_is_diagonalizable : filter_add_step (F^[1] R) w ≤ (F^[5] R : ℕ) := (tower_monotone_in_base_diophantine_approximation_and_covering (up (by decide))).trans (conditional_select w (by linarith))
    have p0 := tower_positive_diophantine_approximation_and_covering.trans_le ad_H_is_diagonalizable
    have := Z_satisfies_relation (f := fun v => θ (c.pt v)) (c := c.cd w) (v := c.cd u) opaque_function_lower_bound_diophantine_approximation_and_covering ad_H_is_diagonalizable
      ((jet_implies c fun i => (theta_specialization i).1.1).mono fun v a => (c1 v (ball_subset_closedBall a)).1) (fun v a => by
        obtain ⟨p, q⟩ := c1 v (ball_subset_closedBall a)
        have := (q.trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 a).le tower_positive_diophantine_approximation_and_covering.le)).trans_eq (mul_inv_cancel₀ tower_positive_diophantine_approximation_and_covering.ne')
        rw [(c.bij.2 w h_approx_bound_25).2.1]
        exact hb' _ (c.bij.1 v p).1 (by linarith [norm_sub_norm_le (c.pt v) w]))
      ((c2 u m).trans (mul_le_mul_of_nonneg_left (h.trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast count_in_set (sc_from_growth g sd.1) (4 * F^[5] R ^ 3) 7))) tower_positive_diophantine_approximation_and_covering.le))
    rw [(c.bij.2 w h_approx_bound_25).2.1, (c.bij.2 u m).2.1] at this
    exact tower_one_lower_bound s0 this
  obtain ⟨countable_polynomial, eisenstein_e2⟩ := rep hP
  obtain ⟨n, hn, fin⟩ := linear_combination_of_evaluations (iterate_preserves_domain g sd 13).1 (count_in_set (sc_from_growth g sd.1) _ 13) (v := monomial_two_var j (θ y)) (c := countable_polynomial) (s := (4 / ‖θ w‖) ^ j * s)
    (W := {v | ∃ α, bounded_rational_scaling D (F^[8] R) α ∧ ‖map_submodule_by_linear D α w - w‖ ≤ 1 / (F^[7] R : ℕ) ∧ ∃ i, θ (map_submodule_by_linear D α w) i ≠ 0 ∧
      ‖(θ (map_submodule_by_linear D α w) i)⁻¹‖ ≤ 4 / ‖θ w‖ ∧ v = monomial_two_var j ((θ (map_submodule_by_linear D α w) i)⁻¹ • θ (map_submodule_by_linear D α w))})
    (by
      rintro _ ⟨α, p, -, i, n, -, rfl⟩
      have q : map_to_real_x (0 : sq_matrix D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
      have d := to_onnf_abbrev _ (valuation_bound_monotone_in_radius (root_bound_transfer (iterate_preserves_domain g sd 8).1 (iterate_preserves_domain g sd 8).2.1.1 p.2 weight_shift_formula_graded_module_commutators) (A_9i_le_iterated_F g R))
        ⟨fun _ => by rw [zero_mul, mul_zero], ⟨by rw [q, mul_zero], main_approximation_step p.1 h_approx_bound_25 omega_matrix_def⟩, fun _ _ => by
          rw [q, zero_mulVec, zero_add]; exact p.1.2.2.2 w h_approx_bound_25⟩
      simp only [q, zero_mulVec, zero_add] at d
      exact valuation_bound_monotone_in_radius (small (iterate_preserves_domain g sd 10).1 (hr.trans (up (by decide))) (right_mul_is_lie_hom.trans (up (i := 0) (by decide))) d
        (fun _ ⟨_, _, _, t, _, _, e⟩ => ⟨t, congrArg Prod.snd e⟩) n ⟨_, w, h_approx_bound_25, 1, _, one_ne_zero, inv_ne_zero n, rfl⟩) (A_9i_le_iterated_F g R))
    (fun c' h => by
      obtain ⟨Q, hQ, modular_e4⟩ := affine_transform c'
      have := bounded_vanishing_extends.at g sd 7 8 (by decide) _ (count_in_set (sc_from_growth g sd.1) _ 7) _ 0 (galois_descent_framework.K.homogeneous_mv_poly_bound theta_specialization hQ) w
        ⟨h_approx_bound_25, by linarith [r2 (up (k := 7) (by decide))]⟩ (fun α p q => by
          obtain ⟨i, n, e⟩ := fiber_norm_scaling _ (p.1.2.2.2 w h_approx_bound_25) q
          have := h _ ⟨α, p, q, i, n, e, rfl⟩
          rw [monomial_product_smul, dotProduct_smul, ← modular_e4] at this
          exact norm_le_zero_iff.2 ((smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero n)))) y hy
      rwa [zero_mul, norm_le_zero_iff, modular_e4] at this)
    (by
      rintro _ ⟨α, p, q, i, -, e, rfl⟩
      rw [monomial_product_smul, dotProduct_smul, ← eisenstein_e2, norm_smul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) e j) (hs _ ⟨p.1.2.2.2 w h_approx_bound_25, by linarith [one q, r2 (iterate_bound_by_threshold g l)]⟩)
        (norm_nonneg _) (by positivity))
    (monomial_eval_norm_bound _)
  have : sc_reaches_class (sc_from_growth g sd.1) n 13 := ⟨hn⟩
  have : sc_reaches_class (sc_from_growth g sd.1) (A 17 (F^[13] R)) 15 := ⟨A_9i_le_iterated_F g R⟩
  rw [eisenstein_e2]
  refine last_active_index s0 ((norm_nonneg _).trans (hs z (set_monotone_in_bound (iterate_bound_by_threshold g l) map_to_V))) (norm_nonneg _) (by positivity) (Nat.cast_nonneg _) fin
    (hb' x hx.1 (by linarith [(set_monotone_in_bound (up (i := 0) (k := 1) (by decide)) hx).2])) ?_
  exact_mod_cast (count_in_set (sc_from_growth g sd.1) (n * (Fintype.card (Fin j → Fin ((S.C D).r 3)) * ((A 17 (F^[13] R) + 1) * (4 * F^[5] R) ^ j))) 30).trans
    (iterate_bound_by_threshold g l)

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.monomial_products_and_norm_bounds

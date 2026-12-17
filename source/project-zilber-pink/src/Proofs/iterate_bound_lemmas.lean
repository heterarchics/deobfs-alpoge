import Proofs.multiplicative_character_bound
import Proofs.lie_algebra_invariant_existence
import Proofs.pseudoinverse_valuation_extension

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.polynomial_hierarchy_tower_growth
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit Matrix Finset Polynomial fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
variable {F G : Sc} {R n a c : ℕ} (g : fast_growing_structure F)
include g

theorem a_9_le_g_r (k R : ℕ) : A (9 * k) R ≤ F^[k] R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply', mul_add, add_comm, ← A_composition_law_bounded_growth_height_transcendence]; exact (g.le _).trans (g.mono ih)
omit g in
theorem approx_star (j : ℕ) : F (F^[j] R) ≤ F^[j + 1] R := (Function.iterate_succ_apply' F j R).ge
variable (b : growth_param_conditions R)
include b
omit g in
theorem nat_in_ball_of_le {K : Type} [CommRing K] (l : c ≤ R) : vanishing_ideal_cone_geometry R (c : K) := by
  simpa using alpha_k_is_integer (K := K) (c := c) (R := R) (by simpa using l) (k_leq_R_bound b)
section
variable (j : ℕ) {K ι : Type} [CommRing K] {x y : K} {s : Finset ι} {u v : ι → K}
theorem filter_mul_step (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a * c ≤ F^[j + 1] R :=
  (matrix_mul_span_mem h h').trans ((iterate_le_f_r g (iterate_preserves_bound g b j) (k := 1)).trans (approx_star j))
theorem proj_omega_action (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a ^ c ≤ F^[j + 1] R :=
  (two_pow_q_leq_C (le_add_right h) (le_add_right h')).trans ((iterate_le_f_r g (iterate_preserves_bound g b j) (k := 1)).trans (approx_star j))
theorem filter_add_step (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a + c ≤ F^[j + 1] R := (sum_k_n_le_F_R g (iterate_preserves_bound g b j) h h').trans (approx_star j)
theorem add_closure_next_iterate (h : vanishing_ideal_cone_geometry (F^[j] R) x) (h' : vanishing_ideal_cone_geometry (F^[j] R) y) : vanishing_ideal_cone_geometry (F^[j + 1] R) (x + y) := denominator_monotone (height_add_basis_existence_decomposition g (iterate_preserves_bound g b j) h h') (approx_star j)
theorem sub_closure_next_iterate (h : vanishing_ideal_cone_geometry (F^[j] R) x) (h' : vanishing_ideal_cone_geometry (F^[j] R) y) : vanishing_ideal_cone_geometry (F^[j + 1] R) (x - y) := denominator_monotone (height_sub_basis_existence_decomposition g (iterate_preserves_bound g b j) h h') (approx_star j)
theorem product_over_finite_set_bound (l : #s ≤ F^[j] R) (h : vector_weight_support (F^[j] R) u) : vanishing_ideal_cone_geometry (F^[j + 1] R) (∏ i ∈ s, u i) :=
  denominator_monotone (height_finset_prod_basis_existence_decomposition g (iterate_preserves_bound g b j) l fun i _ => h i) (approx_star j)
theorem dot_product_bound_iterate_bound_lemmas (l : #s ≤ F^[j] R) (h : vector_weight_support (F^[j] R) u) (h' : vector_weight_support (F^[j] R) v) : vanishing_ideal_cone_geometry (F^[j + 1] R) (∑ i ∈ s, u i * v i) :=
  denominator_monotone (height_dot_product g (iterate_preserves_bound g b j) l h h') (approx_star j)
theorem set_closed_under_pow (h : vanishing_ideal_cone_geometry (F^[j] R) x) (l : c ≤ F^[j] R) : vanishing_ideal_cone_geometry (F^[j + 1] R) (x ^ c) := by
  have := product_over_finite_set_bound g b j (s := range c) ((card_range c).trans_le l) fun _ => h
  rwa [prod_const, card_range] at this
theorem integer_power {x : ℂ} {z : ℤ} (h : vanishing_ideal_cone_geometry (F^[j] R) x) (l : |z| ≤ (F^[j] R : ℕ)) : vanishing_ideal_cone_geometry (F^[j + 1] R) (x ^ z) := by
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast]; exact set_closed_under_pow g b j h (by simpa using l)
  · rw [_root_.zpow_neg, zpow_natCast]; exact property_preserved_under_inverse (set_closed_under_pow g b j h (by simpa using l))
end
theorem iterate_two_matrix_power (l : n ≤ R) {M : sq_matrix n ℚ} (h : theta_function_properties_trace_identities_and_valuation_bounds R M) (l' : c ≤ R) : theta_function_properties_trace_identities_and_valuation_bounds (F^[2] R) (M ^ c) := by
  have B := f_preserves_bound g b
  have : ∀ k, theta_function_properties_trace_identities_and_valuation_bounds (nat_poly_bound_growth_bound_predicates^[8 * k] (F R)) (M ^ k) := fun k => by
    induction k with
    | zero => exact fun i j => by rw [pow_zero, one_apply]; split_ifs; exacts [limit_coordinate_one B, zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound B)]
    | succ k ih =>
      have e := (r_le_f_r g R).trans (R_le_iterated_F (8 * k) _)
      intro i j
      rw [pow_succ, show 8 * (k + 1) = 4 + (4 + 8 * k) by ring, Function.iterate_add_apply, Function.iterate_add_apply, mul_apply]
      exact bounded_finsum ((card_fin n).trans_le (l.trans (e.trans (R_le_iterated_F 4 _)))) fun t _ => set_closed_under_mul_representation_galois_scaled_hom (ih i t) (denominator_monotone (h t j) e) ((k_leq_R_bound b).trans e)
  have e : 32 * c ≤ F R := (matrix_mul_span_mem (k_leq_R_bound b) l').trans (iterate_le_f_r g b (k := 1))
  exact (this c).mono ((iterate_bound_le_A (R := F R) (by omega)).trans ((a_k_r_le_f_r_small_k g (F^[1] R)).trans (approx_star 1)))

theorem Z_F_family (l : n ≤ R) {M : sq_matrix n ℚ} (h : theta_function_properties_trace_identities_and_valuation_bounds R M) : ∃ P : ℚ[X], neighborhood_structure (F^[16] R) (aeval M P) ∧ Set.InjOn (aeval · P) (scaling_factor_existence M) ∧
    ∀ x ∈ scaling_factor_existence M, aeval x P ≠ 0 ∧ ∀ y ∈ scaling_factor_existence M, x + y ∈ scaling_factor_existence M → aeval (x + y) P = aeval x P * aeval y P := by
  classical
  have B := iterate_preserves_bound g b
  obtain ⟨Λ, e, lc⟩ : ∃ Λ : Finset ℂ, scaling_factor_existence M = Λ ∧ Λ.card ≤ (minpoly ℚ M).natDegree := ⟨_, rootSet_def _ _,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)⟩
  have dg : (minpoly ℚ M).natDegree ≤ n :=
    (natDegree_le_of_dvd M.minpoly_dvd_charpoly M.charpoly_monic.ne_zero).trans_eq (by simp)
  replace lc := (lc.trans dg).trans l
  have etale_lifting_2 : ∀ t : Λ, vanishing_ideal_cone_geometry (F^[5] R) (t : ℂ) := fun t => by
    obtain ⟨z, z0, integer_matrix_one⟩ := charpoly_root_has_eigenvector M (e.ge t.2)
    exact denominator_monotone (kernel_sub.span_covers_top b ((Fintype.card_fin n).trans_le l) (h.map _) z0 integer_matrix_one) ((tower_index_monotone (by omega) R).trans (a_9_le_g_r g 5 R))
  have card_le_two_pow_T : A 1 (F^[2] R) ≤ F^[3] R := (a_k_r_le_f_r_small_k g _).trans (approx_star 2)
  obtain ⟨u, u1, χ, c1, c2, abs_le_one_cases⟩ := exists_multiplicative_character Λ (A 1 (F^[2] R))
    (fun σ a ha => e.le (rootSet_mapsTo σ.toRingHom.toRatAlgHom (e.ge ha))) (fun a a' ne => by
      obtain ⟨ψ, hψ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ (a - a' : ℂ)).1 (sub_ne_zero.2 (Subtype.coe_ne_coe.2 ne)))
      obtain ⟨x, ⟨x1, c0_prime_bound⟩, n0_times_c0_cubed_bound⟩ := (K.holds_free_lattice_evaluation.property_implies_bounded_rational_solution_existence Λ (F^[2] R) {v | ∃ a b c : Λ, (c : ℂ) = a + b ∧
          v = fun i => (Pi.single a 1 : Λ → ℂ) i + (Pi.single b 1 : Λ → ℂ) i - (Pi.single c 1 : Λ → ℂ) i} (B 2)
        ((Fintype.card_coe Λ).trans_le (lc.trans (up g R 0 2))) (by
          rintro _ ⟨p, q, r, -, rfl⟩
          exact rank_condition_equiv.2 fun i => sub_closure_next_iterate g b 1 (add_closure_next_iterate g b 0 (sup_norm_single_one b p i) (sup_norm_single_one b q i)) (sup_norm_single_one (B 1) r i))).2
        (.X a - .X a') ((MvPolynomial.totalDegree_sub _ _).trans (le_trans (by simp) (k_leq_R_bound (B 2) (k := 1)))) ⟨fun i => ψ i, by
          rintro _ ⟨p, q, r, k, rfl⟩
          simp [dotProduct, add_mul, sub_mul, sum_add_distrib, Pi.single_apply, k], by
          rw [map_sub] at hψ
          simpa using (Rat.cast_ne_zero (α := ℂ)).2 hψ⟩
      have idempotent_commutes_with_ad : ∀ i, ((x i).num : ℚ) = x i := fun i => Rat.coe_int_num_of_den_eq_one (c0_prime_bound i).1
      refine ⟨fun i => (x i).num, fun p q r k => ?_, fun i => ?_, fun k => n0_times_c0_cubed_bound ?_⟩
      · have := x1 _ ⟨p, q, r, k, rfl⟩
        simp only [dotProduct, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
          sum_ite_eq', mem_univ, if_true, sub_eq_zero] at this
        rw [← idempotent_commutes_with_ad p, ← idempotent_commutes_with_ad q, ← idempotent_commutes_with_ad r] at this
        exact_mod_cast this.symm
      · have := (c0_prime_bound i).2
        rw [← idempotent_commutes_with_ad i] at this
        exact_mod_cast this
      · rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, ← idempotent_commutes_with_ad a, ← idempotent_commutes_with_ad a', show (x a).num = (x a').num from k, sub_self])
    (M := F^[7] R) (filter_mul_step g b 6 (proj_omega_action g b 5 (filter_add_step g b 4 (filter_mul_step g b 3 (k_leq_R_bound (B 3)) card_le_two_pow_T) (k_leq_R_bound (B 4))) (lc.trans (up g R 0 5)))
      ((filter_mul_step g b 3 card_le_two_pow_T card_le_two_pow_T).trans (up g R 4 6)))
  replace u1 : u ≤ F^[11] R := u1.trans (filter_mul_step g b 10 ((filter_mul_step g b 0 lc lc).trans (up g R 1 10))
    (filter_add_step g b 9 (filter_mul_step g b 8 (lc.trans (up g R 0 8)) (filter_add_step g b 7 le_rfl le_rfl)) (k_leq_R_bound (B 9))))
  obtain ⟨P, hP⟩ := lagrange_interp_poly (minpoly ℚ M) χ fun σ a ha => c1 σ a (e.le ha)
  have monomial_to_poly := minpoly.monic (rational_matrix_is_integral M)
  obtain ⟨y, one_le_y_x, y2⟩ := (linear_combination_of_evaluations g.le (F^[14] R) (Fin (n + 1)) Λ (of fun t k => (t : ℂ) ^ k.1) (fun t => χ t) ⊥ (B 14)
    ((Fintype.card_fin _).trans_le ((filter_add_step g b 0 l (k_leq_R_bound b)).trans (up g R 1 14)))
    (fun t k => denominator_monotone (set_closed_under_pow g b 5 (etale_lifting_2 t) ((Nat.lt_succ_iff.1 k.2).trans (l.trans (up g R 0 5)))) (up g R 6 14)) fun t => by
      obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := (abs_le_one_cases t t.2).1
      beta_reduce
      rw [matrix_left_inverse]
      exact product_over_finite_set_bound g b 13 ((Fintype.card_coe Λ).trans_le (lc.trans (up g R 0 13))) fun s => integer_power g b 12
        (add_closure_next_iterate g b 11 (nat_in_ball_of_le (B 11) u1) (denominator_monotone (etale_lifting_2 s) (up g R 5 11))) ((matrix_right_inverse s).trans (Nat.cast_le.2 (up g R 7 12)))).2
    (fun k => (P %ₘ minpoly ℚ M).coeff k) (funext fun t => by
      rw [← hP t (e.ge t.2), ← aeval_modByMonic_eq_self_of_root (q := minpoly ℚ M) (mem_rootSet.1 (e.ge t.2)).2,
        aeval_eq_sum_range' (Nat.lt_succ_of_le ((natDegree_modByMonic_le P monomial_to_poly).trans dg)), sum_range]
      simp only [mulVec, dotProduct, of_apply, Rat.smul_def, mul_comm])
  have ev : ∀ t ∈ Λ, aeval t (∑ k : Fin (n + 1), monomial k.1 (y k)) = χ t := fun t ht => by
    refine Eq.trans ?_ (congrFun one_le_y_x ⟨t, ht⟩)
    simp only [map_sum, aeval_monomial, mulVec, dotProduct, of_apply, eq_ratCast, mul_comm]
  refine ⟨∑ k : Fin (n + 1), monomial k.1 (y k), fun i j => ?_, e ▸ fun s hs t ht k => c2 hs ht ((ev s hs).symm.trans (k.trans (ev t ht))),
    e ▸ fun s hs => ⟨(ev s hs).symm ▸ (abs_le_one_cases s hs).2.1, fun t ht k => by rw [ev s hs, ev t ht, ev _ k, (abs_le_one_cases s hs).2.2 t ht k]⟩⟩
  simp only [map_sum, aeval_monomial, ← Algebra.smul_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact dot_product_bound_iterate_bound_lemmas g b 15 ((card_fin _).trans_le ((filter_add_step g b 0 l (k_leq_R_bound b)).trans (up g R 1 15))) (y2.mono (approx_star 14)) fun k =>
    denominator_monotone (iterate_two_matrix_power g b l h ((Nat.lt_succ_iff.1 k.2).trans l) i j) (up g R 2 15)

omit g b in
theorem inst_mem_setOf (h : separable_property F G) : uniqueness_via_bilinear_form G := fun D 𝔱 x R s t m => by
  have g := h.1
  have b := s.1
  have l : D.n ≤ R := s.2.1
  refine main_existence_theorem_lie_algebra D 𝔱 x m (vector_weight_support (F^[5] R)) (neighborhood_structure (G R)) (fun i j => ?_) (fun ι V f c k => ?_) fun a ha => ?_
  · rw [one_apply]; split_ifs
    exacts [limit_coordinate_one (b.trans (h.iterate_le_g_r R 0)), zero_bounded_tower_exp_and_integral_bounds ((k_leq_R_bound b).trans (h.iterate_le_g_r R 0))]
  · obtain ⟨v, v1, v2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x ∈ 𝔱 | vector_weight_support R x}
    have r := ((Submodule.finrank_le (Submodule.span ℚ {x ∈ 𝔱 | vector_weight_support R x})).trans_eq (Module.finrank_fin_fun ℚ)).trans l
    obtain ⟨u, u1, double_submodule_via_product⟩ := exists_close_index ((Submodule.span_range_subtype_eq_top_iff 𝔱 fun i => (v1 i).1).2
      (v2.trans (le_antisymm (Submodule.span_le.2 fun _ a => a.1) t))) V f k
    replace u1 : u ≤ F^[3] R := u1.trans (filter_mul_step g b 2 (c.trans (filter_add_step g b 1 (filter_mul_step g b 0 l l) (l.trans (up g R 0 1)))) (r.trans (up g R 0 2)))
    refine ⟨_, fun i => ?_, double_submodule_via_product⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact dot_product_bound_iterate_bound_lemmas g b 4 ((card_fin _).trans_le (r.trans (up g R 0 4))) (fun k => set_closed_under_pow g b 3 (nat_in_ball_of_le (iterate_preserves_bound g b 3) u1)
      (k.2.le.trans (r.trans (up g R 0 3)))) fun k => denominator_monotone ((v1 k).2 i) (up g R 0 4)
  · exact (Z_F_family g (iterate_preserves_bound g b 6) (l.trans (up g R 0 6)) ((adjoint_mult_preserves_integrality g (s.mono (up g R 0 5)) ha).mono (approx_star 5))).imp fun P p =>
      ⟨theta_function_properties_trace_identities_and_valuation_bounds.mono ((Function.iterate_add_apply F 16 6 R).ge.trans (h.iterate_le_g_r R _)) p.1, p.2⟩

end fast_growing_bounds_algebraic.basis_existence_decomposition.polynomial_hierarchy_tower_growth

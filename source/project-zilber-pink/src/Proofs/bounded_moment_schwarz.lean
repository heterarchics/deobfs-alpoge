import Proofs.schwarz_lemma_growth_bound
import Proofs.bordered_det_interpolation
import Proofs.homogeneous_poly_vanishing_4

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.lifting_condition_integrality_embedding_bounded
open Matrix MvPolynomial almost_complex_lattice_automorphic.smoothness_elimination_density.K
open W (bounded_integral_element_conjecture_hypothesis_coercions embedding_data_automorphic_transfer_framework is_zariski_dense_subset derivation_as_end prime_span_is_prime taylor_determinant)
open almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives (homogeneous_eval_scalar_mul)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M w d d' : ℕ} {S : Set (vec_2 D.n ℝ)} {t f g : vec_2 D.n ℝ → ℂ} {B B' V : ℝ}

variable (M w d S t f B) in
def bounded_moment_condition : Prop := D.symplectic_change_of_basis M (w * d) f ∧ ∀ y ∈ S, bounded_integral_element_conjecture_hypothesis_coercions B (t y ^ d * f y)
theorem bounded_moment_condition.mono (h : bounded_moment_condition M w d S t f B) (l : B ≤ B') : bounded_moment_condition M w d S t f B' := ⟨h.1, fun y m => W.matrix_determinant_and_nullspace.mono (h.2 y m) l⟩
theorem bounded_moment_condition.neg_2 (h : bounded_moment_condition M w d S t f B) : bounded_moment_condition M w d S t (fun y => (-1) ^ 1 * f y) B :=
  ⟨bounded_fn_smul _ h.1, fun y m => by rw [mul_left_comm]; exact W.matrix_determinant_and_nullspace.prop_to_sign (h.2 y m) 1⟩
theorem bounded_moment_condition.height_prod_le {ι : Type} [Fintype ι] {F : ι → vec_2 D.n ℝ → ℂ} {a : ι → ℕ} (h : ∀ i, bounded_moment_condition M w (a i) S t (F i) B) :
    bounded_moment_condition M w (∑ i, a i) S t (fun y => ∏ i, F i y) (Fintype.card ι * B) :=
  ⟨by rw [Finset.mul_sum]; exact bounded_fn_prod _ fun i _ => (h i).1, fun y m => by
    have := W.matrix_determinant_and_nullspace.height_prod_le Finset.univ _ (fun _ => B) fun i _ => (h i).2 y m
    rwa [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this⟩
theorem bounded_moment_condition.pow (h : bounded_moment_condition M w d S t f B) (n : ℕ) : bounded_moment_condition M w (n * d) S t (fun y => f y ^ n) (n * B) :=
  ⟨by rw [mul_left_comm]; exact power_of_bounded_function_q_submodule_and_formal_series h.1 n, fun y m => by rw [pow_mul', ← mul_pow]; exact W.matrix_determinant_and_nullspace.pow (h.2 y m) n⟩
theorem bounded_moment_condition.det {n : ℕ} {F : Fin n → Fin n → vec_2 D.n ℝ → ℂ} (h : ∀ i j, bounded_moment_condition M w d S t (F i j) B) :
    bounded_moment_condition M w (n * d) S t (fun y => (of fun i j => F i j y).det) (n * (B + n)) := by
  refine ⟨?_, fun y m => ?_⟩
  · simp only [det_apply', of_apply]
    refine bounded_fn_sum _ fun σ _ => bounded_fn_smul _ ?_
    have := bounded_fn_prod Finset.univ fun i _ => (h (σ i) i).1
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_left_comm] at this
  · have := W.matrix_determinant_and_nullspace.det (t y ^ d • of fun i j => F i j y) fun i j => (h i j).2 y m
    rwa [det_smul, Fintype.card_fin, ← pow_mul'] at this
variable {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ}
variable (β f) in
def cons_vector (y : vec_2 D.n ℝ) : Fin (derivation_as_end D + 1) → ℂ := Fin.cons (f y) fun i => prime_span_is_prime D (β i) f y
variable (c : local_chart_structure_nonvanishing_interpolation D β cd) {r Δ Q Z n : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} (E : embedding_data_automorphic_transfer_framework D M w z Δ) (property_embedding_monotone_in_R : is_zariski_dense_subset D M Q S)
  (ht : ∀ y ∈ S, t y ≠ 0 ∧ ∀ i, bounded_integral_element_conjecture_hypothesis_coercions V (t y * z y i)) {Δ' : ℕ} (hΔ : Δ * M ^ D.n ^ 2 * w ^ derivation_as_end D ≤ Δ')
  (one_point_weighted_sum_probabilistic_independence_bounds : (derivation_as_end D + 1) * (Δ' * (derivation_as_end D + 1) ^ derivation_as_end D * 1) ≤ Z) (hQ : w * Z ≤ Q) (all_entries_in_trivial_subring : Z ≤ V) (en : derivation_as_end D ≤ n)
  {I : Fin (derivation_as_end D + 1) → Fin r} (hI : taylor_determinant D β (fun x => z x ∘ I) D.y₀ ≠ 0)
include c E property_embedding_monotone_in_R ht hΔ one_point_weighted_sum_probabilistic_independence_bounds hQ all_entries_in_trivial_subring en hI
omit hI in
theorem row_expansion_formula {v : vec_2 D.n ℝ → Option (Fin (derivation_as_end D + 1)) → ℂ} (integrated_slice_measure : ∀ o, D.symplectic_change_of_basis M (w * 1) (v · o)) (boolean_component_weight : ∀ y ∈ S, ∀ o, bounded_integral_element_conjecture_hypothesis_coercions V (t y * v y o))
    (hI : taylor_determinant D β (fun x i => v x (some i)) D.y₀ ≠ 0) (hw : D.smooth_decay_condition (taylor_determinant D β fun x i => v x (some i))) : ∃ d ≤ Z,
    ∃ p : Option (Fin (derivation_as_end D + 1)) → vec_2 D.n ℝ → ℂ, (∀ o, bounded_moment_condition M w d S t (p o) (bound_iterated (n + 2) V)) ∧ (∃ y ∈ D.X, p none y ≠ 0) ∧
      ∀ y ∈ D.X, p none y • cons_vector (v · none) β y = ∑ i, ((-1) ^ 1 * p (some i) y) • cons_vector (v · (some i)) β y := by
  classical
  obtain ⟨-, M0, -, w_is_grade_zero, -⟩ := E.pos
  have m0 := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (D := D)
  have submatrix_2 := c.submatrix_2 E M0 w_is_grade_zero (wt := 1) (u := v) integrated_slice_measure property_embedding_monotone_in_R hQ (B := V) (fun y m => ⟨t y, (ht y m).1, fun o => by
    rw [Pi.one_apply, pow_one]; exact boolean_component_weight y m o⟩) hΔ
  have e1 : (fun o : Option (Fin (derivation_as_end D + 1)) => o.elim 1 fun _ => 1) = (1 : Option (Fin (derivation_as_end D + 1)) → ℕ) := _root_.funext fun o => by cases o <;> rfl
  obtain ⟨F₀, a1, a2, -, a3⟩ := W.weighted_homogeneous_constructions.floor_log_theta_inverse_over_f submatrix_2.deg 1 X fun o => by rw [congrFun e1 o]; exact isWeightedHomogeneous_X ℂ 1 o
  rw [e1] at a2
  rw [aeval_X_left_apply] at a3
  have ex : ∃ δ, δ ≤ Z ∧ ∃ F : MvPolynomial (Option (Fin (derivation_as_end D + 1))) ℂ, F ≠ 0 ∧ F.IsHomogeneous δ ∧
      ∀ y ∈ D.X, eval (v y) F = 0 := ⟨_, one_point_weighted_sum_probabilistic_independence_bounds, F₀, a1, a2, fun y hy => Polynomial.C_eq_zero.1
        ((mul_eq_zero.1 ((W.weighted_homogeneous_constructions.aeval_homogeneous_X_substitution D.X 1 v a2 ⟨y, hy⟩).symm.trans (congrFun a3 ⟨y, hy⟩))).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero))⟩
  obtain ⟨single_derivation, F, b_ge_one, k_leq_R_bound, h_weighted_homogeneous⟩ := Nat.find_spec ex
  have basis_product := fun δ => Nat.find_min ex (m := δ)
  generalize Nat.find ex = δ at single_derivation k_leq_R_bound basis_product
  obtain ⟨G, g_at_base, g1, g2⟩ := schwarz_lemma_with_derivative_bound (S := S) (x := fun y => t y • v y) (s := n + 2)
    boolean_component_weight b_ge_one k_leq_R_bound (fun y m => by rw [homogeneous_eval_scalar_mul k_leq_R_bound, h_weighted_homogeneous y (property_embedding_monotone_in_R.1 m), mul_zero]) ((Nat.cast_le.2 single_derivation).trans all_entries_in_trivial_subring)
    (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  have eta2_over_eta3_cubed := property_embedding_monotone_in_R.2 _ ((Nat.mul_le_mul_left w single_derivation).trans hQ) _ (bounded_fn_weighted_homogeneous_eval (wt := 1) (u := v) integrated_slice_measure g1) fun y m =>
    (mul_eq_zero.1 ((homogeneous_eval_scalar_mul g1 (t y) (v y)).symm.trans (g2 y m).1)).resolve_left (pow_ne_zero _ (ht y m).1)
  have partial_sum_mul_element := fun o => bounded_fn_weighted_homogeneous_eval (wt := 1) (u := v) integrated_slice_measure (g1.pderiv (i := o))
  have exists_derivative_operator := g1.sum_X_mul_pderiv
  have k : ∀ y ∈ D.X, eval (v y) (pderiv none G) • cons_vector (v · none) β y =
      ∑ i, ((-1) ^ 1 * eval (v y) (pderiv (some i) G)) • cons_vector (v · (some i)) β y := fun y hy => by
    simp only [pow_one, neg_one_mul, neg_smul, Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero]
    refine (Fintype.sum_option fun o => eval (v y) (pderiv o G) • cons_vector (v · o) β y).symm.trans
      (_root_.funext fun a => (Finset.sum_apply _ _ _).trans (Fin.cases ?_ (fun a => ?_) a))
    · have := congrArg (eval (v y)) exists_derivative_operator
      rw [map_nsmul, eta2_over_eta3_cubed y hy, smul_zero, map_sum] at this
      exact (Finset.sum_congr rfl fun o _ => by rw [map_mul, eval_X]; exact mul_comm _ _).trans this
    · exact (c.directional_deriv_polynomial_chain_rule (u := v) (fun o => (integrated_slice_measure o).1.1) G hy a).symm.trans ((c.directional_deriv_congr (f := fun x => eval (v x) G) (g := fun _ => 0) eta2_over_eta3_cubed hy a).trans
        (deriv_const (0 : ℂ) (0 : ℂ)))
  refine ⟨δ - 1, tsub_le_self.trans single_derivation, fun o y => eval (v y) (pderiv o G), fun o => ⟨partial_sum_mul_element o, fun y m => by
    rw [← homogeneous_eval_scalar_mul g1.pderiv]; exact (g2 y m).2 o⟩, by_contra fun z0 => ?_, k⟩
  have d0 : δ ≠ 0 := by
    rintro rfl
    obtain ⟨a, rfl⟩ : ∃ a, G = C a := ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 g1)⟩
    exact g_at_base (by rw [(eval_C a).symm.trans (eta2_over_eta3_cubed _ m0), map_zero])
  have integer_matrix_one : ∀ y ∈ D.X, eval (v y) (pderiv none G) = 0 := fun y hy => by_contra fun n => z0 ⟨y, hy, n⟩
  refine g_at_base ((smul_eq_zero.1 (exists_derivative_operator.symm.trans (Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (by_contra fun n =>
    basis_product (δ - 1) (by omega) ⟨tsub_le_self.trans single_derivation, _, n, g1.pderiv, ?_⟩)))).resolve_left d0)
  obtain _ | i := o
  · exact integer_matrix_one
  refine (c.minimal_primes_degree_bound (partial_sum_mul_element _).1.1 hw fun y hy => mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => ?_)).resolve_right fun q => hI (q _ m0)
  have := k y hy
  rw [integer_matrix_one y hy, zero_smul] at this
  exact (mul_eq_zero.1 (congrFun (eq_zero_of_vecMul_eq_zero (M := of fun i => cons_vector (v · (some i)) β y)
    (v := fun i => (-1) ^ 1 * eval (v y) (pderiv (some i) G)) n ((vecMul_eq_sum _ _).trans this.symm)) i)).resolve_left (by simp)

theorem row (hw : D.smooth_decay_condition (taylor_determinant D β fun x => z x ∘ I)) (j : Fin r) : ∃ d ≤ Z, ∃ p : Option (Fin (derivation_as_end D + 1)) → vec_2 D.n ℝ → ℂ, (∀ o, bounded_moment_condition M w d S t (p o) (bound_iterated (n + 2) V)) ∧
    (∃ y ∈ D.X, p none y ≠ 0) ∧ ∀ y ∈ D.X, p none y • cons_vector (z · j) β y = ∑ i, ((-1) ^ 1 * p (some i) y) • cons_vector (z · (I i)) β y :=
  row_expansion_formula c E property_embedding_monotone_in_R ht hΔ one_point_weighted_sum_probabilistic_independence_bounds hQ all_entries_in_trivial_subring en (v := fun y o => z y (o.elim j I)) (fun o => by rw [mul_one]; exact E.theta_specialization _) (fun y m _ => (ht y m).2 _) hI hw

theorem theta_proportionality (rZ : r ≤ Z) (eZ : derivation_as_end D + 1 ≤ Z) (hw : ∀ J, D.smooth_decay_condition (taylor_determinant D β fun x => z x ∘ J)) : ∃ d ≤ Z * (Z * Z),
    ∃ G : (Fin (derivation_as_end D + 1) → Fin r) → vec_2 D.n ℝ → ℂ, (∀ J, bounded_moment_condition M w d S t (G J) (V * (V * bound_iterated (n + 2) V + V))) ∧ (∃ y ∈ D.X, G I y ≠ 0) ∧
      ∀ J J', ∀ y ∈ D.X, G J y * taylor_determinant D β (fun x => z x ∘ J') y = G J' y * taylor_determinant D β (fun x => z x ∘ J) y := by
  classical
  choose d single_derivation p p1 p2 two_pow_le_ack_three using row c E property_embedding_monotone_in_R ht hΔ one_point_weighted_sum_probabilistic_independence_bounds hQ all_entries_in_trivial_subring en hI (hw I)
  have kernel_vanishes_on_range_complement : 0 ≤ V := Z.cast_nonneg.trans all_entries_in_trivial_subring
  have index_three : 0 ≤ bound_iterated (n + 2) V := by unfold bound_iterated; positivity
  have eval_at_point_derivation_wronskian_galois_invariance : ((derivation_as_end D + 1 : ℕ) : ℝ) ≤ V := (Nat.cast_le.2 eZ).trans all_entries_in_trivial_subring
  obtain ⟨A, a1, a2⟩ : ∃ A : Fin r → Fin (derivation_as_end D + 1) → vec_2 D.n ℝ → ℂ, (∀ j i, bounded_moment_condition M w (∑ j, d j) S t (A j i) (V * bound_iterated (n + 2) V)) ∧
      ∀ y ∈ D.X, ∀ j, (∏ j, p j none y) • cons_vector (z · j) β y = ∑ i, A j i y • cons_vector (z · (I i)) β y := by
    refine ⟨fun j i y => ∏ l, (if l = j then fun y => (-1) ^ 1 * p l (some i) y else p l none) y, fun j i => (bounded_moment_condition.height_prod_le fun l => by
      split_ifs; exacts [(p1 l _).neg_2, p1 l _]).mono (mul_le_mul_of_nonneg_right (by
        rw [Fintype.card_fin]; exact (Nat.cast_le.2 rZ).trans all_entries_in_trivial_subring) index_three), fun y hy j => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul, two_pow_le_ack_three j y hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), if_pos rfl, smul_smul]
    exact congrArg (fun u => (u * _) • _) (Finset.prod_congr rfl fun l h => by rw [if_neg (Finset.ne_of_mem_erase h)])
  have sc_from_growth := fun J : Fin (derivation_as_end D + 1) → Fin r => bounded_moment_condition.det fun a i => a1 (J a) i
  have k : ∀ J : Fin (derivation_as_end D + 1) → Fin r, ∀ y ∈ D.X, (∏ j, p j none y) ^ (derivation_as_end D + 1) * taylor_determinant D β (fun x => z x ∘ J) y =
      (of fun a i => A (J a) i y).det * taylor_determinant D β (fun x => z x ∘ I) y := fun J y hy => by
    have : (∏ j, p j none y) • (of fun a => cons_vector (z · (J a)) β y) = (of fun a i => A (J a) i y) * of fun i => cons_vector (z · (I i)) β y :=
      Matrix.ext fun a b => (congrFun (a2 y hy (J a)) b).trans (Finset.sum_apply _ _ _)
    have := congrArg det this
    rwa [det_smul, det_mul, Fintype.card_fin] at this
  refine ⟨_, Nat.mul_le_mul eZ ((Finset.sum_le_card_nsmul _ _ Z fun j _ => single_derivation j).trans (by
    rw [Finset.card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right Z rZ)), _, fun J => (sc_from_growth J).mono (by gcongr), ?_,
      fun J J' y hy => sub_eq_zero.1 ((c.minimal_primes_degree_bound (f := fun y => (of fun a i => A (J a) i y).det * taylor_determinant D β (fun x => z x ∘ J') y -
        (of fun a i => A (J' a) i y).det * taylor_determinant D β (fun x => z x ∘ J) y) ((theta_submodule D).sub_mem ((theta_submodule D).mul_mem (sc_from_growth J).1.1.1 (hw J'))
          ((theta_submodule D).mul_mem (sc_from_growth J').1.1.1 (hw J))) (hw I) fun y hy => by
            linear_combination taylor_determinant D β (fun x => z x ∘ J) y * k J' y hy - taylor_determinant D β (fun x => z x ∘ J') y * k J y hy).resolve_right
              (fun q => hI (q _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)) y hy)⟩
  obtain ⟨y, hy, v⟩ := c.common_zero_exists_for_analytic_family (fun o : Option (Fin r) => o.elim (taylor_determinant D β fun x => z x ∘ I) fun j => p j none) fun o => by
    cases o; exacts [hw I, (p1 _ _).1.1.1]
  exact ⟨y, hy, left_ne_zero_of_mul ((k I y hy).symm.trans_ne (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ q =>
    let ⟨x, hx, n⟩ := p2 j; n (v (some j) q x hx))) fun q => hI (v none q _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)))⟩

end almost_complex_lattice_automorphic.smoothness_elimination_density.lifting_condition_integrality_embedding_bounded

import Proofs.root_height_homogenization_2
import Proofs.number_field_height_norm

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open Polynomial entropy_decomposition_determinant bounded_height_framework bounded_height_framework.D entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section
variable {K : Type} [Field K]

theorem mv_polynomial_eq_of_eval_eq_on_nonzero_coord [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') :
    F = F' := by
  refine mul_left_cancel₀ (MvPolynomial.X_ne_zero i) (MvPolynomial.funext fun ξ => ?_)
  by_cases hξ : ξ i = 0
  · simp [hξ]
  · simp [h ξ hξ]

private theorem eval_weighted_homogeneous_scaling_root_height_bound_homogenization {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ n := by
    rw [← hF (MvPolynomial.mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.prod,
      Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem eval_transformed_polynomial_formula_root_height_bound_homogenization {a e : ℕ} {u : K[X][X]} (hu : weighted_degree_bound_root_height_bound_homogenization_3 a e u) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (expand_u_to_mvpoly a e u) =
      ξ (0, 0) ^ e * eval_pair_root_height_bound_homogenization u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [eval_pair_root_height_bound_homogenization, eval_eq_sum (p := u), sum_def, eval_finsetSum, expand_u_to_mvpoly, sum_def, map_sum,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_def, map_sum, eval_mul, eval_pow, eval_C, eval_eq_sum (p := u.coeff i), sum_def,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have := pow_ne_zero j h0
  have := pow_ne_zero (a * i) h0
  field_simp

theorem transformed_polynomial_weighted_homogeneous_root_height_bound_homogenization {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : weighted_degree_bound_root_height_bound_homogenization_3 a e u) :
    (expand_u_to_mvpoly a e u).IsWeightedHomogeneous (combined_weight a p) e := by
  rw [expand_u_to_mvpoly, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  have hX (v : Fin 3 × Fin 2) (k : ℕ) :=
    (MvPolynomial.isWeightedHomogeneous_X K (combined_weight a p) v).pow k
  convert (((MvPolynomial.isWeightedHomogeneous_C (combined_weight a p) ((u.coeff i).coeff j)).mul
    (hX (0, 0) (e - j - a * i))).mul (hX (2, 0) j)).mul (hX (1, 0) i) using 1
  simp only [combined_weight, weight_vector_a_root_height_bound_homogenization]
  simp
  have := Nat.mul_comm i a
  omega

theorem divisibility_of_X_in_transformed_polynomial {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : weighted_degree_bound_root_height_bound_homogenization_3 a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : mv_poly_fin3_fin2_root_height_bound_homogenization K) ^ m ∣ expand_u_to_mvpoly a e u := by
  rw [expand_u_to_mvpoly, sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  exact ((Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _).mul_right _).mul_right _

private theorem dehomogenize_eval_at_point (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    eval_pair_root_height_bound_homogenization (aeval_C0_to_bivariate F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [aeval_C0_to_bivariate, eval_pair_root_height_bound_homogenization]
  | add f g hf hg => simp only [aeval_C0_to_bivariate, map_add, eval_pair_root_height_bound_homogenization, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [aeval_C0_to_bivariate, map_mul, eval_pair_root_height_bound_homogenization, eval_mul, MvPolynomial.aeval_X,
        MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem univariate_to_mv_eval (c : analytic_growth_bounds K) (t0 : K) :
    (aeval_delta_to_polynomial c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [aeval_delta_to_polynomial]
  | add f g hf hg => simp only [aeval_delta_to_polynomial, map_add, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [aeval_delta_to_polynomial, map_mul, eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem pderiv_to_derivative_commutes (c : analytic_growth_bounds K) : aeval_delta_to_polynomial (MvPolynomial.pderiv 1 c) = derivative
    (aeval_delta_to_polynomial c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [aeval_delta_to_polynomial]
  | add f g hf hg => simp only [aeval_delta_to_polynomial, map_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [aeval_delta_to_polynomial, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul,
      smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
      ring

private theorem coeff_derivative_commutes_root_height_bound_homogenization_2 (u : K[X][X]) (n : ℕ) : (formal_derivative_x u).coeff n = derivative (u.coeff n) := by
  rw [formal_derivative_x, sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem coeff_pderiv_commutes (i : Fin 2) (G : (analytic_growth_bounds K)[X]) (n : ℕ) :
    (monomial_weight i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [bounded_height_framework.D.monomial_weight, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem map_commutes_with_homogenization (G : (analytic_growth_bounds K)[X]) : heights_valuations_kahler.alg_hom_option_elim (monomial_weight 1 G) = formal_derivative_x (heights_valuations_kahler.alg_hom_option_elim G) := by
  ext1 n
  rw [coeff_derivative_commutes_root_height_bound_homogenization_2, heights_valuations_kahler.alg_hom_option_elim, heights_valuations_kahler.alg_hom_option_elim, coeff_map, coeff_map,
      coeff_pderiv_commutes]
  exact pderiv_to_derivative_commutes _

theorem map_commutes_with_derivative_root_height_bound_homogenization (G : (analytic_growth_bounds K)[X]) : heights_valuations_kahler.alg_hom_option_elim (derivative G) = derivative
    (heights_valuations_kahler.alg_hom_option_elim G) :=
  (derivative_map G _).symm

private theorem rename_preserves_weighted_homogeneity_root_height_bound_homogenization_3 {a d : ℕ} {c : analytic_growth_bounds K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (weight_vector_a_root_height_bound_homogenization a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hc (MvPolynomial.mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun (i : Fin 3) (k : ℕ) => k • weight_vector_a_root_height_bound_homogenization a i)
      (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [weight_vector_a_root_height_bound_homogenization]

def weighted_degree_condition_root_height_bounds_3 (a w : ℕ) (H : (analytic_growth_bounds K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

private theorem weighted_degree_condition_root_height_bounds_3.support_bound_from_weighted_homogeneous {a w : ℕ} {H : (analytic_growth_bounds K)[X]} (hH : weighted_degree_condition_root_height_bounds_3 a w H)
    {i : ℕ} (hi : i ∈ H.support) : a * i ≤ w :=
  not_lt.mp fun h => mem_support_iff.mp hi (hH.2 i h)

theorem implies_weighted_homogeneous {a w : ℕ} {H : (analytic_growth_bounds K)[X]} (hH : weighted_degree_condition_root_height_bounds_3 a w H) :
    (eval_G_at_X1 H).IsWeightedHomogeneous (weight_vector_a_root_height_bound_homogenization a) w := by
  rw [eval_G_at_X1, eval₂_eq_sum, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle := hH.support_bound_from_weighted_homogeneous hi
  convert (rename_preserves_weighted_homogeneity_root_height_bound_homogenization_3 (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (weight_vector_a_root_height_bound_homogenization a) (1 : Fin 3)).pow i) using 1
  simp [weight_vector_a_root_height_bound_homogenization]
  have := Nat.mul_comm i a
  omega

theorem eval_homogenized_polynomial_root_height_bound_homogenization {a w : ℕ} {H : (analytic_growth_bounds K)[X]} (hH : weighted_degree_condition_root_height_bounds_3 a w H)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (lift_to_power_ring K (eval_G_at_X1 H)) =
      ξ (0, 0) ^ w * eval_pair_root_height_bound_homogenization (heights_valuations_kahler.alg_hom_option_elim H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  rw [lift_to_power_ring, MvPolynomial.eval_rename, eval_G_at_X1, hom_eval₂, eval₂_eq_sum, sum_def,
      eval_pair_root_height_bound_homogenization, heights_valuations_kahler.alg_hom_option_elim,
    eval_map, eval₂_eq_sum, sum_def, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle := hH.support_bound_from_weighted_homogeneous hi
  have existence_special_eigenvector : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have eval2_homogeneous_scaling_compatible_embedding_lifting := eval_weighted_homogeneous_scaling_root_height_bound_homogenization (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [existence_special_eigenvector] at eval2_homogeneous_scaling_compatible_embedding_lifting
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := univariate_to_mv_eval (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [aeval_delta_to_polynomial] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.eval_rename, MvPolynomial.eval_X, eval_mul, eval_pow, eval_C] at *
  rw [hcomp, eval2_homogeneous_scaling_compatible_embedding_lifting, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have := pow_ne_zero (a * i) h0
  field_simp

theorem weighted_degree_condition_root_height_bounds_3.derivative_preserves {a w : ℕ} {H : (analytic_growth_bounds K)[X]} (hH : weighted_degree_condition_root_height_bounds_3 a w H) :
    weighted_degree_condition_root_height_bounds_3 a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem weighted_degree_condition_root_height_bounds_3.shift_preserves_root_height_bound_homogenization {a w : ℕ} {H : (analytic_growth_bounds K)[X]} (hH : weighted_degree_condition_root_height_bounds_3 a w H) :
    weighted_degree_condition_root_height_bounds_3 a (w - 1) (monomial_weight 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_pderiv_commutes, show w - 1 - a * i = w - a * i - 1 by omega]
    exact (hH.1 i).pderiv
  · rw [coeff_pderiv_commutes]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by simpa [show w - a * i = 0 by omega] using hH.1 i
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc),
          MvPolynomial.pderiv_C]

private theorem homogenization_additive (G H : (analytic_growth_bounds K)[X]) : eval_G_at_X1 (G + H) = eval_G_at_X1 G +
    eval_G_at_X1 H :=
  eval₂_add _ _

theorem pderiv1_commutes_with_homogenization (H : (analytic_growth_bounds K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (eval_G_at_X1 H) = eval_G_at_X1 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, homogenization_additive, homogenization_additive, map_add, hp, hq]
  | monomial n c =>
    have hr : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
      induction c using MvPolynomial.induction_on with
      | C k => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | mul_X f j hf =>
        rw [map_mul, Derivation.leibniz, hf, MvPolynomial.rename_X]
        fin_cases j <;> simp [MvPolynomial.pderiv_X]
    simp only [eval_G_at_X1, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
    ring

theorem pderiv2_commutes_with_homogenization (H : (analytic_growth_bounds K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (eval_G_at_X1 H) = eval_G_at_X1 (monomial_weight 1 H) := by
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    have bound_add_diophantine_approximation_bounds_7 : monomial_weight 1 (p + q) = monomial_weight 1 p + monomial_weight 1 q := by
      ext1 n
      simp only [coeff_pderiv_commutes, coeff_add, map_add]
    rw [bound_add_diophantine_approximation_bounds_7, homogenization_additive, homogenization_additive, map_add, hp, hq]
  | monomial n c =>
    have h_nat_degree_bound : monomial_weight 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := by
      ext1 m
      rw [coeff_pderiv_commutes, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hr
    rw [h_nat_degree_bound]
    simp only [eval_G_at_X1, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp
    ring

theorem homogenization_commutes_with_ring_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (eval_G_at_X1 G) = eval_G_at_X1 (G.map (MvPolynomial.map f)) := by
  rw [eval_G_at_X1, eval_G_at_X1, hom_eval₂, eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem cartier_operator_identity {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (weight_vector_a_root_height_bound_homogenization a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, lift_to_power_ring K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + lift_to_power_ring K C0) -
      lift_to_power_ring K (MvPolynomial.pderiv 1 W) ^ p * binomial_type_polynomial p a - lift_to_power_ring K (MvPolynomial.pderiv 2
          W) ^ p * cross_difference_poly p -
      MvPolynomial.X (0, 0) ^ p * lift_to_power_ring K C0 = (e : mv_poly_fin3_fin2_root_height_bound_homogenization K) * MvPolynomial.X (0, 1) *
          lift_to_power_ring K W ^ p := by
  have logHeight_nat_bound (n : ℕ) : (n : mv_poly_fin3_fin2_root_height_bound_homogenization K) ^ p = n := by rw [← frobenius_def, map_natCast]
  have hE := congrArg (lift_to_power_ring K) hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, weight_vector_a_root_height_bound_homogenization, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, nsmul_eq_mul, map_add,
    map_mul, map_natCast, lift_to_power_ring, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, logHeight_nat_bound] at hP
  simp only [map_pow, Fin.sum_univ_three, binomial_type_polynomial, cross_difference_poly, lift_to_power_ring]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem sub_root_height_bound_homogenization (u v : K[X][X]) (t0 s0 : K) :
    eval_pair_root_height_bound_homogenization (u - v) t0 s0 = eval_pair_root_height_bound_homogenization u t0 s0 - eval_pair_root_height_bound_homogenization v t0 s0 := by
  simp [eval_pair_root_height_bound_homogenization]

theorem mul_root_height_bound_homogenization (u v : K[X][X]) (t0 s0 : K) :
    eval_pair_root_height_bound_homogenization (u * v) t0 s0 = eval_pair_root_height_bound_homogenization u t0 s0 * eval_pair_root_height_bound_homogenization v t0 s0 := by
  simp [eval_pair_root_height_bound_homogenization]

theorem pow_root_height_bound_homogenization (u : K[X][X]) (n : ℕ) (t0 s0 : K) : eval_pair_root_height_bound_homogenization (u ^ n) t0 s0 = eval_pair_root_height_bound_homogenization u t0 s0 ^
    n := by
  simp [eval_pair_root_height_bound_homogenization]

theorem mv_poly_eval_sum_const (h : K[X]) (t0 s0 : K) : eval_pair_root_height_bound_homogenization (C h) t0 s0 = h.eval t0 := by
  simp [eval_pair_root_height_bound_homogenization]

theorem weighted_homogeneous_eval_decomposition {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (weight_vector_a_root_height_bound_homogenization a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (lift_to_power_ring K F) =
      ξ (0, 0) ^ e * eval_pair_root_height_bound_homogenization (aeval_C0_to_bivariate F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have existence_special_eigenvector : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ weight_vector_a_root_height_bound_homogenization a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [weight_vector_a_root_height_bound_homogenization, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [dehomogenize_eval_at_point, lift_to_power_ring, MvPolynomial.eval_rename, existence_special_eigenvector, eval_weighted_homogeneous_scaling_root_height_bound_homogenization hF]

theorem homogeneous_rename_eval_decomposition {d : ℕ} {r : analytic_growth_bounds K} (hr : r.IsHomogeneous d)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (lift_to_power_ring K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (aeval_delta_to_polynomial r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have existence_special_eigenvector : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [lift_to_power_ring, MvPolynomial.eval_rename, MvPolynomial.eval_rename, univariate_to_mv_eval, existence_special_eigenvector,
      eval_weighted_homogeneous_scaling_root_height_bound_homogenization hr]

end

end multivariate_polynomial_homogeneous.heights_valuations_kahler

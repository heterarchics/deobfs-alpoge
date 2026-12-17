import Proofs.witt_vector_weight_bounds_3

noncomputable section
namespace bounded_height_framework.D
open Polynomial

section
variable {K : Type} [Field K]

theorem mv_polynomial_eq_of_eval_eq [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') : F = F' := by
  have hX : (MvPolynomial.X i : MvPolynomial σ K) * F = MvPolynomial.X i * F' := by
    apply MvPolynomial.funext
    intro ξ
    by_cases hξ : ξ i = 0
    · simp [hξ]
    · simp [h ξ hξ]
  exact mul_left_cancel₀ (MvPolynomial.X_ne_zero i) hX

theorem weighted_homogeneous_eval_scaling_root_height_bounds_3 {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = n := hF (MvPolynomial.mem_support_iff.mp hm)
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hw] at hc
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem eval_transformed_polynomial_root_height_bounds_3 {a e : ℕ} {u : K[X][X]} (hu : nnreal_weighted_index a e u) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (reindex_polynomial_root_height_bounds_3 a e u) =
      ξ (0, 0) ^ e * eval_polynomial_at_pair u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [eval_polynomial_at_pair, Polynomial.eval_eq_sum (p := u), Polynomial.sum_def, Polynomial.eval_finset_sum, reindex_polynomial_root_height_bounds_3, Polynomial.sum_def,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_eq_sum (p := u.coeff i), Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j + a * i ≤ e := by
    have h1 := hu i (Polynomial.mem_support_iff.mp hi)
    have h2 := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have hj' : ξ (0, 0) ^ j ≠ 0 := pow_ne_zero _ h0
  have hi' : ξ (0, 0) ^ (a * i) ≠ 0 := pow_ne_zero _ h0
  field_simp

theorem transformed_polynomial_weighted_homogeneous_root_height_bounds_3 {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : nnreal_weighted_index a e u) :
    (reindex_polynomial_root_height_bounds_3 a e u).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) e := by
  rw [reindex_polynomial_root_height_bounds_3, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle : j + a * i ≤ e := by
    have h1 := hu i (Polynomial.mem_support_iff.mp hi)
    have h2 := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  have hx : ∀ (v : Fin 3 × Fin 2) (k : ℕ), ((MvPolynomial.X v : complex_p_adic_instances K) ^ k).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (k * extended_weight_root_height_bounds_3 a p v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K (extended_weight_root_height_bounds_3 a p) v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (extended_weight_root_height_bounds_3 a p) (((u.coeff i).coeff j) : K)).mul
    (hx (0, 0) (e - j - a * i))).mul (hx (2, 0) j)).mul (hx (1, 0) i)
  convert this using 1
  simp [extended_weight_root_height_bounds_3, weight_vector_root_height_bounds_3_3]
  have := Nat.mul_comm i a
  omega

theorem divisibility_by_X0_power {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : nnreal_weighted_index a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : complex_p_adic_instances K) ^ m ∣ reindex_polynomial_root_height_bounds_3 a e u := by
  rw [reindex_polynomial_root_height_bounds_3, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (Polynomial.mem_support_iff.mp hi)
  have h2 := Polynomial.le_natDegree_of_mem_supp j hj
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _) _) _

theorem eval_rename_three_var (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    eval_polynomial_at_pair (aeval_to_iterated_polynomial F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [aeval_to_iterated_polynomial, eval_polynomial_at_pair]
  | add f g hf hg => simp only [aeval_to_iterated_polynomial, map_add, eval_polynomial_at_pair, Polynomial.eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [aeval_to_iterated_polynomial, map_mul, eval_polynomial_at_pair, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem eval_eq_mv_eval (c : analytic_growth_bounds K) (t0 : K) : (aeval_to_polynomial c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [aeval_to_polynomial]
  | add f g hf hg => simp only [aeval_to_polynomial, map_add, Polynomial.eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [aeval_to_polynomial, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

theorem pderiv1_commutes_with_univariate_map (c : analytic_growth_bounds K) : aeval_to_polynomial (MvPolynomial.pderiv 1 c) = derivative (aeval_to_polynomial c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [aeval_to_polynomial]
  | add f g hf hg => simp only [aeval_to_polynomial, map_add, derivative_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [aeval_to_polynomial, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul, smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i <;> simp [MvPolynomial.pderiv_X] <;> ring

private theorem derivative_coeff_root_height_bounds_3_4 (u : K[X][X]) (n : ℕ) : (coeff_derivative_sum u).coeff n = derivative (u.coeff n) := by
  rw [coeff_derivative_sum, Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, derivative_zero]

private theorem coeff_pderiv_univariate (i : Fin 2) (G : (analytic_growth_bounds K)[X]) (n : ℕ) : (eqn_to_divisor i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [eqn_to_divisor, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem pderiv1_commutes_with_dehom (G : (analytic_growth_bounds K)[X]) : map_aeval_to_polynomial (eqn_to_divisor 1 G) = coeff_derivative_sum (map_aeval_to_polynomial G) := by
  ext1 n
  rw [derivative_coeff_root_height_bounds_3_4, map_aeval_to_polynomial, map_aeval_to_polynomial, Polynomial.coeff_map, Polynomial.coeff_map, coeff_pderiv_univariate]
  exact pderiv1_commutes_with_univariate_map _

theorem derivative_commutes_with_dehom (G : (analytic_growth_bounds K)[X]) : map_aeval_to_polynomial (derivative G) = derivative (map_aeval_to_polynomial G) :=
  (Polynomial.derivative_map G _).symm

private theorem rename_preserves_weighted_homogeneity_root_height_bounds_3_4 {a d : ℕ} {c : analytic_growth_bounds K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (weight_vector_root_height_bounds_3_3 a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  have hd : Finsupp.weight 1 s = d := hc (MvPolynomial.mem_support_iff.mp hs)
  rw [← hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index
    (h := fun (i : Fin 3) (k : ℕ) => k • weight_vector_root_height_bounds_3_3 a i) (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [weight_vector_root_height_bounds_3_3]

def weighted_degree_condition_root_height_bounds_3 (a w : ℕ) (H : (analytic_growth_bounds K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

theorem weighted_degree_implies_weighted_homogeneous {a w : ℕ} {H : (analytic_growth_bounds K)[X]} (hH : weighted_degree_condition_root_height_bounds_3 a w H) :
    (eval_substitute_x1 H).IsWeightedHomogeneous (weight_vector_root_height_bounds_3_3 a) w := by
  rw [eval_substitute_x1, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle : a * i ≤ w := by
    by_contra h
    exact Polynomial.mem_support_iff.mp hi (hH.2 i (by omega))
  have := (rename_preserves_weighted_homogeneity_root_height_bounds_3_4 (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (weight_vector_root_height_bounds_3_3 a) (1 : Fin 3)).pow i)
  convert this using 1
  simp [weight_vector_root_height_bounds_3_3]
  have := Nat.mul_comm i a
  omega

theorem eval_of_weighted_homogeneous {a w : ℕ} {H : (analytic_growth_bounds K)[X]} (hH : weighted_degree_condition_root_height_bounds_3 a w H) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 H)) =
      ξ (0, 0) ^ w * eval_polynomial_at_pair (map_aeval_to_polynomial H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [rename_to_fin3_fin2_root_height_bounds_3, MvPolynomial.eval_rename, eval_substitute_x1, Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    eval_polynomial_at_pair, map_aeval_to_polynomial, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.eval_finset_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : a * i ≤ w := by
    by_contra h
    exact Polynomial.mem_support_iff.mp hi (hH.2 i (by omega))
  have existence_special_eigenvector : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have eval2_homogeneous_scaling_compatible_embedding_lifting := weighted_homogeneous_eval_scaling_root_height_bounds_3 (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [existence_special_eigenvector] at eval2_homogeneous_scaling_compatible_embedding_lifting
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := eval_eq_mv_eval (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [aeval_to_polynomial] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_rename, MvPolynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, map_mul, map_pow] at *
  rw [hcomp, eval2_homogeneous_scaling_compatible_embedding_lifting, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have hi' : ξ (0, 0) ^ (a * i) ≠ 0 := pow_ne_zero _ h0
  field_simp

theorem weighted_degree_condition_root_height_bounds_3.bounded_complexity_derivative {a w : ℕ} {H : (analytic_growth_bounds K)[X]} (hH : weighted_degree_condition_root_height_bounds_3 a w H) :
    weighted_degree_condition_root_height_bounds_3 a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [Polynomial.coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [Polynomial.coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem weighted_degree_condition_root_height_bounds_3.eqn_to_divisor {a w : ℕ} {H : (analytic_growth_bounds K)[X]} (hH : weighted_degree_condition_root_height_bounds_3 a w H) : weighted_degree_condition_root_height_bounds_3 a (w - 1) (eqn_to_divisor 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_pderiv_univariate]
    have h1 := (hH.1 i).pderiv (i := (1 : Fin 2))
    rwa [show w - a * i - 1 = w - 1 - a * i by omega] at h1
  · rw [coeff_pderiv_univariate]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by
        have h1 := hH.1 i
        rwa [show w - a * i = 0 by omega] at h1
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc), MvPolynomial.pderiv_C]

theorem additive_root_height_bounds_3 (G H : (analytic_growth_bounds K)[X]) : eval_substitute_x1 (G + H) = eval_substitute_x1 G + eval_substitute_x1 H := Polynomial.eval₂_add _ _

theorem pderiv1_equals_derivative (H : (analytic_growth_bounds K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (eval_substitute_x1 H) = eval_substitute_x1 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, additive_root_height_bounds_3, additive_root_height_bounds_3, map_add, hp, hq]
  | monomial n c =>
    have hr : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
      induction c using MvPolynomial.induction_on with
      | C k => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | mul_X f j hf =>
        rw [map_mul, Derivation.leibniz, hf, MvPolynomial.rename_X]
        fin_cases j <;> simp [MvPolynomial.pderiv_X]
    simp only [eval_substitute_x1, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, smul_zero, add_zero]
    ring

theorem pderiv2_equals (H : (analytic_growth_bounds K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (eval_substitute_x1 H) = eval_substitute_x1 (eqn_to_divisor 1 H) := by
  have bound_add_diophantine_approximation_bounds_7 : ∀ p q : (analytic_growth_bounds K)[X], eqn_to_divisor 1 (p + q) = eqn_to_divisor 1 p + eqn_to_divisor 1 q := fun p q => by
    ext1 n
    simp only [coeff_pderiv_univariate, Polynomial.coeff_add, map_add]
  have h_nat_degree_bound_2 : ∀ (n : ℕ) (c : analytic_growth_bounds K), eqn_to_divisor 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := fun n c => by
    ext1 m
    rw [coeff_pderiv_univariate, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs <;> simp
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [bound_add_diophantine_approximation_bounds_7, additive_root_height_bounds_3, additive_root_height_bounds_3, map_add, hp, hq]
  | monomial n c =>
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at hr
    rw [h_nat_degree_bound_2]
    simp only [eval_substitute_x1, Polynomial.eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp [Pi.single_apply]
    ring

theorem commutes_with_map_root_height_bounds_3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (eval_substitute_x1 G) = eval_substitute_x1 (G.map (MvPolynomial.map f)) := by
  rw [eval_substitute_x1, eval_substitute_x1, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem frobenius_like_identity_weighted_homogeneous_root_height_bounds_3 {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (weight_vector_root_height_bounds_3_3 a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + rename_to_fin3_fin2_root_height_bounds_3 K C0) -
      rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 1 W) ^ p * cross_monomial_pa p a - rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 2 W) ^ p * analytic_diophantine_approximation p -
      MvPolynomial.X (0, 0) ^ p * rename_to_fin3_fin2_root_height_bounds_3 K C0 = (e : complex_p_adic_instances K) * MvPolynomial.X (0, 1) * rename_to_fin3_fin2_root_height_bounds_3 K W ^ p := by
  have logHeight_nat_bound : ∀ n : ℕ, ((n : complex_p_adic_instances K)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have h_e_eq_zero := hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, weight_vector_root_height_bounds_3_3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_smul, nsmul_eq_mul] at h_e_eq_zero
  have hE := congrArg (rename_to_fin3_fin2_root_height_bounds_3 K) h_e_eq_zero
  simp only [map_add, map_mul, map_natCast, rename_to_fin3_fin2_root_height_bounds_3, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, logHeight_nat_bound] at hP
  simp only [map_pow, Fin.sum_univ_three, cross_monomial_pa, analytic_diophantine_approximation, rename_to_fin3_fin2_root_height_bounds_3]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem subtractive_root_height_bounds_3 (u v : K[X][X]) (t0 s0 : K) : eval_polynomial_at_pair (u - v) t0 s0 = eval_polynomial_at_pair u t0 s0 - eval_polynomial_at_pair v t0 s0 := by simp [eval_polynomial_at_pair]

theorem multiplicative_root_height_bounds_3 (u v : K[X][X]) (t0 s0 : K) : eval_polynomial_at_pair (u * v) t0 s0 = eval_polynomial_at_pair u t0 s0 * eval_polynomial_at_pair v t0 s0 := by simp [eval_polynomial_at_pair]

theorem power_root_height_bounds_3 (u : K[X][X]) (n : ℕ) (t0 s0 : K) : eval_polynomial_at_pair (u ^ n) t0 s0 = eval_polynomial_at_pair u t0 s0 ^ n := by simp [eval_polynomial_at_pair]

theorem constant_root_height_bounds_3 (h : K[X]) (t0 s0 : K) : eval_polynomial_at_pair (C h) t0 s0 = h.eval t0 := by simp [eval_polynomial_at_pair]

theorem eval_weighted_homogeneous_general {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (weight_vector_root_height_bounds_3_3 a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K F) =
      ξ (0, 0) ^ e * eval_polynomial_at_pair (aeval_to_iterated_polynomial F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have existence_special_eigenvector : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ weight_vector_root_height_bounds_3_3 a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [weight_vector_root_height_bounds_3_3, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [eval_rename_three_var, rename_to_fin3_fin2_root_height_bounds_3, MvPolynomial.eval_rename, existence_special_eigenvector, weighted_homogeneous_eval_scaling_root_height_bounds_3 hF]

theorem eval_rename_homogeneous {d : ℕ} {r : analytic_growth_bounds K} (hr : r.IsHomogeneous d) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (aeval_to_polynomial r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have existence_special_eigenvector : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [rename_to_fin3_fin2_root_height_bounds_3, MvPolynomial.eval_rename, MvPolynomial.eval_rename, eval_eq_mv_eval, existence_special_eigenvector, weighted_homogeneous_eval_scaling_root_height_bounds_3 hr]

end

end bounded_height_framework.D

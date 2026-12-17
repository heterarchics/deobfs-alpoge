import Proofs.homogeneous_height_lift
import Proofs.number_field_height_norm

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
open bounded_height_framework
open D Polynomial

variable {F : Type} [Field F]

private theorem homogeneous_mvpoly_eval_scaling_homogeneous_height_bounds {K : Type} [Field K] {n : ℕ} {P : analytic_growth_bounds K}
    (hP : P.IsHomogeneous n)
    (c x z : K) : MvPolynomial.eval ![c * x, c * z] P = c ^ n * MvPolynomial.eval ![x, z] P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := homogeneous_degree_sum_multivariate_polynomial_homogeneous hP hm
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  rw [← h, pow_add]
  ring

private theorem homogeneous_univariate_eval_scaling {K : Type} [Field K] {n : ℕ} {H : (analytic_growth_bounds K)[X]}
    (hH : ∀ i, (H.coeff i).IsHomogeneous (n - i)) (hz : ∀ i, n < i → H.coeff i = 0) (c x y z : K) :
    tensor_table_evaluate H (c * x) (c * y) (c * z) = c ^ n * tensor_table_evaluate H x y z := by
  have hd : H.natDegree < n + 1 := Nat.lt_succ_of_le
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 hz)
  unfold tensor_table_evaluate
  rw [Polynomial.eval₂_eq_sum_range' _ hd, Polynomial.eval₂_eq_sum_range' _ hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [homogeneous_mvpoly_eval_scaling_homogeneous_height_bounds (hH i), mul_pow,
    show c ^ n = c ^ (n - i) * c ^ i by rw [← pow_add, Nat.sub_add_cancel hi]]
  ring

private theorem lift_homogeneous_scaling_root_height_and_homogeneous_degree {K : Type} [Field K] [Algebra F K] {n : ℕ} {H : (analytic_growth_bounds F)[X]}
    (hH : ∀ i, (H.coeff i).IsHomogeneous (n - i)) (hz : ∀ i, n < i → H.coeff i = 0) (c x y z : K) :
    tensor_table_evaluate (lift K H) (c * x) (c * y) (c * z) = c ^ n * tensor_table_evaluate (lift K H) x y z :=
  homogeneous_univariate_eval_scaling (fun i => by rw [lift, Polynomial.coeff_map]; exact (hH i).map _)
    (fun i hi => by rw [lift, Polynomial.coeff_map, hz i hi, map_zero]) c x y z

private theorem lift_trivariate_decomposition (K : Type) [Field K] [Algebra F K] (G : (analytic_growth_bounds F)[X]) (α β : F)
    (lam : analytic_growth_bounds F)
    (x y z : K) :
    tensor_table_evaluate (lift K (linear_combination_derivatives_root_height_bounds_3 G α β lam)) x y z = algebraMap F K α * tensor_table_evaluate (lift K (monomial_weight 0 G)) x y z +
      algebraMap F K β * tensor_table_evaluate (lift K (monomial_weight 1 G)) x y z +
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F K) lam) * tensor_table_evaluate
          (lift K (derivative G)) x y z := by
  simp only [tensor_table_evaluate, lift, linear_combination_derivatives_root_height_bounds_3, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.map_C, MvPolynomial.eval_C]

private theorem univariate_eval_as_bivariate_eval {K : Type} [Field K] (P : analytic_growth_bounds K) (t : K) :
    (alg_hom_option_elim P).eval t = MvPolynomial.eval ![1, t] P := by
  have h : (Polynomial.evalRingHom t).comp alg_hom_option_elim = MvPolynomial.eval ![1, t] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [alg_hom_option_elim]
    · intro i
      fin_cases i <;> simp [alg_hom_option_elim]
  exact RingHom.congr_fun h P

private theorem count_scaled (N : ℕ) : (N * (1 * (N - 1)) + 1) * (N * 2) ≤ 2 * N ^ 3 := by
  rcases N with _ | M
  · simp
  · simp only [one_mul, Nat.add_sub_cancel]
    nlinarith [Nat.zero_le (M * M), Nat.zero_le M]

theorem geodesic_deriv_exists [CharZero F] {N : ℕ} {G : (analytic_growth_bounds F)[X]} (hF : monic_homogeneous_degree_condition 1 N G)
    (hΔ : project_x G (derivative G) ≠ 0)
    (aeval_homogeneous_scaling_span_integrality_transcendence : ∀ x y z : AlgebraicClosure F, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
      tensor_table_evaluate (lift _ (monomial_weight 0 G)) x y z ≠ 0 ∨ tensor_table_evaluate (lift _ (monomial_weight 1 G)) x y z ≠ 0 ∨
        tensor_table_evaluate (lift _ (derivative G)) x y z ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ x y z : AlgebraicClosure F, x ≠ 0 ∨ z ≠ 0 →
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) (project_x G (derivative G))) = 0 →
      tensor_table_evaluate (lift _ G) x y z = 0 → tensor_table_evaluate (lift _ (linear_combination_derivatives_root_height_bounds_3 G 1 j (MvPolynomial.C ((j : F) ^ 2)))) x y z
          ≠ 0 := by
  classical
  have : CharZero (AlgebraicClosure F) := charZero_of_injective_algebraMap
      (algebraMap F _).injective
  have h_is_homogeneous : (MvPolynomial.map (algebraMap F (AlgebraicClosure F))
      (project_x G (derivative G))).IsHomogeneous
      (N * (1 * (N - 1))) := (heights_valuations_kahler.resultant_is_homogeneous_root_height_bound_homogenization hF).map _
  have h_ne_zero_right : MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (project_x G (derivative G)) ≠ 0 := by
    intro h
    apply hΔ
    apply MvPolynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
    rw [map_zero]
    exact h
  obtain ⟨p, hp⟩ : ∃ p : (AlgebraicClosure F)[X],
      p = alg_hom_option_elim (MvPolynomial.map (algebraMap F (AlgebraicClosure F))
          (project_x G (derivative G))) :=
    ⟨_, rfl⟩
  have hp0 : p ≠ 0 := by
    intro h
    refine h_ne_zero_right (univariate_injective_on_homogeneous h_is_homogeneous (MvPolynomial.isHomogeneous_zero _ _ _) ?_)
    rw [← hp, h, map_zero]
  have hT : p.roots.toFinset.card ≤ N * (1 * (N - 1)) :=
    (Multiset.toFinset_card_le _).trans ((card_roots' p).trans
      (hp ▸ (univariate_natDegree_le_totalDegree_multivariate_polynomial_homogeneous _).trans (h_is_homogeneous.totalDegree h_ne_zero_right).le))
  obtain ⟨B, hB⟩ : ∃ B : Finset (AlgebraicClosure F × AlgebraicClosure F),
      B = insert (0, 1) (p.roots.toFinset.image fun t => (1, t)) := ⟨_, rfl⟩
  have hBc : B.card ≤ N * (1 * (N - 1)) + 1 := by
    rw [hB]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans hT) 1)
  have measurable_g : (lift (AlgebraicClosure F) G).Monic := hF.monic.map _
  obtain ⟨Y_sum_component, unique_derivation_implies_homogeneous_irreducibility⟩ : ∃ Y_sum_component : AlgebraicClosure F × AlgebraicClosure F → Finset (AlgebraicClosure F),
      ∀ b, Y_sum_component b = ((lift (AlgebraicClosure F) G).map
          (MvPolynomial.eval ![b.1, b.2])).roots.toFinset :=
    ⟨_, fun _ => rfl⟩
  have sum_card_bound : ∀ b, (Y_sum_component b).card ≤ N := fun b => by
    rw [unique_derivation_implies_homogeneous_irreducibility]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (le_of_eq ?_))
    rw [measurable_g.natDegree_map, lift, hF.monic.natDegree_map, hF.deg]
  obtain ⟨Q, hQ⟩ : ∃ Q : AlgebraicClosure F × AlgebraicClosure F → AlgebraicClosure F →
      (AlgebraicClosure F)[X],
      ∀ b y, Q b y = C (tensor_table_evaluate (lift _ (derivative G)) b.1 y b.2) * X ^ 2 +
        C (tensor_table_evaluate (lift _ (monomial_weight 1 G)) b.1 y b.2) * X + C (tensor_table_evaluate (lift _ (monomial_weight 0 G)) b.1 y b.2) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : Finset (AlgebraicClosure F),
      J = B.biUnion fun b => (Y_sum_component b).biUnion fun y => (Q b y).roots.toFinset := ⟨_, rfl⟩
  have height_sum_bound_3 : J.card ≤ B.card * (N * 2) := by
    rw [left_kernel_of_one_minus_eps]
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (N * 2) fun b _ => ?_).trans (le_of_eq (smul_eq_mul _ _))
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 2 fun y _ => ?_).trans ?_
    · rw [hQ]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_quadratic_le)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right 2 (sum_card_bound b)
  have hlt : J.card < ((Finset.range (2 * N ^ 3 + 1)).image fun j : ℕ =>
      (j : AlgebraicClosure F)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (height_sum_bound_3.trans ((Nat.mul_le_mul_right _ hBc).trans (count_scaled N)))
  obtain ⟨e, he, h_coeff_in_filter⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), fun x y z hxz h_triple hG hf => h_coeff_in_filter ?_⟩
  obtain ⟨c, hc, hb⟩ : ∃ c : AlgebraicClosure F, c ≠ 0 ∧ (c * x, c * z) ∈ B := by
    rw [hB]
    by_cases hx : x = 0
    · have hz : z ≠ 0 := hxz.resolve_left (not_not.2 hx)
      refine ⟨z⁻¹, inv_ne_zero hz, ?_⟩
      rw [hx, mul_zero, inv_mul_cancel₀ hz]
      exact Finset.mem_insert_self _ _
    · refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
      rw [inv_mul_cancel₀ hx]
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x⁻¹ * z, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, hp, univariate_eval_as_bivariate_eval]
      have h := homogeneous_mvpoly_eval_scaling_homogeneous_height_bounds h_is_homogeneous x⁻¹ x z
      rw [inv_mul_cancel₀ hx, h_triple, mul_zero] at h
      exact h
  have h_homogeneous : ∀ i, (G.coeff i).IsHomogeneous (N - i) := fun i => by
    by_cases hi : i ≤ N
    · have h := hF.hom i hi
      rwa [one_mul] at h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; omega)]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  have h_last_component : ∀ i, N < i → G.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; exact hi)
  have h_homogeneous_coeff : ∀ i, ((linear_combination_derivatives_root_height_bounds_3 G 1 (j : F) (MvPolynomial.C ((j : F) ^ 2))).coeff i).IsHomogeneous
      (N - 1 - i) :=
    fun i => by
      have h := heights_valuations_kahler.pde_operator_coeff_homogeneous ⟨hF.monic, hF.deg, hF.hom⟩ le_rfl
        (MvPolynomial.isHomogeneous_C (Fin 2) ((j : F) ^ 2)) 1 (j : F) i
      rwa [show N - 1 - i = 1 * N - 1 - 1 * i by omega]
  have hfz : ∀ i, N - 1 < i → (linear_combination_derivatives_root_height_bounds_3 G 1 (j : F) (MvPolynomial.C ((j : F) ^ 2))).coeff i = 0 :=
      fun i hi => by
    exact heights_valuations_kahler.pde_operator_coeff_vanishes ⟨hF.monic, hF.deg, hF.hom⟩ (by omega)
  have approx_comap_prop : tensor_table_evaluate (lift _ G) (c * x) (c * y) (c * z) = 0 := by
    rw [lift_homogeneous_scaling_root_height_and_homogeneous_degree h_homogeneous h_last_component, hG, mul_zero]
  have hfb := lift_homogeneous_scaling_root_height_and_homogeneous_degree (K := AlgebraicClosure F) h_homogeneous_coeff hfz c x y z
  rw [hf, mul_zero, lift_trivariate_decomposition] at hfb
  simp only [map_one, map_natCast, map_pow, one_mul] at hfb
  have kernel_nonzero : c * x ≠ 0 ∨ c * y ≠ 0 ∨ c * z ≠ 0 := by
    rcases hxz with h | h
    · exact Or.inl (mul_ne_zero hc h)
    · exact Or.inr (Or.inr (mul_ne_zero hc h))
  have h_log_height_nonneg_2 : Q (c * x, c * z) (c * y) ≠ 0 := by
    intro h0
    rw [hQ] at h0
    rcases aeval_homogeneous_scaling_span_integrality_transcendence _ _ _ kernel_nonzero with h | h | h
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 0) h0
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 1) h0
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 2) h0
  have hy : c * y ∈ Y_sum_component (c * x, c * z) := by
    rw [unique_derivation_implies_homogeneous_irreducibility, Multiset.mem_toFinset, mem_roots ((measurable_g.map _).ne_zero), IsRoot.def,
        Polynomial.eval_map]
    exact approx_comap_prop
  have bounded_integral_power_and_root : (Q (c * x, c * z) (c * y)).IsRoot (j : AlgebraicClosure F) := by
    rw [hQ, IsRoot.def]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination hfb
  rw [left_kernel_of_one_minus_eps]
  exact Finset.mem_biUnion.2 ⟨_, hb, Finset.mem_biUnion.2
      ⟨_, hy, Multiset.mem_toFinset.2 ((mem_roots h_log_height_nonneg_2).2 bounded_integral_power_and_root)⟩⟩

end multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds

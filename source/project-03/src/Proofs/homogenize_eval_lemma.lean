module
public import Proofs.theta_quotient_local_ring
public import Proofs.fourier_series_theta_character

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial Module

section section_main_2

variable {κ S : Type}

private lemma aeval_eq_eval_pointwise_gaussian_theta_transformations_2 (w : κ → S → ℂ) (G : MvPolynomial κ ℂ) (z : S) :
    aeval w G z = eval (fun c => w c z) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [Pi.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma eval_homogeneous_scaling_gaussian_theta_transformations_2 {G : MvPolynomial κ ℂ} {n : ℕ} (hG : G.IsHomogeneous n)
    (r : ℂ) (x : κ → ℂ) : eval (r • x) G = r ^ n * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = n := by
    have := hG (mem_support_iff.1 hd)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private def homogenize_at_variable_gaussian_theta_transformations (b : κ) (e : ℕ) (P : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ j ∈ Finset.range (e + 1), homogeneousComponent j P * X b ^ (e - j)

private lemma homogenize_is_homogeneous_gaussian_theta_transformations (b : κ) (e : ℕ) (P : MvPolynomial κ ℂ) :
    (homogenize_at_variable_gaussian_theta_transformations b e P).IsHomogeneous e := by
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have hj' : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h := (homogeneousComponent_isHomogeneous j P).mul (isHomogeneous_X_pow b (e - j))
  rwa [Nat.add_sub_cancel' hj'] at h

private lemma sum_homogeneous_components_eq_self_gaussian_theta_transformations (P : MvPolynomial κ ℂ) {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    ∑ j ∈ Finset.range (e + 1), homogeneousComponent j P = P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  symm
  apply Finset.sum_subset
  · intro d hd
    exact Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hd) (Nat.succ_le_succ hP))
  · intro d _ hnd
    simp only [Finset.mem_range, not_lt] at hnd
    exact homogeneousComponent_eq_zero _ _ (by omega)

private lemma eval_homogenize_dehomogenize (b : κ) {e : ℕ} (P : MvPolynomial κ ℂ) (hP : P.totalDegree ≤ e)
    (x : κ → ℂ) (hx : x b ≠ 0) :
    eval x (homogenize_at_variable_gaussian_theta_transformations b e P) = x b ^ e * eval (fun c => x c / x b) P := by
  have hxy : x = x b • fun c => x c / x b := by
    funext c
    simp [mul_div_cancel₀ _ hx]
  conv_rhs => rw [← sum_homogeneous_components_eq_self_gaussian_theta_transformations P hP]
  rw [homogenize_at_variable_gaussian_theta_transformations, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : eval x (homogeneousComponent j P) =
      x b ^ j * eval (fun c => x c / x b) (homogeneousComponent j P) := by
    rw [← eval_homogeneous_scaling_gaussian_theta_transformations_2 (homogeneousComponent_isHomogeneous j P), ← hxy]
  rw [eval_mul, eval_pow, eval_X, h1, ← pow_mul_pow_sub (x b) hj']
  ring

private lemma homogeneous_submodule_finite_dimensional [Finite κ] (d : ℕ) :
    FiniteDimensional ℂ (homogeneousSubmodule κ ℂ d) :=
  have := Fintype.ofFinite κ
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree κ ℂ d) fun _ hp =>
    (mem_restrictTotalDegree _ _ _).mpr ((mem_homogeneousSubmodule _ _).mp hp).totalDegree_le

private lemma monomials_linearly_independent_gaussian_theta_transformations_2 (n m : ℕ) :
    LinearIndependent ℂ (fun α : Fin n → Fin (m + 1) =>
      (monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) 1 :
        MvPolynomial (Fin n) ℂ)) := by
  refine (basisMonomials (Fin n) ℂ).linearIndependent.comp _ ?_
  intro α β h
  funext i
  exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)

end section_main_2

private lemma arithmetic_inequality_for_transcendence (n e N : ℕ) :
    ((n + 1) * e * ((n + 1) * e * N ^ 2) ^ n * N ^ 2) ^ n <
      (((n + 1) * e * N ^ 2) ^ n + 1) ^ (n + 1) := by
  have h : (n + 1) * e * ((n + 1) * e * N ^ 2) ^ n * N ^ 2 =
      ((n + 1) * e * N ^ 2) * ((n + 1) * e * N ^ 2) ^ n := by ring
  rw [h, mul_pow, ← pow_succ']
  exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero n)

variable {g M : ℕ}

private lemma ring_element_is_polynomial_eval (τ : Matrix (Fin g) (Fin g) ℂ) (b : derivation_rank_kernel_structure g M)
    (a : quotient_adjoin_algebra M τ b) :
    ∃ P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ,
      aeval (quotient_function M τ b) P = (a : nonvanishing_set M τ b → ℂ) := by
  have ha : (a : nonvanishing_set M τ b → ℂ) ∈
      Algebra.adjoin ℂ (Set.range (quotient_function M τ b)) := a.2
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  exact (AlgHom.mem_range _).mp ha

private lemma not_algebraically_independent_gaussian_theta_transformations_2 (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_imag τ) (b : derivation_rank_kernel_structure g M) (v : Fin (g + 1) → quotient_adjoin_algebra M τ b) :
    ¬ AlgebraicIndependent ℂ v := by
  classical
  choose P hP using fun i => ring_element_is_polynomial_eval τ b (v i)
  set e := Finset.univ.sup (fun i => (P i).totalDegree) + 1 with he
  have hPe : ∀ i, (P i).totalDegree ≤ e := fun i =>
    (Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)).trans (Nat.le_succ _)
  set m := ((g + 1) * e * M ^ 2) ^ g with hm
  set k := (g + 1) * e * m with hk
  have he1 : 0 < e := by omega
  have hm1 : 0 < m := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos g) he1) (pow_pos hM 2)) g
  have from_membership : 0 < k := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos g) he1) hm1
  let H : Fin (g + 1) → MvPolynomial (derivation_rank_kernel_structure g M) ℂ := fun i => homogenize_at_variable_gaussian_theta_transformations b e (P i)
  let G : (Fin (g + 1) → Fin (m + 1)) → MvPolynomial (derivation_rank_kernel_structure g M) ℂ := fun α =>
    ∏ i, H i ^ (α i : ℕ) * X b ^ (e * (m - α i))
  have hG : ∀ α, (G α).IsHomogeneous k := by
    intro α
    have h := IsHomogeneous.prod Finset.univ (fun i => H i ^ (α i : ℕ) * X b ^ (e * (m - α i)))
      (fun _ => e * m) fun i _ => by
        have hα : (α i : ℕ) ≤ m := Nat.lt_succ_iff.mp (α i).isLt
        have h := ((homogenize_is_homogeneous_gaussian_theta_transformations b e (P i)).pow (α i : ℕ)).mul
          (isHomogeneous_X_pow b (e * (m - α i)))
        rwa [← Nat.mul_add, Nat.add_sub_cancel' hα] at h
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk, mul_assoc] using h
  have h_last_component_3 : ∀ α, ∀ z : nonvanishing_set M τ b,
      eval (theta_function_gaussian_theta_transformations_3 M τ z) (G α) =
        theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ^ k * ∏ i, ((v i : quotient_adjoin_algebra M τ b) :
          nonvanishing_set M τ b → ℂ) z ^ (α i : ℕ) := by
    intro α z
    have h_coeff_degree_2 : ∀ i, eval (theta_function_gaussian_theta_transformations_3 M τ z) (H i) =
        theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ^ e * ((v i : quotient_adjoin_algebra M τ b) : nonvanishing_set M τ b → ℂ) z := by
      intro i
      change eval _ (homogenize_at_variable_gaussian_theta_transformations b e (P i)) = _
      rw [eval_homogenize_dehomogenize b (P i) (hPe i) (theta_function_gaussian_theta_transformations_3 M τ z) z.2, ← hP i,
        aeval_eq_eval_pointwise_gaussian_theta_transformations_2]
      rfl
    have hfac : ∀ i, (theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ^ e *
        ((v i : quotient_adjoin_algebra M τ b) : nonvanishing_set M τ b → ℂ) z) ^ (α i : ℕ) *
          theta_function_gaussian_theta_transformations_3 M τ z b ^ (e * (m - α i)) = theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ^ (e * m) *
            ((v i : quotient_adjoin_algebra M τ b) : nonvanishing_set M τ b → ℂ) z ^ (α i : ℕ) := by
      intro i
      have hα : (α i : ℕ) ≤ m := Nat.lt_succ_iff.mp (α i).isLt
      unfold theta_function_gaussian_theta_transformations_3
      rw [mul_pow, ← pow_mul, mul_right_comm, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hα]
    simp only [G, map_prod, map_mul, map_pow, eval_X, h_coeff_degree_2]
    rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, hk]
    ring
  let f : (Fin (g + 1) → Fin (m + 1)) → (Fin g → ℂ) → ℂ := fun α z =>
    eval (theta_function_gaussian_theta_transformations_3 M τ z) (G α)
  let Φ := Fintype.linearCombination ℂ f
  set T := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
    ∃ G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ, G.IsHomogeneous k ∧
      f = fun z => eval (theta_function_gaussian_theta_transformations_3 M τ z) G} with hT
  have h_t_upper_bound : T ≤ (homogeneousSubmodule _ ℂ k).map
      (aeval fun c (z : Fin g → ℂ) => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, (mem_homogeneousSubmodule _ _).mpr hG,
      funext fun z => by
        change aeval (fun c (z : Fin g → ℂ) => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) G z = _
        rw [aeval_eq_eval_pointwise_gaussian_theta_transformations_2]
        rfl⟩
  have := homogeneous_submodule_finite_dimensional (κ := derivation_rank_kernel_structure g M) k
  have : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le h_t_upper_bound
  have hrange : LinearMap.range Φ ≤ T := by
    rw [Fintype.range_linearCombination]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun α =>
      Submodule.subset_span ⟨G α, hG α, rfl⟩)
  have h_not_injective : ¬ Function.Injective Φ := by
    intro hinj
    have h1 := LinearMap.finrank_range_of_inj hinj
    have h2 := (Submodule.finrank_mono hrange).trans (homogeneous_poly_span_dim_bound_gaussian_theta_transformations_2 g M k τ hM from_membership hτ)
    rw [h1, Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at h2
    exact absurd h2 (not_le.mpr (arithmetic_inequality_for_transcendence g e M))
  obtain ⟨c, hc0, hc⟩ : ∃ c, Φ c = 0 ∧ c ≠ 0 := by
    by_contra kernel_nonzero
    simp only [not_exists, not_and, not_not] at kernel_nonzero
    exact h_not_injective ((injective_iff_map_eq_zero Φ).mpr kernel_nonzero)
  set Q : MvPolynomial (Fin (g + 1)) ℂ := ∑ α, c α •
    (monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) 1) with hQ
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    intro h
    exact hc (funext (Fintype.linearIndependent_iff.mp (monomials_linearly_independent_gaussian_theta_transformations_2 _ m) c h))
  have hQz : ∀ y : Fin (g + 1) → ℂ, eval y Q = ∑ α, c α * ∏ i, y i ^ (α i : ℕ) := by
    intro y
    simp [hQ, map_sum, eval_monomial, Finsupp.prod_fintype]
  intro boolean_component_weight
  apply h_log_height_nonneg_2
  refine (algebraicIndependent_iff.mp boolean_component_weight) Q ?_
  apply Subtype.ext
  funext z
  have complex_sign_to_zmod2 : ((aeval v Q : quotient_adjoin_algebra M τ b) : nonvanishing_set M τ b → ℂ) =
      aeval (fun i => ((v i : quotient_adjoin_algebra M τ b) : nonvanishing_set M τ b → ℂ)) Q := by
    change (quotient_adjoin_algebra M τ b).val (aeval v Q) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have h_cong_fun_eval := congrFun hc0 (z : Fin g → ℂ)
  rw [Fintype.linearCombination_apply, Finset.sum_apply] at h_cong_fun_eval
  simp only [Pi.smul_apply, smul_eq_mul, f, h_last_component_3 _ z, Pi.zero_apply] at h_cong_fun_eval
  have hsum : theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ^ k * eval
      (fun i => ((v i : quotient_adjoin_algebra M τ b) : nonvanishing_set M τ b → ℂ) z) Q = 0 := by
    rw [hQz, Finset.mul_sum]
    rw [← h_cong_fun_eval]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  rw [complex_sign_to_zmod2, aeval_eq_eval_pointwise_gaussian_theta_transformations_2]
  simpa using (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ z.2)

theorem transcendence_degree_bound_main : transcendence_degree_bound_gaussian_theta_transformations_2 := by
  intro g
  refine ⟨1, one_pos, fun M hM _ τ hτ b => ?_⟩
  rw [Algebra.trdeg]
  refine ciSup_le' fun s => ?_
  by_contra hlt
  rw [not_le, Fintype.card_fin] at hlt
  have hle : Cardinal.mk (Fin (g + 1)) ≤ Cardinal.mk s.1 := by
    have h := Order.succ_le_of_lt hlt
    rw [Cardinal.succ_natCast] at h
    rw [Cardinal.mk_fin]
    exact_mod_cast h
  obtain ⟨φ⟩ := Cardinal.le_def _ _ |>.mp hle
  exact not_algebraically_independent_gaussian_theta_transformations_2 hM hτ b _ (s.2.comp φ φ.injective)

end bounded_height_framework.gaussian_theta_transformations

module
public import Proofs.theta_transformation_psd

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial Module

private def eval_exterior_power_dual_map (g M : ℕ) :
    MvPolynomial (derivation_rank_kernel_structure g M) ℂ →ₗ[ℂ]
      ({τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} → ℂ) where
  toFun P τ := eval (theta_series_zero_linear_term M τ.1) P
  map_add' P Q := by ext τ; simp
  map_smul' c P := by ext τ; simp [smul_eval]

private lemma eval_homogeneous_scalar_mul_gaussian_theta_transformations {σ : Type*} {H : MvPolynomial σ ℂ} {j : ℕ}
    (hH : H.IsHomogeneous j) (s : ℂ) (x : σ → ℂ) : eval (s • x) H = s ^ j * eval x H := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hH.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

private lemma eval_smul_decomposition {σ : Type*} (P : MvPolynomial σ ℂ) (s : ℂ) (x : σ → ℂ) :
    eval (s • x) P = ∑ j ∈ Finset.range (P.totalDegree + 1),
      s ^ j * eval x (homogeneousComponent j P) := by
  have h := congrArg (eval (s • x)) (sum_homogeneousComponent P)
  rw [← h, map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    eval_homogeneous_scalar_mul_gaussian_theta_transformations (homogeneousComponent_isHomogeneous j P) s x

private lemma rank_bound_homogeneous_component {g M : ℕ} {K : ℝ}
    (hK : ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (derivation_rank_kernel_structure g M) ℂ),
      (∀ G ∈ s, G.IsHomogeneous k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} =>
        eval (theta_series_zero_linear_term M τ.1) G.1) →
      (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] MvPolynomial (derivation_rank_kernel_structure g M) ℂ) {k : ℕ} (hk : 1 ≤ k) :
    (finrank ℂ (LinearMap.range (eval_exterior_power_dual_map g M ∘ₗ homogeneousComponent k ∘ₗ f)) : ℝ) ≤
      K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  set W := LinearMap.range (eval_exterior_power_dual_map g M ∘ₗ homogeneousComponent k ∘ₗ f)
  let b := Module.finBasis ℂ W
  have hb : ∀ i, ∃ v : V, (eval_exterior_power_dual_map g M ∘ₗ homogeneousComponent k ∘ₗ f) v = b i :=
    fun i => LinearMap.mem_range.mp (b i).2
  choose v ratio_le_sum_cross using hb
  let G : Fin (finrank ℂ W) → MvPolynomial (derivation_rank_kernel_structure g M) ℂ :=
    fun i => homogeneousComponent k (f (v i))
  have hli : LinearIndependent ℂ (fun i => eval_exterior_power_dual_map g M (G i)) := by
    have h := b.linearIndependent.map' W.subtype W.ker_subtype
    convert h using 1
    funext i
    exact ratio_le_sum_cross i
  have hinj : Function.Injective G := fun i j h => hli.injective (by simp only [h])
  let s := Finset.univ.image G
  let e : Fin (finrank ℂ W) ≃ s := Equiv.ofBijective
    (fun i => ⟨G i, Finset.mem_image_of_mem G (Finset.mem_univ i)⟩)
    ⟨fun i j h => hinj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, rfl⟩⟩
  have hcard : s.card = finrank ℂ W := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hs := hK k hk s (fun P hP => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP
      exact homogeneousComponent_isHomogeneous k _)
    ((linearIndependent_equiv e).mp hli)
  rwa [hcard] at hs

private lemma rank_bound_degree_zero {g M : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] MvPolynomial (derivation_rank_kernel_structure g M) ℂ) :
    finrank ℂ (LinearMap.range (eval_exterior_power_dual_map g M ∘ₗ homogeneousComponent 0 ∘ₗ f)) ≤ 1 := by
  have hle : LinearMap.range (eval_exterior_power_dual_map g M ∘ₗ homogeneousComponent 0 ∘ₗ f) ≤
      Submodule.span ℂ {fun _ => (1 : ℂ)} := by
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨(f v).coeff 0, ?_⟩
    ext τ
    simp [eval_exterior_power_dual_map, homogeneousComponent_zero]
  refine (Submodule.finrank_mono hle).trans ?_
  refine (finrank_span_le_card _).trans ?_
  simp

theorem main_implication_step : implication_step_vanishing_to_nonzero_ideal_polynomial := by
  intro hN g M q
  obtain ⟨K, hK⟩ := hN g M
  have hK0 : 0 ≤ K := by
    have h := hK 1 le_rfl ∅ (by simp) linearIndependent_empty_type
    simpa using h
  generalize hn : g * (g + 1) / 2 = n at hK q ⊢
  obtain ⟨d, hd⟩ : ∃ d, ∀ i, (q i).totalDegree ≤ d :=
    ⟨Finset.univ.sup fun i => (q i).totalDegree, fun i =>
      Finset.le_sup (f := fun i => (q i).totalDegree) (Finset.mem_univ i)⟩
  obtain ⟨D, hCD, hD1⟩ : ∃ D : ℕ,
      (((n + 2) * d : ℕ) + 1 : ℝ) * (1 + K * (((n + 2) * d : ℕ) : ℝ) ^ n) < D ∧ 1 ≤ D :=
    ⟨⌈(((n + 2) * d : ℕ) + 1 : ℝ) * (1 + K * (((n + 2) * d : ℕ) : ℝ) ^ n)⌉₊ + 1, by
      rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil ((((n + 2) * d : ℕ) + 1 : ℝ) *
        (1 + K * (((n + 2) * d : ℕ) : ℝ) ^ n))], by omega⟩
  generalize hA : (n + 2) * d = A at hCD
  obtain ⟨B, hB⟩ : ∃ B, B = A * D := ⟨_, rfl⟩
  let e : (Fin (n + 2) → Fin D) → (Fin (n + 2) →₀ ℕ) :=
    fun m => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)
  have he : Function.Injective e := by
    intro m m' h
    funext i
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  let P : (Fin (n + 2) → Fin D) → MvPolynomial (derivation_rank_kernel_structure g M) ℂ :=
    fun m => ∏ i, q i ^ (m i : ℕ)
  let Φ := Fintype.linearCombination ℂ P
  let T : ((Fin (n + 2) → Fin D) → ℂ) →ₗ[ℂ] ((j : Fin (B + 1)) →
      LinearMap.range (eval_exterior_power_dual_map g M ∘ₗ homogeneousComponent (j : ℕ) ∘ₗ Φ)) :=
    LinearMap.pi fun j => (eval_exterior_power_dual_map g M ∘ₗ homogeneousComponent (j : ℕ) ∘ₗ Φ).rangeRestrict
  have existence_of_differentiable_determinant_function : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    rw [hbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin] at h1
    have h2 : finrank ℂ (LinearMap.range T) ≤ ∑ j : Fin (B + 1),
        finrank ℂ (LinearMap.range (eval_exterior_power_dual_map g M ∘ₗ homogeneousComponent (j : ℕ) ∘ₗ Φ)) :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_pi_fintype ℂ)
    have h3 : ∀ j : Fin (B + 1), (finrank ℂ (LinearMap.range
        (eval_exterior_power_dual_map g M ∘ₗ homogeneousComponent (j : ℕ) ∘ₗ Φ)) : ℝ) ≤
          1 + K * (B : ℝ) ^ n := by
      intro j
      have h_param_ineq : 0 ≤ K * (B : ℝ) ^ n := by positivity
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
      · have h := rank_bound_degree_zero (g := g) (M := M) Φ
        rw [← hj] at h
        have h' : (finrank ℂ (LinearMap.range
            (eval_exterior_power_dual_map g M ∘ₗ homogeneousComponent (j : ℕ) ∘ₗ Φ)) : ℝ) ≤ 1 := by
          exact_mod_cast h
        linarith
      · have h := rank_bound_homogeneous_component (hn ▸ hK) Φ hj
        rw [hn] at h
        have h_valuation_bound_17 : ((j : ℕ) : ℝ) ^ n ≤ (B : ℝ) ^ n :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt) n
        nlinarith
    have h4 : ((D ^ (n + 2) : ℕ) : ℝ) ≤ (B + 1 : ℝ) * (1 + K * (B : ℝ) ^ n) := by
      rw [← h1]
      calc ((finrank ℂ (LinearMap.range T) : ℕ) : ℝ)
          ≤ ((∑ j : Fin (B + 1), finrank ℂ (LinearMap.range
              (eval_exterior_power_dual_map g M ∘ₗ homogeneousComponent (j : ℕ) ∘ₗ Φ)) : ℕ) : ℝ) := by
            exact_mod_cast h2
        _ ≤ ∑ _j : Fin (B + 1), (1 + K * (B : ℝ) ^ n) := by
            push_cast
            exact Finset.sum_le_sum fun j _ => h3 j
        _ = (B + 1 : ℝ) * (1 + K * (B : ℝ) ^ n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    have h_d_ge_one : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    have h_clearable_product : (1 : ℝ) ≤ (D : ℝ) ^ n := one_le_pow₀ h_d_ge_one
    have log_height_bound_10 : (B : ℝ) = A * D := by rw [hB]; push_cast; ring
    have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have hKA : 0 ≤ K * (A : ℝ) ^ n := by positivity
    have s1 : (B + 1 : ℝ) ≤ (A + 1) * D := by rw [log_height_bound_10]; nlinarith
    have s2 : 1 + K * (B : ℝ) ^ n ≤ (1 + K * (A : ℝ) ^ n) * (D : ℝ) ^ n := by
      have : K * ((A : ℝ) * D) ^ n = K * (A : ℝ) ^ n * (D : ℝ) ^ n := by ring
      rw [log_height_bound_10, this]
      nlinarith
    have main_theorem_chain_2_main_implication_chains : (B + 1 : ℝ) * (1 + K * (B : ℝ) ^ n) ≤
        ((A + 1) * D) * ((1 + K * (A : ℝ) ^ n) * (D : ℝ) ^ n) :=
      mul_le_mul s1 s2 (by positivity) (by positivity)
    have main_theorem_chain_3_main_implication_chains : ((A : ℝ) + 1) * (1 + K * (A : ℝ) ^ n) * (D : ℝ) ^ (n + 1) <
        (D : ℝ) * (D : ℝ) ^ (n + 1) :=
      mul_lt_mul_of_pos_right hCD (by positivity)
    have hypotheses_implication_chain : ((D ^ (n + 2) : ℕ) : ℝ) = (D : ℝ) * (D : ℝ) ^ (n + 1) := by push_cast; ring
    have e6_weight_finset : ((A + 1) * D) * ((1 + K * (A : ℝ) ^ n) * (D : ℝ) ^ n) =
        ((A : ℝ) + 1) * (1 + K * (A : ℝ) ^ n) * (D : ℝ) ^ (n + 1) := by ring
    linarith
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot existence_of_differentiable_determinant_function
  refine ⟨∑ m, c m • monomial (e m) (1 : ℂ), ?_, ?_⟩
  · obtain ⟨m0, hm0⟩ : ∃ m, c m ≠ 0 := by
      by_contra h
      push Not at h
      exact hc0 (funext h)
    intro h0
    have hcoeff : (∑ m, c m • monomial (e m) (1 : ℂ)).coeff (e m0) = c m0 := by
      rw [coeff_sum, Finset.sum_eq_single m0]
      · simp
      · intro m _ hm
        simp [coeff_monomial, he.ne hm]
      · simp
    rw [h0] at hcoeff
    exact hm0 (by simpa using hcoeff.symm)
  · have hP : aeval q (∑ m, c m • monomial (e m) (1 : ℂ)) = Φ c := by
      simp only [Φ, Fintype.linearCombination_apply, map_sum, map_smul, aeval_monomial, map_one,
        one_mul, P]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      simp [e]
    have total_coeff_degree : (Φ c).totalDegree ≤ B := by
      simp only [Φ, Fintype.linearCombination_apply]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
      refine (totalDegree_smul_le _ _).trans ?_
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ i, (q i ^ (m i : ℕ)).totalDegree ≤ ∑ _i : Fin (n + 2), D * d :=
            Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
              (Nat.mul_le_mul (m i).isLt.le (hd i))
        _ = B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hB, ← hA]
            ring
    rw [hP]
    show Φ c ∈ vanishingIdeal ℂ (tau_eigenvalue_span g M)
    rw [mem_vanishingIdeal_iff]
    rintro x ⟨τ, hτ, s, rfl⟩
    rw [aeval_eq_eval, eval_smul_decomposition]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h_valuation_bound_17 : j < B + 1 := by
      rw [Finset.mem_range] at hj
      omega
    have h_continuous_6 := congrFun (LinearMap.mem_ker.mp hc) ⟨j, h_valuation_bound_17⟩
    have ratio_le_sum_cross := congrFun (congrArg Subtype.val h_continuous_6) ⟨τ, hτ⟩
    have hz : eval (eval_tau_at_c M τ) (homogeneousComponent j (Φ c)) = 0 := ratio_le_sum_cross
    rw [hz, mul_zero]

end bounded_height_framework_2.gaussian_theta_transformations

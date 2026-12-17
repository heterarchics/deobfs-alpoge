module
public import Proofs.gaussian_theta_degree_bound
public import Proofs.height_power_basis_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial NumberField Height Module height_bound_roth_theorem

private lemma log_height_scales_by_degree_gaussian_theta_transformations {F M ι : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [Finite ι] (x : ι → F) :
    logHeight (fun i => algebraMap F M (x i)) = finrank F M * logHeight x := by
  let e := (Finite.equivFin ι).symm
  rw [← logHeight_comp_equiv e x, ← logHeight_comp_equiv e (fun i => algebraMap F M (x i)),
    logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  have h := bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.mul_height_degree (F := F) (M := M) (x ∘ e)
  rw [show ((fun i => algebraMap F M (x i)) ∘ e) = fun i => algebraMap F M ((x ∘ e) i) from rfl, h,
    Real.log_pow]

private lemma normalized_log_height_invariant_under_extension {F M : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] (x : F) :
    logHeight ![(1 : M), algebraMap F M x] / finrank ℚ M =
      logHeight ![(1 : F), x] / finrank ℚ F := by
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  have h : ![(1 : M), algebraMap F M x] = fun i => algebraMap F M (![(1 : F), x] i) := by
    ext i; fin_cases i <;> simp
  have h1 : (0 : ℝ) < finrank F M := by exact_mod_cast Module.finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [h, log_height_scales_by_degree_gaussian_theta_transformations, ← Module.finrank_mul_finrank ℚ F M]
  push_cast
  field_simp

private lemma log_height_pair_eq_log_height_one_gaussian_theta_transformations_4 (x : ℚ) : logHeight ![(1 : ℚ), x] = logHeight₁ x := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

private lemma bound_from_average {h C₀ J : ℝ} {n d : ℕ} (hn : 0 < n) (hnd : n ≤ d) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (h' : h / n ≤ C₀ * (J + 1)) : h ≤ d * max C₀ 0 * (J + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn'] at h'
  have h1 : C₀ * (J + 1) ≤ max C₀ 0 * (J + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h2 : (n : ℝ) ≤ d := by exact_mod_cast hnd
  have h3 : 0 ≤ max C₀ 0 * (J + 1) := mul_nonneg (le_max_right _ _) (by linarith)
  nlinarith

private lemma power_basis_coefficient_uniqueness {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {c c' : Fin (finrank ℚ F) → ℚ}
    (h : ∑ k, (c k : F) * θ ^ (k : ℕ) = ∑ k, (c' k : F) * θ ^ (k : ℕ)) : c = c' := by
  have total_coeff_degree : (minpoly ℚ θ).natDegree = finrank ℚ F :=
    (Field.primitive_element_iff_minpoly_natDegree_eq ℚ θ).mp hθ
  have hli : LinearIndependent ℚ fun i : Fin (finrank ℚ F) => θ ^ (i : ℕ) :=
    (linearIndependent_pow (K := ℚ) θ).comp (Fin.cast total_coeff_degree.symm) (Fin.cast_injective _)
  funext k
  have := Fintype.linearIndependent_iff.mp hli (fun k => c k - c' k) (by
    simp only [sub_smul, Finset.sum_sub_distrib, Rat.smul_def]
    rw [h, sub_self]) k
  exact sub_eq_zero.mp this

private lemma simultaneous_archimedean_and_height_bound {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ : ℝ}
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (hH : ∀ α : F, ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1))
    (α : F) (B : ℝ) (hα : ∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) :
    ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      (∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂)) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) := by
  obtain ⟨c, hc, hcb⟩ := hB α B hα
  obtain ⟨c', hc', hch⟩ := hH α
  have := power_basis_coefficient_uniqueness hθ (hc.symm.trans hc')
  subst this
  exact ⟨c, hc, hcb, hch⟩

private lemma coefficient_bound_with_height_control {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ homogeneous_approximation T J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (hH : ∀ α : F, ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1))
    (integral_generator : logHeight ![(1 : F), θ] ≤ T * (J + 1)) (α : F)
    (hα : ∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp homogeneous_approximation) (log_height_bound : logHeight ![(1 : F), α] ≤ T * (J + 1)) :
    ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      (∀ k, |(c k : ℝ)| ≤ Real.exp (homogeneous_approximation + max C₂ 0)) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
  obtain ⟨c, hc, hcb, hch⟩ := simultaneous_archimedean_and_height_bound hθ hB hH α homogeneous_approximation hα
  refine ⟨c, hc, fun k => (hcb k).trans (Real.exp_le_exp.mpr (by linarith [le_max_left C₂ 0])),
    fun k => ?_⟩
  have h0 : 0 ≤ logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1 := by
    linarith [logHeight_nonneg ![(1 : F), θ], logHeight_nonneg ![(1 : F), α]]
  have hm : 0 ≤ max C₃ 0 := le_max_right _ _
  calc logHeight ![(1 : ℚ), c k]
      ≤ C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) := hch k
    _ ≤ max C₃ 0 * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hm

private lemma minpoly_degree_expansion {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    minpoly ℚ θ = Polynomial.X ^ finrank ℚ F + ∑ k : Fin (finrank ℚ F),
      Polynomial.C ((minpoly ℚ θ).coeff k) * Polynomial.X ^ (k : ℕ) := by
  have total_coeff_degree : (minpoly ℚ θ).natDegree = finrank ℚ F :=
    (Field.primitive_element_iff_minpoly_natDegree_eq ℚ θ).mp hθ
  have h_nat_degree_bound_3 : (minpoly ℚ θ).Monic := minpoly.monic (IsIntegral.of_finite ℚ θ)
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C ((minpoly ℚ θ).coeff i) * Polynomial.X ^ i),
    ← total_coeff_degree]
  exact h_nat_degree_bound_3.as_sum

private lemma minpoly_coefficient_bounds {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ homogeneous_approximation T J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (hT : 0 ≤ T)
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (h_log_height_bound_11 : ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
      C₃ * (logHeight ![(1 : F), θ] + 1))
    (integral_generator : logHeight ![(1 : F), θ] ≤ T * (J + 1))
    (hα : ∀ φ : F →+* ℂ, ‖φ (θ ^ finrank ℚ F)‖ ≤ Real.exp homogeneous_approximation) (k : Fin (finrank ℚ F)) :
    |((minpoly ℚ θ).coeff k : ℝ)| ≤ Real.exp (homogeneous_approximation + max C₂ 0) ∧
      logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
  have hsum : -(θ ^ finrank ℚ F) = ∑ k : Fin (finrank ℚ F),
      (((minpoly ℚ θ).coeff k : ℚ) : F) * θ ^ (k : ℕ) := by
    have h0 := minpoly.aeval ℚ θ
    rw [minpoly_degree_expansion hθ] at h0
    simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C,
      eq_ratCast] at h0
    linear_combination -h0
  obtain ⟨c, hc, hcb⟩ := hB _ homogeneous_approximation (fun φ => by rw [map_neg, norm_neg]; exact hα φ)
  have hcc := power_basis_coefficient_uniqueness hθ (hc.symm.trans hsum)
  have hk : (minpoly ℚ θ).coeff k = c k := (congr_fun hcc k).symm
  refine ⟨?_, ?_⟩
  · rw [hk]
    exact (hcb k).trans (Real.exp_le_exp.mpr (by linarith [le_max_left C₂ 0]))
  · have h0 : 0 ≤ logHeight ![(1 : F), θ] + 1 := by linarith [logHeight_nonneg ![(1 : F), θ]]
    have hm : 0 ≤ max C₃ 0 := le_max_right _ _
    calc logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ C₃ * (logHeight ![(1 : F), θ] + 1) := h_log_height_bound_11 k
      _ ≤ max C₃ 0 * (logHeight ![(1 : F), θ] + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      _ ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hT]) hm

private lemma minpoly_from_integer_data {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : ℤ) (N : Fin (finrank ℚ F) → ℤ)
    (hN : ∀ k : Fin (finrank ℚ F), ((N k : ℚ) / n) = (minpoly ℚ θ).coeff k) :
    minpoly ℚ θ = monic_poly_with_rational_coeffs (finrank ℚ F) n N := by
  rw [minpoly_degree_expansion hθ, monic_poly_with_rational_coeffs]
  simp only [hN]

private lemma norm_bound_transfer_algebra {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {x : L} {B : ℝ}
    (h : ∀ φ : L' →+* ℂ, ‖φ (algebraMap L L' x)‖ ≤ B) (ψ : L →+* ℂ) : ‖ψ x‖ ≤ B := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have := h (NumberField.ComplexEmbedding.lift L' ψ)
  rwa [NumberField.ComplexEmbedding.lift_algebraMap_apply] at this

private def mv_poly_weighted_norm {σ : Type} (P : MvPolynomial σ ℤ) (E : ℝ) : ℝ :=
  ∑ m ∈ P.support, |(P.coeff m : ℝ)| * ∏ v ∈ m.support, Real.exp E ^ m v

private lemma mv_poly_weighted_norm_nonneg {σ : Type} (P : MvPolynomial σ ℤ) (E : ℝ) : 0 ≤ mv_poly_weighted_norm P E :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun _ _ => pow_nonneg (Real.exp_pos E).le _)

private lemma aeval_norm_bound_by_weighted_norm {σ K : Type} [Field K] (P : MvPolynomial σ ℤ) (x : σ → K)
    (φ : K →+* ℂ) (E : ℝ) (hx : ∀ v, ‖φ (x v)‖ ≤ Real.exp E) :
    ‖φ (aeval x P)‖ ≤ mv_poly_weighted_norm P E := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [aeval_monomial, map_mul, norm_mul, Finsupp.prod, map_prod, norm_prod]
  simp only [eq_intCast, map_intCast, Complex.norm_intCast, map_pow, norm_pow]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
    fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hx v) _) (abs_nonneg _)

private lemma power_norm_bound {F : Type} [Field F] {x : F} {φ : F →+* ℂ} {C₀ : ℝ} {n d : ℕ}
    (hn : n ≤ d) (hx : ‖φ x‖ ≤ Real.exp C₀) : ‖φ (x ^ n)‖ ≤ Real.exp (d * max C₀ 0) := by
  rw [map_pow, norm_pow]
  calc ‖φ x‖ ^ n ≤ Real.exp (max C₀ 0) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) (hx.trans (Real.exp_le_exp.mpr (le_max_left _ _))) n
    _ = Real.exp (n * max C₀ 0) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (d * max C₀ 0) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (le_max_right _ _))

private lemma cone_fiber_card_bound (𝒞 : Cone) {d₀ d' d : ℕ} (h₀ : d₀ ≤ d) (h' : d' ≤ d) :
    Fintype.card (index_type_full_gaussian_theta_transformations 𝒞 d₀ d') ≤
      1 + (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * d := by
  simp only [index_type_full_gaussian_theta_transformations, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  have h1 := Nat.mul_le_mul_left (Fintype.card 𝒞.θ) h₀
  have h2 := Nat.mul_le_mul_left (Fintype.card 𝒞.η) h'
  have h3 := Nat.mul_le_mul_left (Fintype.card 𝒞.Φ) h'
  nlinarith

private lemma rat_div_int_eq_in_charzero {K : Type} [Field K] [CharZero K] {z n : ℤ} {q : ℚ} (hn : n ≠ 0)
    (h : (z : ℚ) = q * n) : (z : K) / n = q := by
  have h' : (z : ℚ) / n = q := by
    rw [h]; field_simp
  have := congrArg (fun x : ℚ => (x : K)) h'
  simpa using this

private lemma poly_expr_from_rational_coeffs {K : Type} [Field K] {m : ℕ} {θ α : K} {n : ℤ} {N : Fin m → ℤ}
    {c : Fin m → ℚ} (h : α = ∑ k, (c k : K) * θ ^ (k : ℕ)) (hN : ∀ k, (N k : K) / n = c k) :
    is_rational_linear_combination θ n N α := by
  rw [is_rational_linear_combination, h]
  exact Finset.sum_congr rfl fun k _ => by rw [hN k]

private lemma finsupp_single_le_sum_gaussian_theta_transformations {σ : Type} (m : σ →₀ ℕ) (v : σ) : m v ≤ m.sum fun _ e => e := by
  by_cases boolean_component_weight : v ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) boolean_component_weight
  · rw [Finsupp.notMem_support_iff.mp boolean_component_weight]
    exact Nat.zero_le _

private lemma multivariate_polynomial_support_card_bound {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (total_coeff_degree : P.totalDegree ≤ N) : P.support.card ≤ (N + 1) ^ Fintype.card σ := by
  classical
  calc P.support.card = (P.support.image fun m : σ →₀ ℕ => (m : σ → ℕ)).card :=
        (Finset.card_image_of_injective _ DFunLike.coe_injective).symm
    _ ≤ (Fintype.piFinset fun _ : σ => Finset.range (N + 1)).card := by
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        refine Fintype.mem_piFinset.mpr fun v => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
        exact (finsupp_single_le_sum_gaussian_theta_transformations m v).trans ((le_totalDegree hm).trans total_coeff_degree)
    _ = (N + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

private lemma mv_poly_weighted_norm_upper_bound {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {E : ℝ}
    (hE : 0 ≤ E) {N : ℕ} (total_coeff_degree : P.totalDegree ≤ N) (hc : ∀ m, |P.coeff m| ≤ N) :
    mv_poly_weighted_norm P E ≤ ((N + 1 : ℕ) : ℝ) ^ Fintype.card σ * (N * Real.exp E ^ N) := by
  have log_height_bound_2 : ∀ m ∈ P.support, |(P.coeff m : ℝ)| * ∏ v ∈ m.support, Real.exp E ^ m v ≤
      N * Real.exp E ^ N := by
    intro m hm
    rw [Finset.prod_pow_eq_pow_sum]
    have h1 : ∑ v ∈ m.support, m v ≤ N := (le_totalDegree hm).trans total_coeff_degree
    have h2 : |(P.coeff m : ℝ)| ≤ N := by exact_mod_cast hc m
    exact mul_le_mul h2 (pow_le_pow_right₀ (Real.one_le_exp hE) h1) (by positivity)
      (Nat.cast_nonneg _)
  have hcard : (P.support.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ Fintype.card σ := by
    exact_mod_cast multivariate_polynomial_support_card_bound P total_coeff_degree
  calc mv_poly_weighted_norm P E ≤ ∑ _m ∈ P.support, (N * Real.exp E ^ N : ℝ) := Finset.sum_le_sum log_height_bound_2
    _ = P.support.card * (N * Real.exp E ^ N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

private lemma cone_log_sum_bound (𝒞 : Cone) {N C₀ : ℕ} (h : 𝒞.bounded_size_condition N) (hC₀ : C₀ ≤ N) :
    Real.log (∑ f, mv_poly_weighted_norm (𝒞.W f) (max (C₀ : ℝ) 0) + 1) ≤ N * (2 * N + 2) + N * N := by
  obtain ⟨_, _, _, _, _, _, hθ, hη, hΦ, _, _, _, hW, _⟩ := h
  have h_e_eq_zero : 0 ≤ max (C₀ : ℝ) 0 := le_max_right _ _
  have h_nonneg_14 : max (C₀ : ℝ) 0 ≤ N := max_le (by exact_mod_cast hC₀) (Nat.cast_nonneg _)
  have exp_nilpotent_intertiner : Real.exp (max (C₀ : ℝ) 0) ^ N ≤ Real.exp (N * N) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_nonneg_14 (Nat.cast_nonneg _))
  have hσ : ((N + 1 : ℕ) : ℝ) ^ Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N) :=
    pow_le_pow_right₀ (by simp) (by rw [Fintype.card_sum]; omega)
  have hP : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N) := by positivity
  have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ Real.exp (N * N) := Real.one_le_exp (by positivity)
  have hsum : ∑ f, mv_poly_weighted_norm (𝒞.W f) (max (C₀ : ℝ) 0) ≤
      N * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N))) := by
    calc ∑ f, mv_poly_weighted_norm (𝒞.W f) (max (C₀ : ℝ) 0)
        ≤ ∑ _f : 𝒞.Φ, ((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N)) :=
          Finset.sum_le_sum fun f _ => (mv_poly_weighted_norm_upper_bound _ h_e_eq_zero (hW f).1 (hW f).2).trans
            (mul_le_mul hσ (mul_le_mul_of_nonneg_left exp_nilpotent_intertiner (Nat.cast_nonneg _)) (by positivity)
              hP)
      _ = Fintype.card 𝒞.Φ * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hΦ) (by positivity)
  have logHeight_nat_bound : N * ((N + 1) ^ (2 * N) * N) + 1 ≤ (N + 1) ^ (2 * N + 2) := by
    have hQ : 1 ≤ (N + 1) ^ (2 * N) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [pow_add]
    nlinarith
  have g_cubed_bound : (N : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * N) + 1 ≤
      ((N + 1 : ℕ) : ℝ) ^ (2 * N + 2) := by
    exact_mod_cast logHeight_nat_bound
  have hN1 : ((N + 1 : ℕ) : ℝ) ≤ Real.exp N := by
    push_cast
    linarith [Real.add_one_le_exp (N : ℝ)]
  have hpos : 0 < ∑ f, mv_poly_weighted_norm (𝒞.W f) (max (C₀ : ℝ) 0) + 1 := by
    linarith [Finset.sum_nonneg fun f (_ : f ∈ Finset.univ) => mv_poly_weighted_norm_nonneg (𝒞.W f)
      (max (C₀ : ℝ) 0)]
  have hfin : ∑ f, mv_poly_weighted_norm (𝒞.W f) (max (C₀ : ℝ) 0) + 1 ≤
      Real.exp (N * (2 * N + 2) + N * N) := by
    calc ∑ f, mv_poly_weighted_norm (𝒞.W f) (max (C₀ : ℝ) 0) + 1
        ≤ (N * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * N) + 1) * Real.exp (N * N) := by nlinarith
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N + 2) * Real.exp (N * N) :=
          mul_le_mul_of_nonneg_right g_cubed_bound (Real.exp_pos _).le
      _ ≤ Real.exp N ^ (2 * N + 2) * Real.exp (N * N) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hN1 _) (Real.exp_pos _).le
      _ = Real.exp (N * (2 * N + 2) + N * N) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          push_cast
          ring_nf
  calc Real.log (∑ f, mv_poly_weighted_norm (𝒞.W f) (max (C₀ : ℝ) 0) + 1)
      ≤ Real.log (Real.exp (N * (2 * N + 2) + N * N)) := Real.log_le_log hpos hfin
    _ = _ := Real.log_exp _

private def complexity_bound_formula_gaussian_theta_transformations (b h : ℕ → ℕ) (N : ℕ) : ℕ :=
  (1 + (4 + 3 * N) * N) * (h N * (2 * (N * N) + 1)) +
    (N * N + (N * (2 * N + 2) + N * N) + N + b N)

private lemma complexity_bound_computable_gaussian_theta_transformations {b h : ℕ → ℕ} (hb : Computable b)
    (hh : Computable h) : Computable (complexity_bound_formula_gaussian_theta_transformations b h) := by
  have add : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n + g n :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n * g n :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have c : ∀ k : ℕ, Computable fun _ : ℕ => k := fun k => Computable.const k
  have i : Computable fun n : ℕ => n := Computable.id
  exact add (mul (add (c 1) (mul (add (c 4) (mul (c 3) i)) i))
      (mul hh (add (mul (c 2) (mul i i)) (c 1))))
    (add (add (add (mul i i) (add (mul i (add (mul (c 2) i) (c 2))) (mul i i))) i) hb)

theorem main_result_implies_computable_bound : implies_exists_computable_bound_v2 := by
  rintro ⟨galois_lattice_torsion, h_norm_bound_2, hBC⟩ ⟨h_finite_cover, h_f_prop, h_charpoly_eval⟩
  refine ⟨complexity_bound_formula_gaussian_theta_transformations galois_lattice_torsion h_finite_cover, complexity_bound_computable_gaussian_theta_transformations h_norm_bound_2 h_f_prop, ?_⟩
  intro 𝒞 N g d K C₀ a₀ α hsize _ term_vaptzo _ h_cover
  have hC₂ := hBC N d C₀ term_vaptzo h_cover
  have nd_coeff_result := h_charpoly_eval N d term_vaptzo
  generalize h_cover_eq_c2 : (galois_lattice_torsion N : ℝ) = C₂ at hC₂
  generalize gen_real_cast : (h_finite_cover N : ℝ) = C₃ at nd_coeff_result
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = max (C₀ : ℝ) 0 := ⟨_, rfl⟩
  have h_e_eq_zero : 0 ≤ E := hE ▸ le_max_right _ _
  have e_le_c : C₀ ≤ E := hE ▸ le_max_left _ _
  obtain ⟨global_growth_estimate, h_wronskian_vanish⟩ : ∃ global_growth_estimate : ℝ, global_growth_estimate = ∑ f, mv_poly_weighted_norm (𝒞.W f) E := ⟨_, rfl⟩
  have h_growth_nonneg : 0 ≤ global_growth_estimate := h_wronskian_vanish ▸ Finset.sum_nonneg fun f _ => mv_poly_weighted_norm_nonneg _ _
  have h_log_nonneg_20 : 0 ≤ Real.log (global_growth_estimate + 1) := Real.log_nonneg (by linarith)
  have d_le_e : 0 ≤ (d : ℝ) * E := mul_nonneg (Nat.cast_nonneg _) h_e_eq_zero
  obtain ⟨homogeneous_approximation, b_le_approximation⟩ : ∃ homogeneous_approximation : ℝ, homogeneous_approximation = d * E + Real.log (global_growth_estimate + 1) + E := ⟨_, rfl⟩
  have h_approx_nonneg : 0 ≤ homogeneous_approximation := by rw [b_le_approximation]; linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = d * E := ⟨_, rfl⟩
  have valuation_subring_integral_2 : 0 ≤ T := hT ▸ d_le_e
  obtain ⟨Hc, h_continuous_on⟩ : ∃ Hc : ℝ, Hc = max C₃ 0 * (2 * T + 1) := ⟨_, rfl⟩
  have h_hc_nonneg : 0 ≤ Hc := h_continuous_on ▸ mul_nonneg (le_max_right _ _) (by linarith)
  obtain ⟨Cb, range_bdd_above⟩ : ∃ Cb : ℝ, Cb = homogeneous_approximation + max C₂ 0 := ⟨_, rfl⟩
  have h_cb_nonneg : 0 ≤ Cb := by rw [range_bdd_above]; linarith [le_max_right C₂ 0]
  obtain ⟨M, hM⟩ : ∃ M : ℕ,
      M = 1 + (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * d := ⟨_, rfl⟩
  have h_nonneg_14 : E ≤ N := by rw [hE]; exact max_le (by exact_mod_cast h_cover) (Nat.cast_nonneg _)
  have h_d_le_n_2 : (d : ℝ) ≤ N := by exact_mod_cast term_vaptzo
  have h_nonneg_product_13 : (d : ℝ) * E ≤ N * N := mul_le_mul h_d_le_n_2 h_nonneg_14 h_e_eq_zero (Nat.cast_nonneg _)
  have hM' : (M : ℝ) ≤ ((1 + (4 + 3 * N) * N : ℕ) : ℝ) := by
    obtain ⟨_, _, _, _, _, _, h1, h2, h3, _⟩ := hsize
    rw [hM]
    exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul (by omega) term_vaptzo) 1
  have h_hc_bound : Hc ≤ h_finite_cover N * (2 * (N * N) + 1) := by
    rw [h_continuous_on, ← gen_real_cast, max_eq_left (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by rw [hT]; linarith) (Nat.cast_nonneg _)
  have h_cb_bound : Cb ≤ N * N + (N * (2 * N + 2) + N * N) + N + galois_lattice_torsion N := by
    have nonvanishing_log_representation : Real.log (global_growth_estimate + 1) ≤ N * (2 * N + 2) + N * N := by
      rw [h_wronskian_vanish, hE]; exact cone_log_sum_bound 𝒞 hsize h_cover
    rw [range_bdd_above, b_le_approximation, ← h_cover_eq_c2, max_eq_left (Nat.cast_nonneg _)]
    linarith
  have key : (M : ℝ) * Hc + Cb ≤ complexity_bound_formula_gaussian_theta_transformations galois_lattice_torsion h_finite_cover N := by
    have h := mul_le_mul hM' h_hc_bound h_hc_nonneg (Nat.cast_nonneg _)
    rw [complexity_bound_formula_gaussian_theta_transformations]
    push_cast at h ⊢
    linarith
  intro L L' _ _ _ _ _ t y D cone_satisfaction_2 hvalid hbdd log_height_from_proj h_log_height_bound_4 existence_special_eigenvector hG hA
  obtain ⟨hd', -, -, -, -, -, -⟩ := cone_satisfaction_2
  obtain ⟨h_theta_4, hθ, -, h_min_spec, -⟩ := hvalid
  obtain ⟨bdd_components, stabilizer_implies_membership_in_A, h_bound_54, sep, h_bound_69, valuation_bound_valuation_component_power_bounds_2, A_j_is_valid_bound⟩ := hbdd
  have left_kernel_of_one_minus_eps : 0 ≤ normalized_log_height_gaussian_theta_transformations_2 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have tower_degree_lower_bound : finrank ℚ L ≤ d := le_trans (by
    rw [← Module.finrank_mul_finrank ℚ L L']
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos) hd'
  have hB' := (hC₂ L' hd').1 D.l_prime h_theta_4 bdd_components stabilizer_implies_membership_in_A
  have hB := (hC₂ L tower_degree_lower_bound).1 D.sc_nnreal hθ h_bound_54 sep
  obtain ⟨h_first_component_8, h_apply_10⟩ := nd_coeff_result L' hd' D.l_prime h_theta_4
  obtain ⟨h_log_height_bound_11, hH⟩ := nd_coeff_result L tower_degree_lower_bound D.sc_nnreal hθ
  have hL' : ∀ x : L', logHeight ![(1 : L'), x] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L'), x] ≤ T * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := fun x hx => by
    rw [hT, hE]; exact bound_from_average Module.finrank_pos hd' left_kernel_of_one_minus_eps hx
  have hL : ∀ x : L, logHeight ![(1 : L), x] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), x] ≤ T * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := fun x hx => by
    rw [hT, hE]; exact bound_from_average Module.finrank_pos tower_degree_lower_bound left_kernel_of_one_minus_eps hx
  have exp_c0_le_exp : Real.exp C₀ ≤ Real.exp homogeneous_approximation := Real.exp_le_exp.mpr (by rw [b_le_approximation]; linarith)
  have exp_d_max_bound : Real.exp (d * max (C₀ : ℝ) 0) ≤ Real.exp homogeneous_approximation :=
    Real.exp_le_exp.mpr (by rw [b_le_approximation, ← hE]; linarith)
  have approx_comap_prop : ∀ φ : L' →+* ℂ, ‖φ D.G‖ ≤ Real.exp homogeneous_approximation := by
    intro φ
    obtain ⟨f, hf⟩ := (valuation_bound_valuation_component_power_bounds_2 φ).1
    have hW : ‖φ (aeval (D.lift_to_away_den t y) (𝒞.W f))‖ ≤ global_growth_estimate + 1 := by
      have h1 := aeval_norm_bound_by_weighted_norm (𝒞.W f) (D.lift_to_away_den t y) φ E
        (fun v => ((h_bound_69 φ).2 v).trans (Real.exp_le_exp.mpr e_le_c))
      have h2 : mv_poly_weighted_norm (𝒞.W f) E ≤ global_growth_estimate := h_wronskian_vanish ▸
        Finset.single_le_sum (fun f _ => mv_poly_weighted_norm_nonneg (𝒞.W f) E) (Finset.mem_univ f)
      linarith
    have hom : D.omega t y f * D.G = aeval (D.lift_to_away_den t y) (𝒞.W f) := div_mul_cancel₀ _ h_min_spec
    have H_product_rule : ‖φ D.G‖ * Real.exp (-C₀) ≤ global_growth_estimate + 1 := by
      calc ‖φ D.G‖ * Real.exp (-C₀) ≤ ‖φ D.G‖ * ‖φ (D.omega t y f)‖ :=
            mul_le_mul_of_nonneg_left hf (norm_nonneg _)
        _ = ‖φ (aeval (D.lift_to_away_den t y) (𝒞.W f))‖ := by rw [← hom, map_mul, norm_mul, mul_comm]
        _ ≤ global_growth_estimate + 1 := hW
    calc ‖φ D.G‖ = ‖φ D.G‖ * Real.exp (-C₀) * Real.exp C₀ := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ (global_growth_estimate + 1) * Real.exp C₀ := mul_le_mul_of_nonneg_right H_product_rule (Real.exp_pos _).le
      _ = Real.exp (Real.log (global_growth_estimate + 1) + C₀) := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp homogeneous_approximation := Real.exp_le_exp.mpr (by rw [b_le_approximation]; linarith)
  have hm' := minpoly_coefficient_bounds h_theta_4 left_kernel_of_one_minus_eps valuation_subring_integral_2 hB' h_first_component_8 (hL' _ log_height_from_proj)
    (fun φ => (power_norm_bound hd' (bdd_components φ)).trans exp_d_max_bound)
  have hm := minpoly_coefficient_bounds hθ left_kernel_of_one_minus_eps valuation_subring_integral_2 hB h_log_height_bound_11 (hL _ h_log_height_bound_4)
    (fun φ => (power_norm_bound tower_degree_lower_bound (h_bound_54 φ)).trans exp_d_max_bound)
  obtain ⟨prim, hprim, h_prim_exists, h_coeff_bound⟩ := coefficient_bound_with_height_control h_theta_4 left_kernel_of_one_minus_eps hB' h_apply_10 (hL' _ log_height_from_proj)
    (algebraMap L L' D.sc_nnreal) (fun φ => (h_bound_54 (φ.comp (algebraMap L L'))).trans exp_c0_le_exp)
    (hL' _ (by rw [normalized_log_height_invariant_under_extension]; exact h_log_height_bound_4))
  have ideal_restriction_norm_bound := fun a => coefficient_bound_with_height_control hθ left_kernel_of_one_minus_eps hB hH (hL _ h_log_height_bound_4) (D.s * t a)
    (norm_bound_transfer_algebra fun φ => ((h_bound_69 φ).2 (Sum.inl a)).trans exp_c0_le_exp)
    (hL _ (by rw [← normalized_log_height_invariant_under_extension (M := L')]; exact existence_special_eigenvector (Sum.inl a)))
  choose low h_ideal_restriction_norm h_norm_bound_23 h_norm_bound_22 using ideal_restriction_norm_bound
  have h_pow_bound_7 := fun j => coefficient_bound_with_height_control h_theta_4 left_kernel_of_one_minus_eps hB' h_apply_10 (hL' _ log_height_from_proj) (D.lift_to_away_den t y (Sum.inr j))
    (fun φ => ((h_bound_69 φ).2 (Sum.inr j)).trans exp_c0_le_exp) (hL' _ (existence_special_eigenvector (Sum.inr j)))
  choose high h_high h_high_exists h_chosen_2 using h_pow_bound_7
  obtain ⟨scale, h_scale, h_scale_3, scale_factor_result⟩ :=
    coefficient_bound_with_height_control h_theta_4 left_kernel_of_one_minus_eps hB' h_apply_10 (hL' _ log_height_from_proj) D.G approx_comap_prop (hL' _ hG)
  have h_bezout := fun f => coefficient_bound_with_height_control h_theta_4 left_kernel_of_one_minus_eps hB' h_apply_10 (hL' _ log_height_from_proj) (D.A f)
    (fun φ => (A_j_is_valid_bound φ f).trans exp_c0_le_exp) (hL' _ (hA f))
  choose ideal_contains_constant_nonzero ideal_contains_const h_ideal_prop ideal_contains_result using h_bezout
  obtain ⟨r, hr⟩ : ∃ r : index_type_full_gaussian_theta_transformations 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ, r =
      (Sum.elim (fun _ => (1 : ℚ)) (Sum.elim (fun k => (minpoly ℚ D.sc_nnreal).coeff k)
        (Sum.elim (fun k => (minpoly ℚ D.l_prime).coeff k) (Sum.elim prim
          (Sum.elim (fun p : 𝒞.θ × Fin (finrank ℚ L) => low p.1 p.2)
            (Sum.elim (fun p : 𝒞.η × Fin (finrank ℚ L') => high p.1 p.2)
            (Sum.elim scale fun p : 𝒞.Φ × Fin (finrank ℚ L') => ideal_contains_constant_nonzero p.1 p.2)))))) :
        index_type_full_gaussian_theta_transformations 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ) := ⟨_, rfl⟩
  have h_coeff_bound_31 : ∀ l, |(r l : ℝ)| ≤ Real.exp Cb ∧ logHeight₁ (r l) ≤ Hc * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := by
    subst range_bdd_above h_continuous_on
    intro l
    rcases l with u | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩ <;>
      simp only [hr, Sum.elim_inl, Sum.elim_inr] <;> rw [← log_height_pair_eq_log_height_one_gaussian_theta_transformations_4]
    · refine ⟨?_, ?_⟩
      · simpa using Real.one_le_exp (by linarith [le_max_right C₂ 0] : 0 ≤ homogeneous_approximation + max C₂ 0)
      · rw [log_height_pair_eq_log_height_one_gaussian_theta_transformations_4, logHeight₁_one]
        exact mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (by linarith)
    · exact hm k
    · exact hm' k
    · exact ⟨h_prim_exists k, h_coeff_bound k⟩
    · exact ⟨h_norm_bound_23 a k, h_norm_bound_22 a k⟩
    · exact ⟨h_high_exists j k, h_chosen_2 j k⟩
    · exact ⟨h_scale_3 k, scale_factor_result k⟩
    · exact ⟨h_ideal_prop f k, ideal_contains_result f k⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∏ l, ((r l).den : ℤ) := ⟨_, rfl⟩
  have quadratic_form_real_part_nonnegativity : 0 < n := hn ▸ Finset.prod_pos fun l _ => by exact_mod_cast (r l).den_pos
  have hint : ∀ l, ∃ z : ℤ, (z : ℚ) = r l * n := by
    intro l
    obtain ⟨m, hm⟩ : ((r l).den : ℤ) ∣ n := hn ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
    refine ⟨(r l).num * m, ?_⟩
    rw [hm]; push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  obtain ⟨ζ, hζ⟩ : ∃ ζ : height_bound_roth_theorem 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ,
      ∀ l, (ζ (Sum.inl (true, l)) : ℚ) = r l * n := by
    choose z hz using hint
    exact ⟨Sum.elim (fun p => z p.2) 0, fun l => hz l⟩
  have hden : ζ (den true) = n := by
    have h := hζ (Sum.inl ())
    rw [hr] at h
    simp only [Sum.elim_inl, one_mul] at h
    exact_mod_cast h
  have hK : ∀ (K : Type) [Field K] [CharZero K] (l : index_type_full_gaussian_theta_transformations 𝒞 (finrank ℚ L) (finrank ℚ L')),
      (ζ (Sum.inl (true, l)) : K) / n = (r l : K) := fun K _ _ l => rat_div_int_eq_in_charzero quadratic_form_real_part_nonnegativity.ne' (hζ l)
  refine ⟨ζ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hden]; exact quadratic_form_real_part_nonnegativity
  · rw [hden]
    exact minpoly_from_integer_data h_theta_4 n _ fun k => (hK ℚ _).trans (by simp [hr])
  · rw [hden]
    exact minpoly_from_integer_data hθ n _ fun k => (hK ℚ _).trans (by simp [hr])
  · rw [hden]; exact poly_expr_from_rational_coeffs hprim fun k => (hK L' _).trans (by simp [hr])
  · intro a; rw [hden]; exact poly_expr_from_rational_coeffs (h_ideal_restriction_norm a) fun k => (hK L _).trans (by simp [hr])
  · intro j; rw [hden]; exact poly_expr_from_rational_coeffs (h_high j) fun k => (hK L' _).trans (by simp [hr])
  · rw [hden]; exact poly_expr_from_rational_coeffs h_scale fun k => (hK L' _).trans (by simp [hr])
  · intro f; rw [hden]; exact poly_expr_from_rational_coeffs (ideal_contains_const f) fun k => (hK L' _).trans (by simp [hr])
  · rw [hden, hn]
    push_cast
    rw [Real.log_prod fun l _ => by exact_mod_cast (r l).den_pos.ne']
    have hcard : (Fintype.card (index_type_full_gaussian_theta_transformations 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) ≤ M := by
      rw [hM]; exact_mod_cast cone_fiber_card_bound 𝒞 tower_degree_lower_bound hd'
    have h_height_nonneg_5 : 0 ≤ Hc * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := mul_nonneg h_hc_nonneg (by linarith)
    calc ∑ l, Real.log ((r l).den : ℝ) ≤ ∑ _l : index_type_full_gaussian_theta_transformations 𝒞 (finrank ℚ L) (finrank ℚ L'),
          Hc * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := Finset.sum_le_sum fun l _ => by
            refine le_trans ?_ (h_coeff_bound_31 l).2
            rw [Rat.logHeight₁_eq_log_max]
            exact Real.log_le_log (by exact_mod_cast (r l).den_pos)
              (by exact_mod_cast le_max_right _ _)
      _ = Fintype.card (index_type_full_gaussian_theta_transformations 𝒞 (finrank ℚ L) (finrank ℚ L')) *
          (Hc * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ M * (Hc * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) := mul_le_mul_of_nonneg_right hcard h_height_nonneg_5
      _ ≤ (M * Hc + Cb) * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := by nlinarith
      _ ≤ complexity_bound_formula_gaussian_theta_transformations galois_lattice_torsion h_finite_cover N * (normalized_log_height_gaussian_theta_transformations_2 t + 1) :=
          mul_le_mul_of_nonneg_right key (by linarith)
  · intro l hl
    rcases l with ⟨c, l⟩ | l
    · have hc : c = true := hl
      subst hc
      have h1 : (ζ (Sum.inl (true, l)) : ℝ) = (r l : ℝ) * n := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hζ l)
        push_cast at this
        exact this
      have hnR : (0 : ℝ) < n := by exact_mod_cast quadratic_form_real_part_nonnegativity
      have h_impl_prop : 0 ≤ (M : ℝ) * Hc := mul_nonneg (Nat.cast_nonneg _) h_hc_nonneg
      rw [h1, hden, abs_mul, abs_of_pos hnR, mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((h_coeff_bound_31 l).1.trans (Real.exp_le_exp.mpr (by linarith))) hnR.le
    · exact (hl : False).elim

end bounded_height_framework.gaussian_theta_transformations

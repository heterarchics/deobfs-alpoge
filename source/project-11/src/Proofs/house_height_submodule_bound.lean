import Proofs.diophantine_approximation_2
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K]

theorem house_mul_le_prod_house_height_and_lattice_definitions_3 {ι : Type*} (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h1 : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
    simp [h1]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

theorem matrix_det_integral_house_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) {B : ℝ} (hM : ∀ i j, IsIntegral ℤ (M i j) ∧ house (M i j) ≤ B) :
    IsIntegral ℤ M.det ∧ house M.det ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  constructor
  · change _ ∈ integralClosure ℤ K
    refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (intCast_mem _ _) ?_
    exact Subalgebra.prod_mem _ fun i _ => (hM _ _).1
  · calc house (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i)
        ≤ ∑ σ : Equiv.Perm ι, house (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hε : house ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
            rw [house_intCast]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          calc house (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i)
              ≤ house ((Equiv.Perm.sign σ : ℤ) : K) * house (∏ i, M (σ i) i) := house_mul_le _ _
            _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact house_mul_le_prod_house_height_and_lattice_definitions_3 _ _
            _ ≤ ∏ _i : ι, B := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => (hM _
                _).2
            _ = B ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
      _ = (Fintype.card ι).factorial * B ^ Fintype.card ι := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem integral_element_finite_place_le_one_height_and_lattice_definitions_2 {z : K} (hz : IsIntegral ℤ z) (v : FinitePlace K) :
    v z ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨z, hz⟩ : 𝓞 K)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem mulHeight_eq_height_mulHeight {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) :
    height_product_height_and_lattice_definitions x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem projective_height_scale_invariant {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) {c : K} (hc : c ≠ 0) :
    degree_weight_finsupp (c • x) = degree_weight_finsupp x := by
  unfold degree_weight_finsupp
  rw [mulHeight_eq_height_mulHeight (smul_ne_zero hc hx), mulHeight_eq_height_mulHeight hx,
    Height.mulHeight_smul_eq_mulHeight _ hc]

theorem projective_height_log_bound {N : ℕ} {x : Fin N → K} {B : ℝ} (hB1 : 1 ≤ B)
    (h : ∀ i, IsIntegral ℤ (x i) ∧ house (x i) ≤ B) : degree_weight_finsupp x ≤ Real.log B := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hB : 0 ≤ B := zero_le_one.trans hB1
  have hinf : ∀ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ≤ B := fun w =>
    Real.iSup_le (fun i => by
      rw [← w.norm_embedding_eq]
      exact (norm_embedding_le_house _ _).trans (h i).2) hB
  have h_sup_nonneg : ∀ w : InfinitePlace K, 0 ≤ infinite_place_sup_norm_height_and_lattice_definitions w x := fun w =>
    Real.iSup_nonneg fun i => by rw [← w.norm_embedding_eq]; exact norm_nonneg _
  have nonlattice_tuple_shift : ∀ v : FinitePlace K, finite_place_sup_norm v x ≤ 1 := fun v =>
    Real.iSup_le (fun i => integral_element_finite_place_le_one_height_and_lattice_definitions_2 (h i).1 v) zero_le_one
  have h_span_finite : ∀ v : FinitePlace K, 0 ≤ finite_place_sup_norm v x := fun v =>
    Real.iSup_nonneg fun i => by
      rw [← FinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have hfp : ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x ≤ 1 := by
    by_cases hs : (fun v : FinitePlace K => finite_place_sup_norm v x).HasFiniteMulSupport
    · calc ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x ≤ ∏ᶠ _v : FinitePlace K, (1 : ℝ) :=
            finprod_le_finprod₀ hs h_span_finite (by fun_prop) fun v => nonlattice_tuple_shift v
        _ = 1 := finprod_one
    · rw [finprod_of_not_hasFiniteMulSupport hs]
  have h_finprod_nonneg : 0 ≤ ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x := finprod_nonneg h_span_finite
  have hip : ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult ≤ B ^ Module.finrank ℚ K := by
    calc ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult ≤ ∏ w : InfinitePlace K, B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (h_sup_nonneg w) _)
            fun w _ => pow_le_pow_left₀ (h_sup_nonneg w) (hinf w) _
      _ = B ^ Module.finrank ℚ K := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hle : height_product_height_and_lattice_definitions x ≤ B ^ Module.finrank ℚ K := by
    unfold height_product_height_and_lattice_definitions
    calc (∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x
        ≤ B ^ Module.finrank ℚ K * 1 :=
          mul_le_mul hip hfp h_finprod_nonneg (pow_nonneg hB _)
      _ = B ^ Module.finrank ℚ K := mul_one _
  have h_rel_bound_3 : 0 ≤ height_product_height_and_lattice_definitions x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (h_sup_nonneg w) _) h_finprod_nonneg
  unfold degree_weight_finsupp
  rw [div_le_iff₀ hd]
  rcases h_rel_bound_3.eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    exact mul_nonneg (Real.log_nonneg hB1) hd.le
  calc Real.log (height_product_height_and_lattice_definitions x) ≤ Real.log (B ^ Module.finrank ℚ K) := Real.log_le_log hpos hle
    _ = Real.log B * Module.finrank ℚ K := by rw [Real.log_pow]; ring

theorem factorial_exp_product_log_bound {n k N : ℕ} (hk : 1 ≤ k) (main_result_q_submodule_and_formal_series : k ≤ n) (hN : 1 ≤ N)
    (hN2 : N ≤ 2 ^ n) {h₁ : ℝ} (hh : 0 ≤ h₁) :
    Real.log ((N.factorial : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ N) ≤
      (4 : ℝ) ^ n * n * (h₁ + n) := by
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast hN
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  have h_weighted_sum_bound : (k : ℝ) ≤ n := by exact_mod_cast main_result_q_submodule_and_formal_series
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hk.trans main_result_q_submodule_and_formal_series
  have h_n2_applied : (N : ℝ) ≤ 2 ^ n := by exact_mod_cast hN2
  have hfN : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
  have finrank_pos_3 : Real.log (k.factorial : ℝ) ≤ k * Real.log k := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow k)
  have log_bound_2 : Real.log N ≤ n := by
    have h2 : Real.log N ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log valuation_bound_submodule_2 h_n2_applied
    rw [Real.log_pow] at h2
    have := Real.log_two_lt_d9
    nlinarith
  have log_nonneg_7 : Real.log k ≤ n := (Real.log_le_sub_one_of_pos transition_matrix_existence).trans (by linarith)
  have h_log_nonneg_9 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hk.trans main_result_q_submodule_and_formal_series)
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have hA : Real.log (k.factorial : ℝ) + k * h₁ ≤ n * n + n * h₁ := by
    have : (k : ℝ) * Real.log k ≤ n * n := by nlinarith
    nlinarith
  calc Real.log (N.factorial : ℝ) + N * (Real.log (k.factorial : ℝ) + k * h₁)
      ≤ N * n + N * (n * n + n * h₁) := by
        have := mul_le_mul_of_nonneg_left log_bound_2 valuation_bound_submodule_2.le
        have := mul_le_mul_of_nonneg_left hA valuation_bound_submodule_2.le
        linarith
    _ = N * (n * (1 + n + h₁)) := by ring
    _ ≤ 2 ^ n * (n * (1 + n + h₁)) := mul_le_mul_of_nonneg_right h_n2_applied (by positivity)
    _ ≤ 2 ^ n * (n * (2 ^ n * (h₁ + n))) := by
        gcongr
        nlinarith
    _ = (4 : ℝ) ^ n * n * (h₁ + n) := by rw [h4]; ring

theorem submodule_height_bound_holds : submodule_height_bound_polynomial_system_degree_bounds := by
  intro n R K _ _ L h₁ hL hh T hT
  classical
  obtain ⟨hbot, -, hR⟩ := hT
  set k := Module.finrank K T with hk
  set ω := max_minors_matrix (submodule_basis_vectors T) with h_omega_def
  have main_result_q_submodule_and_formal_series : k ≤ n := (Submodule.finrank_le T).trans (Module.finrank_fin_fun K).le
  have from_membership : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  let N := n.choose k
  have hN1 : 1 ≤ N := Nat.choose_pos main_result_q_submodule_and_formal_series
  have hN2 : N ≤ 2 ^ n := Nat.choose_le_two_pow n k
  have h_house_zero : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
  have house_one : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
  unfold submodule_max_minors
  rw [← h_omega_def]
  by_cases hω : ω = 0
  · rw [hω]
    refine (projective_height_log_bound le_rfl fun i => ⟨isIntegral_zero, ?_⟩).trans ?_
    · rw [h_house_zero]; exact zero_le_one
    · rw [Real.log_one]; positivity
  set B₁ : ℝ := (k.factorial : ℝ) * Real.exp h₁ ^ k with hB₁
  have one_le_b1 : 1 ≤ B₁ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k))
    (one_le_pow₀ (Real.one_le_exp hh))
  have fin_n_property : ∀ (J : Fin k → Fin R) (I : Fin N),
      IsIntegral ℤ (reindex_max_minors L J I) ∧ house (reindex_max_minors L J I) ≤ B₁ := by
    intro J I
    have h := matrix_det_integral_house_bound
      (Matrix.of fun a b : Fin k => L (J b) (index_to_s_subset n k I a)) (B := Real.exp h₁)
      fun a b => hL (J b) (index_to_s_subset n k I a)
    rw [Fintype.card_fin] at h
    exact h
  let S : Finset (Fin k → Fin R) := Finset.univ.filter fun J => reindex_max_minors L J ⬝ᵥ ω = 0
  let F : Matrix S (Fin N) K := fun J => reindex_max_minors L J.1
  have hmem : ∀ z, z ∈ orthogonality_submodule L ω ↔
      ∀ J : Fin k → Fin R, reindex_max_minors L J ⬝ᵥ ω = 0 → reindex_max_minors L J ⬝ᵥ z = 0 := fun z => Iff.rfl
  have existence_of_differentiable_determinant_function : LinearMap.ker F.mulVecLin = orthogonality_submodule L ω := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmem]
    constructor
    · intro hz J left_kernel_of_one_minus_eps
      exact congrFun hz ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_kernel_of_one_minus_eps⟩⟩
    · intro hz
      funext J
      exact hz J.1 (Finset.mem_filter.mp J.2).2
  have obtained_pair : Module.finrank K (orthogonality_submodule L ω) = 1 := by
    rw [hR]; exact finrank_span_singleton hω
  have hW : Module.finrank K (Submodule.span K (Set.range F)) + 1 = N := by
    have h := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
    rw [existence_of_differentiable_determinant_function, obtained_pair, Module.finrank_fin_fun] at h
    have h2 : F.rank = Module.finrank K (Submodule.span K (Set.range F)) :=
      F.rank_eq_finrank_span_row
    unfold Matrix.rank at h2
    omega
  obtain ⟨s, hsF, h_log_sum_bound_2, h_s_bound⟩ := exists_linearIndependent K (Set.range F)
  haveI : Fintype s := ((Set.finite_range F).subset hsF).fintype
  have hcard : Fintype.card s + 1 = N := by
    have h3 := finrank_span_eq_card h_s_bound
    rw [Subtype.range_coe, h_log_sum_bound_2] at h3
    have h4 : Fintype.card s = Fintype.card {x // x ∈ s} := rfl
    omega
  obtain ⟨j₀, sieve_bound⟩ : ∃ j₀ : Fin N, Pi.single j₀ (1 : K) ∉ Submodule.span K (Set.range F) := by
    by_contra! H
    have htop : Submodule.span K (Set.range F) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun K (Fin N)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [Pi.basisFun_apply]
      exact H j
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  let g : Option s → Fin N → K := fun o => Option.casesOn' o (Pi.single j₀ 1) Subtype.val
  have hg : LinearIndependent K g :=
    linearIndependent_option'.mpr ⟨h_s_bound, by rw [Subtype.range_coe, h_log_sum_bound_2]; exact sieve_bound⟩
  let e : Fin N ≃ Option s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_option, hcard])
  let A : Matrix (Fin N) (Fin N) K := Matrix.of fun i => g (e i)
  have det_bound_divisibility : A.det ≠ 0 := by
    have hrows : LinearIndependent K A.row := hg.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero
  let b : Fin N → K := Pi.single (e.symm none) 1
  let v : Fin N → K := A.cramer b
  have hAv : A *ᵥ v = A.det • b := Matrix.mulVec_cramer A b
  have height_bound_bilinear : ∀ i, (A *ᵥ v) i = g (e i) ⬝ᵥ v := fun i => rfl
  have hvs : ∀ r ∈ s, r ⬝ᵥ v = 0 := by
    intro r hr
    have h1 := congrFun hAv (e.symm (some ⟨r, hr⟩))
    rw [height_bound_bilinear, Equiv.apply_symm_apply] at h1
    have kernel_nonzero : e.symm (some ⟨r, hr⟩) ≠ e.symm none := by simp
    simpa [g, b, kernel_nonzero] using h1
  have h_j_bound : v j₀ = A.det := by
    have h1 := congrFun hAv (e.symm none)
    rw [height_bound_bilinear, Equiv.apply_symm_apply] at h1
    simpa [g, b, single_dotProduct] using h1
  have cons_le_sum_pairs : v ≠ 0 := fun h => det_bound_divisibility (by rw [← h_j_bound, h, Pi.zero_apply])
  have h_t_sub : ∀ w ∈ Submodule.span K s, w ⬝ᵥ v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hvs x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have eval_eq_value : v ∈ orthogonality_submodule L ω := by
    rw [hmem]
    intro J left_kernel_of_one_minus_eps
    apply h_t_sub
    rw [h_log_sum_bound_2]
    exact Submodule.subset_span ⟨⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_kernel_of_one_minus_eps⟩⟩, rfl⟩
  rw [hR] at eval_eq_value
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp eval_eq_value
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact cons_le_sum_pairs (by rw [← hc, zero_smul])
  rw [← projective_height_scale_invariant hω hc0, hc]
  have h_integral_house_bound : ∀ x : K, (x = 0 ∨ x = 1) → IsIntegral ℤ x ∧ house x ≤ B₁ := by
    rintro x (rfl | rfl)
    · exact ⟨isIntegral_zero, by rw [h_house_zero]; linarith⟩
    · exact ⟨isIntegral_one, by rw [house_one]; exact one_le_b1⟩
  have integer_primitive : ∀ o j, IsIntegral ℤ (g o j) ∧ house (g o j) ≤ B₁ := by
    rintro (_ | ⟨r, hr⟩) j
    · apply h_integral_house_bound
      by_cases hj : j = j₀
      · right; simp [g, hj]
      · left; simp [g, hj]
    · obtain ⟨J, rfl⟩ := hsF hr
      exact fin_n_property J.1 j
  have integral_house_bound : ∀ j, IsIntegral ℤ (v j) ∧ house (v j) ≤ N.factorial * B₁ ^ N := by
    intro j
    have h := matrix_det_integral_house_bound (A.updateCol j b) (B := B₁) fun i j' => by
      rw [Matrix.updateCol_apply]
      split_ifs
      · apply h_integral_house_bound
        by_cases hi : i = e.symm none
        · right; simp [b, hi]
        · left; simp [b, hi]
      · exact integer_primitive (e i) j'
    rw [Fintype.card_fin] at h
    show IsIntegral ℤ (A.cramer b j) ∧ house (A.cramer b j) ≤ _
    rw [Matrix.cramer_apply]
    exact h
  have h_special_eigvec : 1 ≤ (N.factorial : ℝ) * B₁ ^ N := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ one_le_b1)
  exact (projective_height_log_bound h_special_eigvec integral_house_bound).trans (factorial_exp_product_log_bound from_membership main_result_q_submodule_and_formal_series hN1 hN2 hh)

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds

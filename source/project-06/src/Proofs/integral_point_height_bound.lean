import Proofs.root_height_descent
import Proofs.bounded_approximation_positive
import Proofs.minkowski_discriminant_bound

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system Module
open scoped nonZeroDivisors

section Helpers
variable {F : Type} [Field F] [NumberField F]

private lemma house_le_uniform_bound_algebraic_number_theory_minkowski_3 (α : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w α ≤ B) :
    house α ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w α).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

omit [NumberField F] in
private lemma infinite_place_natural_cast_algebraic_number_theory_minkowski (w : InfinitePlace F) (k : ℕ) : w (k : F) = k := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply, map_natCast, Complex.norm_natCast]

private lemma integral_element_house_exp_bound (v : 𝓞 F) {b : ℝ} (hb : 0 ≤ b) (h : house (v : F) ≤ Real.exp b) :
    log_house v ≤ b := by
  unfold log_house
  rw [← Real.log_exp b]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le (Real.one_le_exp hb) h)

private lemma log_degree_bound : Real.log (3 * approximation_constant F) ≤ 2 * height_bound_constant_def F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hR := house_degree_nonneg F
  have reduction_coordinate_height_dichotomy : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hsplit : Real.log (3 * approximation_constant F) =
      Real.log 6 + 2 * Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    unfold approximation_constant
    rw [show 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) =
        6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [hsplit]
  unfold height_bound_constant_def
  nlinarith

private lemma mulheight_option_product_bound {ι : Type} (s : Finset ι) (x : ι → F) :
    Height.mulHeight (fun j : Option s => j.elim (1 : F) fun i => x i) ≤
      ∏ i : s, Height.mulHeight₁ (x i) := by
  classical
  let T : s → Fin 2 → F := fun i => ![1, x i]
  have hT : ∀ i, T i ≠ 0 := fun i h => by simpa [T] using congrFun h 0
  let g : Option s → (s → Fin 2) := fun j => j.elim (fun _ => 0) fun i a => if a = i then 1 else 0
  have hcomp : (fun j : Option s => j.elim (1 : F) fun i => x i) =
      (fun I : s → Fin 2 => ∏ a, T a (I a)) ∘ g := by
    funext j
    cases j with
    | none => simp [g, T]
    | some i =>
      simp only [Function.comp, g, T, Option.elim]
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
  rw [hcomp]
  refine (Height.mulHeight_comp_le g _).trans (le_of_eq ?_)
  rw [Height.mulHeight_fun_prod_eq hT]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Height.mulHeight₁_eq_mulHeight, Height.mulHeight_swap]

end Helpers

theorem scaled_integral_point_existence_conclusion : height_discriminant_bounds := by
  intro F _ _ ι s x
  classical
  set d : ℕ := finrank ℚ F with hd
  have moller_character_formula : 0 < d := Module.finrank_pos
  have hden : ∀ i, ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : F) * x i) := fun i => by
    obtain ⟨n, hn, -, h⟩ := NumberField.exists_nat_le_mulHeight₁ (x i)
    exact ⟨n, hn, h⟩
  choose n hn hint using hden
  set D : ℕ := ∏ i ∈ s, n i with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hn i
  have discriminant_pos : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
  have hDF : (D : F) ≠ 0 := by exact_mod_cast hD0
  let b : ι → 𝓞 F := fun i => ⟨(n i : F) * x i, hint i⟩
  let a : ι → 𝓞 F := fun i => ((∏ j ∈ s.erase i, n j : ℕ) : 𝓞 F) * b i
  have ha : ∀ i ∈ s, ((a i : 𝓞 F) : F) = (D : F) * x i := fun i hi => by
    have hb : ((b i : 𝓞 F) : F) = (n i : F) * x i := rfl
    simp only [a]
    push_cast
    exact (congrArg (fun y => (∏ j ∈ s.erase i, (n j : F)) * y) hb).trans
      (by rw [hD, ← Finset.mul_prod_erase s n hi]; push_cast; ring)
  let t : Option s → 𝓞 F := fun j => j.elim (D : 𝓞 F) fun i => a i
  have height_of_finite_family_nonneg : t ≠ 0 := fun h => hD0 (by simpa [t] using congrFun h none)
  have t_none_eq_d : ((t none : 𝓞 F) : F) = D := by simp [t]
  have h_t_eq_dx : ∀ i : s, ((t (some i) : 𝓞 F) : F) = (D : F) * x i := fun i => ha i i.2
  have hfin := NumberField.absNorm_mul_finprod_finitePlace_eq_one height_of_finite_family_nonneg
  set Φ : ℝ := ∏ᶠ v : FinitePlace F, ⨆ j, v ((t j : 𝓞 F) : F) with hΦ
  set M : InfinitePlace F → ℝ := fun w => ⨆ j, w ((t j : 𝓞 F) : F) with hM
  have h_m_sq_bound : ∀ w j, w ((t j : 𝓞 F) : F) ≤ M w := fun w j => Finite.le_ciSup_of_le j le_rfl
  have h_mult_jacobian : ∀ w, (D : ℝ) ≤ M w := fun w => by
    have h := h_m_sq_bound w none
    rwa [t_none_eq_d, infinite_place_natural_cast_algebraic_number_theory_minkowski] at h
  have m_pos_x : ∀ w, 0 < M w := fun w => discriminant_pos.trans_le (h_mult_jacobian w)
  have h_t_ne_zero : (fun j => ((t j : 𝓞 F) : F)) ≠ 0 := fun h => hDF (by simpa [t_none_eq_d] using congrFun h none)
  set H : ℝ := Height.mulHeight (fun j => ((t j : 𝓞 F) : F)) with hH
  have h_h_pos : 0 < H := Height.mulHeight_pos _
  have kernel_ball_eq : H = (∏ w : InfinitePlace F, M w ^ w.mult) * Φ := NumberField.mulHeight_eq h_t_ne_zero
  have height_bound : Real.log H / d ≤ ∑ i ∈ s, diophantine_approximation_height_bounds.ht (x i) := by
    have htx : (fun j => ((t j : 𝓞 F) : F)) = (D : F) • (fun j : Option s => j.elim (1 : F) fun i => x i) := by
      funext j
      cases j with
      | none => simp [t_none_eq_d]
      | some i => simp [h_t_eq_dx i]
    have h1 : H ≤ ∏ i : s, Height.mulHeight₁ (x i) := by
      rw [hH, htx, Height.mulHeight_smul_eq_mulHeight _ hDF]
      exact mulheight_option_product_bound s x
    have h2 : Real.log H ≤ ∑ i ∈ s, Height.logHeight₁ (x i) := by
      refine (Real.log_le_log h_h_pos h1).trans (le_of_eq ?_)
      rw [Real.log_prod (fun i _ => Height.mulHeight₁_ne_zero _)]
      exact Finset.sum_coe_sort s (fun i => Height.logHeight₁ (x i))
    simp only [diophantine_approximation_height_bounds.ht, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
  set c : ℝ := Real.exp (Real.log H / d) with hc
  have hcd : c ^ d = H := by
    rw [hc, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0), Real.exp_log h_h_pos]
  set A : Ideal (𝓞 F) := Ideal.span (Set.range t) with hA
  have h_poly_coeff_nonneg : A ≠ ⊥ := fun h => by
    have hmem : t none ∈ A := Ideal.subset_span ⟨none, rfl⟩
    rw [h, Ideal.mem_bot] at hmem
    exact hDF (by rw [← t_none_eq_d, hmem]; simp)
  have hAF : (A : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 h_poly_coeff_nonneg
  set I : FractionalIdeal (𝓞 F)⁰ F :=
    (A : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.spanSingleton _ (D : F) with hI
  have hI0 : I ≠ 0 :=
    mul_ne_zero (inv_ne_zero hAF) (FractionalIdeal.spanSingleton_ne_zero_iff.2 hDF)
  have section_bundle_quotient_2 : Φ = ((A.absNorm : ℕ) : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hfin
  have abs_norm_eq : ((FractionalIdeal.absNorm I : ℚ) : ℝ) = (D : ℝ) ^ d * Φ := by
    rw [hI, map_mul, map_inv₀, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.absNorm_span_singleton,
      show (D : F) = algebraMap ℚ F (D : ℚ) by simp, Algebra.norm_algebraMap, section_bundle_quotient_2]
    push_cast
    rw [abs_of_nonneg (by positivity), mul_comm]
  set padic_definable_families : InfinitePlace F → ℝ := fun w => c * D / M w with h_beta_nat_multiple
  have h_pos_n : ∀ w, 0 < padic_definable_families w := fun w => div_pos (mul_pos (Real.exp_pos _) discriminant_pos) (m_pos_x w)
  have H_product_rule : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, padic_definable_families w ^ w.mult := by
    have hP : 0 < ∏ w : InfinitePlace F, M w ^ w.mult := Finset.prod_pos fun w _ => pow_pos (m_pos_x w) _
    apply le_of_eq
    simp only [h_beta_nat_multiple, div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← hd, mul_pow,
      hcd, kernel_ball_eq, abs_norm_eq]
    field_simp
  obtain ⟨u, h_u, hu⟩ := bounded_approximation_secondary_result F I padic_definable_families hI0 h_pos_n H_product_rule
  have i_eq_map : I * (A : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton _ (D : F) := by
    rw [hI, mul_right_comm, inv_mul_cancel₀ hAF, one_mul]
  have hmem : ∀ j, ∃ z : 𝓞 F, (z : F) * D = u * ((t j : 𝓞 F) : F) := fun j => by
    have h1 : ((t j : 𝓞 F) : F) ∈ (A : FractionalIdeal (𝓞 F)⁰ F) :=
      (FractionalIdeal.mem_coeIdeal _).2 ⟨t j, Ideal.subset_span ⟨j, rfl⟩, rfl⟩
    have h2 := FractionalIdeal.mul_mem_mul h_u h1
    rw [i_eq_map, FractionalIdeal.mem_spanSingleton] at h2
    obtain ⟨z, hz⟩ := h2
    exact ⟨z, by rw [← hz, Algebra.smul_def]⟩
  set μ := approximation_constant F with hμ
  have hu3 : ∀ w : InfinitePlace F, w u ≤ 3 * μ * c * D / M w := fun w => by
    have := (hu w).2
    simp only [h_beta_nat_multiple] at this
    rw [mul_div_assoc] at this ⊢
    linarith [show 3 * μ * (c * D / M w) = 3 * μ * c * (D / M w) by ring]
  have hμ0 : 0 ≤ μ := by rw [hμ]; unfold approximation_constant; positivity
  have pos_log_bound : ∀ j, ∀ w : InfinitePlace F, w (u * ((t j : 𝓞 F) : F)) ≤ 3 * μ * c * D := fun j w => by
    rw [map_mul]
    calc w u * w ((t j : 𝓞 F) : F) ≤ 3 * μ * c * D / M w * M w :=
          mul_le_mul (hu3 w) (h_m_sq_bound w j) (apply_nonneg _ _) ((apply_nonneg w u).trans (hu3 w))
      _ = 3 * μ * c * D := div_mul_cancel₀ _ (m_pos_x w).ne'
  obtain ⟨m, hm⟩ := hmem none
  rw [t_none_eq_d] at hm
  have h_mu_bound_2 : (m : F) = u := mul_right_cancel₀ hDF hm
  have hy : ∀ i ∈ s, ∃ z : 𝓞 F, (z : F) = (m : F) * x i := fun i hi => by
    obtain ⟨z, hz⟩ := hmem (some ⟨i, hi⟩)
    rw [h_t_eq_dx] at hz
    exact ⟨z, mul_right_cancel₀ hDF (by rw [hz, h_mu_bound_2]; ring)⟩
  choose! y hy using hy
  have h_witness_36 : ∀ w : InfinitePlace F, ∀ z : F, w (z * D) = w z * D := fun w z => by
    rw [map_mul, infinite_place_natural_cast_algebraic_number_theory_minkowski]
  have place_log_nonpos : ∀ w : InfinitePlace F, w (m : F) ≤ 3 * μ * c := fun w => by
    have h := pos_log_bound none w
    rw [t_none_eq_d, ← h_mu_bound_2, h_witness_36] at h
    exact le_of_mul_le_mul_right h discriminant_pos
  have filter_le_atTop_delta_kernel_encoding : ∀ i ∈ s, ∀ w : InfinitePlace F, w (y i : F) ≤ 3 * μ * c := fun i hi w => by
    have h := pos_log_bound (some ⟨i, hi⟩) w
    rw [h_t_eq_dx, show u * ((D : F) * x i) = ((m : F) * x i) * D by rw [← h_mu_bound_2]; ring, h_witness_36, ← hy i hi] at h
    exact le_of_mul_le_mul_right h discriminant_pos
  have mu_pos : 0 < μ := by rw [hμ]; unfold approximation_constant; positivity
  have sum_abs_nonneg : 0 ≤ ∑ i ∈ s, diophantine_approximation_height_bounds.ht (x i) :=
    Finset.sum_nonneg fun i _ => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_height_bound_nonneg : 0 ≤ height_bound_constant_def F := by
    have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    unfold height_bound_constant_def
    have := Real.log_nonneg moller_column_decomposition
    have := house_degree_nonneg F
    positivity
  have hB0 : 0 ≤ ∑ i ∈ s, diophantine_approximation_height_bounds.ht (x i) + 2 * height_bound_constant_def F := by linarith
  have exp_nilpotent_intertiner : 3 * μ * c ≤ Real.exp (∑ i ∈ s, diophantine_approximation_height_bounds.ht (x i) + 2 * height_bound_constant_def F) := by
    rw [hc, ← Real.exp_log (by positivity : (0 : ℝ) < 3 * μ), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [log_degree_bound (F := F)])
  obtain ⟨kronecker_delta_index⟩ := (inferInstance : Nonempty (InfinitePlace F))
  refine ⟨m, y, fun h0 => ?_, ?_, fun i hi => ⟨hy i hi, ?_⟩⟩
  · have h1 := (hu kronecker_delta_index).1
    rw [← h_mu_bound_2, h0] at h1
    simp only [map_zero] at h1
    linarith [mul_pos mu_pos (h_pos_n kronecker_delta_index)]
  · exact integral_element_house_exp_bound m hB0 (house_le_uniform_bound_algebraic_number_theory_minkowski_3 _ fun w => (place_log_nonpos w).trans exp_nilpotent_intertiner)
  · exact integral_element_house_exp_bound (y i) hB0 (house_le_uniform_bound_algebraic_number_theory_minkowski_3 _ fun w => (filter_le_atTop_delta_kernel_encoding i hi w).trans exp_nilpotent_intertiner)

end bounded_height_framework.algebraic_number_theory_minkowski

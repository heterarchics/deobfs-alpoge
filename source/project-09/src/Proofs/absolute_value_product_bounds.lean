import Proofs.determinant_valuation_bound
import Proofs.determinant_degree_bound

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial Module
open effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition (cross_difference_polynomial product_of_evaluations_sigma_ideal_homogeneous_decomposition subst_linear_map determinant_homogeneous_degree_sigma_ideal_homogeneous_decomposition determinant_commutes_with_subst)

namespace absolute_value_product_bounds

theorem absolute_value_homog_degree_absolute_value_product_bounds_2 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : sum_natAbs_coeffs v (C c * p) = v c * sum_natAbs_coeffs v p := by
  classical
  unfold sum_natAbs_coeffs
  rw [C_mul', support_smul_eq hc, Finset.mul_sum]
  simp only [coeff_smul, smul_eq_mul, map_mul]

theorem absolute_value_homog_degree_absolute_value_product_bounds_3 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : linf_norm_polynomial v (C c * p) = v c * linf_norm_polynomial v p := by
  classical
  unfold linf_norm_polynomial
  rw [C_mul', support_smul_eq hc, Real.mul_iSup_of_nonneg (v.nonneg c)]
  simp only [coeff_smul, smul_eq_mul, map_mul]

theorem product_power_inequality_absolute_value_product_bounds {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) {c B : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, f i * c ≤ B) : (∏ i ∈ s, f i) * c ^ s.card ≤ B ^ s.card := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hf i) hc) fun i _ => h i

theorem multivariate_product_bound {K : Type} [Field K] {q a N₀ : ℕ} {α π : Type} (f : MvPolynomial (Fin q) K → ℝ)
    (hf : ∀ p, 0 ≤ f p) (hmul : ∀ (β : Type) (s : Finset β) (g : β → MvPolynomial (Fin q) K),
      f (∏ i ∈ s, g i) ≤ ∏ i ∈ s, f (g i))
    (ω : α → MvPolynomial (Fin q) K) (l : π → MvPolynomial (Fin q) K) (A : Fin a → α) (B : Fin N₀ → π)
    {c weight_bound closed_ball_in_X : ℝ} (hc : 0 ≤ c) (hω : ∀ i, f (ω i) * c ≤ weight_bound) (hl : ∀ p, f (l p) ≤ closed_ball_in_X) :
    f (effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition.product_of_evaluations_sigma_ideal_homogeneous_decomposition ω l A B) * c ^ a ≤ weight_bound ^ a * closed_ball_in_X ^ N₀ := by
  have h2 := hmul Bool Finset.univ fun t => if t then ∏ i, ω (A i) else ∏ j, l (B j)
  simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false] at h2
  have hA := product_power_inequality_absolute_value_product_bounds Finset.univ (fun i => f (ω (A i))) (fun i => hf _) hc fun i => hω (A i)
  have hB : ∏ j, f (l (B j)) ≤ closed_ball_in_X ^ N₀ := by
    calc ∏ j, f (l (B j)) ≤ ∏ _j : Fin N₀, closed_ball_in_X :=
          Finset.prod_le_prod₀ (fun j _ => hf _) fun j _ => hl (B j)
      _ = closed_ball_in_X ^ N₀ := by simp
  simp only [Finset.card_univ, Fintype.card_fin] at hA
  have h1 := hmul (Fin a) Finset.univ fun i => ω (A i)
  have h3 := hmul (Fin N₀) Finset.univ fun j => l (B j)
  have hP1 : 0 ≤ ∏ i, f (ω (A i)) := Finset.prod_nonneg fun i _ => hf _
  have h_nonneg_pow : 0 ≤ weight_bound ^ a := le_trans (mul_nonneg hP1 (pow_nonneg hc a)) hA
  unfold effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition.product_of_evaluations_sigma_ideal_homogeneous_decomposition
  calc f ((∏ i, ω (A i)) * ∏ j, l (B j)) * c ^ a
      ≤ (f (∏ i, ω (A i)) * f (∏ j, l (B j))) * c ^ a :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hc a)
    _ = (f (∏ i, ω (A i)) * c ^ a) * f (∏ j, l (B j)) := by ring
    _ ≤ ((∏ i, f (ω (A i))) * c ^ a) * (∏ j, f (l (B j))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (pow_nonneg hc a)) h3 (hf _)
          (mul_nonneg hP1 (pow_nonneg hc a))
    _ ≤ weight_bound ^ a * closed_ball_in_X ^ N₀ := mul_le_mul hA hB (Finset.prod_nonneg fun j _ => hf _) h_nonneg_pow

theorem matrix_derivation_combination {V V'' D M Z B : ℝ} (q e N R : ℕ) (hV : 0 ≤ V) (h_top_le_pullback : 0 ≤ V'') (omega1_relation : 0 ≤ M)
    (morphism_evaluation_at_points : 0 ≤ Z)
    (house_pow_le_pow_house : V'' ^ q = D ^ (N * R) * V ^ q) (h_intro_2 : Z ^ (q + 1) ≤ D * M) (hB : V'' * Z ^ (e * R) ≤ B ^ R) :
    V ^ q * Z ^ (q * e * R + N * R * (q + 1)) ≤ B ^ (R * q) * M ^ (N * R) := by
  have hB' : V'' ^ q * Z ^ (q * e * R) ≤ B ^ (R * q) := by
    calc V'' ^ q * Z ^ (q * e * R) = (V'' * Z ^ (e * R)) ^ q := by rw [mul_pow, ← pow_mul]; ring_nf
      _ ≤ (B ^ R) ^ q := pow_le_pow_left₀ (mul_nonneg h_top_le_pullback (pow_nonneg morphism_evaluation_at_points _)) hB q
      _ = B ^ (R * q) := by rw [pow_mul]
  have hM : (Z ^ (q + 1)) ^ (N * R) ≤ (D * M) ^ (N * R) := pow_le_pow_left₀ (pow_nonneg morphism_evaluation_at_points _) h_intro_2 _
  calc V ^ q * Z ^ (q * e * R + N * R * (q + 1))
      = V ^ q * Z ^ (q * e * R) * (Z ^ (q + 1)) ^ (N * R) := by rw [← pow_mul, pow_add]; ring_nf
    _ ≤ V ^ q * Z ^ (q * e * R) * (D * M) ^ (N * R) := mul_le_mul_of_nonneg_left hM (mul_nonneg (pow_nonneg hV _) (pow_nonneg morphism_evaluation_at_points _))
    _ = V'' ^ q * Z ^ (q * e * R) * M ^ (N * R) := by rw [house_pow_le_pow_house, mul_pow]; ring
    _ ≤ B ^ (R * q) * M ^ (N * R) := mul_le_mul_of_nonneg_right hB' (pow_nonneg omega1_relation _)

end absolute_value_product_bounds

theorem main_conjunction_theorem_main_development : absolute_value_product_bounds := by
  intro h_homogeneous_in_ideal h_intro_var_20 h_intro_var_24 h_intro_48 h_param_12 homog_poly_span_dim h_param_3 h_intro_var_12 h_bound_49 h_param_8 h_valuation_norm h_theta_diff F ι τ _ _ _ v n Λ ρ s z q y b₀ a N₀ if_then_pick hq hτ hm hW hΛ h_main_9 htan hind hb₀
  classical
  intro Δ R N S M Z
  have : Nonempty τ := ⟨b₀⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => v (z l)) ⟨b₀, Finset.mem_univ _⟩
  have hmax : ∀ l, v (z l) ≤ v (z b) := fun l => hb l (Finset.mem_univ _)
  have morphism_evaluation_at_points : Z = v (z b) := le_antisymm (ciSup_le hmax) (le_ciSup (f := fun l => v (z l)) (Finite.bddAbove_range _) b)
  have v_pos : 0 < v (z b) := lt_of_lt_of_le (v.pos hb₀) (hmax b₀)
  have hzb : z b ≠ 0 := fun h => by simp [h] at v_pos
  have hμ : ∀ l, (fun l => if l ∈ Λ then z l else z b) l ≠ 0 := fun l => by
    simp only []; split_ifs with h
    exacts [hΛ l h, hzb]
  have mu_factor : (fun l => if l ∈ Λ then z l else z b) b = z b := by simp only []; split_ifs <;> rfl
  obtain ⟨G, c, h_j_bound_5, det_bound_divisibility⟩ := h_param_12 F v τ q z y _ b hind hμ mu_factor
  have omega1_relation : 0 ≤ M := Real.iSup_nonneg fun _ => v.nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ⨆ I : Fin (q + 1) → τ,
      v (effective_nullstellensatz_projective.wronskian_determinant_effective_nullstellensatz_projective z y I) / ∏ t, v (if I t ∈ Λ then z (I t) else z b) := ⟨_, rfl⟩
  rw [← hP] at det_bound_divisibility
  have h_intro_2 : Z ^ (q + 1) ≤ v G.det * M := by
    have hsup : P * Z ^ (q + 1) ≤ M := by
      rw [hP, Real.iSup_mul_of_nonneg (pow_nonneg (morphism_evaluation_at_points ▸ v_pos.le) _)]
      exact ciSup_le fun I => morphism_evaluation_at_points ▸ homog_poly_span_dim F v τ Λ z q y b hmax hΛ I
    calc Z ^ (q + 1) = 1 * Z ^ (q + 1) := (one_mul _).symm
      _ ≤ (v G.det * P) * Z ^ (q + 1) := mul_le_mul_of_nonneg_right det_bound_divisibility (pow_nonneg (morphism_evaluation_at_points ▸ v_pos.le) _)
      _ = v G.det * (P * Z ^ (q + 1)) := mul_assoc _ _ _
      _ ≤ v G.det * M := mul_le_mul_of_nonneg_left hsup (v.nonneg _)
  obtain ⟨y'', h_destructured_2⟩ : ∃ y'' : Fin q → τ → F, y'' = fun j => ∑ k, G j k • y k + c j • z := ⟨_, rfl⟩
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ j l, v (y'' j l) ≤ v (if l ∈ Λ then z l else z b) := fun j l => by
    have h := h_j_bound_5 j l
    subst h_destructured_2
    simpa [Finset.sum_apply, smul_eq_mul] using h
  have v_y_le_v_z : ∀ j l, v (y'' j l) ≤ v (z b) := fun j l =>
    (aeval_homogeneous_scaling_span_integrality_transcendence j l).trans (by split_ifs; exacts [hmax l, le_rfl])
  obtain ⟨h_extra_42, linear_indep⟩ := h_intro_var_24 F ι τ Λ ρ s z q y G c b₀ h_main_9 htan
  have omega_witness := (h_intro_var_24 F ι τ Λ ρ s z q y G c b h_main_9 htan).1
  rw [← h_destructured_2] at h_extra_42 linear_indep omega_witness
  have h_triangle_ineq : ∀ i, C (z b) ^ (s.W + s.k) * log_deriv_pairing s z y'' b₀ i =
      C (z b₀) ^ (s.W + s.k) * log_deriv_pairing s z y'' b i := by
    intro i
    have h := congrArg (effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition.subst G.transpose) (h_intro_48 F ι τ Λ ρ s z q y h_main_9 htan b₀ b i)
    rw [h_extra_42 i, omega_witness i]
    simpa only [effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition.subst, map_mul, map_pow, aeval_C, algebraMap_eq] using h
  have h_combined_conditions : Z = v (z b) := morphism_evaluation_at_points
  have h_z_nonneg : 0 ≤ Z := morphism_evaluation_at_points ▸ v_pos.le
  have homogeneous_scaling_identity : ∀ (f : MvPolynomial (Fin q) F → ℝ), (∀ {x : F} (p : MvPolynomial (Fin q) F), x ≠ 0 →
      f (C x * p) = v x * f p) → ∀ i, v (z b) ^ (s.W + s.k) * f (log_deriv_pairing s z y'' b₀ i) =
        v (z b₀) ^ (s.W + s.k) * f (log_deriv_pairing s z y'' b i) := by
    intro f hf i
    have h := congrArg f (h_triangle_ineq i)
    rwa [← map_pow, ← map_pow, hf _ (pow_ne_zero _ hzb), hf _ (pow_ne_zero _ hb₀), map_pow, map_pow] at h
  have left_cancellation_x : ∀ {x y' B : ℝ}, v (z b) ^ (s.W + s.k) * x = v (z b₀) ^ (s.W + s.k) * y' →
      y' ≤ B * v (z b) ^ s.W → x * Z ^ s.k ≤ B * v (z b₀) ^ (s.W + s.k) := by
    intro x y' B h1 h2
    rw [h_combined_conditions]
    refine le_of_mul_le_mul_left ?_ (pow_pos v_pos s.W)
    calc v (z b) ^ s.W * (x * v (z b) ^ s.k) = v (z b) ^ (s.W + s.k) * x := by ring
      _ = v (z b₀) ^ (s.W + s.k) * y' := h1
      _ ≤ v (z b₀) ^ (s.W + s.k) * (B * v (z b) ^ s.W) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (v.nonneg _) _)
      _ = v (z b) ^ s.W * (B * v (z b₀) ^ (s.W + s.k)) := by ring
  have trace_decomp_witness : ∀ i, sum_natAbs_coeffs v (log_deriv_pairing s z y'' b₀ i) * Z ^ s.k ≤
      ((2 * n + 1) ^ (2 * n) * q ^ s.m * S) * v (z b₀) ^ (s.W + s.k) := fun i =>
    left_cancellation_x (homogeneous_scaling_identity (sum_natAbs_coeffs v) (fun p hx => absolute_value_product_bounds.absolute_value_homog_degree_absolute_value_product_bounds_2 v hx p) i)
      (h_valuation_norm F v n τ Λ s z q y'' b b i hτ hm hW hmax hΛ aeval_homogeneous_scaling_span_integrality_transcendence).1
  have h_norm_bound_8 : IsNonarchimedean v → ∀ i, linf_norm_polynomial v (log_deriv_pairing s z y'' b₀ i) * Z ^ s.k ≤
      S * v (z b₀) ^ (s.W + s.k) := fun hna i =>
    left_cancellation_x (homogeneous_scaling_identity (linf_norm_polynomial v) (fun p hx => absolute_value_product_bounds.absolute_value_homog_degree_absolute_value_product_bounds_3 v hx p) i)
      ((h_valuation_norm F v n τ Λ s z q y'' b b i hτ hm hW hmax hΛ aeval_homogeneous_scaling_span_integrality_transcendence).2 hna)
  have h_large_prime : ∀ p, sum_natAbs_coeffs v (cross_difference_polynomial z y'' p) ≤ 2 * q * Z ^ 2 := fun p =>
    h_combined_conditions ▸ (h_theta_diff F v τ q z y'' b hmax v_y_le_v_z p).1
  have h_log_height_bound : IsNonarchimedean v → ∀ p, linf_norm_polynomial v (cross_difference_polynomial z y'' p) ≤ Z ^ 2 := fun hna p =>
    h_combined_conditions ▸ (h_theta_diff F v τ q z y'' b hmax v_y_le_v_z p).2 hna
  have add_monoid_hom_eq : ∀ k, (product_of_evaluations_sigma_ideal_homogeneous_decomposition (log_deriv_pairing s z y b₀) (cross_difference_polynomial z y) (if_then_pick k).1 (if_then_pick k).2).IsHomogeneous N :=
    fun k => determinant_homogeneous_degree_sigma_ideal_homogeneous_decomposition _ _ (h_homogeneous_in_ideal F τ Λ s z q y b₀) (h_intro_var_20 F τ q z y).1 _ _
  have he'' : (fun k => product_of_evaluations_sigma_ideal_homogeneous_decomposition (log_deriv_pairing s z y'' b₀) (cross_difference_polynomial z y'') (if_then_pick k).1 (if_then_pick k).2) =
      fun k => effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition.subst G.transpose
        (product_of_evaluations_sigma_ideal_homogeneous_decomposition (log_deriv_pairing s z y b₀) (cross_difference_polynomial z y) (if_then_pick k).1 (if_then_pick k).2) := by
    funext k
    rw [← determinant_commutes_with_subst]
    congr 1
    · funext x; exact h_extra_42 x
    · funext x; exact linear_indep x
  obtain ⟨hrank, hconj⟩ := h_param_3 F q N
  have hV : v (mv_polynomial_coefficient_matrix fun k => product_of_evaluations_sigma_ideal_homogeneous_decomposition (log_deriv_pairing s z y'' b₀) (cross_difference_polynomial z y'') (if_then_pick k).1 (if_then_pick k).2).det ^ q =
      v G.det ^ (N * R) * v Δ ^ q := by
    rw [he'', hconj _ _ add_monoid_hom_eq, map_mul, mul_pow, ← map_pow, h_intro_var_12 F q N G.transpose, hrank,
      Matrix.det_transpose, map_pow]
  have hcard : (Finset.univ : Finset (bounded_composition_main_development q N)).card = R := Finset.card_univ
  have hbound : ∀ (f : MvPolynomial (Fin q) F → ℝ) (weight_bound closed_ball_in_X : ℝ), (∀ p, 0 ≤ f p) →
      (∀ (β : Type) (t : Finset β) (g : β → MvPolynomial (Fin q) F), f (∏ i ∈ t, g i) ≤ ∏ i ∈ t, f (g i)) →
      v (mv_polynomial_coefficient_matrix fun k => product_of_evaluations_sigma_ideal_homogeneous_decomposition (log_deriv_pairing s z y'' b₀) (cross_difference_polynomial z y'') (if_then_pick k).1 (if_then_pick k).2).det ≤
        ∏ k, f (product_of_evaluations_sigma_ideal_homogeneous_decomposition (log_deriv_pairing s z y'' b₀) (cross_difference_polynomial z y'') (if_then_pick k).1 (if_then_pick k).2) →
      (∀ i, f (log_deriv_pairing s z y'' b₀ i) * Z ^ s.k ≤ weight_bound) → (∀ p, f (cross_difference_polynomial z y'' p) ≤ closed_ball_in_X) →
      v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤ (weight_bound ^ a * closed_ball_in_X ^ N₀) ^ (R * q) * M ^ (N * R) := by
    intro f weight_bound closed_ball_in_X rational_in_zmultiples_implies_zero hmul f_det_eq_proj_det hω hl
    have hfac := fun k => absolute_value_product_bounds.multivariate_product_bound f rational_in_zmultiples_implies_zero hmul (log_deriv_pairing s z y'' b₀) (cross_difference_polynomial z y'')
      (if_then_pick k).1 (if_then_pick k).2 (pow_nonneg h_z_nonneg s.k) hω hl
    have cubic_diophantine_bound_for_helper_fn := absolute_value_product_bounds.product_power_inequality_absolute_value_product_bounds Finset.univ _ (fun k => rational_in_zmultiples_implies_zero _)
      (pow_nonneg (pow_nonneg h_z_nonneg s.k) a) hfac
    rw [hcard] at cubic_diophantine_bound_for_helper_fn
    have hB : v (mv_polynomial_coefficient_matrix fun k => product_of_evaluations_sigma_ideal_homogeneous_decomposition (log_deriv_pairing s z y'' b₀) (cross_difference_polynomial z y'') (if_then_pick k).1 (if_then_pick k).2).det *
        Z ^ (s.k * a * R) ≤ (weight_bound ^ a * closed_ball_in_X ^ N₀) ^ R := by
      rw [pow_mul, pow_mul]
      exact (mul_le_mul_of_nonneg_right f_det_eq_proj_det (pow_nonneg (pow_nonneg (pow_nonneg h_z_nonneg _) _) _)).trans cubic_diophantine_bound_for_helper_fn
    rw [show q * a * R * s.k + N * R * (q + 1) = q * (s.k * a) * R + N * R * (q + 1) by ring]
    exact absolute_value_product_bounds.matrix_derivation_combination q (s.k * a) N R (v.nonneg _) (v.nonneg _) omega1_relation h_z_nonneg hV h_intro_2 hB
  have sum_abs_nonneg : ∀ p : MvPolynomial (Fin q) F, 0 ≤ sum_natAbs_coeffs v p := fun p =>
    Finset.sum_nonneg fun _ _ => v.nonneg _
  have sup_norm_nonneg : ∀ p : MvPolynomial (Fin q) F, 0 ≤ linf_norm_polynomial v p := fun p => Real.iSup_nonneg fun _ => v.nonneg _
  refine ⟨(hbound (sum_natAbs_coeffs v) _ _ sum_abs_nonneg (fun β t g => (h_param_8 F v (Fin q) β t g).1) (h_bound_49 F v q N _).1
      trace_decomp_witness h_large_prime).trans (le_of_eq ?_), fun hna => (hbound (linf_norm_polynomial v) _ _ sup_norm_nonneg
      (fun β t g => (h_param_8 F v (Fin q) β t g).2 hna) ((h_bound_49 F v q N _).2 hna) (h_norm_bound_8 hna) (h_log_height_bound hna)).trans
      (le_of_eq ?_)⟩
  · push_cast
    ring
  · ring

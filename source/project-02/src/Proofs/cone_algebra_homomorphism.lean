import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

noncomputable section

open Set Metric

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open adelic_structure
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation valuation_dominance_condition_main_multivariable_approximation)

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {R : Subalgebra k K}

private lemma val_agrees_with_phi_height_bound_roth_theorem_2 (φ : complex_points_of_subalgebra R) {s : K} (h : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ := by
  simp [complex_points_of_subalgebra.val, h]

private lemma valuation_val_mul (φ : complex_points_of_subalgebra R) {s t : K} (hs : s ∈ R) (ht : t ∈ R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 φ hs, val_agrees_with_phi_height_bound_roth_theorem_2 φ ht, val_agrees_with_phi_height_bound_roth_theorem_2 φ (mul_mem hs ht), ← map_mul]
  rfl

private lemma ring_hom_preserves_one_discriminant_height_main (φ : complex_points_of_subalgebra R) : φ.val (1 : K) = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 φ (one_mem R), ← map_one (show R →ₐ[k] ℂ from φ)]
  rfl

private lemma valuation_zero_at_zero_valuation_residue_field_approximation (φ : complex_points_of_subalgebra R) : φ.val (0 : K) = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 φ (zero_mem R), ← map_zero (show R →ₐ[k] ℂ from φ)]
  rfl

private lemma ring_hom_preserves_pow_discriminant_height_main (φ : complex_points_of_subalgebra R) {s : K} (hs : s ∈ R) (e : ℕ) : φ.val (s ^ e) = φ.val s ^ e := by
  induction e with
  | zero => simp [ring_hom_preserves_one_discriminant_height_main]
  | succ e ih => rw [pow_succ, valuation_val_mul φ (pow_mem hs e) hs, ih, pow_succ]

private lemma val_preserves_finite_product (φ : complex_points_of_subalgebra R) {ι : Type} (t : Finset ι) (f : ι → K) (h : ∀ i, f i ∈ R) :
    φ.val (∏ i ∈ t, f i) = ∏ i ∈ t, φ.val (f i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp [ring_hom_preserves_one_discriminant_height_main]
  · intro j t hj ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, valuation_val_mul φ (h j) (prod_mem fun i _ => h i), ih]

private lemma cone_map_inv_mul (φ : complex_points_of_subalgebra R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) :
    φ.val s * φ.val s⁻¹ = 1 := by
  rw [← valuation_val_mul φ hs hs', mul_inv_cancel₀ h0, ring_hom_preserves_one_discriminant_height_main]

private lemma ring_hom_invertible_nonzero (φ : complex_points_of_subalgebra R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 :=
  left_ne_zero_of_mul_eq_one (cone_map_inv_mul φ hs hs' h0)

private lemma val_inverse (φ : complex_points_of_subalgebra R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) : φ.val s⁻¹ = (φ.val s)⁻¹ := by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [valuation_zero_at_zero_valuation_residue_field_approximation]
  · exact (inv_eq_of_mul_eq_one_right (cone_map_inv_mul φ hs hs' h0)).symm

private lemma evaluation_map_continuous_on_complex_points (s : K) : Continuous fun φ : complex_points_of_subalgebra R => φ.val s :=
  show Continuous ((fun f : K → ℂ => f s) ∘ fun φ : complex_points_of_subalgebra R => fun s => φ.val s) from
    (continuous_apply s).comp continuous_induced_dom

private lemma cone_squared_norm_nonnegativity {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma cone_norm_continuous {ι : Type} [Fintype ι] (w : ι → K) :
    Continuous fun φ : complex_points_of_subalgebra R => squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag w) :=
  continuous_finsetSum _ fun i _ => ((evaluation_map_continuous_on_complex_points (w i)).norm.pow 2)

private lemma cone_complex_point_norm_positivity (φ : complex_points_of_subalgebra R) {ι : Type} [Fintype ι] {w : ι → K}
    (hw : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag w) := by
  obtain ⟨j, h1, h2, h3⟩ := hw
  have hj : 0 < ‖φ.val (w j)‖ ^ 2 := pow_pos (norm_pos_iff.2 (ring_hom_invertible_nonzero φ h1 h2 h3)) 2
  exact hj.trans_le (Finset.single_le_sum (f := fun i => ‖φ.val (w i)‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j))

private lemma cone_log_norm_continuous {ι : Type} [Fintype ι] {w : ι → K}
    (hw : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) : Continuous fun φ : complex_points_of_subalgebra R => Real.log (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag w)) :=
  (cone_norm_continuous w).log fun φ => (cone_complex_point_norm_positivity φ hw).ne'

private lemma cone_log_norm_integrability {n : ℕ} {U : structure_with_polynomial_data (complex_points_of_subalgebra R) n} (infimum_related_value : ∀ s ∈ R, U.polynomial_growth_holomorphic (complex_points_of_subalgebra.val s)) {r : ℕ}
    {w : Fin r → K} (hw : ∀ j, w j ∈ R) (h : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) :
    U.admissible_data_condition_linear_recurrence_and_polynomial_bounds fun φ => Real.log (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag w)) :=
  ⟨r, fun j => complex_points_of_subalgebra.val (w j), fun j => infimum_related_value _ (hw j), fun x _ => ⟨cone_complex_point_norm_positivity x h, rfl⟩⟩

omit [Algebra k ℂ] in
private lemma cone_finset_prod_inv_mem {ι : Type} (t : Finset ι) (f : ι → K) (h : ∀ i, (f i)⁻¹ ∈ R) :
    (∏ i ∈ t, f i)⁻¹ ∈ R := by
  rw [← Finset.prod_inv_distrib]
  exact prod_mem fun i _ => h i

section Disc
variable {X : Type} {n : ℕ}

private lemma cone_log_ratio_bounded_substitution {T : local_data_structure_discriminant_height_main X n} {φ : X → ℝ} {l l' : lifting_data_valuation_ring_axioms n → ℂ} (h : T.filtration_isomorphic φ l)
    (h' : ∃ C, ∀ ζ ∈ T.image_subring, l' ζ ≠ 0 ∧ |Real.log (‖l ζ‖ ^ 2) - Real.log (‖l' ζ‖ ^ 2)| ≤ C) : T.filtration_isomorphic φ l' := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', fun ζ hζ => ⟨(hC' ζ hζ).1, ?_⟩⟩
  have h1 := (hC ζ hζ).2
  have h2 := (hC' ζ hζ).2
  calc |φ (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2)|
      = |(φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)) + (Real.log (‖l ζ‖ ^ 2) - Real.log (‖l' ζ‖ ^ 2))| := by
        congr 1; ring
    _ ≤ C + C' := (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma cone_eq_on_substitution {T : local_data_structure_discriminant_height_main X n} {φ : X → ℝ} {l l' : lifting_data_valuation_ring_axioms n → ℂ} (h : T.filtration_isomorphic φ l)
    (h' : EqOn l l' T.image_subring) : T.filtration_isomorphic φ l' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun ζ hζ => by rw [← h' hζ]; exact hC ζ hζ⟩

private lemma le_smul_mono [TopologicalSpace X] {U : structure_with_polynomial_data X n} {f g : X → ℝ} (h : U.Le f g) {t : ℝ} (ht : 0 ≤ t) :
    U.Le (t • f) (t • g) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨t * C, fun x hx => by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hC x hx]⟩

end Disc

section Atlas
variable {n d : ℕ} {y : Fin d → K} (A : extended_polynomial_valuation_conditions k y n)

omit [Algebra k ℂ] in
private lemma z_mem_ring (b : Fin A.N) (i : Fin n) : A.z b i ∈ A.ring b := ((A.local_deriv_bound b).2.mem i).1

omit [Algebra k ℂ] in
private lemma cone_z_nonzero (b : Fin A.N) (i : Fin n) : A.z b i ≠ 0 := ((A.local_deriv_bound b).2.mem i).2

omit [Algebra k ℂ] in
private lemma ring_b_le_R (hA : A.tendsto_cubic_bound R) (b : Fin A.N) : A.ring b ≤ R := by
  show Algebra.adjoin k _ ≤ R
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe, div_eq_mul_inv]
  exact mul_mem (hA.1 i) (hA.2.2 b).1

omit [Algebra k ℂ] in
private lemma cone_z_mem_R (hA : A.tendsto_cubic_bound R) (b : Fin A.N) (i : Fin n) : A.z b i ∈ R := ring_b_le_R A hA b (z_mem_ring A b i)

omit [Algebra k ℂ] in
private lemma cone_z_inv_mem_R (hA : A.tendsto_cubic_bound R) (b : Fin A.N) (i : Fin n) : (A.z b i)⁻¹ ∈ R := (hA.2.2 b).2.2.2 i

variable {U : structure_with_polynomial_data (complex_points_of_subalgebra R) n} {b : Fin A.N} {T : local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n}

private lemma cone_val_z_eq_coord (hT : A.local_chart_compatibility b T) (h_main_implication_4 : T.is_valid_path U) {ζ : lifting_data_valuation_ring_axioms n} (hζ : ζ ∈ T.image_subring) (i : Fin n) :
    (T.ι ζ).val (A.z b i) = ζ i := by
  have h1 := h_main_implication_4.2.2.2.2 ζ hζ
  have h2 := (hT.1 _ h1.1).1
  rw [h1.2] at h2
  exact (congrFun h2 i).symm

private lemma cone_val_monomial_eq (hA : A.tendsto_cubic_bound R) (hT : A.local_chart_compatibility b T) (h_main_implication_4 : T.is_valid_path U) {ζ : lifting_data_valuation_ring_axioms n} (hζ : ζ ∈ T.image_subring)
    (e : Fin n → ℕ) : (T.ι ζ).val (grid_point e (A.z b)) = grid_point e ζ := by
  unfold grid_point
  rw [val_preserves_finite_product _ _ _ (cone_z_mem_R A hA b)]
  exact Finset.prod_congr rfl fun i _ => cone_val_z_eq_coord A hT h_main_implication_4 hζ i

private lemma cone_val_prod_pow_eq (hA : A.tendsto_cubic_bound R) (hT : A.local_chart_compatibility b T) (h_main_implication_4 : T.is_valid_path U) {ζ : lifting_data_valuation_ring_axioms n} (hζ : ζ ∈ T.image_subring)
    (e : Fin n → ℕ) : (T.ι ζ).val (∏ i, A.z b i ^ e i) = ∏ i, ζ i ^ e i := by
  rw [val_preserves_finite_product _ _ _ fun i => pow_mem (cone_z_mem_R A hA b i) _]
  exact Finset.prod_congr rfl fun i _ => by rw [ring_hom_preserves_pow_discriminant_height_main _ (cone_z_mem_R A hA b i), cone_val_z_eq_coord A hT h_main_implication_4 hζ i]

private lemma cone_unit_inverse_log_bound (hT : A.local_chart_compatibility b T) {u u' : K} (hu : u ∈ A.ring b) (hu' : u' ∈ A.ring b)
    (h : u * u' = 1) : ∃ C, ∀ ζ ∈ T.image_subring, (T.ι ζ).val u' ≠ 0 ∧ |Real.log (‖(T.ι ζ).val u'‖ ^ 2)| ≤ C := by
  obtain ⟨Φ, hΦ, -, hι⟩ := hT.2
  have hK : IsCompact (closedBall T.c (2 * T.r)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((evaluation_map_continuous_on_complex_points u').comp_continuousOn hΦ)
  obtain ⟨M', hM'⟩ := hK.exists_bound_of_continuousOn ((evaluation_map_continuous_on_complex_points u).comp_continuousOn hΦ)
  refine ⟨2 * (|Real.log M| + |Real.log M'|), fun ζ hζ => ?_⟩
  have hb : ζ ∈ closedBall T.c (2 * T.r) := ball_subset_closedBall hζ.1
  have H_product_rule : (Φ ζ).val u * (Φ ζ).val u' = 1 := by
    rw [← valuation_val_mul (Φ ζ) hu hu', h, ring_hom_preserves_one_discriminant_height_main]
  rw [hι ζ hζ u' hu']
  have hx : (Φ ζ).val u' ≠ 0 := right_ne_zero_of_mul_eq_one H_product_rule
  have hy : (Φ ζ).val u ≠ 0 := left_ne_zero_of_mul_eq_one H_product_rule
  refine ⟨hx, ?_⟩
  have h_extra_71 : ‖(Φ ζ).val u'‖ ≤ M := hM ζ hb
  have is_step_fn : ‖(Φ ζ).val u‖ ≤ M' := hM' ζ hb
  have hxy : ‖(Φ ζ).val u‖ * ‖(Φ ζ).val u'‖ = 1 := by rw [← norm_mul, H_product_rule, norm_one]
  have hx0 : 0 < ‖(Φ ζ).val u'‖ := norm_pos_iff.2 hx
  have hy0 : 0 < ‖(Φ ζ).val u‖ := norm_pos_iff.2 hy
  have h1 : Real.log ‖(Φ ζ).val u'‖ ≤ |Real.log M| := (Real.log_le_log hx0 h_extra_71).trans (le_abs_self _)
  have hs : Real.log ‖(Φ ζ).val u‖ + Real.log ‖(Φ ζ).val u'‖ = 0 := by
    rw [← Real.log_mul hy0.ne' hx0.ne', hxy, Real.log_one]
  have h2 : Real.log ‖(Φ ζ).val u‖ ≤ |Real.log M'| := (Real.log_le_log hy0 is_step_fn).trans (le_abs_self _)
  rw [Real.log_pow, abs_le]
  push_cast
  constructor <;> linarith [abs_nonneg (Real.log M), abs_nonneg (Real.log M')]

end Atlas


theorem cone_main_combined_theorem : cone_combined_condition_1 := by
  intro G bounded_complexity_polynomial_closure h_le_mul k K _ _ _ _ n c P A a l R U h_good_regime h_triangle_ineq nonvanishing_log_representation hlead h_witt hR finrank_eq_3 hm
  have hy : Function.Injective (![0, 1] : Fin (0 + 2) → K) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨N, b, T, hcov, hdisc⟩ := G.weighted_tree_extension k K n 0 c ![0, 1] A R U hy rfl (by simp) h_triangle_ineq h_witt finrank_eq_3
  obtain ⟨h_trans_basis, witness_second_sep⟩ := G.chart_compatibility_with_indexed_data_2 k K n 0 c ![0, 1] A R U hy rfl (by simp) h_triangle_ineq h_witt finrank_eq_3
  have hat := witness_second_sep N b T hcov hdisc
  obtain ⟨h_bound_115, diagonal_neg_x⟩ := h_le_mul k K n c A R U h_triangle_ineq h_witt finrank_eq_3
  have hw : ∀ i j, P.w i j ∈ R := fun i j => (hR i j).1
  have hwi : ∀ i j, (P.w i j)⁻¹ ∈ R := fun i j => (hR i j).2
  obtain ⟨b₀, -⟩ := h_triangle_ineq.1 ⊤ fun _ => ValuationSubring.mem_top _
  have kernel_nonzero : ∀ i, ∃ j, P.w i j ∈ R ∧ (P.w i j)⁻¹ ∈ R ∧ P.w i j ≠ 0 :=
    fun i => ⟨l b₀ i, hw _ _, hwi _ _, ((h_good_regime b₀).1 i).1⟩
  have h_generic : ∀ i, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (P.image_of_e_as_finset i) := fun i => cone_log_norm_integrability finrank_eq_3.weakly_differentiable_of_norm_bounded (hw i) (kernel_nonzero i)
  have hcons : ∀ j, (Fin.cons 1 (P.w 4) : Fin (P.len + 1) → K) j ∈ R := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simpa using hw 4 j
  have h_sigma_tendsto_2 : (P.sigma_tendsto_at_top : complex_points_of_subalgebra R → ℝ) =
      fun φ => Real.log (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (Fin.cons 1 (P.w 4) : Fin (P.len + 1) → K))) := by
    funext φ
    simp only [cone_data_cone_fundamental_theory.sigma_tendsto_at_top, squared_norm_sum_main_multivariable_approximation, complex_points_of_subalgebra.evaluate_tag, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ring_hom_preserves_one_discriminant_height_main, norm_one,
      one_pow]
  have admissible_linear_rec_2 : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds P.sigma_tendsto_at_top := by
    rw [h_sigma_tendsto_2]
    exact cone_log_norm_integrability finrank_eq_3.weakly_differentiable_of_norm_bounded hcons ⟨0, by simp, by simp, by simp⟩
  set ω : Fin A.N → K := fun b => P.w 0 (l b 0) / P.w 1 (l b 1) with hω
  have h_tau_7 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R := fun b =>
    ⟨by simpa only [hω, div_eq_mul_inv] using mul_mem (hw 0 (l b 0)) (hwi 1 (l b 1)),
      by
        show (P.w 0 (l b 0) / P.w 1 (l b 1))⁻¹ ∈ R
        rw [inv_div, div_eq_mul_inv]
        exact mul_mem (hw 1 (l b 1)) (hwi 0 (l b 0))⟩
  have h_weight_ratio_units : ∀ b, Cone.cone_weight_ratio A a b ∈ R ∧ (Cone.cone_weight_ratio A a b)⁻¹ ∈ R := fun b => by
    have frame_derivative_formula := (h_witt.2.2 b).2.1
    have tendsto_v := (h_witt.2.2 b).2.2.1
    have hwl : grid_point (a b) (A.z b) ∈ R := by
      unfold grid_point
      exact prod_mem fun i _ => cone_z_mem_R A h_witt b i
    have grid_point_inverse_mem : (grid_point (a b) (A.z b))⁻¹ ∈ R := by
      unfold grid_point
      exact cone_finset_prod_inv_mem _ _ fun i => cone_z_inv_mem_R A h_witt b i
    simp only [Cone.cone_weight_ratio, div_eq_mul_inv, mul_inv, inv_inv]
    exact ⟨mul_mem frame_derivative_formula grid_point_inverse_mem, mul_mem tendsto_v hwl⟩
  obtain ⟨h_first_4, convolution_form_tail⟩ := h_bound_115 ω hlead h_tau_7
  obtain ⟨h_obtained_component_3, h_nonvanishing_11⟩ := h_bound_115 _ nonvanishing_log_representation h_weight_ratio_units
  have h_main_implication_4 : ∀ γ, (T γ).is_valid_path U := hcov.1
  have hdiff : ∀ γ, ∀ s ∈ R, DifferentiableOn ℂ (complex_points_of_subalgebra.val s ∘ (T γ).ι) (T γ).image_subring :=
    fun γ => (diagonal_neg_x (b γ) (T γ) (hdisc γ) (h_main_implication_4 γ)).1
  have weighted_monomial_function : ∀ γ (i : Fin 5), (T γ).filtration_isomorphic (P.image_of_e_as_finset i) (complex_points_of_subalgebra.val (P.w i (l (b γ) i)) ∘ (T γ).ι) := fun γ i =>
    (diagonal_neg_x (b γ) (T γ) (hdisc γ) (h_main_implication_4 γ)).2 _ (P.w i) _ ((h_good_regime (b γ)).1 i).1 (hw _ _) (hwi _ _)
      ((h_good_regime (b γ)).1 i).2
      ⟨l (b γ) i, by rw [div_self ((h_good_regime (b γ)).1 i).1]; exact one_mem _, ((h_good_regime (b γ)).1 i).1⟩
  have eventually_eq_at_zero : ∀ γ, (T γ).filtration_isomorphic (P.image_of_e_as_finset 0 - P.image_of_e_as_finset 1) (complex_points_of_subalgebra.val (ω (b γ)) ∘ (T γ).ι) := fun γ => by
    have height_zero_one_bound := (bounded_complexity_polynomial_closure n (complex_points_of_subalgebra R) U (P.image_of_e_as_finset 0) (P.image_of_e_as_finset 1)).1 (T γ) _ _ (-1) (weighted_monomial_function γ 0) (weighted_monomial_function γ 1)
    have he : (P.image_of_e_as_finset 0 - P.image_of_e_as_finset 1 : complex_points_of_subalgebra R → ℝ) = P.image_of_e_as_finset 0 + ((-1 : ℤ) : ℝ) • P.image_of_e_as_finset 1 := by
      funext φ
      simp [sub_eq_add_neg]
    rw [he]
    refine cone_eq_on_substitution height_zero_one_bound fun ζ _ => ?_
    simp only [Function.comp_apply, zpow_neg_one, hω]
    rw [div_eq_mul_inv, valuation_val_mul _ (hw _ _) (hwi _ _), val_inverse _ (hw _ _) (hwi _ _)]
  have hκ : ∀ γ, (T γ).filtration_isomorphic (nonempty_gluing_data A U c (Cone.cone_weight_ratio A a))
      fun ζ => (T γ).J ((T γ).ι ζ) / grid_point (a (b γ)) ζ := fun γ => by
    refine cone_eq_on_substitution (h_nonvanishing_11 (b γ) (T γ) (hdisc γ) (h_main_implication_4 γ)) fun ζ hζ => ?_
    have threshold_bound_2 := (h_main_implication_4 γ).2.2.2.2 ζ hζ
    have frame_derivative_formula := (h_witt.2.2 (b γ)).2.1
    have hwl : grid_point (a (b γ)) (A.z (b γ)) ∈ R := by
      unfold grid_point
      exact prod_mem fun i _ => cone_z_mem_R A h_witt (b γ) i
    have grid_point_inverse_mem : (grid_point (a (b γ)) (A.z (b γ)))⁻¹ ∈ R := by
      unfold grid_point
      exact cone_finset_prod_inv_mem _ _ fun i => cone_z_inv_mem_R A h_witt (b γ) i
    simp only [Function.comp_apply, Cone.cone_weight_ratio]
    rw [((hdisc γ).1 _ threshold_bound_2.1).2, div_eq_mul_inv, valuation_val_mul _ frame_derivative_formula grid_point_inverse_mem, val_inverse _ hwl grid_point_inverse_mem,
      cone_val_monomial_eq A h_witt (hdisc γ) (h_main_implication_4 γ) hζ, div_eq_mul_inv]
  have hθ : ∀ γ, (T γ).filtration_isomorphic P.θ fun ζ => (∏ i, ζ i ^ a (b γ) i)⁻¹ := fun γ => by
    have F := h_good_regime (b γ)
    have h23 := (bounded_complexity_polynomial_closure n (complex_points_of_subalgebra R) U (P.image_of_e_as_finset 2) (P.image_of_e_as_finset 3)).1 (T γ) _ _ (-1) (weighted_monomial_function γ 2) (weighted_monomial_function γ 3)
    have he : (P.θ : complex_points_of_subalgebra R → ℝ) = P.image_of_e_as_finset 2 + ((-1 : ℤ) : ℝ) • P.image_of_e_as_finset 3 := by
      funext φ
      simp [cone_data_cone_fundamental_theory.θ, sub_eq_add_neg]
    rw [he]
    refine cone_log_ratio_bounded_substitution h23 ?_
    have hx2 := (F.1 2).1
    have hx3 := (F.1 3).1
    have hp0 : ∏ i, A.z (b γ) i ^ a (b γ) i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (cone_z_nonzero A (b γ) i)
    have zero_character_bounded_denominator : P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2) ≠ 0 := div_ne_zero hx3 hx2
    obtain ⟨C, hC⟩ := cone_unit_inverse_log_bound A (hdisc γ) F.2.2.1 F.2.2.2 (by
      rw [div_mul_div_comm, mul_comm (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2)), div_self (mul_ne_zero hp0 zero_character_bounded_denominator)])
    refine ⟨C, fun ζ hζ => ?_⟩
    obtain ⟨hne', h_ne_bound⟩ := hC ζ hζ
    have h_has_fderiv_2 : ∏ i, A.z (b γ) i ^ a (b γ) i ∈ R := prod_mem fun i _ => pow_mem (cone_z_mem_R A h_witt (b γ) i) _
    have hmono := cone_val_prod_pow_eq A h_witt (hdisc γ) (h_main_implication_4 γ) hζ (a (b γ))
    have hpz : ∏ i, ζ i ^ a (b γ) i ≠ 0 := by
      rw [← hmono]
      refine ring_hom_invertible_nonzero _ h_has_fderiv_2 ?_ hp0
      rw [← Finset.prod_inv_distrib]
      exact prod_mem fun i _ => by rw [← inv_pow]; exact pow_mem (cone_z_inv_mem_R A h_witt (b γ) i) _
    have complex_sign_to_zmod2 : ((T γ).ι ζ).val ((∏ i, A.z (b γ) i ^ a (b γ) i) /
        (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2))) = (∏ i, ζ i ^ a (b γ) i) *
          (((T γ).ι ζ).val (P.w 2 (l (b γ) 2)) * (((T γ).ι ζ).val (P.w 3 (l (b γ) 3)))⁻¹) := by
      rw [div_eq_mul_inv, inv_div, div_eq_mul_inv, valuation_val_mul _ h_has_fderiv_2 (mul_mem (hw _ _) (hwi _ _)),
        valuation_val_mul _ (hw _ _) (hwi _ _), val_inverse _ (hw _ _) (hwi _ _), hmono]
    have hl : (complex_points_of_subalgebra.val (P.w 2 (l (b γ) 2)) ∘ (T γ).ι) ζ * (complex_points_of_subalgebra.val (P.w 3 (l (b γ) 3)) ∘ (T γ).ι) ζ ^ (-1 : ℤ) =
        ((T γ).ι ζ).val ((∏ i, A.z (b γ) i ^ a (b γ) i) / (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2))) *
          (∏ i, ζ i ^ a (b γ) i)⁻¹ := by
      rw [complex_sign_to_zmod2, zpow_neg_one]
      simp only [Function.comp_apply]
      field_simp
    refine ⟨inv_ne_zero hpz, ?_⟩
    rw [hl, norm_mul, mul_pow, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hne'))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero hpz))), add_sub_cancel_right]
    exact h_ne_bound
  have hα : Continuous U.α := by
    have he : (U.α : complex_points_of_subalgebra R → ℝ) = fun φ => Real.log (1 + squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag A.next_w)) := by
      funext φ
      simp only [structure_with_polynomial_data.α, finrank_eq_3.proj]
    rw [he]
    exact (continuous_const.add (cone_norm_continuous _)).log fun φ =>
      (add_pos_of_pos_of_nonneg one_pos (cone_squared_norm_nonnegativity _)).ne'
  have h_last_23 : Continuous (nonempty_gluing_data A U c ω) := by
    have hs : ∃ β, A.σ β ^ c * ω β ∈ R ∧ (A.σ β ^ c * ω β)⁻¹ ∈ R ∧ A.σ β ^ c * ω β ≠ 0 :=
      ⟨b₀, mul_mem (pow_mem (h_witt.1 _) c) (h_tau_7 b₀).1,
        by rw [mul_inv, ← inv_pow]; exact mul_mem (pow_mem (h_witt.2.2 b₀).1 c) (h_tau_7 b₀).2,
        mul_ne_zero (pow_ne_zero _ (A.ne b₀)) (hlead b₀).1⟩
    exact (cone_log_norm_continuous hs).sub (continuous_const.mul hα)
  have h_forall_l_w : Continuous (P.image_of_e_as_finset 0 - P.image_of_e_as_finset 1 : complex_points_of_subalgebra R → ℝ) :=
    (cone_log_norm_continuous (kernel_nonzero 0)).sub (cone_log_norm_continuous (kernel_nonzero 1))
  have padic_val_bound : U.Le (nonempty_gluing_data A U c ω) (P.image_of_e_as_finset 0 - P.image_of_e_as_finset 1) :=
    (bounded_complexity_polynomial_closure n (complex_points_of_subalgebra R) U _ _).2.2.1 N T finrank_eq_3.prime_homogeneous_ideal_from_evaluation hcov h_last_23.continuousOn h_forall_l_w.continuousOn
      fun γ => ⟨_, convolution_form_tail (b γ) (T γ) (hdisc γ) (h_main_implication_4 γ), eventually_eq_at_zero γ⟩
  have h_card_sum_2 : U.Le (P.image_of_e_as_finset 0 - P.image_of_e_as_finset 1) (nonempty_gluing_data A U c ω) :=
    (bounded_complexity_polynomial_closure n (complex_points_of_subalgebra R) U _ _).2.2.1 N T finrank_eq_3.prime_homogeneous_ideal_from_evaluation hcov h_forall_l_w.continuousOn h_last_23.continuousOn
      fun γ => ⟨_, eventually_eq_at_zero γ, convolution_form_tail (b γ) (T γ) (hdisc γ) (h_main_implication_4 γ)⟩
  have h_epsilon_bound_4 : (P.m : ℝ) • ((P.m : ℝ)⁻¹ • nonempty_gluing_data A U c ω) = nonempty_gluing_data A U c ω := by
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]
  have hdom : ∀ j, valuation_dominance_condition_main_multivariable_approximation k (P.w 2) (P.w 3 j) := fun j O hO => by
    obtain ⟨β, hβ⟩ := h_triangle_ineq.1 O hO
    have F := h_good_regime β
    have hx2 := (F.1 2).1
    have hx3 := (F.1 3).1
    have hp : ∏ i, A.z β i ^ a β i ∈ A.ring β := prod_mem fun i _ => pow_mem (z_mem_ring A β i) _
    have hp0 : ∏ i, A.z β i ^ a β i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (cone_z_nonzero A β i)
    have hq : P.w 3 (l β 3) / P.w 2 (l β 2) ∈ A.ring β := by
      have h := mul_mem F.2.2.1 hp
      rwa [div_mul_cancel₀ _ hp0] at h
    have hj : P.w 3 j / P.w 2 (l β 2) ∈ O := by
      apply hβ
      have h := mul_mem ((F.1 3).2 j) hq
      have he : P.w 3 j / P.w 3 (l β 3) * (P.w 3 (l β 3) / P.w 2 (l β 2)) = P.w 3 j / P.w 2 (l β 2) := by
        field_simp
      rwa [he] at h
    refine ⟨l β 2, ?_⟩
    calc O.valuation (P.w 3 j) = O.valuation (P.w 3 j / P.w 2 (l β 2)) * O.valuation (P.w 2 (l β 2)) := by
          rw [← map_mul, div_mul_cancel₀ _ hx2]
      _ ≤ 1 * O.valuation (P.w 2 (l β 2)) := mul_le_mul_left ((O.valuation_le_one_iff _).2 hj) _
      _ = O.valuation (P.w 2 (l β 2)) := one_mul _
  have h_siegel_exists : U.Le 0 P.θ := by
    choose B hB using fun j => finrank_eq_3.height_one_set (Fin P.len) (P.w 2) (P.w 3 j) (hw 2) (hw 3 j) (hdom j)
    refine ⟨|Real.log (∑ j, B j)|, fun φ _ => ?_⟩
    have h2 := cone_complex_point_norm_positivity φ (kernel_nonzero 2)
    have h3 := cone_complex_point_norm_positivity φ (kernel_nonzero 3)
    have hle : squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 3)) ≤ (∑ j, B j) * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 2)) :=
      calc squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 3)) = ∑ j, ‖φ.val (P.w 3 j)‖ ^ 2 := rfl
        _ ≤ ∑ j, B j * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 2)) := Finset.sum_le_sum fun j _ => hB j φ
        _ = (∑ j, B j) * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 2)) := (Finset.sum_mul _ _ _).symm
    have hS : 0 < ∑ j, B j := by
      by_contra hS
      nlinarith [not_lt.1 hS]
    have nonvanishing_log_representation : Real.log (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 3))) ≤ Real.log (∑ j, B j) + Real.log (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 2))) := by
      rw [← Real.log_mul hS.ne' h2.ne']
      exact Real.log_le_log h3 hle
    simp only [Pi.zero_apply, cone_data_cone_fundamental_theory.θ, Pi.sub_apply, cone_data_cone_fundamental_theory.image_of_e_as_finset]
    linarith [le_abs_self (Real.log (∑ j, B j))]
  have h_is_trivial : ∀ γ, (T γ).has_log_norm_bound P.sigma_tendsto_at_top := fun γ => by
    rw [h_sigma_tendsto_2]
    have hx := (h_good_regime (b γ)).1 4
    have hd := (diagonal_neg_x (b γ) (T γ) (hdisc γ) (h_main_implication_4 γ)).2 (P.len + 1) (Fin.cons 1 (P.w 4))
    rcases (h_good_regime (b γ)).2.1 with h | h
    · refine ⟨_, hdiff γ 1 (one_mem R), hd 1 one_ne_zero (one_mem R) (by simp) ?_ ⟨0, by simp, by simp⟩⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp only [Fin.cons_succ, div_one]
        have h' := mul_mem (hx.2 j) h
        rwa [div_mul_cancel₀ _ hx.1] at h'
    · refine ⟨_, hdiff γ _ (hw 4 (l (b γ) 4)), hd _ hx.1 (hw _ _) (hwi _ _) ?_
        ⟨(l (b γ) 4).succ, by simp [div_self hx.1], by simpa using hx.1⟩⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa [one_div] using h
      · simpa using hx.2 j
  refine ⟨h_generic, admissible_linear_rec_2, N, b, T, A.masked_perturbed_ratio_flat_main_constructions U c, (P.m : ℝ)⁻¹ • nonempty_gluing_data A U c ω, fun γ => complex_points_of_subalgebra.val (A.σ (b γ)),
    A.a ∘ b, h_trans_basis, hat, le_smul_mono padic_val_bound (by positivity), le_smul_mono h_card_sum_2 (by positivity), h_siegel_exists, by rw [h_epsilon_bound_4]; exact h_first_4,
    h_obtained_component_3, fun γ => ⟨hθ γ, hκ γ, ⟨_, hdiff γ _ (h_witt.1 _), hat.local_equation_def γ⟩, ?_,
      ⟨_, hdiff γ _ (h_weight_ratio_units _).1, h_nonvanishing_11 (b γ) (T γ) (hdisc γ) (h_main_implication_4 γ)⟩, h_is_trivial γ,
      fun i => ⟨_, hdiff γ _ (hw _ _), weighted_monomial_function γ i⟩⟩⟩
  rw [h_epsilon_bound_4]
  exact ⟨_, hdiff γ _ (h_tau_7 _).1, convolution_form_tail (b γ) (T γ) (hdisc γ) (h_main_implication_4 γ)⟩

end bounded_height_framework.height_bound_conjectures_2.Cone

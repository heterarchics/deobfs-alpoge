module
public import Proofs.alg_indep_conditions

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.adelic_transcendence_setup

section Value
variable {G : ℕ → ℕ} {g₁ : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} (z : valuation_data_diophantine_approximation_framework_2 K F)

private theorem val_agrees_with_phi_valuation_approximation_bounds_3 {c : K} (h : c ∈ z.A) : z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem val_one_eq_one_valuation_approximation_bounds_3 : z.val 1 = 1 := by rw [val_agrees_with_phi_valuation_approximation_bounds_3 z (one_mem _)]; exact map_one z.φ

private theorem val_zero_eq_zero_valuation_approximation_bounds_3_2 : z.val 0 = 0 := by rw [val_agrees_with_phi_valuation_approximation_bounds_3 z (zero_mem _)]; exact map_zero z.φ

private theorem val_mul_valuation_approximation_bounds_3_2 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  rw [val_agrees_with_phi_valuation_approximation_bounds_3 z ha, val_agrees_with_phi_valuation_approximation_bounds_3 z hc, val_agrees_with_phi_valuation_approximation_bounds_3 z (mul_mem ha hc), ← map_mul]; rfl

private theorem val_inv_valuation_approximation_bounds_3 {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← val_mul_valuation_approximation_bounds_3_2 z ha ha', mul_inv_cancel₀ h0, val_one_eq_one_valuation_approximation_bounds_3]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

private theorem val_aeval_commutes_valuation_approximation_bounds_3 {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let xi_in_closure : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval xi_in_closure p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval xi_in_closure p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval xi_in_closure p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ xi_in_closure) = fun i => z.val (ξ i) := funext fun i => (val_agrees_with_phi_valuation_approximation_bounds_3 z (hξ i)).symm
  rw [val_agrees_with_phi_valuation_approximation_bounds_3 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

theorem coeff_in_valuation_ring_valuation_approximation_bounds_3 (hG : good_function_structure_probabilistic_independence_bounds G) (hz : exponent_bound_membership (G g₁) y z) {c : K} (hc : bounded_dependence_with_constant g₁ y c) :
    c ∈ z.A := by
  have hg : g₁ ≤ G g₁ := by
    have h1 : g₁ < (g₁ + 2) ^ (g₁ + 2) :=
      lt_of_lt_of_le (by omega : g₁ < g₁ + 2) (Nat.le_self_pow (by omega) _)
    exact (h1.trans_le (hG.2 g₁)).le
  obtain ⟨H, hH, ⟨hd, hs⟩, boolean_component_weight⟩ := hc
  exact hz c ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, boolean_component_weight⟩

theorem val_mul_of_coefficients (hG : good_function_structure_probabilistic_independence_bounds G) (hz : exponent_bound_membership (G g₁) y z) {a c : K}
    (ha : bounded_dependence_with_constant g₁ y a) (hc : bounded_dependence_with_constant g₁ y c) : z.val (a * c) = z.val a * z.val c :=
  val_mul_valuation_approximation_bounds_3_2 z (coeff_in_valuation_ring_valuation_approximation_bounds_3 z hG hz ha) (coeff_in_valuation_ring_valuation_approximation_bounds_3 z hG hz hc)

theorem val_inv_of_coefficients (hG : good_function_structure_probabilistic_independence_bounds G) (hz : exponent_bound_membership (G g₁) y z) {c : K}
    (hc : bounded_dependence_with_constant g₁ y c) (hci : bounded_dependence_with_constant g₁ y c⁻¹) (h0 : c ≠ 0) :
    z.val c⁻¹ = (z.val c)⁻¹ ∧ z.val c ≠ 0 :=
  val_inv_valuation_approximation_bounds_3 z (coeff_in_valuation_ring_valuation_approximation_bounds_3 z hG hz hc) (coeff_in_valuation_ring_valuation_approximation_bounds_3 z hG hz hci) h0

end Value

section valuation_transfer_main
variable {F : Type} [Field F] [NumberField F]

private theorem finite_place_nat_le_one_valuation_approximation_bounds_3 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  have h : ((n : 𝓞 F) : F) = n := by simp
  rw [← h, ← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one F w.maximalIdeal _

omit [NumberField F] in
private theorem infinite_place_nat_eq_self_valuation_approximation_bounds_3 (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

theorem finite_place_unit_ball_eq_one (w : FinitePlace F) (S : ℝ) : defect_quantity w.1 S = 1 := by
  have h : IsNonarchimedean (w.1 : F → ℝ) := fun a b => FinitePlace.add_le w a b
  simp only [defect_quantity, h, ite_true]

omit [NumberField F] in
theorem infinite_place_norm_eq_id (w : InfinitePlace F) (S : ℝ) : defect_quantity w.1 S = S := by
  suffices hn : ¬ IsNonarchimedean (w.1 : F → ℝ) by simp only [defect_quantity, hn, ite_false]
  intro h
  have h1 := h 1 1
  have h2 : w.1 ((1 : F) + 1) = 2 := by
    have := infinite_place_nat_eq_self_valuation_approximation_bounds_3 w 2
    norm_num at this
    rw [one_add_one_eq_two]
    exact this
  rw [h2, map_one, max_self] at h1
  norm_num at h1

omit [NumberField F] in
theorem infinite_place_bound_valuation_approximation_bounds_3 (w : InfinitePlace F) {S R N : ℕ} (hS : S ≤ R) (hN : 0 < N)
    {a X : ℝ} (hX : 0 ≤ X) (h : w (N : F) * a ≤ defect_quantity w.1 S * X) : a ≤ R * X := by
  rw [infinite_place_norm_eq_id, infinite_place_nat_eq_self_valuation_approximation_bounds_3] at h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hSR : (S : ℝ) * X ≤ R * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hX
  rcases le_or_gt 0 a with ha | ha
  · nlinarith
  · nlinarith

private theorem finite_place_factorial_le (w : FinitePlace F) {S N : ℕ} (hN : 0 < N) (h_contradiction_2 : N ≤ S) :
    w (S.factorial : F) ≤ w (N : F) := by
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hN h_contradiction_2
  rw [hq, Nat.cast_mul, map_mul]
  calc w (N : F) * w (q : F) ≤ w (N : F) * 1 :=
        mul_le_mul_of_nonneg_left (finite_place_nat_le_one_valuation_approximation_bounds_3 w q) (apply_nonneg _ _)
    _ = w (N : F) := mul_one _

theorem finite_place_factorial_bound (w : FinitePlace F) {S N : ℕ} (hN : 0 < N) (h_contradiction_2 : N ≤ S)
    {a X : ℝ} (ha : 0 ≤ a) (h : w (N : F) * a ≤ defect_quantity w.1 S * X) : w (S.factorial : F) * a ≤ X := by
  rw [finite_place_unit_ball_eq_one, one_mul] at h
  exact (mul_le_mul_of_nonneg_right (finite_place_factorial_le w hN h_contradiction_2) ha).trans h

theorem finite_place_factorial_one_implies_N_one (w : FinitePlace F) {S : ℕ} (h : w (S.factorial : F) = 1)
    {N : ℕ} (hN : 0 < N) (h_contradiction_2 : N ≤ S) : w (N : F) = 1 :=
  le_antisymm (finite_place_nat_le_one_valuation_approximation_bounds_3 w N) (h ▸ finite_place_factorial_le w hN h_contradiction_2)

end valuation_transfer_main

private theorem aeval_homogeneous_scaling_valuation_approximation_bounds_3 {σ L : Type} [CommRing L] {g : MvPolynomial σ ℤ} {d : ℕ}
    (hg : g.IsHomogeneous d) (c : L) (y : σ → L) :
    aeval (fun i => c * y i) g = c ^ d * aeval y g := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hg (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring
theorem exists_nonvanishing_eval_with_unit_norm {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K} (log_height_upper_bound_height_bounds_and_monotonicity : field_extension_data P T g₁ m k u f) {F : Type}
    [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F) (hz : exponent_bound_membership (G g₁) (P.x ∘ T) z)
    (w : FinitePlace F) (hD : ¬ height_bound_specialization.bad_finite_place_condition P (fun b => z.val (P.x b)) w) (b : Fin (P.M + 1))
    (hb : ∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) :
    ∃ j, aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0 ∧
      w (z.val (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹) ≤ 1 := by
  set y : Fin (P.M + 1) → F := fun b' => z.val (P.x b') with hy
  have hmem : ∀ {c : P.K}, bounded_dependence_with_constant g₁ (P.x ∘ T) c → c ∈ z.A := fun hc =>
    coeff_in_valuation_ring_valuation_approximation_bounds_3 z hG hz hc
  obtain ⟨j, hj⟩ : ∃ j, ∀ b', w (y b') ^ P.deg j ≤ w (aeval y (P.g j)) := by
    simpa only [height_bound_specialization.bad_finite_place_condition, not_forall, not_exists, not_lt] using hD
  have hyb : 1 ≤ w (y b) := by
    have h0 := hb 0
    rwa [P.x_zero, val_one_eq_one_valuation_approximation_bounds_3, map_one] at h0
  have h_yb_ne_zero : y b ≠ 0 := by
    intro h
    rw [h, map_zero] at hyb
    norm_num at hyb
  have hinv : z.val (P.x b)⁻¹ = (y b)⁻¹ :=
    (val_inv_valuation_approximation_bounds_3 z (hmem (log_height_upper_bound_height_bounds_and_monotonicity.coord b).1) (hmem (log_height_upper_bound_height_bounds_and_monotonicity.coord b).2) (P.x_ne b)).1
  have h_ratio_in_oval : ∀ i, z.val (P.x i / P.x b) = (y b)⁻¹ * y i := fun i => by
    rw [div_eq_mul_inv, val_mul_valuation_approximation_bounds_3_2 z (hmem (log_height_upper_bound_height_bounds_and_monotonicity.coord i).1) (hmem (log_height_upper_bound_height_bounds_and_monotonicity.coord b).2), hinv, mul_comm]
  have complex_sign_to_zmod2 :
      z.val (aeval (fun i => P.x i / P.x b) (P.g j)) = (y b)⁻¹ ^ P.deg j * aeval y (P.g j) := by
    rw [val_aeval_commutes_valuation_approximation_bounds_3 z _ (fun i => hmem (log_height_upper_bound_height_bounds_and_monotonicity.ratio i b)) (P.g j)]
    simp only [h_ratio_in_oval]
    exact aeval_homogeneous_scaling_valuation_approximation_bounds_3 (P.homogeneous j) _ y
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ w (z.val (aeval (fun i => P.x i / P.x b) (P.g j))) := by
    rw [complex_sign_to_zmod2, map_mul, map_pow, map_inv₀]
    have hpos : 0 < w (y b) ^ P.deg j := pow_pos (lt_of_lt_of_le one_pos hyb) _
    rw [inv_pow, ← div_eq_inv_mul, one_le_div hpos]
    exact hj b
  have kernel_nonzero : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0 := by
    intro h
    rw [h, val_zero_eq_zero_valuation_approximation_bounds_3_2, map_zero] at house_one_le_one_house_function_and_theta_polynomials
    norm_num at house_one_le_one_house_function_and_theta_polynomials
  refine ⟨j, kernel_nonzero, ?_⟩
  rw [(val_inv_of_coefficients z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.form j b).1 (log_height_upper_bound_height_bounds_and_monotonicity.form j b).2 kernel_nonzero).1, map_inv₀]
  exact inv_le_one_of_one_le₀ house_one_le_one_house_function_and_theta_polynomials

end bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound

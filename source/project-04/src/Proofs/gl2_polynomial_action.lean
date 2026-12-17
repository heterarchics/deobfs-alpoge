module

public import Proofs.homogenized_poly_evaluation

@[expose] public section

open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.gl2_transform_polynomials

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def sub_2 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  submodule_x D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem gl2_apply_degree_bound (D : ℕ) (q : k[X]) : (sub_2 γ D q).natDegree ≤ D :=
  eval_poly_result_degree D q natDegree_linear_le natDegree_linear_le

theorem gl2_apply_eval_commutes (D : ℕ) (q : k[X]) (x y : A) : submodule_x D (sub_2 γ D q) x y =
    submodule_x D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [sub_2, eval_poly_composition D q natDegree_linear_le natDegree_linear_le, eval_poly_linear, eval_poly_linear]

theorem gl2_apply_composition (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : sub_2 γ' D (sub_2 γ D q) = sub_2 (γ * γ') D q := by
  rw [sub_2, gl2_apply_eval_commutes, sub_2]
  congr 1 <;> simp only [algebraMap_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem gl2_apply_identity {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub_2 1 D q = q := by
  simpa [sub_2] using eval_poly_X_one hq

theorem gl2_apply_inverse {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub_2 γ⁻¹ D (sub_2 γ D q) = q := by
  rw [gl2_apply_composition, mul_inv_cancel, gl2_apply_identity hq]

theorem gl2_apply_zero (D : ℕ) : sub_2 γ D 0 = 0 := by
  simp [sub_2, submodule_x]

theorem transform_vanishes_iff_zero {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub_2 γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← gl2_apply_inverse γ hq, h, gl2_apply_zero], fun h => h ▸ gl2_apply_zero γ D⟩

theorem transform_multiplicative {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    sub_2 γ (D + E) (p * q) = sub_2 γ D p * sub_2 γ E q := eval_poly_mul_gl2_transform_polynomials hp hq _ _

theorem transform_power_linear {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : sub_2 γ n (L ^ n) = sub_2 γ 1 L ^ n := eval_poly_pow_linear hL n _ _

theorem resultant_sub_sub (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    linear_combination_at_point l (sub_2 γ D f) (sub_2 γ D g) = sub_2 γ D (linear_combination_at_point l f g) := by
  cases l with
  | infty => rfl
  | coe v => simp only [linear_combination_at_point, OnePoint.elim_some, sub_2, eval_poly_sub, eval_poly_smul_gl2_transform_polynomials, algebraMap_eq]

theorem gamma_matrix_nonsingular {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra hc
  push Not at hc
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  rcases h with h | h
  · exact mul_ne_zero hd h (by linear_combination γ 1 1 * hc.1 - γ 0 1 * hc.2)
  · exact mul_ne_zero hd h (by linear_combination γ 0 0 * hc.2 - γ 1 0 * hc.1)

theorem one_point_components_nonzero (s : OnePoint k) : one_point_to_k s ≠ 0 ∨ one_point_to_pair_snd s ≠ 0 := by
  cases s <;> simp [one_point_to_k, one_point_to_pair_snd]

variable [DecidableEq k]

theorem gamma_action_on_one_point (s : OnePoint k) :
    γ • s = ratio_def (γ 1 0 * one_point_to_k s + γ 1 1 * one_point_to_pair_snd s) (γ 0 0 * one_point_to_k s + γ 0 1 * one_point_to_pair_snd s) := by
  cases s with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [ratio_def, one_point_to_k, one_point_to_pair_snd]
  | coe v => rw [OnePoint.smul_some_eq_ite]; simp [ratio_def, one_point_to_k, one_point_to_pair_snd]

theorem gamma_action_on_pair {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • ratio_def x y = ratio_def (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := valuation_proportional_decomposition h
  rw [gamma_action_on_one_point, ← a_ratio_property hc]
  congr 1
  · linear_combination -γ 1 0 * hy - γ 1 1 * hx
  · linear_combination -γ 0 0 * hy - γ 0 1 * hx

theorem valuation_transform_scaling (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (sub_2 γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, hx, hy⟩ := valuation_proportional_decomposition (gamma_matrix_nonsingular γ (one_point_components_nonzero s)).symm
  rw [← gamma_action_on_one_point] at hx hy
  refine ⟨c, hc, fun D q => ?_⟩
  rw [val, gl2_apply_eval_commutes, val, ← eval_poly_scaling, ← hx, ← hy]
  rfl

theorem transform_degree_one_scalar (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ sub_2 γ 1 (linear_map_preserves_reduction (γ • b)) = C c * linear_map_preserves_reduction b := by
  obtain ⟨c, -, hc⟩ := valuation_transform_scaling γ b
  obtain ⟨e, he⟩ := vanishing_degree_one_implies_multiple_of_linear_form (gl2_apply_degree_bound γ 1 (linear_map_preserves_reduction (γ • b))) (by rw [hc, linear_form_vanishes_at_own_point, mul_zero])
  refine ⟨e, ?_, he⟩
  rintro rfl
  rw [C_0, zero_mul, transform_vanishes_iff_zero γ (linear_form_natDegree_le_one _)] at he
  exact linear_form_ne_zero _ he

theorem order_inequality_transform (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    valuation_log_at (γ • b) D q ≤ valuation_log_at b D (sub_2 γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (ord_eq_multiplicity_char hq h₀).mp (le_refl (valuation_log_at (γ • b) D q))
  obtain ⟨c, -, hc⟩ := transform_degree_one_scalar γ b
  generalize valuation_log_at (γ • b) D q = m at hD hqr
  rw [ord_eq_multiplicity_char (gl2_apply_degree_bound γ D q) ((transform_vanishes_iff_zero γ hq).not.mpr h₀)]
  refine ⟨E, C (c ^ m) * sub_2 γ E r, hD, (natDegree_C_mul_le _ _).trans (gl2_apply_degree_bound γ E r), ?_⟩
  rw [hqr, hD, transform_multiplicative γ (nat_degree_pow_linear (linear_form_natDegree_le_one _) m) hr, transform_power_linear γ (linear_form_natDegree_le_one _), hc,
    C_pow]
  ring

theorem order_equality_transform (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    valuation_log_at b D (sub_2 γ D q) = valuation_log_at (γ • b) D q := by
  refine le_antisymm ?_ (order_inequality_transform γ b hq h₀)
  have h := order_inequality_transform γ⁻¹ (γ • b) (gl2_apply_degree_bound γ D q) ((transform_vanishes_iff_zero γ hq).not.mpr h₀)
  rwa [inv_smul_smul, gl2_apply_inverse γ hq] at h

theorem coprime_transform_nonvanishing {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (max_nat_degree f g) (sub_2 γ (max_nat_degree f g) f) s ≠ 0 ∨ val (max_nat_degree f g) (sub_2 γ (max_nat_degree f g) g) s ≠ 0 := by
  obtain ⟨c, hc, complex_sign_to_zmod2⟩ := valuation_transform_scaling γ s
  rw [complex_sign_to_zmod2, complex_sign_to_zmod2]
  exact (coprime_implies_nonvanishing_at_some_point h (γ • s)).imp (mul_ne_zero (pow_ne_zero _ hc)) (mul_ne_zero (pow_ne_zero _ hc))

theorem coprime_degree_invariant {f g : k[X]} (h : IsCoprime f g) :
    max_nat_degree (sub_2 γ (max_nat_degree f g) f) (sub_2 γ (max_nat_degree f g) g) = max_nat_degree f g :=
  valuation_at_infinity_degree_bound (gl2_apply_degree_bound _ _ _) (gl2_apply_degree_bound _ _ _) (coprime_transform_nonvanishing γ h _)

theorem coprime_preserved_under_transform_gl2_transform_polynomials_2 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (sub_2 γ (max_nat_degree f g) f) (sub_2 γ (max_nat_degree f g) g) := by
  obtain ⟨u, v, huv⟩ := id h
  obtain ⟨c, hc, h_linear_map_3⟩ := transform_degree_one_scalar γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at h_linear_map_3
  set s : OnePoint k := γ⁻¹ • OnePoint.infty
  set n := max_nat_degree u v + max_nat_degree f g
  have bezout_identity_for_norm_derivative : sub_2 γ (max_nat_degree u v) u * sub_2 γ (max_nat_degree f g) f + sub_2 γ (max_nat_degree u v) v * sub_2 γ (max_nat_degree f g) g =
      (C c * linear_map_preserves_reduction s) ^ n := by
    rw [← transform_multiplicative γ (natDegree_le_fst u v) (natDegree_le_fst f g),
      ← transform_multiplicative γ (natDegree_le_snd u v) (natDegree_le_snd f g), ← h_linear_map_3,
      ← transform_power_linear γ (linear_form_natDegree_le_one _), sub_2, sub_2, ← eval_poly_add_gl2_transform_polynomials, huv]
    simp [sub_2, linear_map_preserves_reduction, n]
  have frobenius_composition : ∀ q : k[X], val (max_nat_degree f g) (sub_2 γ (max_nat_degree f g) q) s ≠ 0 →
      IsCoprime ((C c * linear_map_preserves_reduction s) ^ n) (sub_2 γ (max_nat_degree f g) q) := fun q hq =>
    ((isCoprime_mul_unit_left_left (isUnit_C.mpr hc.isUnit) _ _).mpr
      (val_nonzero_implies_coprime (gl2_apply_degree_bound _ _ _) hq)).pow_left
  refine IsRelPrime.isCoprime fun z hf hg => ?_
  have hz : z ∣ (C c * linear_map_preserves_reduction s) ^ n := bezout_identity_for_norm_derivative ▸ dvd_add (hf.mul_left _) (hg.mul_left _)
  rcases coprime_transform_nonvanishing γ h s with hs | hs
  · exact (frobenius_composition f hs).isUnit_of_dvd' hz hf
  · exact (frobenius_composition g hs).isUnit_of_dvd' hz hg

omit [DecidableEq k] in
theorem bilinear_degree_bound (l : OnePoint k) (f g : k[X]) : (linear_combination_at_point l f g).natDegree ≤ max_nat_degree f g := by
  cases l with
  | infty => exact natDegree_le_fst f g
  | coe v =>
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_le_snd f g) ((natDegree_C_mul_le _ _).trans (natDegree_le_fst f g)))

theorem transformed_resultant_eq_scaled (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    local_contribution a b l (sub_2 γ (max_nat_degree f g) f) (sub_2 γ (max_nat_degree f g) g) = local_contribution a (γ • b) l f g := by
  rw [local_contribution, local_contribution, coprime_degree_invariant γ h, resultant_sub_sub]
  by_cases h₀ : linear_combination_at_point l f g = 0
  · simp [gl2_apply_zero, h₀]
  · simp [transform_vanishes_iff_zero γ (bilinear_degree_bound l f g), h₀, order_equality_transform γ b (bilinear_degree_bound l f g) h₀]

theorem transformed_discriminant_eq_scaled {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    reduce_modulo_place (sub_2 γ (max_nat_degree f g) f) (sub_2 γ (max_nat_degree f g) g) s = reduce_modulo_place f g (γ • s) := by
  obtain ⟨c, hc, complex_sign_to_zmod2⟩ := valuation_transform_scaling γ s
  rw [discriminant_via_val, discriminant_via_val, coprime_degree_invariant γ h, complex_sign_to_zmod2, complex_sign_to_zmod2, a_ratio_property (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem valuation_linear_combination_gl2_transform_polynomials (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp only [val, eval_poly_add_gl2_transform_polynomials, eval_poly_smul_gl2_transform_polynomials, Algebra.algebraMap_self_apply]

omit [DecidableEq k] in
theorem natDegree_linear_combination_bound (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ max_nat_degree f g :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (natDegree_le_snd f g))
    ((natDegree_C_mul_le _ _).trans (natDegree_le_fst f g))

omit [DecidableEq k] in
theorem degree_bound_invariant_under_transform {f g : k[X]} (h : IsCoprime f g) :
    max_nat_degree (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = max_nat_degree f g := by
  refine valuation_at_infinity_degree_bound (natDegree_linear_combination_bound _ _ f g) (natDegree_linear_combination_bound _ _ f g) ?_
  rw [valuation_linear_combination_gl2_transform_polynomials, valuation_linear_combination_gl2_transform_polynomials]
  exact (gamma_matrix_nonsingular γ (coprime_implies_nonvanishing_at_some_point h _).symm).symm

omit [DecidableEq k] in
theorem coprime_preserved_under_transform_gl2_transform_polynomials_3 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨u, v, huv⟩ := h
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  obtain ⟨e, he⟩ := hd.isUnit.exists_right_inv
  have coroot_commutes_with_other_e : (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) * C e = (1 : k[X]) := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, he, C_1]
  exact ⟨C e * (C (γ 0 0) * u - C (γ 0 1) * v), C e * (C (γ 1 1) * v - C (γ 1 0) * u),
    by linear_combination huv + (u * f + v * g) * coroot_commutes_with_other_e⟩

theorem transformed_proportional (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    linear_combination_at_point (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * linear_combination_at_point l f g := by
  obtain ⟨c, hc, h_linear_map_3⟩ := transform_degree_one_scalar γ l
  refine ⟨c, hc, ?_⟩
  have h := gl2_apply_eval_commutes γ 1 (linear_map_preserves_reduction (γ • l)) g f
  rw [h_linear_map_3, eval_poly_smul_gl2_transform_polynomials, algebraMap_eq] at h
  rw [resultant_via_val, resultant_via_val, h]

theorem resultant_invariant_under_transform_gl2_transform_polynomials_2 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    local_contribution a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = local_contribution a b l f g := by
  obtain ⟨c, hc, hl⟩ := transformed_proportional γ l f g
  by_cases h₀ : linear_combination_at_point l f g = 0 <;> simp [local_contribution, degree_bound_invariant_under_transform γ h, hl, ord_invariant_under_scalar b _ hc, hc, h₀]

theorem discriminant_transform_eq_gamma_action {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    reduce_modulo_place (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • reduce_modulo_place f g s := by
  rw [discriminant_via_val, discriminant_via_val, degree_bound_invariant_under_transform γ h, valuation_linear_combination_gl2_transform_polynomials, valuation_linear_combination_gl2_transform_polynomials, gamma_action_on_pair γ (coprime_implies_nonvanishing_at_some_point h s)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.gl2_transform_polynomials

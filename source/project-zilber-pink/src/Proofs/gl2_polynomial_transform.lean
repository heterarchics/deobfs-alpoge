module
public import Proofs.binary_form_homomorphism

@[expose] public section

open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.gl2_transform_polynomials

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def sub_2 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  four_point_cayley_matrix D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem gl2_apply_degree_bound (D : ℕ) (q : k[X]) : (sub_2 γ D q).natDegree ≤ D :=
  bilinear_form_degree_bound D q natDegree_linear_le natDegree_linear_le

theorem transformed_eval_eq_linear_substitution (D : ℕ) (q : k[X]) (x y : A) : four_point_cayley_matrix D (sub_2 γ D q) x y =
    four_point_cayley_matrix D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [sub_2, bilinear_form_composition_law _ _ natDegree_linear_le natDegree_linear_le, bilinear_form_linear_expansion, bilinear_form_linear_expansion]

theorem transform_composition_gl2_transform_polynomials (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : sub_2 γ' D (sub_2 γ D q) = sub_2 (γ * γ') D q := by
  rw [sub_2, transformed_eval_eq_linear_substitution, sub_2]
  congr 1 <;> simp only [Polynomial.algebraMap_eq, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem gl2_apply_identity {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub_2 1 D q = q := by
  simpa [sub_2] using eval_poly_X_one hq

theorem gl2_apply_inverse {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub_2 γ⁻¹ D (sub_2 γ D q) = q := by
  rw [transform_composition_gl2_transform_polynomials, mul_inv_cancel, gl2_apply_identity hq]

theorem transform_zero_is_zero (D : ℕ) : sub_2 γ D 0 = 0 := by
  show four_point_cayley_matrix D 0 _ _ = 0
  simpa using binary_form_subtractive D (0 : k[X]) 0 (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

theorem transform_vanishes_iff_zero {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub_2 γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← gl2_apply_inverse γ hq, h, transform_zero_is_zero], fun h => h ▸ transform_zero_is_zero γ D⟩

theorem transform_multiplicative {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    sub_2 γ (D + E) (p * q) = sub_2 γ D p * sub_2 γ E q := binary_form_mul hp hq _ _

theorem transform_power_of_linear {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : sub_2 γ n (L ^ n) = sub_2 γ 1 L ^ n :=
  eval_poly_pow_linear hL n _ _

private theorem transform_additive_gl2_transform_polynomials (D : ℕ) (p q : k[X]) : sub_2 γ D (p + q) = sub_2 γ D p + sub_2 γ D q :=
  binary_form_additive _ _ _ _ _

theorem resultant_sub_bilinear (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    linear_combination_at_point l (sub_2 γ D f) (sub_2 γ D g) = sub_2 γ D (linear_combination_at_point l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [linear_combination_at_point, sub_2, binary_form_subtractive, binary_form_scalar_mul, Polynomial.algebraMap_eq]

private theorem det_nonzero_one_point : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using γ.det_ne_zero

theorem gamma_preserves_nonzero_pair {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra! H
  refine h.elim (fun hx => hx ?_) fun hy => hy ?_
  · exact (mul_eq_zero.1 (show (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * x = 0 by
      linear_combination γ 1 1 * H.1 - γ 0 1 * H.2)).resolve_left (det_nonzero_one_point γ)
  · exact (mul_eq_zero.1 (show (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * y = 0 by
      linear_combination γ 0 0 * H.2 - γ 1 0 * H.1)).resolve_left (det_nonzero_one_point γ)

theorem onepoint_coords_nonzero (s : OnePoint k) : one_point_to_k s ≠ 0 ∨ one_point_to_pair_snd s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [one_point_to_k, one_point_to_pair_snd]

variable [DecidableEq k]

theorem gamma_action_on_onepoint (s : OnePoint k) :
    γ • s = growth_factor_growth_sequence_moments (γ 1 0 * one_point_to_k s + γ 1 1 * one_point_to_pair_snd s) (γ 0 0 * one_point_to_k s + γ 0 1 * one_point_to_pair_snd s) := by
  induction s using OnePoint.rec with
  | infty => simp [OnePoint.smul_infty_eq_ite, growth_factor_growth_sequence_moments, one_point_to_k, one_point_to_pair_snd]
  | coe v => simp [OnePoint.smul_some_eq_ite, growth_factor_growth_sequence_moments, one_point_to_k, one_point_to_pair_snd]

theorem gamma_smul_on_pair {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • growth_factor_growth_sequence_moments x y = growth_factor_growth_sequence_moments (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := homogeneous_coord_decomposition h
  rw [gamma_action_on_onepoint]
  refine (homogeneous_coord_scale_invariant hc _ _).symm.trans (congrArg₂ growth_factor_growth_sequence_moments ?_ ?_)
  · linear_combination -(γ 1 0) * hy - γ 1 1 * hx
  · linear_combination -(γ 0 0) * hy - γ 0 1 * hx

theorem valuation_transform_scales_by_constant (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (sub_2 γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, ha, hb⟩ := homogeneous_coord_decomposition (gamma_preserves_nonzero_pair γ (onepoint_coords_nonzero s)).symm
  refine ⟨c, hc, fun D q => ?_⟩
  rw [gamma_action_on_onepoint]
  unfold val
  rw [transformed_eval_eq_linear_substitution, ← bilinear_form_scalar_pullout_gl2_transform_polynomials, ← ha, ← hb]
  simp

theorem transform_degree_one_valuation_scales (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ sub_2 γ 1 (linear_combination_of_evaluations (γ • b)) = C c * linear_combination_of_evaluations b := by
  obtain ⟨c', -, hc'⟩ := valuation_transform_scales_by_constant γ b
  obtain ⟨c, hc⟩ := linear_vanishing_implies_scalar_multiple (gl2_apply_degree_bound γ 1 _) (by rw [hc', one_point_poly_vanishes, mul_zero])
  refine ⟨c, fun h0 => swap_neg_nonzero (γ • b) ?_, hc⟩
  rwa [h0, C_0, zero_mul, gl2_transform_polynomials.transform_vanishes_iff_zero γ (one_point_poly_degree_le_one _)] at hc

theorem valuation_inequality_under_transform (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    neg_log_valuation (γ • b) D q ≤ neg_log_valuation b D (sub_2 γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (order_divisibility_characterization hq h₀).1 le_rfl
  generalize neg_log_valuation (γ • b) D q = m at hD hqr ⊢
  obtain ⟨c, -, hc⟩ := transform_degree_one_valuation_scales γ b
  subst hD hqr
  refine (order_divisibility_characterization (gl2_apply_degree_bound γ _ _) (mt (gl2_transform_polynomials.transform_vanishes_iff_zero γ hq).1 h₀)).2
    ⟨E, C (c ^ m) * sub_2 γ E r, rfl, (natDegree_C_mul_le _ _).trans (gl2_apply_degree_bound γ E r), ?_⟩
  rw [transform_multiplicative γ (nat_degree_pow_linear_le_n (one_point_poly_degree_le_one _) m) hr, transform_power_of_linear γ (one_point_poly_degree_le_one _),
    hc, mul_pow, ← C_pow]
  ring

theorem valuation_equality_under_transform (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    neg_log_valuation b D (sub_2 γ D q) = neg_log_valuation (γ • b) D q := by
  have := valuation_inequality_under_transform γ⁻¹ (γ • b) (gl2_apply_degree_bound γ D q) (mt (gl2_transform_polynomials.transform_vanishes_iff_zero γ hq).1 h₀)
  rw [inv_smul_smul, gl2_apply_inverse γ hq] at this
  exact le_antisymm this (valuation_inequality_under_transform γ b hq h₀)

theorem coprime_resultant_val_nonzero {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (max_nat_degree f g) (sub_2 γ (max_nat_degree f g) f) s ≠ 0 ∨ val (max_nat_degree f g) (sub_2 γ (max_nat_degree f g) g) s ≠ 0 := by
  obtain ⟨c, hc, boolean_component_weight⟩ := valuation_transform_scales_by_constant γ s
  simpa [boolean_component_weight, hc] using bezout_nonvanishing_at_point h (γ • s)

theorem resultant_invariant_under_transform_gl2_transform_polynomials_3 {f g : k[X]} (h : IsCoprime f g) :
    max_nat_degree (sub_2 γ (max_nat_degree f g) f) (sub_2 γ (max_nat_degree f g) g) = max_nat_degree f g :=
  bezout_degree_bound_gl2_transform_polynomials (gl2_apply_degree_bound γ _ f) (gl2_apply_degree_bound γ _ g) (coprime_resultant_val_nonzero γ h OnePoint.infty)

omit [DecidableEq k] in
private theorem coprime_from_linear_combination_gl2_transform_polynomials {P Q w a b : k[X]} (hw : a * P + b * Q = w)
    (h : IsCoprime w P ∨ IsCoprime w Q) : IsCoprime P Q := by
  rcases h with ⟨α, β, h⟩ | ⟨α, β, h⟩
  · exact ⟨α * a + β, α * b, by rw [← h, ← hw]; ring⟩
  · exact ⟨α * a, α * b + β, by rw [← h, ← hw]; ring⟩

theorem transformed_pair_is_coprime {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (sub_2 γ (max_nat_degree f g) f) (sub_2 γ (max_nat_degree f g) g) := by
  obtain ⟨a, b, hab⟩ := id h
  obtain ⟨c, hc0, hc⟩ := transform_degree_one_valuation_scales γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at hc
  change sub_2 γ 1 1 = _ at hc
  have h1 := transform_power_of_linear γ (L := 1) (by simp) (max a.natDegree b.natDegree + max_nat_degree f g)
  rw [one_pow, hc, ← hab, transform_additive_gl2_transform_polynomials, transform_multiplicative γ (le_max_left _ _) (natDegree_le_fst f g),
    transform_multiplicative γ (le_max_right _ _) (natDegree_le_snd f g)] at h1
  refine coprime_from_linear_combination_gl2_transform_polynomials h1 ((coprime_resultant_val_nonzero γ h (γ⁻¹ • OnePoint.infty)).imp ?_ ?_) <;>
    intro boolean_component_weight <;>
    exact ((isCoprime_mul_unit_left_left (isUnit_C.2 hc0.isUnit) _ _).2
      (val_nonzero_implies_coprime (gl2_apply_degree_bound γ _ _) boolean_component_weight)).pow_left

omit [DecidableEq k] in
theorem nat_degree_bound_by_resultant (l : OnePoint k) (f g : k[X]) : (linear_combination_at_point l f g).natDegree ≤ max_nat_degree f g := by
  induction l using OnePoint.rec with
  | infty => exact natDegree_le_fst f g
  | coe v => exact (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_le_snd f g)
      ((natDegree_C_mul_le _ _).trans (natDegree_le_fst f g)))

theorem transformed_identity_gl2_transform_polynomials_2 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    local_contribution a b l (sub_2 γ (max_nat_degree f g) f) (sub_2 γ (max_nat_degree f g) g) = local_contribution a (γ • b) l f g := by
  simp only [local_contribution, resultant_invariant_under_transform_gl2_transform_polynomials_3 γ h, resultant_sub_bilinear, gl2_transform_polynomials.transform_vanishes_iff_zero γ (nat_degree_bound_by_resultant l f g)]
  by_cases h0 : linear_combination_at_point l f g = 0 <;> simp [h0, valuation_equality_under_transform γ b (nat_degree_bound_by_resultant l f g)]

theorem transformed_identity_gl2_transform_polynomials_3 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    reduce_modulo_place (sub_2 γ (max_nat_degree f g) f) (sub_2 γ (max_nat_degree f g) g) s = reduce_modulo_place f g (γ • s) := by
  obtain ⟨c, hc, boolean_component_weight⟩ := valuation_transform_scales_by_constant γ s
  rw [val_decomposition_gl2_transform_polynomials, val_decomposition_gl2_transform_polynomials, resultant_invariant_under_transform_gl2_transform_polynomials_3 γ h, boolean_component_weight, boolean_component_weight, homogeneous_coord_scale_invariant (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem val_linear_combination (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp [val, binary_form_additive, binary_form_scalar_mul]

omit [DecidableEq k] in
theorem linear_combination_degree_bound (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ max_nat_degree f g :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegree_le_snd f g))
    ((natDegree_C_mul_le _ _).trans (natDegree_le_fst f g)))

omit [DecidableEq k] in
theorem resultant_invariant_under_matrix_transform {f g : k[X]} (h : IsCoprime f g) :
    max_nat_degree (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = max_nat_degree f g :=
  bezout_degree_bound_gl2_transform_polynomials (linear_combination_degree_bound _ _ f g) (linear_combination_degree_bound _ _ f g) (by
    simpa only [val_linear_combination] using (gamma_preserves_nonzero_pair γ (bezout_nonvanishing_at_point h OnePoint.infty).symm).symm)

omit [DecidableEq k] in
theorem matrix_transformed_pair_coprime {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨a, b, hab⟩ := h
  set d := γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0
  have e : C d⁻¹ * (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) = 1 := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, inv_mul_cancel₀ (det_nonzero_one_point γ), C_1]
  refine ⟨C d⁻¹ * (C (γ 0 0) * a - C (γ 0 1) * b), C d⁻¹ * (C (γ 1 1) * b - C (γ 1 0) * a), ?_⟩
  linear_combination (C d⁻¹ * (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0))) * hab + e

theorem matrix_transform_scalar (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    linear_combination_at_point (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * linear_combination_at_point l f g := by
  obtain ⟨c, hc, h⟩ := transform_degree_one_valuation_scales γ l
  have := transformed_eval_eq_linear_substitution γ 1 (linear_combination_of_evaluations (γ • l)) g f
  rw [h, binary_form_scalar_mul] at this
  simp only [Polynomial.algebraMap_eq] at this
  exact ⟨c, hc, by rw [as_bilinear_form_gl2_transform_polynomials, as_bilinear_form_gl2_transform_polynomials]; exact this.symm⟩

theorem matrix_transform_invariance (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    local_contribution a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = local_contribution a b l f g := by
  obtain ⟨c, hc, hl⟩ := matrix_transform_scalar γ l f g
  simp [local_contribution, resultant_invariant_under_matrix_transform γ h, hl, order_scalar_invariance _ _ hc, hc]

theorem discriminant_transform_eq_gamma_action {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    reduce_modulo_place (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • reduce_modulo_place f g s := by
  rw [val_decomposition_gl2_transform_polynomials, val_decomposition_gl2_transform_polynomials, resultant_invariant_under_matrix_transform γ h, val_linear_combination, val_linear_combination, gamma_smul_on_pair γ (bezout_nonvanishing_at_point h s)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.gl2_transform_polynomials

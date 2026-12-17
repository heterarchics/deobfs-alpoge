module
public import Proofs.geometric_height_statements
public import Proofs.schwarz_lemma_bounds_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements.schwarz_lemma_height_bounds
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum
open bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds MvPolynomial

theorem norm_one_is_one (hPL : product_formula_axiom) {F : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F) : w.norm 1 = 1 := by
  obtain ⟨hm, -⟩ := hPL F
  have h := (hm w 1 1).1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
  rw [mul_one] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

private theorem norm_of_power (hPL : product_formula_axiom) {F : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F) (x : F) (n : ℕ) :
    w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, norm_one_is_one hPL]
  | succ n ih => rw [pow_succ, pow_succ, ((hPL F).1 w _ _).1, ih]

private theorem val_agrees_with_phi_valuation_approximation_bounds_3 {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {c : K} (h : c ∈ z.A) :
    z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem val_zero_is_zero_height_valuation_inequalities {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_approximation_bounds_3 z (zero_mem _)]
  exact map_zero z.φ

private theorem val_of_power {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {c : K} (h : c ∈ z.A) (n : ℕ) :
    z.val (c ^ n) = z.val c ^ n := by
  rw [val_agrees_with_phi_valuation_approximation_bounds_3 z (pow_mem h n), val_agrees_with_phi_valuation_approximation_bounds_3 z h, ← map_pow]
  rfl

private theorem monomial_degree_bound_height_valuation_inequalities {σ : Type} {g a b : ℕ} (i j : σ) (h : a + b ≤ g) :
    bounded_height_number_field_structure g (X i ^ a * X j ^ b : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]; exact h), ?_⟩
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton, coeff_monomial, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem height_ratio_product_bound {G : ℕ → ℕ} (hS : size_bound_class.entropy_admissibility G) {n : ℕ} {K : Type} [Field K] [CharZero K]
    {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {g d m : ℕ} (hdm : d + m ≤ g) {κ φ h j : K}
    (hκ : bounded_dependence_with_constant g y κ) (hφ : bounded_dependence_with_constant g y φ) (hh : bounded_dependence_with_constant g y h) (hj : bounded_dependence_with_constant g y j)
    (phi_bound : φ ≠ 0) (hj0 : j ≠ 0) :
    bounded_dependence_with_constant (G (2 * g)) y ((κ / (φ * j)) ^ d * h ^ m) := by
  let E : alg_indep_data_algebraic_independence_bounding := ⟨K, Fin n, y, hy⟩
  have h2 : g ≤ 2 * g := by omega
  refine ((hS.2.1 E (2 * g) (Fin 4)).1 ![κ, φ, h, j] _ (fun l => ?_) ?_ :)
  · fin_cases l
    exacts [evaluation_divisibility_monotone h2 hκ, evaluation_divisibility_monotone h2 hφ, evaluation_divisibility_monotone h2 hh, evaluation_divisibility_monotone h2 hj]
  · refine ⟨MvPolynomial.X 0 ^ d * MvPolynomial.X 2 ^ m, MvPolynomial.X 1 ^ d * MvPolynomial.X 3 ^ d,
      monomial_degree_bound_height_valuation_inequalities _ _ (by omega),
      monomial_degree_bound_height_valuation_inequalities _ _ (by omega), ?_, ?_⟩
    · simp [phi_bound, hj0]
    · simp only [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val, div_pow, mul_pow]
      field_simp

private theorem log_inequality_from_product_bound_height_valuation_inequalities {A j J hi H B : ℝ} {num den : ℕ} (hA : 0 < A) (hj : 0 < j) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hhi : 0 ≤ hi) (hH : hi ≤ H) (hB : 1 ≤ B) (hden : 1 ≤ den)
    (h : 1 ≤ B * ((A * j⁻¹) ^ den * hi ^ num * J ^ den)) :
    -Real.log A - (num / den : ℝ) * Real.log H + Real.log j ≤ Real.log J + Real.log B := by
  have hB0 : 0 < B := by linarith
  have H_product_rule : 0 < (A * j⁻¹) ^ den * hi ^ num * J ^ den := by
    by_contra hle
    have := not_lt.mp hle
    nlinarith
  have j_squared_eq_neg_one : 0 < J := by
    rcases left_kernel_of_one_minus_eps.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega), mul_zero] at H_product_rule
      exact absurd H_product_rule (lt_irrefl 0)
  have h_scaled_bound_7 : 0 < hi ^ num := by
    rcases (pow_nonneg hhi num).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero, zero_mul] at H_product_rule
      exact absurd H_product_rule (lt_irrefl 0)
  have hji : 0 < j⁻¹ := inv_pos.2 hj
  have nonvanishing_log_representation := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hB0.ne' H_product_rule.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) h_scaled_bound_7.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hA.ne' hji.ne', Real.log_inv] at nonvanishing_log_representation
  have hnum : (num : ℝ) * Real.log hi ≤ num * Real.log H := by
    rcases Nat.eq_zero_or_pos num with h0 | h0
    · simp [h0]
    · have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 < hi := by
        rcases hhi.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_pow h0.ne'] at h_scaled_bound_7
          exact absurd h_scaled_bound_7 (lt_irrefl 0)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log kernel_preservation_bounded_height_polynomials_and_eigenform_exi hH) (Nat.cast_nonneg _)
  have hd : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have moller_character_formula : (0 : ℝ) < den := by linarith
  have valuation_bound_6 : 0 ≤ Real.log B := Real.log_nonneg hB
  have d_le_b : Real.log B ≤ den * Real.log B := by nlinarith
  have expand : (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den =
      den * Real.log J + den * Real.log B + den * Real.log A + num * Real.log H - den * Real.log j := by
    field_simp
    ring
  have log_bound_2 : 0 ≤ (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den := by
    rw [expand]
    nlinarith
  have := (mul_nonneg_iff_of_pos_right moller_character_formula).1 log_bound_2
  linarith

variable {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {q s : ℕ}

theorem main_height_inequality_height_valuation_inequalities (hPL : product_formula_axiom) (h_transpose_commute : geometric_valuation_bound_statement) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
    (hS : size_bound_class.entropy_admissibility G) (shift_span_pair_third : pair_height_bound_statement_geometric_height_bound_statements G) {g : ℕ} (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (h𝒜 : 𝒜.size_bound_class g)
    (shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (homogeneous_poly_deriv_at_zero : ∀ a b, shift_deriv b (𝒜.τ a) = if a = b then 1 else 0) {K : V.divisor_data} {φ κ : V.K} {i : Fin (q + 1)}
    (hK : K.good_kahler_form (φ • max_minors_matrix 𝒜.τ)) (hφ : bounded_dependence_with_constant g 𝒜.τ φ) (hκ : 𝒜.divisor_condition_divisor_valuation_covering_data g K i κ)
    (hU : ∃ x, x ∈ (𝒜.U i).1) {Y W : V.X.IdealSheafData} {c : ℚ≥0} {h j : Fin g → V.K}
    (hYW : manin_condition_with_exponent Y c W) (hc : c.num + c.den ≤ g) (hY : generates_ideal_on_affine_open Y (𝒜.U i) h)
    (hW : generates_ideal_on_affine_open W (𝒜.U i) j) (h_coeff_vanishes : ∀ l, bounded_dependence_with_constant g 𝒜.τ (h l) ∧ bounded_dependence_with_constant g 𝒜.τ (j l))
    {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom V.K F) (hz : exponent_bound_membership (G (triple_iterate_succ G g)) 𝒜.τ z)
    (w : theory_with_continuous_lub F) (hb : ∀ l, w.norm (z.val (𝒜.t i l)) ≤ w.bound (bound_factorial (triple_iterate_succ G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, bounded_dependence_with_constant (G (triple_iterate_succ G g)) 𝒜.τ (u l)) ∧
      (construct_pair_from_basis 𝒜 shift_deriv).determinant_ratio u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ)) - (c : ℝ) * Real.log (⨆ l, w.norm (z.val (h l))) +
          Real.log (⨆ l, w.norm (z.val (j l))) ≤
        Real.log (w.norm (z.val ((construct_pair_from_basis 𝒜 shift_deriv).determinant_ratio u))) +
          Real.log (w.bound (bound_factorial (G (triple_iterate_succ G g)))) := by
  obtain ⟨hm, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, -⟩ := hPL F
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have hg1 : g ≤ triple_iterate_succ G g := by have := (helper_function_ordering hG (fun _ _ => 0) g 0).1; omega
  have h_thousand_le : G g ≤ G (triple_iterate_succ G g) := hG.1 hg1
  have h2g : G (2 * g) ≤ triple_iterate_succ G g := by
    have h1 : 2 * g ≤ G (g + 1) := by
      have h3 := hG.2 (g + 1)
      have h4 : (g + 1 + 2) * (g + 1 + 2) ≤ (g + 1 + 2) ^ (g + 1 + 2) := by
        rw [← sq]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have h2 := monotone_growth_bound hG (G (G (g + 1)))
    have h5 := hG.1 (hG.1 h1)
    show G (2 * g) ≤ G (G (G (g + 1)))
    have reduction_coordinate_height_dichotomy : G (2 * g) ≤ G (G (g + 1)) := hG.1 h1
    omega
  have h_z_pow_mem : exponent_bound_membership (G g) 𝒜.τ z := condition_antitone_in_exponent h_thousand_le hz
  have h_g_dominates : g ≤ G g := (Nat.le_succ g).trans (monotone_growth_bound hG g)
  have phi_bound : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_nonneg_expression : κ ≠ 0 := nonvanishing_on_dense hU hκ.1
  obtain ⟨h_kappa, -, -, h_extra_bound_6⟩ := valuation_nonzero_on_invertible_pair hG hS 𝒜.independent h_z_pow_mem hκ.2 h_nonneg_expression
  obtain ⟨-, h_valuation_nonzero, val_nonzero_result, h_phi_eq_sum⟩ := valuation_nonzero_on_invertible_pair hG hS 𝒜.independent h_z_pow_mem hφ phi_bound
  obtain ⟨⟨i₀, hi₀⟩, ⟨l₀, hl₀⟩, hO⟩ := h_transpose_commute k V (𝒜.U i) s g (𝒜.t i) 𝒜.τ shift_deriv K φ κ Y W c h j hU
    (𝒜.psi_eval_dense_set_cover_map i) homogeneous_poly_deriv_at_zero hK hκ.1 hYW hY hW
  have : Nonempty (Fin g) := ⟨l₀⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => w.norm (z.val (j l)))
    ⟨l₀, Finset.mem_univ _⟩
  have h_norm_pos : 0 < w.norm (z.val (j l₀)) :=
    hpos _ (valuation_nonzero_on_invertible_pair hG hS 𝒜.independent h_z_pow_mem (h_coeff_vanishes l₀).2 hl₀).2.2.2
  have hjl : j l ≠ 0 := by
    intro h0
    have := hl l₀ (Finset.mem_univ _)
    rw [h0, val_zero_is_zero_height_valuation_inequalities, ((hm w 0 0).2.2.2.1).mpr rfl] at this
    linarith
  obtain ⟨-, valuation_nonzero, h_valuation_nonzero_2, index_bound⟩ := valuation_nonzero_on_invertible_pair hG hS 𝒜.independent h_z_pow_mem (h_coeff_vanishes l).2 hjl
  have h_sup_norm_eq : (⨆ l', w.norm (z.val (j l'))) = w.norm (z.val (j l)) :=
    le_antisymm (ciSup_le fun l' => hl l' (Finset.mem_univ _))
      (le_ciSup (f := fun l' => w.norm (z.val (j l'))) (Set.finite_range _).bddAbove l)
  set b : Fin g → V.K := fun i' => (κ / (φ * j l)) ^ c.den * h i' ^ c.num with b_def_3
  have hbs : ∀ i', bounded_dependence_with_constant (triple_iterate_succ G g) 𝒜.τ (b i') := fun i' =>
    evaluation_divisibility_monotone h2g (height_ratio_product_bound hS 𝒜.independent (by omega) hκ.2 hφ (h_coeff_vanishes i').1 (h_coeff_vanishes l).2 phi_bound hjl)
  have corollary_Q : b i₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero h_nonneg_expression (mul_ne_zero phi_bound hjl))) (pow_ne_zero _ hi₀)
  obtain ⟨u, i', hu, left_kernel_of_one_minus_eps, hle⟩ := shift_span_pair_third (triple_iterate_succ G g) (construct_pair_from_basis 𝒜 shift_deriv) (index_shift_succ_schwarz_lemma_height_bounds 𝒜) s g c.den (𝒜.t i) b
    (degree_bound_from_schwarz_lemma_height_bounds h𝒜 (helper_function_ordering hG (fun _ _ => 0) g 0).1 shift_deriv) (dual_basis_property_schwarz_lemma_height_bounds 𝒜 shift_deriv homogeneous_poly_deriv_at_zero)
    (by have := h𝒜.1; omega) hg1 (by omega) (fun l' => evaluation_divisibility_monotone hg1 (h𝒜.2 i l')) hbs ⟨i₀, corollary_Q⟩
    (fun O h_comap_bound h_nonvanish_4 => hO l hjl O h_comap_bound h_nonvanish_4) F z w hz hb
  refine ⟨u, hu, left_kernel_of_one_minus_eps, ?_⟩
  have x_minus_base : h i' ∈ z.A := h_z_pow_mem _ (evaluation_divisibility_monotone h_g_dominates (h_coeff_vanishes i').1)
  have rank_composition_eq : b i' = (κ * φ⁻¹ * (j l)⁻¹) ^ c.den * h i' ^ c.num := by
    rw [b_def_3, div_eq_mul_inv, mul_inv, ← mul_assoc]
  have h_coeff_bounded : κ * φ⁻¹ * (j l)⁻¹ ∈ z.A := mul_mem (mul_mem h_kappa h_valuation_nonzero) valuation_nonzero
  have hbv : z.val (b i') = (z.val κ / z.val φ * (z.val (j l))⁻¹) ^ c.den * z.val (h i') ^ c.num := by
    rw [rank_composition_eq, valuation_preserves_multiplication_algebraic_independence_derivations_2 z (pow_mem h_coeff_bounded _) (pow_mem x_minus_base _), val_of_power z h_coeff_bounded, val_of_power z x_minus_base,
      valuation_preserves_multiplication_algebraic_independence_derivations_2 z (mul_mem h_kappa h_valuation_nonzero) valuation_nonzero, valuation_preserves_multiplication_algebraic_independence_derivations_2 z h_kappa h_valuation_nonzero, val_nonzero_result, h_valuation_nonzero_2, div_eq_mul_inv]
  have number_field_height_bound_main : w.norm (z.val (b i')) =
      (w.norm (z.val κ / z.val φ) * (w.norm (z.val (j l)))⁻¹) ^ c.den * w.norm (z.val (h i')) ^ c.num := by
    rw [hbv, (hm w ((z.val κ / z.val φ * (z.val (j l))⁻¹) ^ c.den) (z.val (h i') ^ c.num)).1,
      norm_of_power hPL, norm_of_power hPL, (hm w (z.val κ / z.val φ) (z.val (j l))⁻¹).1,
      (hm w (z.val (j l)) (z.val (j l))).2.1]
  have hle' : 1 ≤ w.bound (bound_factorial (G (triple_iterate_succ G g))) *
      (w.norm (z.val (b i')) * w.norm (z.val ((construct_pair_from_basis 𝒜 shift_deriv).determinant_ratio u)) ^ c.den) := hle
  rw [number_field_height_bound_main] at hle'
  have hH : w.norm (z.val (h i')) ≤ ⨆ l', w.norm (z.val (h l')) :=
    le_ciSup (f := fun l' => w.norm (z.val (h l'))) (Set.finite_range _).bddAbove i'
  have key := log_inequality_from_product_bound_height_valuation_inequalities (hpos _ (div_ne_zero h_extra_bound_6 h_phi_eq_sum)) (hpos _ index_bound) (hm w _ 0).2.2.1 (hm w _ 0).2.2.1 hH
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure w _ 1).1 c.den_pos hle'
  rw [h_sup_norm_eq, NNRat.cast_def]
  exact key

end bounded_height_framework.distance_completeness.geometric_height_bound_statements.schwarz_lemma_height_bounds

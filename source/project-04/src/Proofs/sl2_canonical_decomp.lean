module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.NumberTheory.Divisors

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix
open scoped MatrixGroups

def reduced_fraction_pairs (M : ℕ) : Finset (ℕ × ℕ) :=
  (M.divisors ×ˢ Finset.range M).filter fun x => x.2 < x.1

def canonical_matrix_from_pair (M : ℕ) (x : ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(x.1 : ℤ), (x.2 : ℤ); 0, ((M / x.1 : ℕ) : ℤ)]

private theorem mem_reduced_fraction_pairs_iff {M : ℕ} {x : ℕ × ℕ} :
    x ∈ reduced_fraction_pairs M ↔ x.1 ∣ M ∧ M ≠ 0 ∧ x.2 < M ∧ x.2 < x.1 := by
  simp [reduced_fraction_pairs, Nat.mem_divisors, and_assoc]

theorem canonical_matrix_det_eq_M {M : ℕ} {x : ℕ × ℕ} (hx : x ∈ reduced_fraction_pairs M) : (canonical_matrix_from_pair M x).det = M := by
  obtain ⟨hdvd, -, -, -⟩ := mem_reduced_fraction_pairs_iff.mp hx
  rw [canonical_matrix_from_pair, Matrix.det_fin_two_of]
  simp only [mul_zero, sub_zero]
  exact_mod_cast Nat.mul_div_cancel' hdvd

theorem matrix_sl2_decomposition {M : ℕ} (hM : 0 < M) (Z : Matrix (Fin 2) (Fin 2) ℤ) (morphism_evaluation_at_points : Z.det = M) :
    ∃ x ∈ reduced_fraction_pairs M, ∃ γ : SL(2, ℤ), Z = canonical_matrix_from_pair M x * γ.1 := by
  have det_bound_divisibility : Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0 = M := by rw [← morphism_evaluation_at_points, Matrix.det_fin_two]
  have h_bezout := Int.gcd_eq_gcd_ab (Z 1 0) (Z 1 1)
  obtain ⟨c', hc'⟩ : ((Z 1 0).gcd (Z 1 1) : ℤ) ∣ Z 1 0 := Int.gcd_dvd_left ..
  obtain ⟨d', hd'⟩ : ((Z 1 0).gcd (Z 1 1) : ℤ) ∣ Z 1 1 := Int.gcd_dvd_right ..
  have hg0 : (0 : ℤ) ≤ ((Z 1 0).gcd (Z 1 1) : ℤ) := Int.natCast_nonneg _
  generalize ((Z 1 0).gcd (Z 1 1) : ℤ) = g at h_bezout hc' hd' hg0
  generalize Int.gcdA (Z 1 0) (Z 1 1) = A at h_bezout
  generalize Int.gcdB (Z 1 0) (Z 1 1) = B at h_bezout
  have h_m_eq_product : (M : ℤ) = (Z 0 0 * d' - Z 0 1 * c') * g := by
    rw [← det_bound_divisibility, hc', hd']
    ring
  have m_pos_x : (0 : ℤ) < M := by exact_mod_cast hM
  have hg : 0 < g := by
    rcases hg0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h_m_eq_product
      omega
  have ha : 0 < Z 0 0 * d' - Z 0 1 * c' := by nlinarith
  generalize a_norm_sq : Z 0 0 * d' - Z 0 1 * c' = a at h_m_eq_product ha
  have hunit : c' * A + d' * B = 1 := by
    have h1 : g * (c' * A + d' * B) = g * 1 := by rw [hc', hd'] at h_bezout; linear_combination -h_bezout
    exact mul_left_cancel₀ hg.ne' h1
  set b : ℤ := Z 0 0 * A + Z 0 1 * B with hb
  set k : ℤ := -(b / a) with hk
  let S : SL(2, ℤ) := ⟨!![d', A + d' * k; -c', B - c' * k], by
    rw [Matrix.det_fin_two_of]
    linear_combination hunit⟩
  have hr0 : 0 ≤ b % a := Int.emod_nonneg _ ha.ne'
  have hr1 : b % a < a := Int.emod_lt_of_pos _ ha
  have haM : a ≤ M := by nlinarith
  have h_mod_eq_g : ((M / a.toNat : ℕ) : ℤ) = g := by
    have hM' : M = a.toNat * g.toNat := by
      have : ((a.toNat * g.toNat : ℕ) : ℤ) = M := by
        push_cast
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hg.le, h_m_eq_product]
      exact_mod_cast this.symm
    rw [hM', Nat.mul_div_cancel_left _ (by omega)]
    exact Int.toNat_of_nonneg hg.le
  have hmem : (a.toNat, (b % a).toNat) ∈ reduced_fraction_pairs M := by
    have hM' : M = a.toNat * g.toNat := by
      have : ((a.toNat * g.toNat : ℕ) : ℤ) = M := by
        push_cast
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hg.le, h_m_eq_product]
      exact_mod_cast this.symm
    refine mem_reduced_fraction_pairs_iff.mpr ⟨⟨g.toNat, hM'⟩, hM.ne', ?_, ?_⟩ <;> simp only <;> omega
  have hH : canonical_matrix_from_pair M (a.toNat, (b % a).toNat) = !![a, b % a; 0, g] := by
    rw [canonical_matrix_from_pair]
    simp only [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hr0, h_mod_eq_g]
  have hZS : Z * S.1 = canonical_matrix_from_pair M (a.toNat, (b % a).toNat) := by
    rw [hH]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two, Int.emod_def]
    · linear_combination a_norm_sq
    · linear_combination -hb + k * a_norm_sq + a * hk
    · linear_combination d' * hc' - c' * hd'
    · linear_combination -h_bezout + k * (d' * hc' - c' * hd')
  refine ⟨_, hmem, S⁻¹, ?_⟩
  rw [← hZS, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]

theorem canonical_representative_unique {M : ℕ} {x y : ℕ × ℕ} (hx : x ∈ reduced_fraction_pairs M) (hy : y ∈ reduced_fraction_pairs M)
    (γ : SL(2, ℤ)) (h : canonical_matrix_from_pair M x * γ.1 = canonical_matrix_from_pair M y) : x = y := by
  obtain ⟨hxd, omega1_relation, h_reduced_fraction_2, h_last_cond⟩ := mem_reduced_fraction_pairs_iff.mp hx
  obtain ⟨h_directed, -, h_reduced_fraction, h_frac_eq⟩ := mem_reduced_fraction_pairs_iff.mp hy
  have hex : 0 < M / x.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero omega1_relation) hxd) (by omega)
  have h_vanishing_6 : 0 < M / y.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero omega1_relation) h_directed) (by omega)
  have det_bound_divisibility : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.2
  have block_matrix_product_first_entry := congrFun (congrFun h 0) 0
  have h_upper_unipotent_apply := congrFun (congrFun h 0) 1
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun h 1) 0
  have h_block_one := congrFun (congrFun h 1) 1
  simp only [canonical_matrix_from_pair, Int.natCast_ediv, Fin.isValue, Matrix.mul_apply, of_apply, cons_val',
    cons_val_fin_one, cons_val_zero, Fin.sum_univ_two, cons_val_one, zero_mul, zero_add,
    mul_eq_zero] at block_matrix_product_first_entry h_upper_unipotent_apply frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant h_block_one
  have hex' : (0 : ℤ) < (M : ℤ) / (x.1 : ℤ) := by exact_mod_cast hex
  have h_pos_div : (0 : ℤ) < (M : ℤ) / (y.1 : ℤ) := by exact_mod_cast h_vanishing_6
  have hr : γ.1 1 0 = 0 := frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant.resolve_left hex'.ne'
  rw [hr, mul_zero, sub_zero] at det_bound_divisibility
  rw [hr, mul_zero, add_zero] at block_matrix_product_first_entry
  have hs : 0 < γ.1 1 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hp : 0 < γ.1 0 0 := by nlinarith
  have hs1 : γ.1 1 1 = 1 := by nlinarith
  have hp1 : γ.1 0 0 = 1 := by nlinarith
  rw [hp1, mul_one] at block_matrix_product_first_entry
  rw [hs1, mul_one] at h_upper_unipotent_apply
  have h21 : (x.2 : ℤ) < x.1 := by exact_mod_cast h_last_cond
  have e_diff_ne_zero : (y.2 : ℤ) < y.1 := by exact_mod_cast h_frac_eq
  have h_nonneg_5 : (0 : ℤ) ≤ x.2 := Int.natCast_nonneg _
  have h_y2_nonneg : (0 : ℤ) ≤ y.2 := Int.natCast_nonneg _
  have hq : γ.1 0 1 = 0 := by
    rcases lt_trichotomy (γ.1 0 1) 0 with hq | hq | hq
    · nlinarith
    · exact hq
    · nlinarith
  rw [hq, mul_zero, zero_add] at h_upper_unipotent_apply
  exact Prod.ext (by exact_mod_cast block_matrix_product_first_entry) (by exact_mod_cast h_upper_unipotent_apply)

private noncomputable def canonical_pair_selector (M : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℤ) : ℕ × ℕ :=
  Classical.epsilon fun x => x ∈ reduced_fraction_pairs M ∧ ∃ γ : SL(2, ℤ), Z = canonical_matrix_from_pair M x * γ.1

private theorem canonical_pair_selector_spec {M : ℕ} (hM : 0 < M) {Z : Matrix (Fin 2) (Fin 2) ℤ}
    (morphism_evaluation_at_points : Z.det = M) :
    canonical_pair_selector M Z ∈ reduced_fraction_pairs M ∧ ∃ γ : SL(2, ℤ), Z = canonical_matrix_from_pair M (canonical_pair_selector M Z) * γ.1 := by
  obtain ⟨x, hx, γ, h⟩ := matrix_sl2_decomposition hM Z morphism_evaluation_at_points
  exact Classical.epsilon_spec (p := fun x => x ∈ reduced_fraction_pairs M ∧ ∃ γ : SL(2, ℤ),
    Z = canonical_matrix_from_pair M x * γ.1) ⟨x, hx, γ, h⟩

private theorem mod_pair_inverse_composition {M : ℕ} (hM : 0 < M) (g : SL(2, ℤ)) {x : ℕ × ℕ}
    (hx : x ∈ reduced_fraction_pairs M) :
    canonical_pair_selector M (g⁻¹.1 * canonical_matrix_from_pair M (canonical_pair_selector M (g.1 * canonical_matrix_from_pair M x))) = x := by
  obtain ⟨hy, h_gamma_lt, h1⟩ := canonical_pair_selector_spec hM (Z := g.1 * canonical_matrix_from_pair M x)
    (by rw [Matrix.det_mul, g.2, one_mul, canonical_matrix_det_eq_M hx])
  generalize canonical_pair_selector M (g.1 * canonical_matrix_from_pair M x) = y at hy h1 ⊢
  obtain ⟨hz, h_intro_79, h2⟩ := canonical_pair_selector_spec hM (Z := g⁻¹.1 * canonical_matrix_from_pair M y)
    (by rw [Matrix.det_mul, (g⁻¹).2, one_mul, canonical_matrix_det_eq_M hy])
  generalize canonical_pair_selector M (g⁻¹.1 * canonical_matrix_from_pair M y) = z at hz h2 ⊢
  apply canonical_representative_unique hz hx (h_intro_79 * h_gamma_lt)
  calc canonical_matrix_from_pair M z * (h_intro_79 * h_gamma_lt).1 = canonical_matrix_from_pair M z * h_intro_79.1 * h_gamma_lt.1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    _ = g⁻¹.1 * (canonical_matrix_from_pair M y * h_gamma_lt.1) := by rw [← h2, Matrix.mul_assoc]
    _ = canonical_matrix_from_pair M x := by
        rw [← h1, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

theorem sum_invariant_under_sl2_action {β : Type*} [AddCommMonoid β] {M : ℕ} (hM : 0 < M)
    (Φ : Matrix (Fin 2) (Fin 2) ℤ → β)
    (hΦ : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ, Z.det = M → ∀ γ : SL(2, ℤ), Φ (Z * γ.1) = Φ Z)
    (g : SL(2, ℤ)) :
    ∑ x ∈ reduced_fraction_pairs M, Φ (g.1 * canonical_matrix_from_pair M x) = ∑ x ∈ reduced_fraction_pairs M, Φ (canonical_matrix_from_pair M x) := by
  refine Finset.sum_nbij' (fun x => canonical_pair_selector M (g.1 * canonical_matrix_from_pair M x))
    (fun y => canonical_pair_selector M (g⁻¹.1 * canonical_matrix_from_pair M y)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (canonical_pair_selector_spec hM (by rw [Matrix.det_mul, g.2, one_mul, canonical_matrix_det_eq_M hx])).1
  · intro y hy
    exact (canonical_pair_selector_spec hM (by rw [Matrix.det_mul, (g⁻¹).2, one_mul, canonical_matrix_det_eq_M hy])).1
  · intro x hx
    exact mod_pair_inverse_composition hM g hx
  · intro y hy
    have := mod_pair_inverse_composition hM g⁻¹ hy
    rwa [inv_inv] at this
  · intro x hx
    obtain ⟨hy, γ, h⟩ := canonical_pair_selector_spec hM (Z := g.1 * canonical_matrix_from_pair M x)
      (by rw [Matrix.det_mul, g.2, one_mul, canonical_matrix_det_eq_M hx])
    exact (congrArg Φ h).trans (hΦ _ (canonical_matrix_det_eq_M hy) γ)

noncomputable def matrix_action_on_upper_half_plane (Z : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) : ℍ :=
  ofComplex (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ))

private theorem linear_form_nonzero_on_upper_half_plane {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) (τ : ℍ) : (u : ℂ) * τ + v ≠ 0 := by
  intro h0
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h0
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
  have hu : (u : ℝ) = 0 := by
    rcases mul_eq_zero.mp hasFDeriv_im_of_hasDerivAt with h1 | h1
    · exact h1
    · exact absurd h1 τ.im_pos.ne'
  rw [hu, zero_mul, zero_add] at hasFDeriv_re_of_hasDerivAt
  have hu' : u = 0 := by exact_mod_cast hu
  have hv' : v = 0 := by exact_mod_cast hasFDeriv_re_of_hasDerivAt
  rcases h with h | h <;> contradiction

private theorem mobius_denominator_nonzero_valuation_height_bounds_5_2 {Z : Matrix (Fin 2) (Fin 2) ℤ} (morphism_evaluation_at_points : Z.det ≠ 0) (τ : ℍ) :
    (Z 0 0 : ℂ) - Z 1 0 * τ ≠ 0 := by
  have h : -Z 1 0 ≠ 0 ∨ Z 0 0 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply morphism_evaluation_at_points
    rw [Matrix.det_fin_two, neg_eq_zero.mp hc.1, hc.2]
    ring
  have := linear_form_nonzero_on_upper_half_plane h τ
  push_cast at this
  convert this using 1
  ring

private theorem mobius_imaginary_part_formula_valuation_height_bounds_5 (Z : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ)).im =
      (Z.det : ℝ) * τ.im / Complex.normSq ((Z 0 0 : ℂ) - Z 1 0 * τ) := by
  rw [Complex.div_im, Matrix.det_fin_two]
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero]
  push_cast
  rw [UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  ring

theorem matrix_action_complex_representation {Z : Matrix (Fin 2) (Fin 2) ℤ} (morphism_evaluation_at_points : 0 < Z.det) (τ : ℍ) :
    (matrix_action_on_upper_half_plane Z τ : ℂ) = ((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ) := by
  have hasFDeriv_im_of_hasDerivAt : 0 < (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ)).im := by
    rw [mobius_imaginary_part_formula_valuation_height_bounds_5]
    have hd : (0 : ℝ) < Z.det := by exact_mod_cast morphism_evaluation_at_points
    exact div_pos (mul_pos hd τ.im_pos) (Complex.normSq_pos.mpr (mobius_denominator_nonzero_valuation_height_bounds_5_2 morphism_evaluation_at_points.ne' τ))
  rw [matrix_action_on_upper_half_plane, ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]

private theorem complex_fraction_simplify_plus (N D p q r s : ℂ) (hD : D ≠ 0) :
    (p * (N / D) + q) / (r * (N / D) + s) = (p * N + q * D) / (r * N + s * D) := by
  rw [show p * (N / D) + q = (p * N + q * D) / D by field_simp,
    show r * (N / D) + s = (r * N + s * D) / D by field_simp, div_div_div_cancel_right₀ hD]

private theorem complex_fraction_simplify_minus (N D a b c d : ℂ) (hD : D ≠ 0) :
    (d * (N / D) - b) / (a - c * (N / D)) = (d * N - b * D) / (a * D - c * N) := by
  rw [show d * (N / D) - b = (d * N - b * D) / D by field_simp,
    show a - c * (N / D) = (a * D - c * N) / D by field_simp, div_div_div_cancel_right₀ hD]

theorem mobius_mul_equiv_sl2_action {Z : Matrix (Fin 2) (Fin 2) ℤ} (morphism_evaluation_at_points : 0 < Z.det) (γ : SL(2, ℤ)) (τ : ℍ) :
    matrix_action_on_upper_half_plane (Z * γ.1) τ = γ⁻¹ • matrix_action_on_upper_half_plane Z τ := by
  have det_bound_divisibility : 0 < (Z * γ.1).det := by rw [Matrix.det_mul, γ.2, mul_one]; exact morphism_evaluation_at_points
  apply UpperHalfPlane.ext
  rw [matrix_action_complex_representation det_bound_divisibility, coe_specialLinearGroup_apply, matrix_action_complex_representation morphism_evaluation_at_points,
    complex_fraction_simplify_plus _ _ _ _ _ _ (mobius_denominator_nonzero_valuation_height_bounds_5_2 morphism_evaluation_at_points.ne' τ), Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  congr 1 <;> ring

theorem mobius_sl2_invariance {Z : Matrix (Fin 2) (Fin 2) ℤ} (morphism_evaluation_at_points : 0 < Z.det) (g : SL(2, ℤ)) (τ : ℍ) :
    matrix_action_on_upper_half_plane (g.1 * Z) (g • τ) = matrix_action_on_upper_half_plane Z τ := by
  have det_bound_divisibility : 0 < (g.1 * Z).det := by rw [Matrix.det_mul, g.2, one_mul]; exact morphism_evaluation_at_points
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  have hD : (g.1 1 0 : ℂ) * τ + g.1 1 1 ≠ 0 := by
    refine linear_form_nonzero_on_upper_half_plane ?_ τ
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hg
    simp at hg
  apply UpperHalfPlane.ext
  rw [matrix_action_complex_representation det_bound_divisibility, coe_specialLinearGroup_apply, matrix_action_complex_representation morphism_evaluation_at_points]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [complex_fraction_simplify_minus _ _ _ _ _ _ hD]
  have g_plus_two_le_error : (g.1 0 0 : ℂ) * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by exact_mod_cast hg
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  congr 1
  · linear_combination ((Z 1 1 : ℂ) * τ - Z 0 1) * g_plus_two_le_error
  · linear_combination ((Z 0 0 : ℂ) - Z 1 0 * τ) * g_plus_two_le_error

end valuation_height_bounds_4

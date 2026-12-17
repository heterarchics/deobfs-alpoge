module

public import Proofs.shear_matrix_node_polynomials
public import Proofs.resultant_multiplicativity
public import Proofs.poly_coeff_truncation
public import Proofs.padic_val_matrix_rel
public import Proofs.measurable_weight_convexity

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.Loc.padic_localization_relations

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial
open scoped ENNReal

variable {A : matroid_structure_entropy_decomposition_determinant_3}

theorem padic_val_int_of_power (ℓ : Nat.Primes) (c : ℤ) (n : ℕ) :
    padicValInt ℓ (c ^ n) = n * padicValInt ℓ c := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  simp only [padicValInt, Int.natAbs_pow]
  exact padicValNat.pow _ n

open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub matrix_bundle Poly in
theorem polynomial_map_bound (ℓ : Nat.Primes) {b : ℕ} {L : (A.pl ℓ).T.Sub (Fin b)}
    (hX : L.map (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X : ℤ[X]) b b) ≤ L) (p : ℤ[X]) : L.map (poly_coeff_matrix_matrix_step_filtration_foundations p b b) ≤ L := by
  letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
  have hX' := Sub.map_le_iff_le_comap_2.1 hX
  rw [Sub.map_le_iff_le_comap_2]
  have hC : ∀ c : ℤ, L ≤ L.preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (C c) b b) := fun c => Sub.map_le_iff_le_comap_2.1 (by
    rw [resultant_constant]
    exact (Sub.map_smul_le c 1 L).trans (Sub.map_one_eq_self L).le)
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq =>
    have e : poly_coeff_matrix_matrix_step_filtration_foundations (p + q) b b = poly_coeff_matrix_matrix_step_filtration_foundations p b b + poly_coeff_matrix_matrix_step_filtration_foundations q b b := by
      ext r i
      simp [poly_coeff_matrix_matrix_step_filtration_foundations, add_mul]
    rw [e, Sub.le_iff_forall_b_le]
    intro x hx
    rw [Sub.mem_preimage_iff_x, matrix_vec_mul_add]
    exact add_mem (Sub.mem_preimage_iff_x.1 (Sub.le_iff_forall_b_le.1 hp hx)) (Sub.mem_preimage_iff_x.1 (Sub.le_iff_forall_b_le.1 hq hx))
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, resultant_mul, Sub.le_iff_forall_b_le]
    intro x hx
    rw [Sub.mem_preimage_iff_x, tensor_action_mul]
    exact Sub.mem_preimage_iff_x.1 (Sub.le_iff_forall_b_le.1 h (Sub.mem_preimage_iff_x.1 (Sub.le_iff_forall_b_le.1 hX' hx)))

open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub matrix_bundle in
theorem rel_additive_under_polynomial_product (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (left_kernel_of_one_minus_eps : (J.map (matrix_map_int_to_ring ℚ (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {p : ℤ[X]}
    (hp : p.coeff 0 ≠ 0) (q : ℤ[X]) :
    (A.pl ℓ).T.rel (A.stab_preserved_under ℓ J) ((A.stab_preserved_under ℓ J).map (poly_coeff_matrix_matrix_step_filtration_foundations (p * q) b b)) =
      (A.pl ℓ).T.rel (A.stab_preserved_under ℓ J) ((A.stab_preserved_under ℓ J).map (poly_coeff_matrix_matrix_step_filtration_foundations p b b)) +
        (A.pl ℓ).T.rel (A.stab_preserved_under ℓ J) ((A.stab_preserved_under ℓ J).map (poly_coeff_matrix_matrix_step_filtration_foundations q b b)) := by
  have hX : (A.stab_preserved_under ℓ J).map (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X : ℤ[X]) b b) ≤ A.stab_preserved_under ℓ J :=
    (A.homomorphism_commutes_with_map ℓ _ J).trans ((A.stab_preserved_under ℓ).mono left_kernel_of_one_minus_eps)
  have h_local_bound : A.stab_preserved_under ℓ J ∈ (A.pl ℓ).T.C (Fin b) := (A.approx_dual_basis ℓ J).1.1
  have hinj : Function.Injective (poly_coeff_matrix_matrix_step_filtration_foundations p b b).mulVec :=
    entropy_decomposition_determinant.shifted_submodule_shift.nonsingular_matrix_mulvec_injective (by rw [resultant_det]; exact pow_ne_zero _ hp)
  rw [resultant_mul, ← Sub.sub_map_map_comp,
    (A.pl ℓ).T.rel_add (Sub.sub_map_mono _ (polynomial_map_bound ℓ hX q)) (polynomial_map_bound ℓ hX p),
    entropy_decomposition_determinant.shifted_submodule_shift.rel_preserved_under_injective_map A ℓ hinj h_local_bound ((A.pl ℓ).T.map_preserves _ _ h_local_bound)]

open matrix_bundle in
theorem padic_val_of_int_map_relation (ℓ : Nat.Primes) {b : ℕ} (J : A.M.Sub (Fin b)) {c : ℤ} (hc : c ≠ 0) :
    (A.pl ℓ).T.rel (A.stab_preserved_under ℓ J) ((A.stab_preserved_under ℓ J).map (poly_coeff_matrix_matrix_step_filtration_foundations (C c) b b)) =
      ENNReal.ofReal (padicValInt ℓ c * finite_strict_complete_distance.is_pow_of_succ J) := by
  obtain ⟨hpure, hrk⟩ := A.approx_dual_basis ℓ J
  rw [resultant_constant, A.cross_rel ℓ _ hpure.1 c hc, hpure.rel_scaled_by_t (Nat.cast_nonneg _), hrk]

theorem padic_val_of_poly_map_relation (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (left_kernel_of_one_minus_eps : (J.map (matrix_map_int_to_ring ℚ (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {f : ℤ[X]}
    (hf : f.coeff 0 ≠ 0) :
    (A.pl ℓ).T.rel (A.stab_preserved_under ℓ J) ((A.stab_preserved_under ℓ J).map (poly_coeff_matrix_matrix_step_filtration_foundations f b b)) =
      ENNReal.ofReal (padicValInt ℓ (f.coeff 0) * finite_strict_complete_distance.is_pow_of_succ J) := by
  set τ : ℤ[X] → ℝ≥0∞ := fun p => (A.pl ℓ).T.rel (A.stab_preserved_under ℓ J) ((A.stab_preserved_under ℓ J).map (poly_coeff_matrix_matrix_step_filtration_foundations p b b))
    with h_tau_def
  set v : ℕ := padicValInt ℓ (f.coeff 0) with h_composed_bound
  set a : ℝ≥0∞ := ENNReal.ofReal (v * finite_strict_complete_distance.is_pow_of_succ J) with a_norm_sq
  have ha : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc_le_n : ∀ (c : ℤ) (n : ℕ), c ≠ 0 → padicValInt ℓ c = n * v → τ (C c) = n * a := by
    intro c n hc h_s_c_ne_zero
    simp only [h_tau_def]
    rw [padic_val_of_int_map_relation ℓ J hc, h_s_c_ne_zero, a_norm_sq, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  have jacobian_eq : ∀ p q : ℤ[X], (∀ i < b, p.coeff i = q.coeff i) → τ p = τ q := by
    intro p q h
    simp only [h_tau_def, matrix_bundle.resultant_congr_coeff h]
  have hmul : ∀ p q : ℤ[X], p.coeff 0 ≠ 0 → τ (p * q) = τ p + τ q := fun p q hp =>
    rel_additive_under_polynomial_product ℓ left_kernel_of_one_minus_eps hp q
  have bound_monotone_exponent : ∀ (p : ℤ[X]) (n : ℕ), p.coeff 0 ≠ 0 → padicValInt ℓ (p.coeff 0) = n * v →
      τ p ≤ (b * n : ℕ) * a := by
    intro p n hp h_selector_def
    obtain ⟨r, hr⟩ := Poly.truncation_polynomial_existence p b
    have h1 : τ (p * r) = τ (C (p.coeff 0 ^ b)) := jacobian_eq _ _ fun i hi => by
      rw [hr i hi, coeff_C]
    rw [hmul p r hp, hc_le_n _ (b * n) (pow_ne_zero _ hp) (by rw [padic_val_int_of_power ℓ _, h_selector_def]; push_cast; ring)]
      at h1
    rw [← h1]
    exact le_self_add
  have rational_in_zmultiples_implies_zero : ∀ k : ℕ, (f ^ k).coeff 0 ≠ 0 := fun k => by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ hf
  have house_pow_le_pow_house : ∀ k : ℕ, τ (f ^ k) = k * τ f := by
    intro k
    induction k with
    | zero =>
      have h0 : τ (f ^ 0) = τ (C 1) := jacobian_eq _ _ fun i _ => by simp
      rw [h0, hc_le_n 1 0 one_ne_zero (by simp)]
      simp
    | succ k ih =>
      rw [pow_succ, hmul _ _ (rational_in_zmultiples_implies_zero k), ih]
      push_cast
      ring
  have hbounds : ∀ k : ℕ, b ≤ k → 1 ≤ k →
      ((k + 1 - b : ℕ) : ℝ≥0∞) * a ≤ k * τ f ∧ (k : ℝ≥0∞) * τ f ≤ ((k + 1 - b + b * (b - 1) : ℕ) : ℝ≥0∞) * a := by
    intro k h_dim_bound _
    obtain ⟨q, zero_character_bounded_denominator, hq⟩ := Poly.power_coefficient_factorization f h_dim_bound
    have hc : f.coeff 0 ^ (k + 1 - b) ≠ 0 := pow_ne_zero _ hf
    have h_res_eq_zero : q.coeff 0 ≠ 0 := by rw [zero_character_bounded_denominator]; exact pow_ne_zero _ hf
    have h1 : τ (f ^ k) = τ (C (f.coeff 0 ^ (k + 1 - b)) * q) := jacobian_eq _ _ hq
    rw [house_pow_le_pow_house, hmul _ _ (by rw [coeff_C_zero]; exact hc),
      hc_le_n _ (k + 1 - b) hc (by rw [padic_val_int_of_power ℓ _])] at h1
    have h2 := bound_monotone_exponent q (b - 1) h_res_eq_zero (by rw [zero_character_bounded_denominator, padic_val_int_of_power ℓ _])
    rw [h1]
    refine ⟨le_self_add, ?_⟩
    rw [Nat.cast_add, add_mul]
    exact add_le_add le_rfl h2
  set K : ℕ := b + 1
  have hfin : τ f ≠ ⊤ := by
    obtain ⟨-, h⟩ := hbounds K (by omega) (by omega)
    intro htop
    rw [htop, ENNReal.mul_top (by exact_mod_cast (show K ≠ 0 by omega))] at h
    exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ha) (top_le_iff.1 h)
  change τ f = a
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal ha]
  congr 1
  set t := (τ f).toReal
  set α := a.toReal
  have finrank_eq_2 : ∀ k : ℕ, K ≤ k → ((k : ℝ) + 1 - b) * α ≤ k * t ∧ k * t ≤ ((k : ℝ) + 1 - b + b * (b - 1)) * α := by
    intro k hk
    obtain ⟨h1, h2⟩ := hbounds k (by omega) (by omega)
    have e1 : (((k + 1 - b : ℕ) : ℝ≥0∞) * a).toReal = ((k : ℝ) + 1 - b) * α := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_sub (by omega)]
      push_cast
      ring
    have e2 : (((k + 1 - b + b * (b - 1) : ℕ) : ℝ≥0∞) * a).toReal = ((k : ℝ) + 1 - b + b * (b - 1)) * α := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        rw [Nat.mul_zero, Nat.add_zero, Nat.cast_sub (by omega)]
        push_cast
        ring
      · rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hb]
        push_cast
        ring
    have eval_rename_sum_inr_eq_aeval_map : ((k : ℝ≥0∞) * τ f).toReal = k * t := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    constructor
    · rw [← e1, ← eval_rename_sum_inr_eq_aeval_map]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) h1
    · rw [← e2, ← eval_rename_sum_inr_eq_aeval_map]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ha) h2
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  set integral_valuation_lift : ℝ := (b : ℝ) * (b - 1) * α + (b + 1) * α + 1
  have c_pos : 0 < integral_valuation_lift := by
    have : 0 ≤ (b : ℝ) * (b - 1) * α + (b + 1) * α := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        norm_num [hα0]
      · have : (1 : ℝ) ≤ b := by exact_mod_cast hb
        positivity
    linarith
  have h_approx_bound_11 : ∀ k : ℕ, K ≤ k → k * |t - α| ≤ integral_valuation_lift := by
    intro k hk
    obtain ⟨h1, h2⟩ := finrank_eq_2 k hk
    rcases le_total α t with h | h
    · rw [abs_of_nonneg (by linarith)]
      nlinarith
    · rw [abs_of_nonpos (by linarith)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith
  by_contra kernel_nonzero_2
  have hpos : 0 < |t - α| := abs_pos.2 (sub_ne_zero.2 kernel_nonzero_2)
  obtain ⟨k, hk⟩ := exists_nat_gt (integral_valuation_lift / |t - α| + K)
  have from_membership : K ≤ k := by
    have : (K : ℝ) < k := by
      have : 0 ≤ integral_valuation_lift / |t - α| := div_nonneg c_pos.le hpos.le
      linarith
    exact_mod_cast this.le
  have h := h_approx_bound_11 k from_membership
  have : integral_valuation_lift < k * |t - α| := by
    have h3 : integral_valuation_lift / |t - α| < k := by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    rw [div_lt_iff₀ hpos] at h3
    linarith
  linarith

end spectral_character_approximation.arithmetic_geometry_heights.Loc.padic_localization_relations

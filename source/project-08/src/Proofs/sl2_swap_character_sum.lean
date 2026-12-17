module
public import Proofs.galois_modular_hypotheses

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

variable {p : ℕ}

private def det_two_by_two_valuation_height_bounds_5 (u v : Fin 2 → ZMod p) : ZMod p := u 0 * v 1 - u 1 * v 0

private theorem det_invariant_under_sl2_action (u v : Fin 2 → ZMod p) (g : SL(2, ZMod p)) :
    det_two_by_two_valuation_height_bounds_5 (u ᵥ* g.1) (v ᵥ* g.1) = det_two_by_two_valuation_height_bounds_5 u v := by
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  simp only [det_two_by_two_valuation_height_bounds_5, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (u 0 * v 1 - u 1 * v 0) * hg

private theorem matrix_unique_from_two_vectors [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : det_two_by_two_valuation_height_bounds_5 a b ≠ 0) {X Y : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (ha : a ᵥ* X = a ᵥ* Y) (hb : b ᵥ* X = b ᵥ* Y) : X = Y := by
  have ha0 := congrFun ha 0
  have imaginary_part_inequality := congrFun ha 1
  have corollary_Q := congrFun hb 0
  have hb1 := congrFun hb 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at ha0 imaginary_part_inequality corollary_Q hb1
  simp only [det_two_by_two_valuation_height_bounds_5] at hd
  ext i j
  fin_cases i <;> fin_cases j
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 0 0 - Y 0 0) = 0 := by
      linear_combination b 1 * ha0 - a 1 * corollary_Q
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 0 1 - Y 0 1) = 0 := by
      linear_combination b 1 * imaginary_part_inequality - a 1 * hb1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 1 0 - Y 1 0) = 0 := by
      linear_combination a 0 * corollary_Q - b 0 * ha0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 1 1 - Y 1 1) = 0 := by
      linear_combination a 0 * hb1 - b 0 * imaginary_part_inequality
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)

private noncomputable def swap_matrix (a b : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (det_two_by_two_valuation_height_bounds_5 a b)⁻¹ • !![a 0 * b 1 + a 1 * b 0, 2 * a 1 * b 1; -2 * a 0 * b 0,
    -(a 1 * b 0 + a 0 * b 1)]

private theorem swap_matrix_fixes_a [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : det_two_by_two_valuation_height_bounds_5 a b ≠ 0) : a ᵥ* swap_matrix a b = a := by
  have key := mul_inv_cancel₀ hd
  simp only [det_two_by_two_valuation_height_bounds_5] at key
  ext i
  fin_cases i
  · simp [swap_matrix, det_two_by_two_valuation_height_bounds_5, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination a 0 * key
  · simp [swap_matrix, det_two_by_two_valuation_height_bounds_5, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination a 1 * key

private theorem swap_matrix_negates_b [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : det_two_by_two_valuation_height_bounds_5 a b ≠ 0) : b ᵥ* swap_matrix a b = -b := by
  have key := mul_inv_cancel₀ hd
  simp only [det_two_by_two_valuation_height_bounds_5] at key
  ext i
  fin_cases i
  · simp [swap_matrix, det_two_by_two_valuation_height_bounds_5, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination (-b 0) * key
  · simp [swap_matrix, det_two_by_two_valuation_height_bounds_5, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination (-b 1) * key

private def commuting_or_anti_commuting_subgroup (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Subgroup SL(2, ZMod p) where
  carrier := {g | g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul] at hg hh ⊢
    rcases hg with hg | hg <;> rcases hh with hh | hh
    · left
      rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
    · right
      rw [Matrix.mul_assoc, hh, Matrix.mul_neg, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
    · right
      rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.neg_mul, Matrix.mul_assoc]
    · left
      rw [Matrix.mul_assoc, hh, Matrix.mul_neg, ← Matrix.mul_assoc, hg, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc]
  inv_mem' := by
    intro g hg
    have h1 : (g⁻¹).1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h2 : g.1 * (g⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rcases hg with hg | hg
    · left
      calc (g⁻¹).1 * J = (g⁻¹).1 * J * (g.1 * (g⁻¹).1) := by rw [h2, Matrix.mul_one]
        _ = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹).1 * (g.1 * J) * (g⁻¹).1 := by rw [hg]
        _ = J * (g⁻¹).1 := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    · right
      have hg' : J * g.1 = -(g.1 * J) := by rw [hg, neg_neg]
      calc (g⁻¹).1 * J = (g⁻¹).1 * J * (g.1 * (g⁻¹).1) := by rw [h2, Matrix.mul_one]
        _ = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹).1 * -(g.1 * J) * (g⁻¹).1 := by rw [hg']
        _ = -(J * (g⁻¹).1) := by
          rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]

open Classical in
private theorem character_sum_equality [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : orbit_sum_over_subgroup ρ (commuting_or_anti_commuting_subgroup J) φ = orbit_sum_weil_action ρ J φ := by
  unfold orbit_sum_over_subgroup orbit_sum_weil_action stabilizer_orbit_set
  congr 1
  ext g
  simp [commuting_or_anti_commuting_subgroup]

section good_family_preservation

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} [Fact p.Prime]

open Classical in
private theorem lift_basis_from_module {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W}
    {T : Fin 2 → weierstrass_points_algebraic_closure W} (he : full_p_torsion_embedding W p e) (hT : independent_p_torsion_pair W p T) :
    ∃ a b : Fin 2 → ZMod p, e a = T 0 ∧ e b = T 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ det_two_by_two_valuation_height_bounds_5 a b ≠ 0 := by
  obtain ⟨add_order_eq_n, hind, -⟩ := hT
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hmem : ∀ i, T i ∈ e.range := fun i =>
    he.2 _ (by rw [← add_order_eq_n i]; exact addOrderOf_nsmul_eq_zero _)
  obtain ⟨a, ha⟩ := hmem 0
  obtain ⟨b, hb⟩ := hmem 1
  have kernel_nonzero : ∀ i, T i ≠ 0 := fun i h => hp1 (by rw [← add_order_eq_n i, h, addOrderOf_zero])
  refine ⟨a, b, ha, hb, ?_, ?_, ?_⟩
  · rintro rfl
    exact kernel_nonzero 0 (by rw [← ha, map_zero])
  · rintro rfl
    exact kernel_nonzero 1 (by rw [← hb, map_zero])
  · intro hd
    apply hind
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact kernel_nonzero 0 (by rw [← ha, map_zero])
    obtain ⟨m, hm⟩ : ∃ m : ZMod p, b = m • a := by
      by_cases h0 : a 0 = 0
      · have h1 : a 1 ≠ 0 := by
          intro h1
          apply ha0
          ext i
          fin_cases i
          · exact h0
          · exact h1
        refine ⟨b 1 / a 1, ?_⟩
        have corollary_Q : b 0 = 0 := by
          simp only [det_two_by_two_valuation_height_bounds_5, h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
          exact hd.resolve_left h1
        ext i
        fin_cases i
        · simp [corollary_Q, h0]
        · simp [div_mul_cancel₀ _ h1]
      · refine ⟨b 0 / a 0, ?_⟩
        ext i
        fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · have : b 1 * a 0 = a 1 * b 0 := by
            simp only [det_two_by_two_valuation_height_bounds_5] at hd
            linear_combination hd
          simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination this
    rw [← hb, ← ha, hm, ← ZMod.natCast_zmod_val m, Nat.cast_smul_eq_nsmul, map_nsmul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

open Classical in
private theorem galois_equiv_implies_subgroup_membership {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W}
    {T : Fin 2 → weierstrass_points_algebraic_closure W} (he : full_p_torsion_embedding W p e) (hT : independent_p_torsion_pair W p T)
    {a b : Fin 2 → ZMod p} (ha : e a = T 0) (hb : e b = T 1) (hd : det_two_by_two_valuation_height_bounds_5 a b ≠ 0)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p))
    (hσ : ∀ v, galois_action_on_weierstrass_points W σ (e v) = e (v ᵥ* g.1)) : g ∈ commuting_or_anti_commuting_subgroup (swap_matrix a b) := by
  have height_bound_bilinear : ∀ (i : Fin 2) (u : Fin 2 → ZMod p), e u = T i →
      ∃ (j : Fin 2) (z : ℤ), u ᵥ* g.1 = z • ![a, b] j := by
    intro i u hu
    obtain ⟨j, hj⟩ := hT.2.2 σ i
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hj
    refine ⟨j, z, he.1 ?_⟩
    rw [← hσ, hu, ← hz, map_zsmul]
    congr 1
    fin_cases j
    · simpa using ha.symm
    · simpa using hb.symm
  obtain ⟨j, z, hz⟩ := height_bound_bilinear 0 a ha
  obtain ⟨j', z', hz'⟩ := height_bound_bilinear 1 b hb
  have h_shift_degree_eq := det_invariant_under_sl2_action a b g
  have a_sq_le_j := swap_matrix_fixes_a hd
  have h_det_product_inverse := swap_matrix_negates_b hd
  change _ ∨ _
  fin_cases j <;> fin_cases j' <;>
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hz hz' <;>
    rw [← Int.cast_smul_eq_zsmul (ZMod p)] at hz hz'
  · exfalso
    apply hd
    rw [← h_shift_degree_eq, hz, hz']
    simp only [det_two_by_two_valuation_height_bounds_5, Pi.smul_apply, smul_eq_mul]
    ring
  · left
    apply matrix_unique_from_two_vectors hd
    · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, a_sq_le_j, hz, Matrix.smul_vecMul, a_sq_le_j]
    · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, h_det_product_inverse, hz', Matrix.smul_vecMul, h_det_product_inverse,
        Matrix.neg_vecMul, hz', smul_neg]
  · right
    apply matrix_unique_from_two_vectors hd
    · rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hz,
        Matrix.smul_vecMul, h_det_product_inverse, a_sq_le_j, hz, smul_neg]
    · rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hz',
        Matrix.smul_vecMul, a_sq_le_j, h_det_product_inverse, Matrix.neg_vecMul, hz', neg_neg]
  · exfalso
    apply hd
    rw [← h_shift_degree_eq, hz, hz']
    simp only [det_two_by_two_valuation_height_bounds_5, Pi.smul_apply, smul_eq_mul]
    ring

end good_family_preservation

private def tower_double_exp_valuation_height_bounds_5 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem constant_equals_fibonacci_160 : security_parameter_bound = tower_double_exp_valuation_height_bounds_5 160 := rfl

private theorem tower_lower_bound_valuation_height_bounds_5 (k : ℕ) (hk : 20 ≤ k) : 2 ^ 2 ^ 20 ≤ tower_double_exp_valuation_height_bounds_5 k := by
  unfold tower_double_exp_valuation_height_bounds_5
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)

private theorem prime_lower_bound_valuation_height_bounds_5 (h : security_parameter_bound ≤ p) : 2 ^ 2 ^ 20 ≤ p := by
  rw [constant_equals_fibonacci_160] at h
  exact (tower_lower_bound_valuation_height_bounds_5 160 (by norm_num)).trans h

open Classical in
public theorem modular_construction_to_torsion_eigenvalue_dichotomy : implication_chain_to_conclusion := by
  intro h_intro_41 hS F _ _ W p n s k _ κ ρ T hΔ hp hType computable_bound log_bounded hT
  have h_det_norm_lower_bound : 2 ^ 2 ^ 20 ≤ p := prime_lower_bound_valuation_height_bounds_5 hp
  have h5 : (2 : ℕ) ^ 5 ≤ 2 ^ 2 ^ 20 :=
    Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h_pow_le_pow_7 : 20 ≤ p := ((by norm_num : (20 : ℕ) ≤ 2 ^ 5).trans h5).trans h_det_norm_lower_bound
  refine or_iff_not_imp_right.mpr fun hz => ?_
  push Not at hz
  obtain ⟨ι, τ, μ, infimum_related_value, kernel_nonzero⟩ := hz
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, h_ratio_in_oval⟩ :=
    h_intro_41 F W p n s k κ ρ ι τ μ hΔ h_pow_le_pow_7 hType computable_bound log_bounded infimum_related_value
  obtain ⟨a, b, ha, hb, ha0, corollary_Q, hd⟩ := lift_basis_from_module he hT
  have hsum : orbit_sum_weil_action ρ (swap_matrix a b) (theta_series_mod_p κ τ) ≠ 0 := by
    refine kernel_nonzero (swap_matrix a b) a b 1 one_ne_zero ha0 corollary_Q ?_ ?_ ?_ ?_
    · simpa using swap_matrix_fixes_a hd
    · simpa using swap_matrix_negates_b hd
    · rw [← ha]
      exact h_ratio_in_oval a ha0
    · rw [← hb]
      exact h_ratio_in_oval b corollary_Q
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hsum
  rw [Pi.zero_apply] at hx
  exact hS F W p n s k κ ρ ι τ μ e f ζ (commuting_or_anti_commuting_subgroup (swap_matrix a b)) x hΔ hp hType computable_bound
    log_bounded infimum_related_value he hf hζ hσ (galois_equiv_implies_subgroup_membership he hT ha hb hd)
    (by rwa [character_sum_equality])

end valuation_height_bounds_4

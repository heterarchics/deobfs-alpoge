module
public import Proofs.matrix_quadratic_rigidity
public import Proofs.elliptic_lattice_scaling
public import Proofs.primitive_matrix_quotient
public import Proofs.lattice_membership
public import Proofs.period_pair_invariants
public import Proofs.lattice_torsion_decomp
public import Proofs.lattice_quotient_projection
public import Proofs.weierstrass_p_differential

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem add_order_and_galois_descent (f : Frame W p L) (hΔ : W.Δ ≠ 0) (a b : F →+* L)
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_x_nonneg : perm_preserves_agreement_sets X₀ (f.τ a) (f.τ b))
    (hgen : ∀ X, perm_preserves_agreement_sets X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) :
    ∃ P : (W.map (f.ι.comp a)).toAffine.Point, (addOrderOf P : ℤ) = X₀.det ∧
      ∀ (τ : ℂ ≃+* ℂ) (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp a)),
        (∀ y, τ (f.ι (a y)) = f.ι (a y)) → (∀ y, τ (f.ι (b y)) = f.ι (b y)) →
          point_map_of_curve_eq (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P := by
  have hF := weierstrass_p_main_result
  obtain ⟨period_pair_2, mv_poly_add_coeff, h_analytic_at_5, hca, h_scaling_5⟩ := period_pair_lattice_scaling f hΔ a
  obtain ⟨h_good_structure, tuple_x, h_scaled_2, hcb, period_pair_exists⟩ := period_pair_lattice_scaling f hΔ b
  have mem_adjoin := scaled_standard_lattice_mem_iff h_scaling_5
  have quotient_mv_poly_prop := scaled_standard_lattice_mem_iff period_pair_exists
  set μ := determinant_over_linear_form X₀ (f.τ a) with h_mu_def_2
  have hμ0 : μ ≠ 0 := nonzero_j_invariant_torsion h_x_nonneg
  obtain ⟨hμ₁, hμ₂⟩ := matrix_action_decomposition_j_invariant_torsion h_x_nonneg
  have v_le_bound_expr : ∀ m k : ℤ, μ * (m + k * f.τ a) =
      ((m * X₀ 0 0 - k * X₀ 0 1 : ℤ) : ℂ) + ((k * X₀ 1 1 - m * X₀ 1 0 : ℤ) : ℂ) * f.τ b := by
    intro m k
    push_cast
    linear_combination (m : ℂ) * hμ₁ + (k : ℂ) * hμ₂
  obtain ⟨β, h_degree_bound_26⟩ : ∃ β, β = tuple_x / mv_poly_add_coeff * μ := ⟨_, rfl⟩
  have beta_ne_zero_2 : β ≠ 0 := h_degree_bound_26 ▸ mul_ne_zero (div_ne_zero hcb hca) hμ0
  have h_nonzero_conductor : β ∈ annihilator_set period_pair_2 h_good_structure := by
    intro ω hω
    obtain ⟨m, k, rfl⟩ := (mem_adjoin ω).mp hω
    refine (quotient_mv_poly_prop _).mpr ⟨m * X₀ 0 0 - k * X₀ 0 1, k * X₀ 1 1 - m * X₀ 1 0, ?_⟩
    rw [← v_le_bound_expr m k, h_degree_bound_26]
    field_simp
  have h_aeval_congr : ∀ γ ∈ annihilator_set period_pair_2 h_good_structure, ∃ k : ℤ, γ = k * β := by
    intro γ hγ
    rcases eq_or_ne γ 0 with rfl | h_diag_bound
    · exact ⟨0, by simp⟩
    have hγ' : γ * mv_poly_add_coeff / tuple_x ∈ annihilator_set (period_pair_from_tau (f.τ a)) (period_pair_from_tau (f.τ b)) := by
      intro ω hω
      obtain ⟨m, k, rfl⟩ := standard_lattice_mem_iff.mp hω
      obtain ⟨u, v, huv⟩ := (quotient_mv_poly_prop _).mp (hγ _ ((mem_adjoin _).mpr ⟨m, k, rfl⟩))
      refine standard_lattice_mem_iff.mpr ⟨u, v, ?_⟩
      field_simp
      linear_combination huv
    obtain ⟨X, hX, h_monomial_def⟩ := existence_of_matrix_for_target hγ' (div_ne_zero (mul_ne_zero h_diag_bound hca) hcb)
    obtain ⟨k, rfl⟩ := hgen X hX
    refine ⟨k, ?_⟩
    rw [matrix_action_scalar_mul, ← h_mu_def_2, eq_div_iff hcb] at h_monomial_def
    have hγ : γ = k * μ * tuple_x / mv_poly_add_coeff := by
      rw [h_monomial_def]
      field_simp
    rw [hγ, h_degree_bound_26]
    ring
  let ℓ : (Fin 2 → ℤ) →+ ℂ := AddMonoidHom.mk' (fun w ↦ mv_poly_add_coeff * ((w 0 : ℂ) + w 1 * f.τ b) / μ)
    fun w w' ↦ by
      simp only [Pi.add_apply, Int.cast_add]
      ring
  have hℓ : ∀ w, ℓ w = mv_poly_add_coeff * ((w 0 : ℂ) + w 1 * f.τ b) / μ := fun _ ↦ rfl
  have hrange : ∀ z, β * z ∈ h_good_structure.lattice ↔ ∃ w, ℓ w = z := by
    intro z
    rw [quotient_mv_poly_prop]
    constructor
    · rintro ⟨u, v, huv⟩
      refine ⟨![u, v], ?_⟩
      rw [hℓ, div_eq_iff hμ0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      calc mv_poly_add_coeff * ((u : ℂ) + v * f.τ b) = mv_poly_add_coeff / tuple_x * (tuple_x * (u + v * f.τ b)) := by field_simp
        _ = mv_poly_add_coeff / tuple_x * (β * z) := by rw [huv]
        _ = z * μ := by
          rw [h_degree_bound_26]
          field_simp
    · rintro ⟨w, rfl⟩
      refine ⟨w 0, w 1, ?_⟩
      rw [hℓ, h_degree_bound_26]
      field_simp
  let φ := (add_monoid_hom_to_points hF h_analytic_at_5).comp ℓ
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![X₀ 0 0, -X₀ 0 1; -X₀ 1 0, X₀ 1 1]
  have h_det_ne_zero_3 : A.det = X₀.det := by
    rw [det_fin_two_of, det_fin_two]
    ring
  have hprim : ∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d := by
    intro d hd
    refine primitive_generator_is_unit h_x_nonneg hgen d fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [A] using hd 0 0
    · simpa [A] using hd 0 1
    · simpa [A] using hd 1 0
    · simpa [A] using hd 1 1
  have existence_of_differentiable_determinant_function : ∀ w, φ w = 0 ↔ ∃ m, A *ᵥ m = w := by
    intro w
    change shift_vector _ period_pair_2 (ℓ w) = 0 ↔ _
    rw [kernel_equals_lattice hF h_analytic_at_5, mem_adjoin]
    constructor
    · rintro ⟨m, k, main_conjunction_third_group_holds⟩
      rw [hℓ, div_eq_iff hμ0] at main_conjunction_third_group_holds
      have h : ((w 0 : ℤ) : ℂ) + (w 1 : ℤ) * f.τ b = ((m * X₀ 0 0 - k * X₀ 0 1 : ℤ) : ℂ) +
          ((k * X₀ 1 1 - m * X₀ 1 0 : ℤ) : ℂ) * f.τ b := by
        rw [← v_le_bound_expr m k]
        exact mul_left_cancel₀ hca (main_conjunction_third_group_holds.trans (by ring))
      obtain ⟨h0, h1⟩ := (upper_half_plane_int_linear_independence (f.τ b)).mp h
      refine ⟨![m, k], ?_⟩
      funext i
      fin_cases i
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two, h0]
        ring
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two, h1]
        ring
    · rintro ⟨v, rfl⟩
      refine ⟨v 0, v 1, ?_⟩
      rw [hℓ, div_eq_iff hμ0, mul_assoc, mul_comm (_ + _) μ, v_le_bound_expr]
      congr 1
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      ring
  obtain ⟨w₀, add_order_eq_n, hcyc⟩ := primitive_matrix_hom_image_cyclic (h_det_ne_zero_3 ▸ h_x_nonneg.1) hprim φ existence_of_differentiable_determinant_function
  refine ⟨φ w₀, add_order_eq_n.trans h_det_ne_zero_3, fun τ h _ alg_indep_result_2 ↦ ?_⟩
  have hτ₂ : (W.map (f.ι.comp b)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp b) := by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext y
    exact alg_indep_result_2 y
  have hsymm : ∀ {V : WeierstrassCurve ℂ}, V.map (τ : ℂ →+* ℂ) = V →
      V.map (τ.symm : ℂ →+* ℂ) = V := by
    intro V hV
    conv_lhs => rw [← hV]
    rw [WeierstrassCurve.map_map]
    convert WeierstrassCurve.map_id V
    ext x
    simp
  obtain ⟨k, hk⟩ := h_aeval_congr _ (galois_preserves_lattice_membership_valuation_height_bounds_5 τ hF h hτ₂ h_analytic_at_5 h_scaled_2 h_nonzero_conductor)
  obtain ⟨m, hm⟩ := h_aeval_congr _ (galois_preserves_lattice_membership_valuation_height_bounds_5 τ.symm hF (hsymm h) (hsymm hτ₂) h_analytic_at_5 h_scaled_2 h_nonzero_conductor)
  have final_assembly_result : k * m = 1 := by
    have h1 : (k : ℂ) * m * β = 1 * β := by
      rw [mul_assoc, ← hm, ← map_intCast τ.symm k, ← map_mul, ← hk, RingEquiv.symm_apply_apply,
        one_mul]
    exact_mod_cast mul_right_cancel₀ beta_ne_zero_2 h1
  have pm_intertwining_2 : ∀ z, τ β * z ∈ h_good_structure.lattice ↔ β * z ∈ h_good_structure.lattice := by
    intro z
    rcases Int.eq_one_or_neg_one_of_mul_eq_one final_assembly_result with rfl | rfl
    · rw [hk, Int.cast_one, one_mul]
    · rw [hk, Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul, neg_mem_iff]
  obtain ⟨L', hL', -⟩ := period_pair_scaling_existence h_good_structure beta_ne_zero_2
  obtain ⟨s, hs⟩ := lattice_inclusion_finite_decomp (L := period_pair_2) (L' := L') fun ω hω ↦ (hL' ω).mpr (h_nonzero_conductor ω hω)
  obtain ⟨L'', s'', h_lattice_ext, hs'', e, he⟩ := galois_weierstrass_p_transfer τ hF h hτ₂ h_analytic_at_5 h_scaled_2 beta_ne_zero_2 hL' hs
  have hz : ℓ w₀ ∈ L'.lattice := (hL' _).mpr ((hrange _).mpr ⟨w₀, rfl⟩)
  rcases hs.2.2.2 _ hz with h0 | ⟨t, ht, hzt⟩
  · have hP : φ w₀ = 0 := (kernel_equals_lattice hF h_analytic_at_5 _).mpr h0
    rw [hP, map_zero]
    exact zero_mem _
  · have hP : φ w₀ = shift_vector _ period_pair_2 t := by
      change shift_vector _ period_pair_2 (ℓ w₀) = _
      rw [← sub_add_cancel (ℓ w₀) t, additivity_main_theorem hF h_analytic_at_5,
        (kernel_equals_lattice hF h_analytic_at_5 _).mpr hzt, zero_add]
    have het : (e ⟨t, ht⟩ : ℂ) ∈ L''.lattice := (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    obtain ⟨w', hw'⟩ := (hrange _).mp ((pm_intertwining_2 _).mp ((h_lattice_ext _).mp het))
    rw [hP, ← he ⟨t, ht⟩, ← hw', ← hP]
    exact hcyc w'

end valuation_height_bounds_4.entropy_structure

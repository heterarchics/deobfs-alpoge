import Proofs.conjugation_normalizer_invariants
import Proofs.lie_subalgebra_normalizer

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (lie_subalgebra_construction automorphic_data_structure_automorphic_equivariance_bounds)
open bilinear_form_shift_operator (commutant_of_J map_int_to_rat)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem approx {ι : Type} [Fintype ι] [DecidableEq ι] (X : ℕ → Matrix ι ι ℤ) (U : Set (Matrix ι ι ℚ))
    (h : ∀ x, (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (φ : Matrix ι ι ℚ →ₗ[ℚ] Matrix κ κ ℚ) (W : Submodule ℚ _) (e : ℕ), 0 < e →
      (∀ L : ℕ, 0 < L → ∃ w ∈ W, ∃ z, (e : ℚ) • φ (map_int_to_rat (X L)) = w + map_int_to_rat ((L : ℤ) • z)) → φ x ∈ W) → x ∈ U) :
    ∃ e : ℕ, 0 < e ∧ ∀ L : ℕ, 0 < L → ∃ y, map_int_to_rat y ∈ U ∧ bilinear_form_shift_operator.approx_mod_integer L (X (e * L)) y := by
  obtain ⟨S, hS, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ)
    {B : Matrix ι ι ℤ | ∀ L : ℕ, 0 < L → (L : ℤ) ∣ (B * X L).trace}).1 (IsNoetherian.noetherian _)
  obtain ⟨n, n0, k⟩ := (bilinear_form_shift_operator.kappa_injective ι).1 S
  refine ⟨n, n0, fun L h_zero_smul => ?_⟩
  obtain ⟨y, h1, h2⟩ := k L (X (n * L)) fun B hB => by exact_mod_cast hS hB (n * L) (by positivity)
  refine ⟨y, h _ fun κ _ _ φ W m m0 H => (bilinear_form_shift_operator.closure_of_submodule_is_idempotent W).le fun b hb => ?_, h2⟩
  obtain ⟨d, c, d0, hc⟩ := bilinear_form_shift_operator.rational_finite_set_common_denominator b
  let f := traceLinearMap κ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (map_int_to_rat c) ∘ₗ ((m : ℚ) • φ)
  obtain ⟨a, B, a0, hB⟩ := bilinear_form_shift_operator.rational_finite_set_common_denominator (of fun j i => f (single i j 1))
  have t : ∀ x, ((B * x).trace : ℚ) = a * (map_int_to_rat c * (m : ℚ) • φ (map_int_to_rat x)).trace := fun x => by
    rw [← bilinear_form_shift_operator.eval_eq_scalar_mul, bilinear_form_shift_operator.mul_integral_extension_automorphism_2, ← hB, Matrix.smul_mul, trace_smul]
    exact congrArg _ ((bilinear_form_shift_operator.fourier_expansion_as_linear_combination (RingHom.id ℚ) _ _).trans (bilinear_form_shift_operator.constraint_edge_eval f _).symm)
  have := t y
  rw [show (B * y).trace = 0 from (Submodule.span_le (p := LinearMap.ker (traceLinearMap ι ℤ ℤ ∘ₗ
    LinearMap.mulRight ℤ y))).2 h1 (e ▸ Submodule.subset_span fun L h_zero_smul => by
      obtain ⟨w, hw, z, hz⟩ := H L h_zero_smul
      refine ⟨a * (c * z).trace, Int.cast_injective (α := ℚ) ?_⟩
      rw [t, hz, mul_add, trace_add, ← bilinear_form_shift_operator.mul_integral_extension_automorphism_2, bilinear_form_shift_operator.eval_eq_scalar_mul, ← hc, Matrix.smul_mul, trace_smul, hb w hw,
        Matrix.mul_smul, trace_smul]
      simp [mul_left_comm]), ← hc, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, trace_mul_comm] at this
  simpa [a0.ne', d0.ne', m0.ne'] using this

abbrev theta_proportionality (g r : ℕ) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | is_block_upper_triangular A}

theorem mem_lie_subalgebra_iff (transfer_integral_closure : orbit_stabilizer_axioms) (A : matrix_over (g + r) ℚ) : A ∈ theta_proportionality g r ↔ is_block_upper_triangular A := by
  obtain ⟨𝔭, h, -⟩ := (transfer_integral_closure g r).2.1
  rw [theta_proportionality, show {A : matrix_over (g + r) ℚ | is_block_upper_triangular A} = 𝔭 from Set.ext fun A => (h A).symm, LieSubalgebra.lieSpan_eq, h]

theorem algebraic_independence_product_galois {α A : matrix_over (g + r) ℚ} (h : stabilizes_low_vectors α) (hA : is_block_upper_triangular A) : is_block_upper_triangular (α * A * α⁻¹) := by
  have u := SymplecticGroup.symplectic_det h.1
  obtain ⟨sp, c, hc⟩ := hA
  refine ⟨?_, c, fun j => ?_⟩
  · have s := SymplecticGroup.mem_iff'.1 h.1
    have e1 : αᵀ * J _ ℚ = J _ ℚ * α⁻¹ := by rw [← mul_nonsing_inv_cancel_right α (αᵀ * _) u, s]
    have e2 : J _ ℚ * α = α⁻¹ᵀ * J _ ℚ := by
      conv_rhs => rw [← s, mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ u, transpose_one, one_mul]
    rw [anti_commutes_with_J, transpose_mul, transpose_mul, mul_assoc, mul_assoc, e1, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), e2,
      mul_assoc α⁻¹ᵀ, mul_assoc α⁻¹ᵀ, ← mul_assoc Aᵀ, ← mul_add, ← add_mul, show Aᵀ * J _ ℚ + J _ ℚ * A = 0 from sp, zero_mul, mul_zero]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, show α⁻¹ *ᵥ low ℚ g j = low ℚ g j by
      conv_lhs => rw [← h.2 j, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec], hc, mulVec_smul, h.2]

theorem normalizer_interaction (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) {α : matrix_over (g + r) ℚ} (h : stabilizes_low_vectors α) {𝔪 h_move_result : Lie (g + r)} (c : compatible_data α 𝔪 h_move_result) :
    compatible_data α (𝔪.normalizer ⊓ theta_proportionality g r) (h_move_result.normalizer ⊓ theta_proportionality g r) := fun A => by
  have u := SymplecticGroup.symplectic_det h.1
  have e : ∀ B, α * A * α⁻¹ * (α * B * α⁻¹) - α * B * α⁻¹ * (α * A * α⁻¹) = α * (A * B - B * A) * α⁻¹ := fun B => by
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_sub, sub_mul]
  simp only [LieSubalgebra.mem_inf, mem_ad_stabilizer_iff, mem_lie_subalgebra_iff transfer_integral_closure]
  refine and_congr ⟨fun H B hB => ?_, fun H B hB => (c _).2 (e B ▸ H _ ((c B).1 hB))⟩ ⟨algebraic_independence_product_galois h, fun H => ?_⟩
  · obtain ⟨B, rfl⟩ : ∃ B', α * B' * α⁻¹ = B := ⟨α⁻¹ * B * α, by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]⟩
    exact e B ▸ (c _).1 (H B ((c B).2 hB))
  · simpa only [mul_assoc, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_left _ _ u, nonsing_inv_mul _ u, mul_one]
      using algebraic_independence_product_galois (galois_analytic_div g r α h).1 H

theorem sl2_weight_integer (x : Ext) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) {𝔲 : Sub r} (witt_trunc_lift : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) : ∃ v s U L, s.IsSymm ∧
    principal_element_conditions (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) U L ∧ compatible_data (six_zero_instance 1 v s) (combined_lie_algebra 𝔲 T) (mk true (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) U L) := by
  obtain ⟨f, -, -, ⟨m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, transfer_integral_closure, galois_analytic_div, stabilizer_axioms⟩, -⟩ := x
  obtain ⟨v, s, hs, hw⟩ := (stabilizer_axioms g r T hT).1
  have h1 := ((galois_division_valuation g r T hT).2.2.2 _ (conjugation_preserves_property_lie_algebra_height_and_submodule double_poly_map v hs)).1
  have c := (galois_analytic_div g r _ (conjugation_preserves_property_lie_algebra_height_and_submodule double_poly_map v hs)).2.2.1 𝔲 T hT
  rw [← (transformed_element_invariants ad_J_is_idempotent_cubed f.hL2 hT v hs h1).1]
  generalize mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v s) T = T₁ at h1 c hw
  obtain ⟨t, -, q, -⟩ := (stabilizer_axioms g r T₁ h1).2.2.1 _ ((transfer_integral_closure g r).2.2 T₁ h1).1.2.1 (LieSubalgebra.le_normalizer _ hw)
  replace q := q hw
  rw [(stabilizer_axioms g r T₁ h1).2.2.2 hw] at t q
  generalize poly_q_is (theta_series_lie_algebra.minimal_sub_object T₁) = U at t q
  generalize p_ne_two_jet_integral_uniqueness (theta_series_lie_algebra.minimal_sub_object T₁) = L at t q
  have t' : principal_element_conditions (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T₁)) U (L ⊔ 𝔲) := ⟨t.1, fun S hS => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hS
    exact (t.2.1 a ha).add (witt_trunc_lift b hb), t.2.2.1, fun v boolean_component_weight w hw => Submodule.mem_sup_left (t.2.2.2 v boolean_component_weight w hw)⟩
  have a := ((m1 g r).2.2.2 true _ _ _ t).1
  have b := ((m1 g r).2.2.2 true _ _ _ t').1
  suffices e : combined_lie_algebra 𝔲 T₁ = mk true (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T₁)) U (L ⊔ 𝔲) from ⟨v, s, U, _, hs, t', e ▸ c⟩
  refine le_antisymm (sup_le (q.trans_le fun A hA => ?_) fun A hA => ?_) fun A hA => ?_
  · obtain ⟨c, h, m, hm, w, hw, S, hS, e⟩ := (a A).1 hA
    exact (b A).2 ⟨c, h, m, hm, w, hw, S, Submodule.mem_sup_left hS, e⟩
  · obtain ⟨S, hS, e⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (b A).2 ⟨0, by simp, 0, zero_mem _, 0, zero_mem _, S, Submodule.mem_sup_right hS, e⟩
  · obtain ⟨c, h, m, hm, w, hw, S, hS, rfl⟩ := (b A).1 hA
    obtain ⟨R, hR, S', hS', rfl⟩ := Submodule.mem_sup.1 hS
    have := ((m1 g r).1 ℚ c 0 1 m 0 w 0 R S').1
    simp only [one_smul, add_zero, mul_zero] at this
    exact this ▸ add_mem (le_sup_left (a := theta_series_lie_algebra.minimal_sub_object T₁) (q.ge ((a _).2 ⟨c, h, m, hm, w, hw, R, hR, rfl⟩)))
      (le_sup_right (b := pair_well_formed g 𝔲) (((m1 g r).2.2.1 𝔲 _).2 ⟨S', hS', rfl⟩))

theorem membership_in_ideal_characterization (x : Ext) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) {𝔲 : Sub r} (witt_trunc_lift : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {𝔩} (hl : reduction_data_lie_adjugation_intertwining 𝔩 (delta_i T)) (A) :
    (A ∈ lie_subalgebra_construction 𝔲 T → is_block_upper_triangular A ∧ (∀ Y ∈ index_type_constructor (combined_lie_algebra 𝔲 T), A * Y - Y * A ∈ index_type_constructor (combined_lie_algebra 𝔲 T)) ∧ ∃ b ∈ 𝔩, submatrix_top_left_sum_type A - b ∈ commutant_of_J (-cast_to_complex (delta_i T))) ∧
    (is_block_upper_triangular A → (∀ Y ∈ index_type_constructor (combined_lie_algebra 𝔲 T), A * Y - Y * A ∈ combined_lie_algebra 𝔲 T) → (∃ b ∈ 𝔩, submatrix_top_left_sum_type A - b ∈ commutant_of_J (-cast_to_complex (delta_i T))) → A ∈ lie_subalgebra_construction 𝔲 T) := by
  obtain ⟨v, s, U, L, hs, t, c⟩ := sl2_weight_integer x hT witt_trunc_lift
  have choice_q_H_pi_bound := ext_lie_algebra_height_and_submodule x g r _ 𝔩 U L hl t
  obtain ⟨f, -, -, ⟨m1, double_poly_map, -, -, transfer_integral_closure, galois_analytic_div, -⟩, -⟩ := x
  have of_symm_c := conjugation_preserves_property_lie_algebra_height_and_submodule double_poly_map v hs
  have u := SymplecticGroup.symplectic_det of_symm_c.1
  have perm_cond_apply := fun c a v S => ((m1 g r).1 ℚ c 0 0 a 0 v 0 S 0).2.2.1
  have commutator_x := fun c c' a a' v v' S S' => ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2
  have mem := ((m1 g r).2.2.2 true _ _ _ t).1
  have dec : ∀ A, is_block_upper_triangular A → ∃ c w S, anti_commutes_with_J (submatrix_top_left_sum_type A) ∧ six_zero_instance 1 v s * A * (six_zero_instance 1 v s)⁻¹ = submodule_of_sub c (submatrix_top_left_sum_type A) w S := fun A h => by
    obtain ⟨c, a, w, S, sp, -, rfl⟩ := (iff_decomposition m1 transfer_integral_closure A).1 ((mem_lie_subalgebra_iff transfer_integral_closure A).2 h)
    rw [perm_cond_apply]
    exact ⟨_, _, _, sp, conjugation_shift_formula double_poly_map v hs c w S sp⟩
  have pm := (((transfer_integral_closure g r).2.2 T hT).2.2.2.2.2 𝔲 witt_trunc_lift).1.2.1
  have pb : ∀ A B : matrix_over (g + r) ℚ, is_block_upper_triangular A → is_block_upper_triangular B → submatrix_top_left_sum_type (A * B - B * A) = submatrix_top_left_sum_type A * submatrix_top_left_sum_type B - submatrix_top_left_sum_type B * submatrix_top_left_sum_type A := fun A B a b => by
    obtain ⟨c, a, w, S, sp, -, rfl⟩ := (iff_decomposition m1 transfer_integral_closure A).1 ((mem_lie_subalgebra_iff transfer_integral_closure A).2 a)
    obtain ⟨c, a, w, S, derivation_expansion, -, rfl⟩ := (iff_decomposition m1 transfer_integral_closure B).1 ((mem_lie_subalgebra_iff transfer_integral_closure B).2 b)
    rw [commutator_x _ _ _ _ _ _ _ _ sp derivation_expansion, perm_cond_apply, perm_cond_apply, perm_cond_apply]
  have lift : ∀ c, ∀ a ∈ matrix_quadratic_form_bounds.minimal_sub_object (delta_i T), ∀ w ∈ U, ∃ B ∈ combined_lie_algebra 𝔲 T, submatrix_top_left_sum_type B = a ∧ six_zero_instance 1 v s * B * (six_zero_instance 1 v s)⁻¹ = submodule_of_sub c a w 0 := by
    intro d a ha w hw
    have e : six_zero_instance 1 v s * ((six_zero_instance 1 v s)⁻¹ * submodule_of_sub d a w 0 * six_zero_instance 1 v s) * (six_zero_instance 1 v s)⁻¹ = submodule_of_sub d a w 0 := by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]
    have h := (c _).2 (e.symm ▸ (mem _).2 ⟨d, by simp, a, ha, w, hw, 0, zero_mem _, rfl⟩)
    obtain ⟨_, _, _, -, e'⟩ := dec _ (pm _ h)
    exact ⟨_, h, (perm_cond_apply _ _ _ _).symm.trans ((congrArg submatrix_top_left_sum_type (e'.symm.trans e)).trans (perm_cond_apply _ _ _ _)), e⟩
  refine ⟨fun h => ?_, fun p H no => (normalizer_interaction transfer_integral_closure galois_analytic_div of_symm_c c A).2 ((choice_q_H_pi_bound _).2 ?_)⟩
  · have p := (mem_lie_subalgebra_iff transfer_integral_closure A).1 h.2
    obtain ⟨_, a, _, -, _, -, e, -, ⟨b, hb, no⟩, -⟩ := (choice_q_H_pi_bound _).1 ((normalizer_interaction transfer_integral_closure galois_analytic_div of_symm_c c A).1 h)
    obtain ⟨_, _, _, -, e'⟩ := dec A p
    obtain rfl : submatrix_top_left_sum_type A = a := (perm_cond_apply _ _ _ _).symm.trans ((congrArg submatrix_top_left_sum_type (e'.symm.trans e)).trans (perm_cond_apply _ _ _ _))
    refine ⟨p, fun Y hY => ⟨(mem_ad_stabilizer_iff _ _).1 h.1 Y hY.1, Submodule.subset_span ?_⟩, b, hb, no⟩
    obtain ⟨B, hB, rfl, -⟩ := lift 0 b (hl.2.1 hb) 0 (zero_mem _)
    refine ⟨B, hB, Y, hY.1, ?_⟩
    obtain ⟨_, _, _, -, e⟩ := dec Y (pm Y hY.1)
    obtain ⟨_, -, y, hy, _, -, _, -, e'⟩ := (mem _).1 ((c Y).1 hY.1)
    obtain rfl : submatrix_top_left_sum_type Y = y := (perm_cond_apply _ _ _ _).symm.trans ((congrArg submatrix_top_left_sum_type (e.symm.trans e')).trans (perm_cond_apply _ _ _ _))
    rw [pb _ _ p (pm Y hY.1), pb _ _ (pm B hB) (pm Y hY.1)]
    linear_combination (norm := noncomm_ring) -(centralizer_commutation_characterization f (τ := delta_i T) hT.2 _).1 no _ hy
  · obtain ⟨d, w, S, sp, e⟩ := dec A p
    replace H : ∀ c' : ℚ, ∀ w' ∈ U, submatrix_top_left_sum_type A * w' - (0 : matrix_over g ℚ) * w + c' • w - d • w' ∈ U ∧ make_tuple w w' + (2 * c') • S - (2 * d) • 0 ∈ L := by
      intro c' w' hw'
      obtain ⟨Y, hY, p0, e'⟩ := lift c' 0 (zero_mem _) w' hw'
      have := (c _).1 (H Y ⟨hY, p0 ▸ zero_mem _⟩)
      rw [show six_zero_instance 1 v s * (A * Y - Y * A) * (six_zero_instance 1 v s)⁻¹ = submodule_of_sub d (submatrix_top_left_sum_type A) w S * submodule_of_sub c' 0 w' 0 - submodule_of_sub c' 0 w' 0 * submodule_of_sub d (submatrix_top_left_sum_type A) w S by
        simp only [← e, ← e', mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_sub, sub_mul],
        commutator_x _ _ _ _ _ _ _ _ sp (t.1 0 (zero_mem _))] at this
      obtain ⟨_, -, _, -, _, h2, _, h3, e⟩ := (mem _).1 this
      obtain ⟨-, -, e2, g_inverse_lipschitz⟩ := ((m1 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 e
      exact ⟨e2 ▸ h2, g_inverse_lipschitz ▸ h3⟩
    obtain ⟨h1, h2⟩ := H 1 0 (zero_mem _)
    refine ⟨d, _, w, by simpa using h1, S, (L.smul_mem_iff (two_ne_zero' ℚ)).1 (by simpa [make_tuple] using h2), e, sp, no, fun w' hw => ?_⟩
    simpa using add_mem (H 0 w' hw).1 (U.smul_mem d hw)

end theta_series_lie_algebra.lie_algebra_height_and_submodule

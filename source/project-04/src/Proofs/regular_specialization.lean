module
public import Proofs.kahler_derivations_basis

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField Module MvPolynomial V_structure

private theorem specialization_preserves_regular_embedding {X : Scheme.{0}} [IsIntegral X] {x x' : X}
    (h : x ⤳ x') {y : X.functionField} (hy : is_function_field_element x' y) : is_function_field_element x y := by
  obtain ⟨c, rfl⟩ := hy
  refine ⟨(X.presheaf.stalkSpecializes h).hom c, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra]
  exact TopCat.Presheaf.stalkSpecializes_comp_apply X.presheaf _ h c

private theorem regular_iff_in_stalk_range {X : Scheme.{0}} [IsIntegral X] (x : X)
    (y : X.functionField) :
    is_function_field_element x y ↔ y ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range :=
  (RingHom.mem_range).symm

private theorem is_function_field_element.mul' {X : Scheme.{0}} [IsIntegral X] {x : X}
    {y z : X.functionField} (hy : is_function_field_element x y) (hz : is_function_field_element x z) :
    is_function_field_element x (y * z) := by
  rw [regular_iff_in_stalk_range] at *
  exact mul_mem hy hz

variable {k : Type} [Field k] {V : V_structure k}

private theorem algebra_map_preserves_specialization_kahler_differential_scheme_theory {b : Fin (V.M + 1)} {x : V.X} (hx : x ∈ (V.invert_coordinate b).1) (c : k) :
    is_function_field_element x (algebraMap k V.K c) :=
  (V.formal_rationality_iff b _).2 (Subalgebra.algebraMap_mem _ c) x hx

variable [NumberField k]

private theorem ratio_equals_coordinate (θ : 𝓞 k) (i j : Fin (2 * V.M + 1 + 1)) :
    V.normalized_coordinate_vector θ i / V.normalized_coordinate_vector θ j =
      V.coord ⟨i / 2, by have := i.isLt; omega⟩ / V.coord ⟨j / 2, by have := j.isLt; omega⟩ *
        algebraMap k V.K ((θ : k) ^ (i.val % 2) / (θ : k) ^ (j.val % 2)) := by
  have h0 := V.elem_map_nonzero 0
  simp only [normalized_coordinate_vector, interleave_theta_powers, map_div₀, map_pow]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div_div_cancel_right₀ h0, div_mul_div_comm]

private theorem ratio_preserves_specialization_kahler_differential_scheme_theory (θ : 𝓞 k) (i j : Fin (2 * V.M + 1 + 1)) {x : V.X}
    (hx : x ∈ (V.invert_coordinate ⟨j / 2, by have := j.isLt; omega⟩).1) :
    is_function_field_element x (V.normalized_coordinate_vector θ i / V.normalized_coordinate_vector θ j) := by
  rw [ratio_equals_coordinate]
  exact ((V.mem_local_ring_iff_aeval _ x).1 hx _).mul' (algebra_map_preserves_specialization_kahler_differential_scheme_theory hx _)

private theorem aeval_ratio_preserves_specialization (θ : 𝓞 k) (j : Fin (2 * V.M + 1 + 1)) {x : V.X}
    (hx : x ∈ (V.invert_coordinate ⟨j / 2, by have := j.isLt; omega⟩).1)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) :
    is_function_field_element x (aeval (fun i => V.normalized_coordinate_vector θ i / V.normalized_coordinate_vector θ j) g) := by
  rw [regular_iff_in_stalk_range]
  induction g using MvPolynomial.induction_on with
  | C c => rw [aeval_C, eq_intCast]; exact intCast_mem _ c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp ((regular_iff_in_stalk_range _ _).1 (ratio_preserves_specialization_kahler_differential_scheme_theory θ i j hx))

private theorem exterior_power_form_determinant {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    {shift_deriv : Basis (Fin n) K (Derivation ℚ K K)} {E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K}
    (hE : kahler_differential_determinant_condition shift_deriv E) (u : Fin n → K) :
    E (exteriorPower.ιMulti K n fun i => (u i)⁻¹ • KaehlerDifferential.D k K (u i)) =
      (Matrix.of fun i j => shift_deriv j (u i) / u i).det := by
  rw [AlternatingMap.map_smul_univ, map_smul, hE, smul_eq_mul, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem expansion_chain_implication_holds : expansion_chain_implication := by
  intro hCS h_main_intro_2 h_val_bound_16 k _ _ V D hD d E hE a ω hω j q
  obtain ⟨x, hx, hreg⟩ := hCS k V D d j q
  have hj : j.val / 2 < V.M + 1 := by have : j.val < 2 * V.M + 1 + 1 := j.isLt; omega
  obtain ⟨x', hx', hxx', nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := h_main_intro_2 k V x (V.invert_coordinate ⟨j / 2, hj⟩).1 hx
  obtain ⟨T, c, u, hc, hu, hsum⟩ := h_val_bound_16 k V D hD a ω hω x' ⟨j / 2, hj⟩ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hx'
  have hθ : algebraMap k V.K (d.θ : k) ≠ 0 := (map_ne_zero _).2 (by exact_mod_cast d.theta_ne_zero)
  refine ⟨T, fun τ => algebraMap k V.K (((d.θ : k) ^ (j.val % 2)) ^ a)⁻¹ * c τ, fun τ _ => u τ,
    fun τ => ?_, fun τ _ i => ?_, ?_⟩
  · rw [hreg]
    exact (algebra_map_preserves_specialization_kahler_differential_scheme_theory hx _).mul' (specialization_preserves_regular_embedding hxx' (hc τ))
  · obtain ⟨kernel_nonzero, nonvanishing_on_closed_ball, hoff⟩ := hu τ i
    have hf := aeval_ratio_preserves_specialization d.θ j hx'
    refine ⟨kernel_nonzero, fun j' => ⟨1, (hreg _).2 ?_, (hreg _).2 ?_⟩⟩ <;> rw [pow_one]
    · exact specialization_preserves_regular_embedding hxx' ((hf (d.g j')).mul' nonvanishing_on_closed_ball)
    · exact specialization_preserves_regular_embedding hxx' (hoff _ (hf (d.g j')) fun z hz h_fixed_point_2 =>
        d.valuation_lt_one_iff_membership j' z h_fixed_point_2 j (hz.mem_open (V.invert_coordinate ⟨j / 2, hj⟩).1.isOpen hx'))
  · have h_k_exists_2 : (V.coord 0 / V.coord ⟨j / 2, hj⟩) ^ a * E ω =
        ∑ τ, c τ * (Matrix.of fun i l => d.shift_deriv l (u τ i) / u τ i).det := by
      have h := congrArg E hsum
      rw [map_smul, smul_eq_mul, map_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_smul, smul_eq_mul, exterior_power_form_determinant hE]
    have h0 := V.elem_map_nonzero 0
    have hb := V.elem_map_nonzero ⟨j / 2, hj⟩
    change E ω / V.normalized_coordinate_vector d.θ j ^ a =
      ∑ τ, algebraMap k V.K (((d.θ : k) ^ (j.val % 2)) ^ a)⁻¹ * c τ *
        ∏ _e : Fin 1, (Matrix.of fun i l => d.shift_deriv l (u τ i) / u τ i).det
    simp only [Fin.prod_univ_one, mul_assoc, ← Finset.mul_sum, ← h_k_exists_2, normalized_coordinate_vector, interleave_theta_powers, map_inv₀,
      map_pow]
    field_simp
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp

end bounded_height_framework.V.extended_scheme_height_properties

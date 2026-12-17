import Mathlib
import Proofs.idempotent_filtration_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix Complex NumberField almost_complex_lattice_automorphic.lie_adjugation_intertwining
open frobenius_lift_framework (rule_entry map_int_to_rat)
open E (vector_field_and_frame_conditions submodule_extension_structure theta_linear_map)

section section_ctx_4
variable {n : ℕ} (L : structure_alt_jac n)

theorem ad_matrix_entry_formula_e7_padic_matrix_and_dense_action {R : Type} [CommRing R] (x : vec_2 n R) (k j : Fin n) :
    ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem ad_matrix_vector_product_formula {R : Type} [CommRing R] (x y : vec_2 n R) (k : Fin n) :
    (ad L R x *ᵥ y) k = ∑ i, ∑ j, x i * (L.c i k j : R) * y j := by
  simp only [Matrix.mulVec, dotProduct, ad_matrix_entry_formula_e7_padic_matrix_and_dense_action, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem ad_antisymmetry_e7_padic_matrix_and_dense_action {R : Type} [CommRing R] (x y : vec_2 n R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := by
  ext k
  rw [Pi.neg_apply, ad_matrix_vector_product_formula, ad_matrix_vector_product_formula]
  have h : ∀ i j, x i * (L.c i k j : R) * y j = -(y j * (L.c j k i : R) * x i) := by
    intro i j; rw [L.alt j i k]; push_cast; ring
  simp_rw [h, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

theorem structure_constant_jacobi_identity {R : Type} [CommRing R] (a b u v : Fin n) :
    ∑ w, ((L.c a u w : R) * L.c b w v - L.c b u w * L.c a w v) = ∑ k, (L.c a k b : R) * L.c k u v := by
  have h := congrFun (congrFun (L.jac a b) u) v
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  rw [Finset.sum_sub_distrib]
  exact h'

theorem sum_product_swap_finite {R : Type} [CommRing R] (f g : Fin n → Fin n → R) :
    ∑ w, (∑ a, f a w) * (∑ b, g b w) = ∑ a, ∑ b, ∑ w, f a w * g b w := by
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem sum_product_swap_commutative {R : Type} [CommRing R] (f g : Fin n → Fin n → R) :
    ∑ w, (∑ b, g b w) * (∑ a, f a w) = ∑ a, ∑ b, ∑ w, g b w * f a w := by
  rw [sum_product_swap_finite g f, Finset.sum_comm]

theorem sum_product_swap_three_index {R : Type} [CommRing R] (F : Fin n → Fin n → Fin n → R) (G : Fin n → R) :
    ∑ k, (∑ a, ∑ b, F a k b) * G k = ∑ a, ∑ b, ∑ k, F a k b * G k := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem ad_L_jacobi_identity_e7_padic_matrix_and_dense_action {R : Type} [CommRing R] (x y : vec_2 n R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  ext u v
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ad_matrix_entry_formula_e7_padic_matrix_and_dense_action]
  simp only [ad_matrix_entry_formula_e7_padic_matrix_and_dense_action, ad_matrix_vector_product_formula]
  rw [sum_product_swap_three_index (fun a k b => x a * (L.c a k b : R) * y b) (fun k => (L.c k u v : R)),
    sum_product_swap_finite (fun a w => x a * (L.c a u w : R)) (fun b w => y b * (L.c b w v : R)),
    sum_product_swap_commutative (fun a w => x a * (L.c a w v : R)) (fun b w => y b * (L.c b u w : R)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_sub_distrib]
  have h1 : ∑ k, x a * (L.c a k b : R) * y b * (L.c k u v : R) =
      x a * y b * ∑ k, (L.c a k b : R) * L.c k u v := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, ← structure_constant_jacobi_identity, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem ad_L_single_equals_matrix {R : Type} [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply]

theorem as_trace_product {R : Type} [CommRing R] (i j : Fin n) :
    transpose_relation L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := by
  simp [transpose_relation, Matrix.trace, Matrix.mul_apply]

theorem dot_eq_trace_product_ad {R : Type} [CommRing R] (u v : vec_2 n R) :
    u ⬝ᵥ (transpose_relation L R *ᵥ v) = (ad L R u * ad L R v).trace := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec, as_trace_product]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem symmetric_e7_padic_matrix_and_dense_action {R : Type} [CommRing R] (u v : vec_2 n R) :
    u ⬝ᵥ (transpose_relation L R *ᵥ v) = v ⬝ᵥ (transpose_relation L R *ᵥ u) := by
  rw [dot_eq_trace_product_ad, dot_eq_trace_product_ad, Matrix.trace_mul_comm]

theorem trace_ad_cyclic {R : Type} [CommRing R] (v x y : vec_2 n R) :
    (ad L R (ad L R v *ᵥ x) * ad L R y).trace = (ad L R v * ad L R (ad L R x *ᵥ y)).trace := by
  rw [ad_L_jacobi_identity_e7_padic_matrix_and_dense_action, ad_L_jacobi_identity_e7_padic_matrix_and_dense_action, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem rational_det_nonzero (y : vec_2 n ℝ) (hy : y ∈ special_mu_set L) : (transpose_relation L ℚ).det ≠ 0 := by
  have hP : (-(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))).PosDef := hy.2
  have h1 := hP.det_pos.ne'
  rw [Matrix.det_neg, Matrix.det_mul] at h1
  have h2 : (transpose_relation L ℝ).det ≠ 0 := by intro h; apply h1; rw [h]; ring
  have h3 : transpose_relation L ℝ = (Rat.castHom ℝ).mapMatrix (transpose_relation L ℚ) := by ext i j; simp [transpose_relation]
  rw [h3, ← RingHom.map_det] at h2
  intro h; apply h2; rw [h]; simp

theorem orthogonal_complement_trivial_e7_padic_matrix_and_dense_action_2 (hK : (transpose_relation L ℚ).det ≠ 0) (f : vec_2 n ℚ)
    (h : ∀ x y, f ⬝ᵥ (ad L ℚ x *ᵥ y) = 0) : f = 0 := by
  have hKu : IsUnit (transpose_relation L ℚ).det := isUnit_iff_ne_zero.mpr hK
  set v := (transpose_relation L ℚ)⁻¹ *ᵥ f with v_def_2
  have boolean_component_weight : transpose_relation L ℚ *ᵥ v = f := by
    rw [v_def_2, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hKu, Matrix.one_mulVec]
  have hf : ∀ w, f ⬝ᵥ w = (ad L ℚ v * ad L ℚ w).trace := by
    intro w; rw [← boolean_component_weight, dotProduct_comm, dot_eq_trace_product_ad, Matrix.trace_mul_comm]
  have hinj : ∀ z, transpose_relation L ℚ *ᵥ z = 0 → z = 0 := fun z hz => by
    have h5 := congrArg (fun t => (transpose_relation L ℚ)⁻¹ *ᵥ t) hz
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hKu] using h5
  have h2 : ∀ x, ad L ℚ v *ᵥ x = 0 := by
    intro x
    apply hinj
    ext j
    have reduction_coordinate_height_dichotomy : Pi.single j 1 ⬝ᵥ (transpose_relation L ℚ *ᵥ (ad L ℚ v *ᵥ x)) = 0 := by
      rw [dot_eq_trace_product_ad, Matrix.trace_mul_comm, trace_ad_cyclic, ← hf]
      exact h x _
    simpa using reduction_coordinate_height_dichotomy
  have h3 : ad L ℚ v = 0 := by
    rw [Matrix.ext_iff_mulVec]
    intro x; rw [h2, Matrix.zero_mulVec]
  ext j
  have h7 := hf (Pi.single j 1)
  rw [h3, Matrix.zero_mul, Matrix.trace_zero] at h7
  simpa using h7

theorem left_annihilator_trivial (hK : (transpose_relation L ℚ).det ≠ 0) (X : sq_matrix n ℚ) (h : ∀ x, X * ad L ℚ x = 0) : X = 0 := by
  ext i j
  have z_sub_x_ne_zero := orthogonal_complement_trivial_e7_padic_matrix_and_dense_action_2 L hK (fun k => X i k) (fun x y => by
    have h1 : X *ᵥ (ad L ℚ x *ᵥ y) = 0 := by rw [Matrix.mulVec_mulVec, h x, Matrix.zero_mulVec]
    exact congrFun h1 i)
  exact congrFun z_sub_x_ne_zero j

theorem centralizer_commutes_with_ad {w : sq_matrix n ℚ} (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w) (x : vec_2 n ℚ) :
    ad L ℚ (w *ᵥ x) = w * ad L ℚ x := by
  rw [Matrix.ext_iff_mulVec]
  intro y
  rw [ad_antisymmetry_e7_padic_matrix_and_dense_action L (w *ᵥ x) y, Matrix.mulVec_mulVec, ← hw y, ← Matrix.mulVec_mulVec, ad_antisymmetry_e7_padic_matrix_and_dense_action L y x,
    Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem centralizer_elements_commute_e7_padic_matrix_and_dense_action (hK : (transpose_relation L ℚ).det ≠ 0) {w₁ w₂ : sq_matrix n ℚ}
    (h₁ : ∀ z, w₁ * ad L ℚ z = ad L ℚ z * w₁) (h₂ : ∀ z, w₂ * ad L ℚ z = ad L ℚ z * w₂) :
    w₁ * w₂ = w₂ * w₁ := by
  have h_sub_ne_zero := left_annihilator_trivial L hK (w₁ * w₂ - w₂ * w₁) (fun x => by
    have e1 : w₁ * w₂ * ad L ℚ x = w₂ * (w₁ * ad L ℚ x) := by
      rw [Matrix.mul_assoc, ← centralizer_commutes_with_ad L h₂ x, h₁, centralizer_commutes_with_ad L h₂ x, Matrix.mul_assoc, ← h₁ x]
    rw [Matrix.sub_mul, e1, Matrix.mul_assoc, sub_self])
  exact sub_eq_zero.mp h_sub_ne_zero

theorem conjugated_centralizer_element_commutes {α αi w : sq_matrix n ℚ} (h1 : α * αi = 1) (h2 : αi * α = 1)
    (hα : ∀ x, α * ad L ℚ x = ad L ℚ (α *ᵥ x) * α) (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w) :
    ∀ z, (α * w * αi) * ad L ℚ z = ad L ℚ z * (α * w * αi) := by
  intro z
  have e1 : α * ad L ℚ (αi *ᵥ z) = ad L ℚ z * α := by
    rw [hα, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have e2 : αi * ad L ℚ z = ad L ℚ (αi *ᵥ z) * αi := by
    calc αi * ad L ℚ z = αi * (ad L ℚ z * α) * αi := by simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = αi * (α * ad L ℚ (αi *ᵥ z)) * αi := by rw [e1]
      _ = ad L ℚ (αi *ᵥ z) * αi := by rw [← Matrix.mul_assoc αi α, h2, Matrix.one_mul]
  calc α * w * αi * ad L ℚ z = α * (w * (αi * ad L ℚ z)) := by simp only [Matrix.mul_assoc]
    _ = α * (w * ad L ℚ (αi *ᵥ z)) * αi := by rw [e2]; simp only [Matrix.mul_assoc]
    _ = α * ad L ℚ (αi *ᵥ z) * w * αi := by rw [hw]; simp only [Matrix.mul_assoc]
    _ = ad L ℚ z * (α * w * αi) := by rw [e1]; simp only [Matrix.mul_assoc]

theorem posdef_commutator_trace_nonneg {N : ℕ} {P W : sq_matrix N ℝ} (hP : P.PosDef) (hW : Wᵀ * P = P * W) :
    0 ≤ (W * W).trace ∧ ((W * W).trace = 0 → W = 0) := by
  set G := LDL.lowerInv hP with hG
  set lie_subalgebra_carrier_condition := ⅟G with index_construction
  have coeff_zero_ne : lie_subalgebra_carrier_condition * G = 1 := invOf_mul_self G
  have cutoff_bound : G * lie_subalgebra_carrier_condition = 1 := mul_invOf_self G
  have hT : Gᵀ * lie_subalgebra_carrier_conditionᵀ = 1 := by rw [← Matrix.transpose_mul, coeff_zero_ne, Matrix.transpose_one]
  have hD : LDL.diag hP = G * P * Gᵀ := by
    rw [LDL.diag_eq_lowerInv_conj, Matrix.conjTranspose_eq_transpose_of_trivial]
  set d := LDL.diagEntries hP with h_diff_def
  have hd : ∀ j, 0 < d j := by
    intro j
    have h1 : d j = (G * P * Gᵀ) j j := by rw [← hD]; simp [LDL.diag, d]
    rw [h1, Matrix.mul_mul_apply, Matrix.transpose_transpose]
    have kernel_nonzero : G j ≠ 0 := by
      intro h0
      have h2 : (G * lie_subalgebra_carrier_condition) j j = 1 := by rw [cutoff_bound]; simp
      rw [Matrix.mul_apply] at h2
      simp [h0] at h2
    simpa using hP.dotProduct_mulVec_pos kernel_nonzero
  set u := lie_subalgebra_carrier_conditionᵀ * W * Gᵀ with hu_def
  have hut : uᵀ = G * Wᵀ * lie_subalgebra_carrier_condition := by
    rw [hu_def]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hsym : uᵀ * LDL.diag hP = LDL.diag hP * u := by
    rw [hut, hD, hu_def]
    calc G * Wᵀ * lie_subalgebra_carrier_condition * (G * P * Gᵀ) = G * (Wᵀ * P) * Gᵀ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc lie_subalgebra_carrier_condition G, coeff_zero_ne, Matrix.one_mul]
      _ = G * (P * W) * Gᵀ := by rw [hW]
      _ = G * P * Gᵀ * (lie_subalgebra_carrier_conditionᵀ * W * Gᵀ) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Gᵀ lie_subalgebra_carrier_conditionᵀ, hT, Matrix.one_mul]
  have hrel : ∀ i j, u j i * d j = d i * u i j := by
    intro i j
    have h4 := congrFun (congrFun hsym i) j
    simpa [LDL.diag, Matrix.mul_diagonal, Matrix.diagonal_mul, d] using h4
  have pred_trace : (W * W).trace = (u * u).trace := by
    have h5 : u * u = lie_subalgebra_carrier_conditionᵀ * (W * W) * Gᵀ := by
      rw [hu_def]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Gᵀ lie_subalgebra_carrier_conditionᵀ, hT, Matrix.one_mul]
    rw [h5, Matrix.trace_mul_cycle, hT, Matrix.one_mul]
  have trace_sq_eq_sum : (u * u).trace = ∑ i, ∑ j, u i j * u j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  have log_height_bound_2 : ∀ i j, u i j * u j i = (u i j) ^ 2 * (d i / d j) := by
    intro i j
    have h' : u j i = d i * u i j / d j := (eq_div_iff (hd j).ne').mpr (hrel i j)
    rw [h']
    field_simp
  have hnn : ∀ i j, 0 ≤ u i j * u j i := fun i j => by
    rw [log_height_bound_2]; exact mul_nonneg (sq_nonneg _) (div_pos (hd i) (hd j)).le
  constructor
  · rw [pred_trace, trace_sq_eq_sum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j
  · intro h0
    rw [pred_trace, trace_sq_eq_sum] at h0
    have hu : u = 0 := by
      ext i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)).mp h0 i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).mp h1 j (Finset.mem_univ j)
      rw [log_height_bound_2] at h2
      have h3 : (u i j) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · exact absurd h (div_pos (hd i) (hd j)).ne'
      simpa using h3
    have reduction_coordinate_height_dichotomy : W = Gᵀ * u * lie_subalgebra_carrier_conditionᵀ := by
      rw [hu_def]; simp only [Matrix.mul_assoc]
      rw [hT, Matrix.mul_one, ← Matrix.mul_assoc, hT, Matrix.one_mul]
    rw [reduction_coordinate_height_dichotomy, hu, Matrix.mul_zero, Matrix.zero_mul]

theorem commuting_matrix_trace_nonneg (y : vec_2 n ℝ) (hy : y ∈ special_mu_set L) {w : sq_matrix n ℚ} (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w)
    (hs : wᵀ * transpose_relation L ℚ = transpose_relation L ℚ * w) : 0 ≤ (w * w).trace ∧ ((w * w).trace = 0 → w = 0) := by
  set W := (Rat.castHom ℝ).mapMatrix w with h_span
  have hP : (-(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))).PosDef := hy.2
  have hK : transpose_relation L ℝ = (Rat.castHom ℝ).mapMatrix (transpose_relation L ℚ) := by ext i j; simp [transpose_relation]
  have hC : ∀ i, W * (L.c i).map (Int.cast : ℤ → ℝ) = (L.c i).map (Int.cast : ℤ → ℝ) * W := by
    intro i
    have h1 := congrArg (Rat.castHom ℝ).mapMatrix (hw (Pi.single i 1))
    rw [map_mul, map_mul, ad_L_single_equals_matrix] at h1
    have h2 : (Rat.castHom ℝ).mapMatrix ((L.c i).map (Int.cast : ℤ → ℚ)) =
        (L.c i).map (Int.cast : ℤ → ℝ) := by ext a b; simp
    rwa [h2] at h1
  have hA : Commute W (ad L ℝ y) := by
    show W * ad L ℝ y = ad L ℝ y * W
    simp only [ad, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hC]
  have h_rs_bound : Wᵀ * transpose_relation L ℝ = transpose_relation L ℝ * W := by
    have h3 := congrArg (Rat.castHom ℝ).mapMatrix hs
    rw [map_mul, map_mul] at h3
    rw [hK, ← h3]
    congr 1
  have hX : Commute W (1 + (2 : ℝ) • ad L ℝ y ^ 2) :=
    (Commute.one_right W).add_right ((hA.pow_right 2).smul_right (2 : ℝ))
  have h_intro_param_2 : Wᵀ * (-(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))) =
      (-(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))) * W := by
    rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h_rs_bound, Matrix.mul_assoc, hX.eq,
      Matrix.mul_assoc]
  obtain ⟨h7, z_sub_x_ne_zero⟩ := posdef_commutator_trace_nonneg hP h_intro_param_2
  have pred_trace : (W * W).trace = (((w * w).trace : ℚ) : ℝ) := by
    rw [h_span, ← map_mul]
    simp [Matrix.trace]
  rw [pred_trace] at h7 z_sub_x_ne_zero
  refine ⟨by exact_mod_cast h7, fun h0 => ?_⟩
  have h_sub_ne_zero := z_sub_x_ne_zero (by rw [h0]; simp)
  ext i j
  have eval_sum_result := congrFun (congrFun h_sub_ne_zero i) j
  simpa [h_span] using eval_sum_result

theorem commuting_implies_gram_commutation {w : sq_matrix n ℚ} (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w) :
    wᵀ * transpose_relation L ℚ = transpose_relation L ℚ * w := by
  ext i j
  have e1 : (transpose_relation L ℚ * w) i j = (ad L ℚ (Pi.single i 1) * ad L ℚ (w *ᵥ Pi.single j 1)).trace := by
    rw [← dot_eq_trace_product_ad, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have e2 : (wᵀ * transpose_relation L ℚ) i j = (ad L ℚ (w *ᵥ Pi.single i 1) * ad L ℚ (Pi.single j 1)).trace := by
    rw [← dot_eq_trace_product_ad]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply]
  rw [e1, e2, centralizer_commutes_with_ad L hw, centralizer_commutes_with_ad L hw, hw (Pi.single i 1), Matrix.mul_assoc]

end section_ctx_4

section section_name_97
variable {n : ℕ}

theorem integral_closed_under_ring_ops {a b : sq_matrix n ℚ} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) (hab : Commute a b) :
    IsIntegral ℤ (a + b) ∧ IsIntegral ℤ (a * b) ∧ IsIntegral ℤ (a - b) := by
  have hc : ({a, b} : Set (sq_matrix n ℚ)).Pairwise Commute := by
    intro x hx y hy _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Commute.refl _
    · exact hab
    · exact hab.symm
    · exact Commute.refl _
  let S := Algebra.adjoin ℤ ({a, b} : Set (sq_matrix n ℚ))
  letI : CommRing S := Algebra.adjoinCommRingOfComm ℤ hc
  have hai : (a : sq_matrix n ℚ) ∈ S := Algebra.subset_adjoin (by simp)
  have main_hypothesis_chain_two_unconditional : (b : sq_matrix n ℚ) ∈ S := Algebra.subset_adjoin (by simp)
  have ha' : IsIntegral ℤ (⟨a, hai⟩ : S) := (isIntegral_algHom_iff S.val Subtype.val_injective).mp ha
  have hb' : IsIntegral ℤ (⟨b, main_hypothesis_chain_two_unconditional⟩ : S) := (isIntegral_algHom_iff S.val Subtype.val_injective).mp hb
  exact ⟨(ha'.add hb').map S.val, (ha'.mul hb').map S.val, (ha'.sub hb').map S.val⟩

theorem integral_smul_by_integer (z : ℤ) {x : sq_matrix n ℚ} (hx : IsIntegral ℤ x) : IsIntegral ℤ ((z : ℚ) • x) := by
  have h1 : (z : ℚ) • x = algebraMap ℤ (sq_matrix n ℚ) z * x := by
    rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul, eq_intCast (algebraMap ℤ (sq_matrix n ℚ))]
  rw [h1]
  exact (integral_closed_under_ring_ops isIntegral_algebraMap hx (Algebra.commutes z x)).2.1

theorem integral_of_integer_matrix (A : sq_matrix n ℤ) : IsIntegral ℤ (map_int_to_rat A) :=
  (Matrix.isIntegral A).map_of_comp_eq (RingHom.id ℤ) (Int.castRingHom ℚ).mapMatrix (RingHom.ext_int _ _)

theorem conjugation_preserves_integrality {α αi w : sq_matrix n ℚ} (h1 : α * αi = 1) (h2 : αi * α = 1) (hw : IsIntegral ℤ w) :
    IsIntegral ℤ (α * w * αi) := by
  let f : sq_matrix n ℚ →ₐ[ℤ] sq_matrix n ℚ :=
    { toFun := fun x => α * x * αi
      map_one' := by simp [h1]
      map_mul' := fun x y => by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc αi α, h2, Matrix.one_mul]
      map_zero' := by simp
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun z => by
        show α * (algebraMap ℤ (sq_matrix n ℚ) z) * αi = algebraMap ℤ (sq_matrix n ℚ) z
        rw [← Algebra.commutes, Matrix.mul_assoc, h1, Matrix.mul_one] }
  exact hw.map f

theorem integral_matrix_has_integer_trace_e7_padic_matrix_and_dense_action {w : sq_matrix n ℚ} (hw : IsIntegral ℤ w) : ∃ z : ℤ, w.trace = z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [Matrix.trace]⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let K := AlgebraicClosure ℚ
  set W := (algebraMap ℚ K).mapMatrix w with h_span
  have hW : IsIntegral ℤ W := hw.map_of_comp_eq (RingHom.id ℤ) (algebraMap ℚ K).mapMatrix (RingHom.ext_int _ _)
  obtain ⟨p, pm_intertwining, hp⟩ := hW
  have bounded_integral_power_and_root : ∀ μ ∈ W.charpoly.roots, IsIntegral ℤ μ := by
    intro μ hμ
    have hμ' : μ ∈ spectrum K W :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ)
    have h1 := spectrum.subset_polynomial_aeval W (p.map (algebraMap ℤ K)) ⟨μ, hμ', rfl⟩
    have h2 : Polynomial.aeval W (p.map (algebraMap ℤ K)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]; exact hp
    rw [h2, spectrum.zero_eq, Set.mem_singleton_iff] at h1
    refine ⟨p, pm_intertwining, ?_⟩
    rw [← Polynomial.eval_map]
    exact h1
  have hsum : IsIntegral ℤ W.trace := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    exact multiset_sum_mem (S := integralClosure ℤ K) _ (fun μ hμ => bounded_integral_power_and_root μ hμ)
  have pred_trace : W.trace = algebraMap ℚ K w.trace := by
    simp [h_span, Matrix.trace]
  rw [pred_trace] at hsum
  have h3 : IsIntegral ℤ w.trace :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ K) (algebraMap ℚ K).injective).mp hsum
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
  exact ⟨z, by rw [← hz]; simp⟩

end section_name_97


def scaled_integral_condition (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) (w : sq_matrix D.n ℚ) : Prop :=
  (∀ z, w * ad D.L ℚ z = ad D.L ℚ z * w) ∧ IsIntegral ℤ w ∧
    ∃ (s : ℕ) (B : sq_matrix D.n ℤ), (l : ℚ) ^ s • w = map_int_to_rat B

theorem commutativity_condition_result : commutativity_condition := by
  intro D l M hl hM rho_edge_bound α hα ω hω
  obtain ⟨h_homogeneous_in_ideal_2, ⟨ring_int_embedding, h_clearable_product⟩, ⟨delta_x_expansion_sum, A, hA⟩⟩ := hα
  obtain ⟨-, differentiability_of_matrix_determinant, -, integral_inverse_pair, -, hBi⟩ := h_clearable_product
  have h_omega_ge_half : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  have hK := rational_det_nonzero D.L D.y₀ D.mem
  have hu : IsUnit α.det := isUnit_iff_ne_zero.mpr differentiability_of_matrix_determinant
  set αi := α⁻¹ with alpha_eq_zero
  have h1 : α * αi = 1 := Matrix.mul_nonsing_inv α hu
  have h2 : αi * α = 1 := Matrix.nonsing_inv_mul α hu
  have h_ad_action : ∀ x, α * ad D.L ℚ x = ad D.L ℚ (α *ᵥ x) * α := h_homogeneous_in_ideal_2.1
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have h_c_subset_support : ∀ a b : sq_matrix D.n ℚ, (∀ z, a * ad D.L ℚ z = ad D.L ℚ z * a) →
      (∀ z, b * ad D.L ℚ z = ad D.L ℚ z * b) → ∀ z, (a - b) * ad D.L ℚ z = ad D.L ℚ z * (a - b) :=
    fun a b ha hb z => by rw [Matrix.sub_mul, Matrix.mul_sub, ha z, hb z]
  have commuting_involution : ∀ a b : sq_matrix D.n ℚ, (∀ z, a * ad D.L ℚ z = ad D.L ℚ z * a) →
      (∀ z, b * ad D.L ℚ z = ad D.L ℚ z * b) → ∀ z, (a + b) * ad D.L ℚ z = ad D.L ℚ z * (a + b) :=
    fun a b ha hb z => by rw [Matrix.add_mul, Matrix.mul_add, ha z, hb z]
  have comm_lemma : ∀ (q : ℚ) (a : sq_matrix D.n ℚ), (∀ z, a * ad D.L ℚ z = ad D.L ℚ z * a) →
      ∀ z, (q • a) * ad D.L ℚ z = ad D.L ℚ z * (q • a) :=
    fun q a ha z => by rw [Matrix.smul_mul, Matrix.mul_smul, ha z]
  have h_divisibility_3 : ∀ w : sq_matrix D.n ℚ, (∀ z, w * ad D.L ℚ z = ad D.L ℚ z * w) →
      ∀ z, (α * w * αi) * ad D.L ℚ z = ad D.L ℚ z * (α * w * αi) :=
    fun w hw => conjugated_centralizer_element_commutes D.L h1 h2 h_ad_action hw
  have hpos : ∀ w : sq_matrix D.n ℚ, (∀ z, w * ad D.L ℚ z = ad D.L ℚ z * w) →
      0 ≤ (w * w).trace ∧ ((w * w).trace = 0 → w = 0) :=
    fun w hw => commuting_matrix_trace_nonneg D.L D.y₀ D.mem hw (commuting_implies_gram_commutation D.L hw)
  have h_height_basic : ∀ a b : sq_matrix D.n ℚ, ((α * a * αi) * (α * b * αi)).trace = (a * b).trace := by
    intro a b
    have h3 : (α * a * αi) * (α * b * αi) = α * (a * b) * αi := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc αi α, h2, Matrix.one_mul]
    rw [h3, Matrix.trace_mul_cycle, h2, Matrix.one_mul]
  have obtain_decomp : ∀ X Y : sq_matrix D.n ℤ, map_int_to_rat (X * Y) = map_int_to_rat X * map_int_to_rat Y := fun X Y =>
    map_mul (Int.castRingHom ℚ).mapMatrix X Y
  have hzs : ∀ X Y : sq_matrix D.n ℤ, map_int_to_rat (X - Y) = map_int_to_rat X - map_int_to_rat Y := fun X Y =>
    map_sub (Int.castRingHom ℚ).mapMatrix X Y
  have h_aeval_eq_submodule : ∀ w : sq_matrix D.n ℚ, α * w * αi - w = (α - 1) * w * αi - w * (α - 1) * αi := by
    intro w
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, h1]
    abel
  have h_z_in_analytic : map_int_to_rat A = (M : ℚ)⁻¹ • ((l : ℚ) ^ delta_x_expansion_sum • (α - 1)) := by
    rw [hA, smul_smul, inv_mul_cancel₀ hMq, one_smul]
  have h_indexed_eq : map_int_to_rat integral_inverse_pair = (l : ℚ) ^ ring_int_embedding • αi := by rw [hBi]; push_cast; rfl
  have reduce_polynomial_identity_to_S : ∀ w, scaled_integral_condition D l w → scaled_integral_condition D l ((M : ℚ)⁻¹ • (α * w * αi - w)) ∧
      (M : ℚ) • ((M : ℚ)⁻¹ • (α * w * αi - w)) = α * w * αi - w := by
    rintro w ⟨solution_bundle_eq, h_effective_field, s, inclusion_maps_integral_closure_into_val_ideal, bdd_above_witness⟩
    have norm_sum_eq_m : (M : ℚ) • ((M : ℚ)⁻¹ • (α * w * αi - w)) = α * w * αi - w := by
      rw [smul_smul, mul_inv_cancel₀ hMq, one_smul]
    have hE : (l : ℚ) ^ (delta_x_expansion_sum + s + ring_int_embedding) • ((M : ℚ)⁻¹ • (α * w * αi - w)) =
        map_int_to_rat (A * inclusion_maps_integral_closure_into_val_ideal * integral_inverse_pair - inclusion_maps_integral_closure_into_val_ideal * A * integral_inverse_pair) := by
      rw [hzs, obtain_decomp, obtain_decomp, obtain_decomp, obtain_decomp, h_z_in_analytic, h_indexed_eq, ← bdd_above_witness, h_aeval_eq_submodule w, pow_add, pow_add]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      module
    refine ⟨⟨comm_lemma _ _ (h_c_subset_support _ _ (h_divisibility_3 w solution_bundle_eq) solution_bundle_eq), ?_, delta_x_expansion_sum + s + ring_int_embedding, A * inclusion_maps_integral_closure_into_val_ideal * integral_inverse_pair - inclusion_maps_integral_closure_into_val_ideal * A * integral_inverse_pair, ?_⟩, norm_sum_eq_m⟩
    · have hcomm : Commute (α * w * αi) w := centralizer_elements_commute_e7_padic_matrix_and_dense_action D.L hK (h_divisibility_3 w solution_bundle_eq) solution_bundle_eq
      have h_is_integral_11 : IsIntegral ℤ ((M : ℚ) • ((M : ℚ)⁻¹ • (α * w * αi - w))) := by
        rw [norm_sum_eq_m]; exact (integral_closed_under_ring_ops (conjugation_preserves_integrality h1 h2 h_effective_field) h_effective_field hcomm).2.2
      have hle : IsIntegral ℤ ((l : ℚ) ^ (delta_x_expansion_sum + s + ring_int_embedding) • ((M : ℚ)⁻¹ • (α * w * αi - w))) := by
        rw [hE]; exact integral_of_integer_matrix _
      have hcop : IsCoprime (M : ℤ) ((l ^ (delta_x_expansion_sum + s + ring_int_embedding) : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_right _ rho_edge_bound)
      obtain ⟨a, b, hab⟩ := hcop
      have hX := integral_smul_by_integer a h_is_integral_11
      have hY := integral_smul_by_integer b hle
      have hXY := ((((Commute.refl ((M : ℚ)⁻¹ • (α * w * αi - w))).smul_left (M : ℚ)).smul_left
        (a : ℚ)).smul_right ((l : ℚ) ^ (delta_x_expansion_sum + s + ring_int_embedding))).smul_right (b : ℚ)
      have hsum := (integral_closed_under_ring_ops hX hY hXY).1
      have hab' : (a : ℚ) * M + b * (l : ℚ) ^ (delta_x_expansion_sum + s + ring_int_embedding) = 1 := by exact_mod_cast hab
      have hee : ∀ E : sq_matrix D.n ℚ, (a : ℚ) • ((M : ℚ) • E) + (b : ℚ) • ((l : ℚ) ^ (delta_x_expansion_sum + s + ring_int_embedding) • E) = E :=
        fun E => by rw [smul_smul, smul_smul, ← add_smul, hab', one_smul]
      rw [hee] at hsum
      exact hsum
    · exact hE
  have hind : ∀ N : ℕ, ∀ w, scaled_integral_condition D l w → (w * w).trace = N → α * w * αi = w := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro w hw pred_trace
    by_cases hN : N = 0
    · have h0 : w = 0 := (hpos w hw.1).2 (by rw [pred_trace, hN]; simp)
      rw [h0]; simp
    obtain ⟨r_expression, norm_sum_eq_m⟩ := reduce_polynomial_identity_to_S w hw
    set e := (M : ℚ)⁻¹ • (α * w * αi - w) with euler_eval_def
    have hCe := r_expression.1
    obtain ⟨z, hz⟩ := integral_matrix_has_integer_trace_e7_padic_matrix_and_dense_action (integral_closed_under_ring_ops r_expression.2.1 r_expression.2.1 (Commute.refl e)).2.1
    have valuation_subring_integral : 0 ≤ (e * e).trace := (hpos e hCe).1
    have hcc : ((α * w * αi) * (α * w * αi)).trace = (w * w).trace := h_height_basic w w
    set matrix_to_complex := α * w * αi with h_seq_def
    have hsq : (matrix_to_complex - w) * (matrix_to_complex - w) = matrix_to_complex * matrix_to_complex - matrix_to_complex * w - w * matrix_to_complex + w * w := by noncomm_ring
    have h_norm_sq_bound_4 : (matrix_to_complex + w) * (matrix_to_complex + w) = matrix_to_complex * matrix_to_complex + matrix_to_complex * w + w * matrix_to_complex + w * w := by noncomm_ring
    have h_pow_pos_3 := (hpos (matrix_to_complex + w) (commuting_involution _ _ (h_divisibility_3 w hw.1) hw.1)).1
    rw [h_norm_sq_bound_4, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm w matrix_to_complex,
      hcc, pred_trace] at h_pow_pos_3
    have m_le_m_sq : ((matrix_to_complex - w) * (matrix_to_complex - w)).trace = (M : ℚ) ^ 2 * (e * e).trace := by
      rw [← norm_sum_eq_m, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_smul,
        smul_eq_mul]
      ring
    rw [hsq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm w matrix_to_complex, hcc,
      pred_trace] at m_le_m_sq
    have hM3 : (3 : ℚ) ≤ M := by exact_mod_cast hM
    have h_log_le_transfer : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have h_sub_ne_zero : (9 : ℚ) * (e * e).trace ≤ (M : ℚ) ^ 2 * (e * e).trace :=
      mul_le_mul_of_nonneg_right (by nlinarith) valuation_subring_integral
    have hbound : (e * e).trace < N := by nlinarith
    have h_z_eq_neg_sum : (0 : ℤ) ≤ z := by
      have eval_sum_result : (0 : ℚ) ≤ z := hz ▸ valuation_subring_integral
      exact_mod_cast eval_sum_result
    have hlt : z.toNat < N := by
      have hd_one_one : (z : ℚ) < N := hz ▸ hbound
      have h12 : z < N := by exact_mod_cast hd_one_one
      omega
    have hce : α * e * αi = e := ih z.toNat hlt e r_expression (by
      rw [hz]; exact_mod_cast (Int.toNat_of_nonneg h_z_eq_neg_sum).symm)
    have house_zero_eq_zero_house_function_and_theta_polynomials : ((matrix_to_complex - w) * e).trace = 0 := by
      rw [Matrix.sub_mul, Matrix.trace_sub]
      have h13 : (matrix_to_complex * e).trace = (w * e).trace := by
        conv_lhs => rw [← hce]
        exact h_height_basic w e
      rw [h13, sub_self]
    rw [← norm_sum_eq_m, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at house_zero_eq_zero_house_function_and_theta_polynomials
    have hT : (e * e).trace = 0 := by
      rcases mul_eq_zero.mp house_zero_eq_zero_house_function_and_theta_polynomials with h | h
      · exact absurd h hMq
      · exact h
    have he0 : e = 0 := (hpos e hCe).2 hT
    have one_minus_s_sq : matrix_to_complex - w = 0 := by rw [← norm_sum_eq_m, he0, smul_zero]
    exact sub_eq_zero.mp one_minus_s_sq
  set d : ℕ := ∏ i, ∏ j, (ω i j).den with hd
  have moller_character_formula : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => (ω i j).den_nz
  have hint : ∀ i j, ∃ z : ℤ, (d : ℚ) * ω i j = z := by
    intro i j
    have h_forall_k_j : (ω i j).den ∣ d :=
      (Finset.dvd_prod_of_mem (fun j => (ω i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (ω i j).den) (Finset.mem_univ i))
    obtain ⟨k, hk⟩ := h_forall_k_j
    refine ⟨(ω i j).num * k, ?_⟩
    rw [hk]
    push_cast
    rw [show ((ω i j).den : ℚ) * (k : ℚ) * ω i j = (k : ℚ) * (ω i j * (ω i j).den) by ring,
      Rat.mul_den_eq_num]
    ring
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using hint
  set w₀ := (d : ℚ) • ω with hw₀
  have h_w0_eq_shift_op : w₀ = map_int_to_rat (Matrix.of Z) := by
    ext i j
    simp [hw₀, map_int_to_rat, one_point_weighted_sum_probabilistic_independence_bounds]
  have scaled_integral_cond : scaled_integral_condition D l w₀ :=
    ⟨comm_lemma _ _ h_omega_ge_half, by rw [h_w0_eq_shift_op]; exact integral_of_integer_matrix _, 0, Matrix.of Z, by rw [pow_zero, one_smul, h_w0_eq_shift_op]⟩
  obtain ⟨z, hz⟩ := integral_matrix_has_integer_trace_e7_padic_matrix_and_dense_action (integral_closed_under_ring_ops scaled_integral_cond.2.1 scaled_integral_cond.2.1 (Commute.refl w₀)).2.1
  have h_z_eq_neg_sum : (0 : ℤ) ≤ z := by
    have eval_sum_result : (0 : ℚ) ≤ z := hz ▸ (hpos w₀ scaled_integral_cond.1).1
    exact_mod_cast eval_sum_result
  have hfix := hind z.toNat w₀ scaled_integral_cond (by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg h_z_eq_neg_sum).symm)
  have directed_by_r : α * w₀ = w₀ * α := by
    calc α * w₀ = α * w₀ * αi * α := by rw [Matrix.mul_assoc _ αi α, h2, Matrix.mul_one]
      _ = w₀ * α := by rw [hfix]
  rw [hw₀, Matrix.mul_smul, Matrix.smul_mul] at directed_by_r
  exact smul_right_injective (sq_matrix D.n ℚ) (by exact_mod_cast moller_character_formula : (d : ℚ) ≠ 0) directed_by_r

end almost_complex_lattice_automorphic.E7

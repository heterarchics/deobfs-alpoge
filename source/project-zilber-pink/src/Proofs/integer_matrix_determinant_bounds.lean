import Mathlib
import Proofs.diophantine_approximation_3
set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix

lemma integer_to_rational_embedding {n : ℕ} (v : vec_2 n ℤ) (i : Fin n) : cast_vec_int_to_rat v i = (v i : ℚ) := rfl
lemma integer_to_real_embedding_matrix_determinant_diophantine_approximation {n : ℕ} (v : vec_2 n ℤ) (i : Fin n) : int_to_real_matrix_map v i = (v i : ℝ) := rfl

lemma dot_product_preserved_under_rational_embedding {n : ℕ} (u w : vec_2 n ℤ) : cast_vec_int_to_rat u ⬝ᵥ cast_vec_int_to_rat w = ((u ⬝ᵥ w : ℤ) : ℚ) := by
  simp [dotProduct, integer_to_rational_embedding]

lemma orthogonal_to_span_implies_zero_dot {n : ℕ} {κ : Type} (s : κ → vec_2 n ℤ) (w z : vec_2 n ℤ)
    (hw : cast_vec_int_to_rat w ∈ Submodule.span ℚ (Set.range (fun k => cast_vec_int_to_rat (s k))))
    (hz : ∀ k, z ⬝ᵥ s k = 0) : z ⬝ᵥ w = 0 := by
  have key : ∀ u ∈ Submodule.span ℚ (Set.range (fun k => cast_vec_int_to_rat (s k))), cast_vec_int_to_rat z ⬝ᵥ u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [dot_product_preserved_under_rational_embedding, hz k, Int.cast_zero]
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  have := key _ hw
  rw [dot_product_preserved_under_rational_embedding] at this
  exact_mod_cast this

lemma linear_independence_over_integers {n : ℕ} {κ : Type} [Fintype κ] (s : κ → vec_2 n ℤ)
    (hli : LinearIndependent ℚ (fun k => cast_vec_int_to_rat (s k))) (y : κ → ℤ)
    (hy : ∀ i, ∑ k, s k i * y k = 0) : y = 0 := by
  have h3 : ∑ k, (y k : ℚ) • cast_vec_int_to_rat (s k) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, integer_to_rational_embedding, Pi.zero_apply]
    have := hy i
    have e : (∑ k, (y k : ℚ) * (s k i : ℚ)) = ((∑ k, s k i * y k : ℤ) : ℚ) := by
      push_cast
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [e, this, Int.cast_zero]
  have h4 := Fintype.linearIndependent_iff.mp hli (fun k => (y k : ℚ)) h3
  ext k
  exact_mod_cast h4 k

lemma determinant_bound_by_entry_bound_matrix_determinant_diophantine_approximation {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (x : ℤ)
    (hx : ∀ i j, |M i j| ≤ x) : |M.det| ≤ ((Fintype.card κ).factorial : ℤ) * x ^ Fintype.card κ := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) hx
  simpa [nsmul_eq_mul] using this

lemma adjugate_entry_bound_matrix_determinant_diophantine_approximation_3 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (x : ℤ)
    (hx1 : 1 ≤ x) (hx : ∀ i j, |M i j| ≤ x) (i j : κ) :
    |M.adjugate i j| ≤ ((Fintype.card κ).factorial : ℤ) * x ^ Fintype.card κ := by
  rw [Matrix.adjugate_apply]
  apply determinant_bound_by_entry_bound_matrix_determinant_diophantine_approximation
  intro p q
  by_cases hp : p = j
  · subst hp
    rw [Matrix.updateRow_self]
    by_cases hq : q = i
    · subst hq; simp [hx1]
    · simp [Pi.single_apply, hq]; linarith
  · rw [Matrix.updateRow_ne hp]; exact hx p q

lemma matrix_product_entry_bound_matrix_determinant_diophantine_approximation_3 {ι κ μ : Type} [Fintype κ] (P : Matrix ι κ ℤ) (Q : Matrix κ μ ℤ) (x y : ℤ)
    (hP : ∀ i j, |P i j| ≤ x) (hQ : ∀ i j, |Q i j| ≤ y) (i : ι) (j : μ) :
    |(P * Q) i j| ≤ (Fintype.card κ : ℤ) * (x * y) := by
  rw [Matrix.mul_apply]
  calc |∑ k, P i k * Q k j| ≤ ∑ k, |P i k * Q k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, x * y := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (hP i k) (hQ k j) (abs_nonneg _) ((abs_nonneg _).trans (hP i k))
    _ = (Fintype.card κ : ℤ) * (x * y) := by simp

lemma factorial_le_pow_of_le {k n : ℕ} {X : ℤ} (hk : k ≤ n) (h_n_le_x_2 : (n : ℤ) ≤ X) (hX : 1 ≤ X) :
    ((k.factorial : ℕ) : ℤ) ≤ X ^ n := by
  have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
  have h2 : (k : ℤ) ^ k ≤ X ^ k := pow_le_pow_left₀ (by positivity) ((by exact_mod_cast hk : (k : ℤ) ≤ n).trans h_n_le_x_2) k
  have h3 : X ^ k ≤ X ^ n := pow_le_pow_right₀ hX hk
  calc ((k.factorial : ℕ) : ℤ) ≤ ((k ^ k : ℕ) : ℤ) := by exact_mod_cast h1
    _ = (k : ℤ) ^ k := by push_cast; rfl
    _ ≤ X ^ n := h2.trans h3

lemma dot_mul_symmetric_product {κ m : Type} [Fintype κ] [Fintype m] (A : Matrix κ m ℤ) (y : κ → ℤ) :
    y ⬝ᵥ ((A * Aᵀ) *ᵥ y) = (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y A (Aᵀ *ᵥ y), Matrix.mulVec_transpose]

lemma matrix_cofactor_annihilates_kernel {κ m : Type} [Fintype κ] [DecidableEq κ] [Fintype m] [DecidableEq m]
    (A : Matrix κ m ℤ) :
    A * (Matrix.diagonal (fun _ => (A * Aᵀ).det) - Aᵀ * (A * Aᵀ).adjugate * A) = 0 := by
  rw [Matrix.mul_sub]
  have e1 : A * (Aᵀ * (A * Aᵀ).adjugate * A) = ((A * Aᵀ) * (A * Aᵀ).adjugate) * A := by
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  ext k i
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    mul_comm, sub_self]

lemma cofactor_matrix_acts_as_det_on_kernel {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (A : Matrix κ (Fin n) ℤ)
    (x : vec_2 n ℝ) (hAx : (A.map (Int.castRingHom ℝ)) *ᵥ x = 0) :
    ((Matrix.diagonal (fun _ => (A * Aᵀ).det) - Aᵀ * (A * Aᵀ).adjugate * A).map
      (Int.castRingHom ℝ)) *ᵥ x = (((A * Aᵀ).det : ℤ) : ℝ) • x := by
  rw [Matrix.map_sub _ (map_sub (Int.castRingHom ℝ)), Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map, Matrix.diagonal_map (map_zero _), Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero, Matrix.mulVec_zero,
    sub_zero]
  ext i
  simp [Matrix.mulVec_diagonal]

lemma existence_of_bounded_integer_solution {n : ℕ} (R : Set (vec_2 n ℤ)) (v : Fin n → vec_2 n ℤ)
    (mul_inv_cancel_3 : ∀ r ∈ R, ∀ j, r ⬝ᵥ v j = 0) (K : sq_matrix n ℤ) (hK : Kᵀ = K)
    (hnd : ∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0)
    (Y Z : ℤ) (log_height_nonneg_2 : 0 ≤ Y) (h_z_nonneg : 0 ≤ Z) (boolean_component_weight : ∀ j i, |v j i| ≤ Y) (log_approx_bound_2 : ∀ i j, |K i j| ≤ Z) :
    ∃ N : ℕ, 0 < N ∧ (N : ℤ) ≤ (n.factorial : ℤ) * ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n ∧
      ∀ a : vec_2 n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0 := by
  classical
  obtain ⟨μ, pair_element, j_eq_j_prime, lin_indep_prop, h_det_2⟩ := exists_linearIndependent' ℚ (fun j : Fin n => cast_vec_int_to_rat (v j))
  haveI : Finite μ := Finite.of_injective pair_element j_eq_j_prime
  letI : Fintype μ := Fintype.ofFinite μ
  have h_lin_indep_char_zero : LinearIndependent ℚ (fun u => cast_vec_int_to_rat (v (pair_element u))) := h_det_2
  have card_mu_succ : Fintype.card μ ≤ n := by simpa using h_lin_indep_char_zero.fintype_card_le_finrank
  set Q : Matrix (Fin n) μ ℤ := Matrix.of fun i u => v (pair_element u) i with hQ
  set bounded_at_stage : Matrix μ μ ℤ := Qᵀ * K * Q with h_in_vanishing_ideal
  have ring_hom_ext_via_adic_hausdorff : ∀ z : vec_2 n ℤ, (∀ u, z ⬝ᵥ v (pair_element u) = 0) → ∀ j, z ⬝ᵥ v j = 0 := by
    intro z hz j
    have hmem : cast_vec_int_to_rat (v j) ∈ Submodule.span ℚ (Set.range (fun u => cast_vec_int_to_rat (v (pair_element u)))) := by
      have h := Submodule.subset_span (R := ℚ) (s := Set.range (fun j : Fin n => cast_vec_int_to_rat (v j))) ⟨j, rfl⟩
      rw [← lin_indep_prop] at h
      exact h
    exact orthogonal_to_span_implies_zero_dot (fun u => v (pair_element u)) (v j) z hmem hz
  have hsym : ∀ x w : vec_2 n ℤ, x ⬝ᵥ K *ᵥ w = (K *ᵥ x) ⬝ᵥ w := by
    intro x w
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK]
  have hQR : ∀ y : μ → ℤ, ∀ r ∈ R, r ⬝ᵥ (Q *ᵥ y) = 0 := by
    intro y r hr
    rw [Matrix.dotProduct_mulVec]
    have : r ᵥ* Q = 0 := by
      ext u
      simpa [Matrix.vecMul, dotProduct, hQ] using mul_inv_cancel_3 r hr (pair_element u)
    rw [this, zero_dotProduct]
  have pair_second_component : ∀ z : vec_2 n ℤ, ∀ u, (Qᵀ *ᵥ z) u = z ⬝ᵥ v (pair_element u) := by
    intro z u
    simp [Matrix.mulVec, dotProduct, hQ, mul_comm]
  have v_le_bound_expr : ∀ z : vec_2 n ℤ, Qᵀ *ᵥ (K *ᵥ z) = 0 → ∀ j, z ⬝ᵥ K *ᵥ v j = 0 := by
    intro z hz j
    rw [hsym]
    apply ring_hom_ext_via_adic_hausdorff
    intro u
    rw [← pair_second_component, hz, Pi.zero_apply]
  have differentiability_of_matrix_determinant : bounded_at_stage.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hx0 : Q *ᵥ y = 0 := by
      apply hnd
      · exact hQR y
      · apply v_le_bound_expr
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        exact hy
    apply hy0
    apply linear_independence_over_integers (fun u => v (pair_element u)) h_lin_indep_char_zero y
    intro i
    have := congrFun hx0 i
    simpa [Matrix.mulVec, dotProduct, hQ] using this
  set N : ℕ := bounded_at_stage.det.natAbs with hN
  have theta_nonvanishing : (N : ℤ) = |bounded_at_stage.det| := by rw [hN]; exact Int.natCast_natAbs _
  refine ⟨N, Int.natAbs_pos.mpr differentiability_of_matrix_determinant, ?_, ?_⟩
  · have h1 : ∀ i q, |(Qᵀ * K) i q| ≤ (n : ℤ) * (Y * Z) := by
      intro i q
      have := matrix_product_entry_bound_matrix_determinant_diophantine_approximation_3 Qᵀ K Y Z (fun i p => by simpa [hQ] using boolean_component_weight (pair_element i) p) log_approx_bound_2 i q
      simpa using this
    have h2 : ∀ i w, |bounded_at_stage i w| ≤ (n : ℤ) * ((n : ℤ) * (Y * Z) * Y) := by
      intro i w
      have := matrix_product_entry_bound_matrix_determinant_diophantine_approximation_3 (Qᵀ * K) Q _ Y h1 (fun p u => by simpa [hQ] using boolean_component_weight (pair_element u) p) i w
      simpa [h_in_vanishing_ideal] using this
    have he0 : 0 ≤ (n : ℤ) * ((n : ℤ) * (Y * Z) * Y) := by positivity
    have hdb := determinant_bound_by_entry_bound_matrix_determinant_diophantine_approximation bounded_at_stage ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1)
      (fun i w => (h2 i w).trans (by linarith))
    rw [theta_nonvanishing]
    have hf : (((Fintype.card μ).factorial : ℕ) : ℤ) ≤ (n.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le card_mu_succ
    have hp : ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ Fintype.card μ ≤
        ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n := pow_le_pow_right₀ (by linarith) card_mu_succ
    calc |bounded_at_stage.det| ≤ (((Fintype.card μ).factorial : ℕ) : ℤ) *
          ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ Fintype.card μ := hdb
      _ ≤ (n.factorial : ℤ) * ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n :=
          mul_le_mul hf hp (by positivity) (by positivity)
  · intro a
    set w : μ → ℤ := Qᵀ *ᵥ (K *ᵥ a) with hw
    set ε : ℤ := if 0 < bounded_at_stage.det then 1 else -1 with hε
    have h_coeff_zero_8 : ε * bounded_at_stage.det = (N : ℤ) := by
      rw [theta_nonvanishing, hε]
      split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) differentiability_of_matrix_determinant)]; ring
    set y : μ → ℤ := ε • (bounded_at_stage.adjugate *ᵥ w) with hy
    have h_g_exists : bounded_at_stage *ᵥ y = (N : ℤ) • w := by
      rw [hy, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, h_coeff_zero_8]
    have h_g_y_eq : Qᵀ *ᵥ (K *ᵥ (Q *ᵥ y)) = (N : ℤ) • w := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact h_g_exists
    refine ⟨Q *ᵥ y, hQR y, ?_⟩
    apply v_le_bound_expr
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h_g_y_eq, ← hw]
    ext u
    simp

lemma factorial_power_bound_matrix_determinant_diophantine_approximation (n : ℕ) (X : ℤ) (hX : 2 ≤ X) (h_n_le_x_2 : (n : ℤ) ≤ X) :
    ((n.factorial : ℕ) : ℤ) * ((n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) + 1) ^ n
      ≤ X ^ (8 * n ^ 2 + 15 * n) := by
  have hX1 : 1 ≤ X := by linarith
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith
  have hf : ((n.factorial : ℕ) : ℤ) ≤ X ^ n := factorial_le_pow_of_le le_rfl h_n_le_x_2 hX1
  have opaque_X_property_from_group_data : (n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) + 1 ≤ X ^ (8 * n + 14) := by
    have a1 : (n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) ≤
        X * (X * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) := by gcongr
    have a2 : X * (X * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) = X ^ (8 * n + 13) := by ring
    have a3 : 1 ≤ X ^ (8 * n + 13) := one_le_pow₀ hX1
    have a_le_t_minus_invR_times_J_with_Q : X ^ (8 * n + 14) = X * X ^ (8 * n + 13) := by ring
    rw [a2] at a1
    rw [a_le_t_minus_invR_times_J_with_Q]
    nlinarith
  calc _ ≤ X ^ n * (X ^ (8 * n + 14)) ^ n :=
        mul_le_mul hf (pow_le_pow_left₀ (by positivity) opaque_X_property_from_group_data n) (by positivity) (by positivity)
    _ = X ^ (8 * n ^ 2 + 15 * n) := by rw [← pow_mul, ← pow_add]; ring_nf

theorem bounded_rational_solution_existence_matrix_determinant_diophantine_approximation : bounded_rational_solution_existence_bounded_complex_field_properties := by
  intro n
  refine ⟨(8 * n ^ 2 + 15 * n + 5) * (n + 2), fun B R hR => ?_⟩
  classical
  set L : ℤ := (B : ℤ) + 2 with hL
  set X : ℤ := ((n : ℤ) + 1) * L with h_ratio_quantity_eq
  have hL2 : 2 ≤ L := by rw [hL]; have : (0 : ℤ) ≤ B := by positivity
                         linarith
  have hX2 : 2 ≤ X := by rw [h_ratio_quantity_eq]; nlinarith
  have hX1 : 1 ≤ X := by linarith
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith
  have h_n_le_x_2 : (n : ℤ) ≤ X := by rw [h_ratio_quantity_eq]; nlinarith
  have hBX : (B : ℤ) ≤ X := by rw [h_ratio_quantity_eq]; nlinarith
  have deriv_integrable : X ≤ L ^ (n + 2) := by
    have h1 : (n : ℤ) + 1 ≤ L ^ (n + 1) := by
      have a : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have b : ((2 : ℤ)) ^ (n + 1) ≤ L ^ (n + 1) := pow_le_pow_left₀ (by norm_num) hL2 _
      have a' : ((n : ℤ) + 1) < 2 ^ (n + 1) := by exact_mod_cast a
      linarith
    rw [h_ratio_quantity_eq, pow_succ]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have h_analytic_at_3 : ∀ e, e ≤ 8 * n ^ 2 + 15 * n + 5 → X ^ e ≤ ((B + 2 : ℕ) : ℤ) ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by
    intro e he
    have : ((B + 2 : ℕ) : ℤ) = L := by rw [hL]; push_cast; ring
    rw [this]
    calc X ^ e ≤ X ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_right₀ hX1 he
      _ ≤ (L ^ (n + 2)) ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_left₀ h_log_height_nonneg_3 deriv_integrable _
      _ = L ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by rw [← pow_mul, mul_comm]
  clear_value X L
  have h_top_val_bound : R.Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-(B : ℤ)) B)
      (fun _ => Set.finite_Icc _ _))
    intro r hr
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    exact abs_le.mp (hR r hr i)
  haveI : Finite R := h_top_val_bound.to_subtype
  obtain ⟨κ, a, ha, h_deformation, hli⟩ := exists_linearIndependent' ℚ (fun r : R => cast_vec_int_to_rat (r : vec_2 n ℤ))
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  set rr : κ → vec_2 n ℤ := fun k => ((a k : R) : vec_2 n ℤ) with h_r_le_r_prime
  have h_rr_in_r : ∀ k, rr k ∈ R := fun k => (a k).2
  have h_ring_extension : LinearIndependent ℚ (fun k => cast_vec_int_to_rat (rr k)) := hli
  have h_card_pair_sum : Fintype.card κ ≤ n := by
    have := h_ring_extension.fintype_card_le_finrank
    simpa using this
  have card_le_x : ((Fintype.card κ : ℕ) : ℤ) ≤ X := (by exact_mod_cast h_card_pair_sum : ((Fintype.card κ : ℕ) : ℤ) ≤ n).trans h_n_le_x_2
  set A : Matrix κ (Fin n) ℤ := Matrix.of fun k i => rr k i with hA
  set H : Matrix κ κ ℤ := A * Aᵀ with hH
  set d : ℤ := H.det with hd
  have moller_character_formula : d ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [← dot_mul_symmetric_product A y]
      have : y ⬝ᵥ (H *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
      exact this
    have h2 : Aᵀ *ᵥ y = 0 := dotProduct_self_eq_zero.mp h1
    apply hy0
    apply linear_independence_over_integers rr h_ring_extension y
    intro i
    have := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, hA] using this
  set Pm : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun _ => d) - Aᵀ * H.adjugate * A with p_eq_maximal_ideal
  set v : Fin n → vec_2 n ℤ := fun j i => Pm i j with boolean_component_weight
  have h_sigma_3 : A * Pm = 0 := matrix_cofactor_annihilates_kernel A
  have height_bound_bilinear : ∀ k j, rr k ⬝ᵥ v j = 0 := by
    intro k j
    have := congrFun (congrFun h_sigma_3 k) j
    simpa [Matrix.mul_apply, dotProduct, hA, boolean_component_weight] using this
  have mul_inv_cancel_3 : ∀ r ∈ R, ∀ j, r ⬝ᵥ v j = 0 := by
    intro r hr j
    have hmem : cast_vec_int_to_rat r ∈ Submodule.span ℚ (Set.range (fun k => cast_vec_int_to_rat (rr k))) := by
      have h := Submodule.subset_span (R := ℚ) (s := Set.range (fun r : R => cast_vec_int_to_rat (r : vec_2 n ℤ))) ⟨⟨r, hr⟩, rfl⟩
      rw [← h_deformation] at h
      exact h
    rw [dotProduct_comm]
    exact orthogonal_to_span_implies_zero_dot rr r (v j) hmem (fun k => by rw [dotProduct_comm]; exact height_bound_bilinear k j)
  have prod_in_weight_submodule : ∀ k i, |A k i| ≤ X := fun k i => (hR _ (h_rr_in_r k) i).trans (by exact_mod_cast hBX)
  have h_entry_bound_2 : ∀ i k, |Aᵀ i k| ≤ X := fun i k => prod_in_weight_submodule k i
  have h_second_component_17 : ∀ k l, |H k l| ≤ X ^ 3 := by
    intro k l
    calc |H k l| ≤ (n : ℤ) * (X * X) := by
          have := matrix_product_entry_bound_matrix_determinant_diophantine_approximation_3 A Aᵀ X X prod_in_weight_submodule h_entry_bound_2 k l
          simpa using this
      _ ≤ X * (X * X) := by gcongr
      _ = X ^ 3 := by ring
  have h_x_cubed_le : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have house_pow_le_pow_house : ∀ e, X ^ e * (X ^ 3) ^ Fintype.card κ ≤ X ^ (e + 3 * n) := by
    intro e
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hadj : ∀ k l, |H.adjugate k l| ≤ X ^ (4 * n) := by
    intro k l
    calc |H.adjugate k l| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ :=
          adjugate_entry_bound_matrix_determinant_diophantine_approximation_3 H _ h_x_cubed_le h_second_component_17 k l
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact factorial_le_pow_of_le h_card_pair_sum h_n_le_x_2 hX1
      _ ≤ X ^ (n + 3 * n) := house_pow_le_pow_house n
      _ = X ^ (4 * n) := by ring_nf
  have hdb : |d| ≤ X ^ (4 * n) := by
    calc |d| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ := determinant_bound_by_entry_bound_matrix_determinant_diophantine_approximation H _ h_second_component_17
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact factorial_le_pow_of_le h_card_pair_sum h_n_le_x_2 hX1
      _ ≤ X ^ (n + 3 * n) := house_pow_le_pow_house n
      _ = X ^ (4 * n) := by ring_nf
  have hM1 : ∀ i l, |(Aᵀ * H.adjugate) i l| ≤ X ^ (4 * n + 2) := by
    intro i l
    calc |(Aᵀ * H.adjugate) i l| ≤ (Fintype.card κ : ℤ) * (X * X ^ (4 * n)) :=
          matrix_product_entry_bound_matrix_determinant_diophantine_approximation_3 _ _ _ _ h_entry_bound_2 hadj i l
      _ ≤ X * (X * X ^ (4 * n)) := by gcongr
      _ = X ^ (4 * n + 2) := by ring
  have hM2 : ∀ i j, |(Aᵀ * H.adjugate * A) i j| ≤ X ^ (4 * n + 4) := by
    intro i j
    calc |(Aᵀ * H.adjugate * A) i j| ≤ (Fintype.card κ : ℤ) * (X ^ (4 * n + 2) * X) :=
          matrix_product_entry_bound_matrix_determinant_diophantine_approximation_3 _ _ _ _ hM1 prod_in_weight_submodule i j
      _ ≤ X * (X ^ (4 * n + 2) * X) := by gcongr
      _ = X ^ (4 * n + 4) := by ring
  have hPb : ∀ i j, |Pm i j| ≤ X ^ (4 * n + 5) := by
    intro i j
    have hdiag : |Matrix.diagonal (fun _ : Fin n => d) i j| ≤ X ^ (4 * n + 4) := by
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        exact hdb.trans (pow_le_pow_right₀ hX1 (by omega))
      · simp only [Matrix.diagonal_apply_ne _ hij, abs_zero]; positivity
    calc |Pm i j| ≤ |Matrix.diagonal (fun _ : Fin n => d) i j| + |(Aᵀ * H.adjugate * A) i j| := by
          rw [p_eq_maximal_ideal, Matrix.sub_apply]; exact abs_sub _ _
      _ ≤ X ^ (4 * n + 4) + X ^ (4 * n + 4) := add_le_add hdiag (hM2 i j)
      _ ≤ X * X ^ (4 * n + 4) := by nlinarith [pow_nonneg h_log_height_nonneg_3 (4 * n + 4)]
      _ = X ^ (4 * n + 5) := by ring
  have hvb : ∀ j i, |v j i| ≤ X ^ (4 * n + 5) := fun j i => hPb i j
  refine ⟨v, fun j => ⟨fun i => ?_, fun r hr => mul_inv_cancel_3 r hr j⟩, ?_, ?_⟩
  ·
    have := (hvb j i).trans (h_analytic_at_3 (4 * n + 5) (by nlinarith))
    rw [hL]
    exact_mod_cast this
  ·
    intro x hx
    set f := Int.castRingHom ℝ
    have hAx : (A.map f) *ᵥ x = 0 := by
      ext k
      have := hx (rr k) (h_rr_in_r k)
      simpa [Matrix.mulVec, dotProduct, hA, integer_to_real_embedding_matrix_determinant_diophantine_approximation, f] using this
    have hPx : (Pm.map f) *ᵥ x = (d : ℝ) • x := cofactor_matrix_acts_as_det_on_kernel A x hAx
    have hsum : ∑ j, x j • int_to_real_matrix_map (v j) = (Pm.map f) *ᵥ x := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, integer_to_real_embedding_matrix_determinant_diophantine_approximation, boolean_component_weight, f, mul_comm]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast moller_character_formula
    have : x = (d : ℝ)⁻¹ • ∑ j, x j • int_to_real_matrix_map (v j) := by
      rw [hsum, hPx, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · intro K log_approx_bound_2 hK hnd
    obtain ⟨N, valuation_bound_submodule_2, h_sc_reaches, norm_eq_a⟩ := existence_of_bounded_integer_solution R v mul_inv_cancel_3 K hK hnd (X ^ (4 * n + 5)) X (by positivity) h_log_height_nonneg_3
      hvb (fun i j => (log_approx_bound_2 i j).trans hBX)
    refine ⟨N, valuation_bound_submodule_2, ?_, norm_eq_a⟩
    have hfin := factorial_power_bound_matrix_determinant_diophantine_approximation n X hX2 h_n_le_x_2
    have := (h_sc_reaches.trans hfin).trans (h_analytic_at_3 (8 * n ^ 2 + 15 * n) (by omega))
    exact_mod_cast this

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation

import Proofs.integer_matrix_determinant_bounds
import Proofs.growth_bound_predicates_2
import Proofs.orthogonality_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix
theorem bounded_integer_orthogonality_property_holds : bounded_integer_orthogonality_property := by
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

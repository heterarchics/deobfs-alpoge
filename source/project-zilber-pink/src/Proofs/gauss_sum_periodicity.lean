import Proofs.galois_descent_vanishing_transfer
import Proofs.galois_theta_symplectic
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.R
open Matrix Complex Filter Topology matrix_quadratic_form_bounds.torus_fourier_theta_series
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
variable {g : ℕ}

theorem even_length_avg_formula (l : ℕ) (τ : triplet_structure g) (a : lie_algebra_basis_structure g) : complex_span_of_rational_lattice (2 * l) τ a = base_scale_factor τ (((4 * l : ℕ) : ℂ)⁻¹ • cast_vec_int_to_rat a) := by
  rw [← avg_eq_smul_inv, complex_span_of_rational_lattice]; congr 1; ext i; push_cast; ring
theorem eventually_in_set_gauss_sum_identities : ∀ᶠ u in comap im atTop, u ∈ bounded_coefficient_condition_bounded_growth_radical := (eventually_gt_atTop (0 : ℝ)).comap im
theorem comap_neBot_2 : (comap im atTop).NeBot := Filter.NeBot.comap_of_surj inferInstance im_surjective
theorem periodicity_implies_integer {f : ℂ → ℂ} {q : ℚ} (h : exponential_growth_rate f q) (n : ℕ) {a : ℂ} (H : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, f u = ex a * f (u + n)) :
    ∃ w : ℤ, a + q * n = w := by
  obtain ⟨c, hc, h⟩ := h
  have := comap_neBot_2
  have h1 : Tendsto (fun u : ℂ => u + n) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun u => by simp)
  have h2 := (h.comp h1).const_mul (ex (a + q * n))
  refine complex_exp_eq_one_iff_int (mul_right_cancel₀ hc ((tendsto_nhds_unique_of_eventuallyEq h2 h ?_).trans (one_mul c).symm))
  filter_upwards [eventually_in_set_gauss_sum_identities] with u hu
  have := complex_exp_ne_zero_torus_fourier_theta_series (q * n)
  rw [Function.comp, H u hu, mul_add, exp_addition_formula, exp_addition_formula]; field_simp

theorem character_action_scalar_multiplication_gauss_sum_identities (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) : periodic_coefficient_divisibility := by
  rintro g M ⟨pow_k_eq_16, ⟨𝒯, ⟨hM, -⟩, -⟩, -⟩ c₀ τ z R e l s₀ N s hl rho_edge_bound - - hR valuation_bound_submodule_2 exists_integer_valued_element_sharing_kernel hτ hz hN ha
  obtain ⟨N₀, r_nonneg⟩ : ∃ N₀, R.1 = 1 + N₀ := ⟨R.1 - 1, by abel⟩
  have hχ := norm_preservation_mod_2N l1 (N := 2) (Or.inl hR)
  rw [r_nonneg, add_sub_cancel_left] at valuation_bound_submodule_2 exists_integer_valued_element_sharing_kernel ⊢
  have hH : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ n : ℕ, u + n ∈ bounded_coefficient_condition_bounded_growth_radical := fun u hu n => by simpa [bounded_coefficient_condition_bounded_growth_radical] using hu
  have it : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ n : ℕ, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, base_scale_factor (τ u) y =
      κ * base_scale_factor (τ (u + (n * e : ℕ))) (y + (n : ℂ) • map_ofReal_formula N₀ *ᵥ y) := fun u hu n => by
    induction n with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ n ih =>
      obtain ⟨κ, hκ, h⟩ := ih
      obtain ⟨a, -, b, -⟩ := hτ _ (hH u hu (n * e))
      obtain ⟨κ', hκ', h'⟩ := theta_eq_smul l1 choice_q_H_pi_bound R a hχ
      refine ⟨κ * κ', mul_ne_zero hκ hκ', fun y => ?_⟩
      rw [h, h', ← b, mul_assoc, r_nonneg, map_add, map_one, add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec,
        ← map_mul, valuation_bound_submodule_2, map_zero, zero_mulVec, smul_zero, add_zero, Nat.cast_succ n, add_smul, one_smul, add_assoc y,
        add_assoc u]
      congr 4; push_cast; ring
  obtain ⟨j, hj⟩ := periodicity_implies_integer hz e (a := 0) fun u hu => by rw [complex_exponential_at_zero_equals_one, one_mul, (hτ u hu).2.2.2]
  obtain ⟨M', rfl⟩ : ∃ M', M = 4 * M' := (Dvd.dvd.trans ⟨4, rfl⟩ pow_k_eq_16 : 4 ∣ M)
  have h_last_bound_4 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have omega1_relation : (M' : ℂ) ≠ 0 := by exact_mod_cast (by omega : M' ≠ 0)
  have := Fact.mk hl
  have nz : ∀ n : ℕ, 0 < n → n < l → (n : ZMod l) ≠ 0 := fun n a b h =>
    absurd (Nat.le_of_dvd a ((ZMod.natCast_eq_zero_iff _ _).1 h)) (by omega)
  have h2 : (2 : ZMod l) ≠ 0 := by exact_mod_cast nz 2 two_pos (by omega)
  set W := s • N₀ - (-(2 * j)) • N with hW
  have key : ∀ a : lie_algebra_basis_structure g, ((closure_transfer_across_spans (W *ᵥ a) a : ℤ) : ZMod l) = 0 := fun a => by
    obtain ⟨η, D, k, q, hD, hq, h_bound_29, b, t, ht, hQ⟩ := ha a
    set X := (4 : ℤ) • a + (2 * l : ℤ) • η with hX
    obtain ⟨w, hw⟩ := periodicity_implies_integer hq (2 * (4 * M') ^ 2 * l * e) (a := M' ^ 2 * closure_transfer_across_spans (N₀ *ᵥ X) X / l) fun u hu => by
      obtain ⟨κ, hκ, h⟩ := it u hu (2 * (4 * M') ^ 2 * l)
      have data_bundle_almost_complex_lattice_automorphic := lattice_polarization_property l1 (hτ _ (hH u hu (2 * (4 * M') ^ 2 * l * e))).1
      have hy := scaled_sum_in_lattice hM fun j => ((c₀ j : ℕ) : ℤ)
      have e1 : ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • map_ofReal_formula N₀ *ᵥ (((4 * l : ℕ) : ℂ)⁻¹ • cast_vec_int_to_rat X) =
          (2 : ℂ) • ((4 * M' ^ 2 : ℕ) : ℂ) • cast_vec_int_to_rat (N₀ *ᵥ X) := by
        rw [mulVec_smul, int_matrix_vec_mul_compat_complex, smul_smul, smul_smul]; congr 1; push_cast; field_simp
      have e2 : ∀ y : fin_g_coproduct g → ℂ, ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • y =
          (2 * (4 * M' : ℕ) : ℂ) • (l : ℂ) • ((4 * M' : ℕ) : ℂ) • y := fun y => by
        rw [smul_smul, smul_smul]; congr 1; push_cast; ring
      simp only [pair_well_formed, even_length_avg_formula, coefficient_sum_formula]
      rw [h, h, mul_div_mul_left _ _ hκ, e1, data_bundle_almost_complex_lattice_automorphic.joint_step_measure (nat_scalar_preserves_lattice _ (integer_vector_in_lattice _)), e2,
        data_bundle_almost_complex_lattice_automorphic.affine_transform hy (nat_scalar_preserves_lattice l (scalar_matrix_commute_lattice _ hy)), mul_div_assoc, sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right, alternating_bilinear_form_siegel_parabolic_covering, int_matrix_vec_mul_compat_complex, dot_product_preserves_integers]
      congr 2
      rw [closure_transfer_across_spans]; generalize (N₀ *ᵥ X) ⬝ᵥ _ = p
      push_cast; field_simp
    have dq_eq_ks : (D : ℂ) * q = k * s₀ := by exact_mod_cast h_bound_29
    have e1 : D * M' ^ 2 * closure_transfer_across_spans (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j = D * l * w := by
      have : (D * M' ^ 2 * closure_transfer_across_spans (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j : ℂ) = D * l * w := by
        push_cast at hw; field_simp at hw
        linear_combination D * hw - 32 * M' ^ 2 * l ^ 2 * k * hj - 32 * M' ^ 2 * l ^ 2 * e * dq_eq_ks
      exact_mod_cast this
    have e2 : t * M' ^ 2 * (s * closure_transfer_across_spans (N₀ *ᵥ X) X + 32 * j * closure_transfer_across_spans (N *ᵥ a) a) = l * (w * t * s - 32 * M' ^ 2 * j * b) :=
      mul_left_cancel₀ (by exact_mod_cast hD.ne' : (D : ℤ) ≠ 0) (by
        linear_combination t * s * e1 - 32 * M' ^ 2 * j * hQ)
    have g_inverse_lipschitz := congrArg (Int.cast : ℤ → ZMod l) e2
    have eventually_property_c_at_top : ((closure_transfer_across_spans (N₀ *ᵥ X) X : ℤ) : ZMod l) = 16 * closure_transfer_across_spans (N₀ *ᵥ a) a := by
      simp only [hX, closure_transfer_across_spans, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat]
      ring
    have bounded_height_and_index_main_implication : closure_transfer_across_spans (W *ᵥ a) a = s * closure_transfer_across_spans (N₀ *ᵥ a) a + 2 * j * closure_transfer_across_spans (N *ᵥ a) a := by
      simp only [hW, closure_transfer_across_spans, sub_mulVec, smul_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat, Int.cast_pow, eventually_property_c_at_top,
      zero_mul] at g_inverse_lipschitz
    have ht' : (t : ZMod l) ≠ 0 := fun h => ht ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ht' (pow_ne_zero 2 (nz M' (by omega) (by omega))))
      (pow_ne_zero 4 h2)) ?_
    rw [bounded_height_and_index_main_implication]; push_cast; linear_combination g_inverse_lipschitz
  set S := Wᵀ * J (Fin g) ℤ with hS
  have s1 : ∀ a : lie_algebra_basis_structure g, ((a ⬝ᵥ S *ᵥ a : ℤ) : ZMod l) = 0 := fun a => by
    rw [← key a, closure_transfer_across_spans, hS, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have s2 : S - Sᵀ = (2 * j) • (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) := by
    have : N₀ᵀ * J (Fin g) ℤ = -(J (Fin g) ℤ * N₀) := eq_neg_of_add_eq_zero_left exists_integer_valued_element_sharing_kernel
    simp only [hS, hW, transpose_mul, transpose_transpose, J_transpose, transpose_sub, transpose_smul, sub_mul,
      smul_mul_assoc, neg_mul, mul_neg, neg_neg, transpose_neg, this]
    module
  have cancellation_mod_three : t_pow_r_eq l S = 0 := by
    ext i i'
    have a1 := s1 (Pi.single i 1)
    have a2 := s1 (Pi.single i' 1)
    have a3 := s1 (Pi.single i 1 + Pi.single i' 1)
    have a_le_t_minus_invR_times_J_with_Q := congrArg (Int.cast : ℤ → ZMod l) (congrFun (congrFun s2 i) i')
    rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hN i i')] at a_le_t_minus_invR_times_J_with_Q
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, one_mul, col_apply,
      Int.cast_add, Matrix.sub_apply, transpose_apply, Int.cast_sub] at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
    refine mul_left_cancel₀ h2 ?_
    rw [int_matrix_to_zmod_entrywise, Matrix.zero_apply]
    linear_combination a3 - a1 - a2 + a_le_t_minus_invR_times_J_with_Q
  refine ⟨-(2 * j), fun i i' => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
  have existence_bound_nat_param : t_pow_r_eq l (S * J (Fin g) ℤ) = 0 := by rw [map_mul, cancellation_mod_three, zero_mul]
  rw [hS, mul_assoc, J_squared, mul_neg, mul_one, map_neg, neg_eq_zero] at existence_bound_nat_param
  exact congrFun (congrFun existence_bound_nat_param i') i

end matrix_quadratic_form_bounds.number_theoretic_transfer.R

import Proofs.lie_trace_cubic_relation
import Proofs.quadratic_form_lattice_bounds
import Proofs.ackermann_growth_bounds_4
import Proofs.bounded_complex_property
import Proofs.group_action_invariance_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.flattening_exists
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent Submodule
open NormedSpace (exp)
open scoped almost_complex_lattice_automorphic.N.special_point_condition
variable {H D : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : vec_2 D.n ℝ} {q : ℚ}

theorem of_lb_and (c : ad D.L ℝ z * map_to_real_x φ = 0) (x : vec_2 H.n ℝ) : exp (ad D.L ℝ (map_to_real_x φ *ᵥ x)) *ᵥ z = z := funext fun i => by
  have e : ad D.L ℝ (map_to_real_x φ *ᵥ x) *ᵥ z = 0 := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, c, zero_mulVec, neg_zero]
  have : _ * _ = _ * _ := exp_preserves_intertwining_subalgebra (intertwiner_property (replicateCol (Fin 1) z)) (A := ad D.L ℝ (map_to_real_x φ *ᵥ x)) (B := 0)
    (show _ * _ = _ * _ from Matrix.ext fun i j => (congrFun e i).trans (by simp))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at this
  exact congrFun (congrFun this i) 0
theorem imag_det_def (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (c : ad D.L ℝ z * map_to_real_x φ = 0) (k : φᵀ * transpose_relation D.L ℚ * φ = q • transpose_relation H.L ℚ)
    (y u : vec_2 H.n ℝ) : 𝐐[D, map_to_real_x φ *ᵥ y + z] (map_to_real_x φ *ᵥ u) (map_to_real_x φ *ᵥ u) = q * 𝐐[H, y] u u := by
  have t : left_mult_conjugation D.L (map_to_real_x φ *ᵥ y + z) * map_to_real_x φ = map_to_real_x φ * left_mult_conjugation H.L y :=
    intertwine_add intertwine_one (intertwine_smul _ (intertwine_pow_two (by rw [ad_additive_adjoint_structure_constants, Matrix.add_mul, phi_preserves_bracket a, c, add_zero])))
  have k' : (map_to_real_x φ)ᵀ * transpose_relation D.L ℝ * map_to_real_x φ = (q : ℝ) • transpose_relation H.L ℝ := by
    rw [← descent_approximation_framework.bounded_valuation_data.cast_conj_matrix, ← descent_approximation_framework.bounded_valuation_data.cast_conj_matrix, show (map_to_real_x φ)ᵀ = map_to_real_x φᵀ from rfl, ← rat_det_mul, ← rat_det_mul, k, descent_approximation_framework.bounded_valuation_data.map_smul_is_smul]
  show -((map_to_real_x φ *ᵥ u) ⬝ᵥ transpose_relation D.L ℝ *ᵥ left_mult_conjugation D.L _ *ᵥ map_to_real_x φ *ᵥ u) = q * -(u ⬝ᵥ transpose_relation H.L ℝ *ᵥ left_mult_conjugation H.L y *ᵥ u)
  rw [intertwine_mat_vec t, ← vecMul_transpose _ u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, k', smul_mulVec, dotProduct_smul,
    smul_eq_mul, mul_neg]

theorem complement_mul_mu {F : ℕ → ℕ} (g : fast_growing_structure F) (gamma_existence_2 : self_referential_property F) : galois_group_compatibility (iterate_99 F) := fun H D φ z M R transformed_z h_remaining_16 submatrix_2 lv sq az hm h_good_subset_z m0 => by
  obtain ⟨q, real_inner_product_compatibility⟩ := morphism_scalar_multiple_result H D φ submatrix_2 hm
  have hq := fun i j => K.dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality R _ (K.dependence_transfer.algebraic_element_preserved_forward (Rat.castHom ℂ) (sq i j))
  choose k hk using fun i j => Nat.dvd_factorial (φ i j).den_pos ((hq i j).2.2.2.2.2.2 (φ i j) rfl).1
  obtain ⟨A, hA, A_j_is_valid_bound⟩ : ∃ A : Matrix (Fin D.n) (Fin H.n) ℤ, (∀ i j, (A i j : ℚ) = R.factorial * φ i j) ∧
      ∀ i j, |A i j| ≤ (R.factorial * R : ℕ) := ⟨of fun i j => k i j * (φ i j).num, fun i j => by
    rw [of_apply, hk i j]; push_cast; rw [← Rat.den_mul_eq_num]; ring, fun i j => by
    rw [of_apply, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ (hk i j).symm)))
      ((hq i j).2.2.2.2.2.2 (φ i j) rfl).2 (abs_nonneg _) (Nat.cast_nonneg _)⟩
  have d0 : (R.factorial : ℚ) ≠ 0 := by positivity
  have integral_closure_with_rationals : A.map (Int.castRingHom ℚ) = (R.factorial : ℚ) • φ := Matrix.ext hA
  have height_bounds_and_theta_series_approximation : A.map (Int.cast : ℤ → ℝ) = (R.factorial : ℝ) • map_to_real_x φ := Matrix.ext fun i j => by
    show ((A i j : ℤ) : ℝ) = R.factorial * (φ i j : ℝ)
    exact_mod_cast hA i j
  obtain ⟨a, mul_e2_eq_self, a1, a2⟩ := proj_second_component (M := R * (R * (R.factorial * R))) (Set.range fun (p : Fin D.n × Fin H.n) i => (D.L.c i * A) p.1 p.2) (by
    rintro _ ⟨p, rfl⟩ i
    show |∑ l, D.L.c i p.1 l * A l p.2| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((R : ℤ) * (R.factorial * R : ℕ)) fun l _ =>
      (abs_mul _ _).trans_le (mul_le_mul (h_remaining_16.2.1.2 ..) (A_j_is_valid_bound ..) (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ h_remaining_16.2.1.1) h_remaining_16.2.1.1
  have e : ∀ (t : vec_2 D.n ℚ) (p : Fin D.n × Fin H.n), ∑ i, ((D.L.c i * A) p.1 p.2 : ℤ) * t i = R.factorial * (ad D.L ℚ t * φ) p.1 p.2 :=
    fun t p => by
      rw [ad, Matrix.sum_mul, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, hA, Matrix.map_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
  simp only [Set.forall_mem_range, e, mul_eq_zero_iff_left d0] at a1 a2
  replace a1 : ∀ j, ad D.L ℝ (int_to_real_matrix_map (a j)) * map_to_real_x φ = 0 := fun j => by
    rw [int_to_real_matrix_map, ad_real_commutes_with_coe, ← rat_det_mul]
    exact Matrix.ext fun i l => (congrArg Rat.cast (a1 j (i, l))).trans Rat.cast_zero
  replace hq := fun i j => (hq i j).1
  clear hk k e hA sq submatrix_2
  have n1 : R + 1 ≤ F R := (fast_growing_bounds_algebraic.N.R_le_iterated_F (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have shift_two : R.factorial * R ≤ F R := (fast_growing_bounds_algebraic.N.R_le_iterated_F (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have degree_triple : (2 * (R * (R * (R * (R.factorial * R)))) + 1) ^ 2 ^ R ≤ F R := (fast_growing_bounds_algebraic.N.R_le_iterated_F (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have square_cubic_bound : (2 * F R ^ (1 + ((23 + 1) * F R + (23 + 1) + 2) + 1) + 1) ^ ((R + R + R) * R) ≤ iterate_99 F R :=
    have := fast_growing_bounds_algebraic.N.scaled_matrix g; fast_growing_bounds_algebraic.N.R_le_iterated_F (F := F) (k := 99) (R := R) _
  have gamma_existence_2 := (gamma_existence_2 D R h_remaining_16).1
  generalize F R = b at n1 shift_two degree_triple square_cubic_bound gamma_existence_2
  have f_preserves_bound : 65536 ≤ R := h_remaining_16.1
  have bound_on_exponential_expression := h_remaining_16.2.1.1
  have param_b_n_k_exp := transformed_z.2.1.1
  have t : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have r1 : (R : ℝ) + 1 ≤ b ^ 1 := by rw [pow_one]; exact_mod_cast n1
  have al : ∀ {n} {y : vec_2 n ℝ}, coordinate_integrality ℝ R y → vector_bounded_by_power b 1 y := fun {n y} h i =>
    ((Complex.norm_real (y i)).ge.trans (K.dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality R _ (K.dependence_transfer.algebraic_element_preserved_forward Complex.ofRealHom (h (i, ())))).1).trans r1
  have map_to_V : ∀ {v : vec_2 D.n ℤ} {c : ℕ}, c ≤ b → (∀ i, |v i| ≤ c) → 𝐐[D, map_to_real_x φ *ᵥ H.y₀ + z] (int_to_real_matrix_map v) (int_to_real_matrix_map v) ≤ b ^ (23 + 1) := fun l h =>
    countable_alg_closed (by exact_mod_cast (by omega : D.n ≤ b)) t (fun i j k => le_trans (by exact_mod_cast (h_remaining_16.2.1.2 i j k).trans (lt_add_one _).le) r1)
      (fun i => (abs_add_le _ _).trans (sum_le_pow_succ (i := 3) t (dot_product_eval (i := 1) (j := 1) (by exact_mod_cast (by omega : H.n ≤ b)) (u := map_to_real_x φ i)
        (fun j => ((Complex.norm_ratCast (φ i j)).ge.trans (hq i j)).trans r1) (al transformed_z.2.2)) ((al az i).trans (computable_pred_nat_le_computable_function_closure_5 t (by norm_num)))))
      fun i => by rw [coe_vec_apply_eq, pow_one]; exact_mod_cast (h i).trans (Nat.cast_le.2 l)
  let v : gl_int H.n → Fin H.n ⊕ Fin D.n → vec_2 D.n ℤ := fun γ => Sum.elim (fun j => A *ᵥ γ.1 *ᵥ Pi.single j 1) a
  have indicator_index : ∀ (γ : gl_int H.n) u, int_to_real_matrix_map (A *ᵥ γ.1 *ᵥ u) = map_to_real_x φ *ᵥ gl_int_to_matrix_R ℝ γ *ᵥ ((R.factorial : ℝ) • int_to_real_matrix_map u) := fun γ u => by
    rw [matrix_mul_cast_commutes, matrix_mul_cast_commutes, height_bounds_and_theta_series_approximation, smul_mulVec, mulVec_smul, mulVec_smul]
  have key : ∀ γ : H.tag_of 3, ∃ δ ∈ D.tag_of 3, ∀ s, vector_bounded_by_power b (1 + ((23 + 1) * b + (23 + 1) + 2) + 1) (int_to_real_matrix_map (δ.1 *ᵥ v γ s)) := fun γ => by
    have submonoid_element_is_nonsingular := membership_implies_lattice_condition γ.2
    obtain ⟨w, -, hw, -⟩ := almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A.exists_g_properties matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (submonoid_element_is_nonsingular.2 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)
    have G := exp_ad_preserves_data_structure D (map_to_real_x φ *ᵥ w)
    have x1 : map_to_real_x φ *ᵥ gl_int_to_matrix_R ℝ γ.1 *ᵥ H.y₀ + z = exp (ad D.L ℝ (map_to_real_x φ *ᵥ w)) *ᵥ (map_to_real_x φ *ᵥ H.y₀ + z) := by
      rw [mulVec_add, of_lb_and h_good_subset_z, intertwine_mat_vec (show exp (ad D.L ℝ (map_to_real_x φ *ᵥ w)) * map_to_real_x φ = map_to_real_x φ * exp (ad H.L ℝ w) from
        exp_preserves_intertwining_subalgebra (intertwiner_property (map_to_real_x φ)) (phi_preserves_bracket hm w)), hw]
    refine lattice_vector_bound (x := map_to_real_x φ *ᵥ gl_int_to_matrix_R ℝ γ.1 *ᵥ H.y₀ + z) gamma_existence_2 (by omega) t _ (x1 ▸ G.2 _ m0) (fun s => ?_) (add_mem ?_ ?_)
    · rcases s with j | j
      · have := map_to_V (v := A *ᵥ (1 : gl_int H.n).1 *ᵥ Pi.single j 1) shift_two fun i => by
          rw [Units.val_one, one_mulVec, mulVec_single_one]; exact A_j_is_valid_bound i j
        rw [indicator_index, gl_int_to_matrix_R_one, one_mulVec, imag_det_def hm h_good_subset_z real_inner_product_compatibility, ← quadratic_form_invariance_under_group submonoid_element_is_nonsingular.1, ← imag_det_def hm h_good_subset_z real_inner_product_compatibility, ← indicator_index] at this
        exact this
      · have := map_to_V degree_triple (mul_e2_eq_self j)
        rw [← quadratic_form_invariance_under_group G.1, ← x1, of_lb_and (a1 j)] at this
        exact this
    · rw [show H.y₀ = ∑ j, (H.y₀ j / R.factorial) • ((R.factorial : ℝ) • int_to_real_matrix_map (Pi.single j 1)) from funext fun i => by
        simp [Finset.sum_apply, Pi.single_apply, R.factorial_ne_zero], mulVec_sum, mulVec_sum]
      exact sum_mem fun j _ => by
        rw [mulVec_smul (gl_int_to_matrix_R ℝ γ.1), mulVec_smul (map_to_real_x φ), ← indicator_index]; exact smul_mem _ _ (subset_span ⟨.inl j, rfl⟩)
    refine (real_span_le_iff (U := almost_complex_lattice_automorphic.N.special_point_condition.block_extract_lower_right (span ℝ (Set.range fun s => int_to_real_matrix_map (v γ s))))).2 (fun _ => id) (toR_mem_span_toR.2 fun f => ?_)
    obtain ⟨c, hc⟩ := a2 (f ∘ z) fun p => by
      have := congrFun (ad_map_linear_eq (L := D.L) f z (φ *ᵥ Pi.single p.2 1)) p.1
      rw [← coe_matrix_vecMul_commute, mulVec_mulVec, h_good_subset_z, zero_mulVec, mulVec_mulVec, mulVec_single_one] at this
      exact this.symm.trans (map_zero f)
    rw [hc]
    exact sum_mem fun j _ => smul_mem _ _ (show int_to_real_matrix_map (a j) ∈ span ℝ (Set.range fun s => int_to_real_matrix_map (v γ s)) from subset_span ⟨.inr j, rfl⟩)
  choose δ d1 d2 using key
  let Γ : Subgroup (gl_int H.n) :=
    { carrier := {γ ∈ H.tag_of 3 | ∃ γ' ∈ D.tag_of M, int_vec_to_rat γ' * φ = φ * int_vec_to_rat γ ∧ ∀ t, ad D.L ℚ t * φ = 0 → int_vec_to_rat γ' *ᵥ t = t}
      mul_mem' := fun ⟨m, _, a, e, f⟩ ⟨m', _, a', e', f'⟩ => ⟨mul_mem m m', _, mul_mem a a', descent_approximation_framework.bounded_valuation_data.intertwiner_multiplicative e e', fun t c =>
        (congrArg (· *ᵥ t) (gl_int_to_matrix_R_mul _ _)).trans ((mulVec_mulVec ..).symm.trans ((congrArg _ (f' t c)).trans (f t c)))⟩
      one_mem' := ⟨one_mem _, 1, one_mem _, by simp [int_vec_to_rat], fun t _ => by simp [int_vec_to_rat]⟩
      inv_mem' := fun ⟨m, γ', a, e, f⟩ => ⟨inv_mem m, _, inv_mem a, descent_approximation_framework.bounded_valuation_data.intertwiner_inverse_swap e, fun t c => (congrArg _ (f t c).symm).trans
        ((mulVec_mulVec ..).trans ((congrArg (· *ᵥ t) (gl_int_to_matrix_R_inv γ').2).trans (one_mulVec t)))⟩ }
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R.property_R_monotone_with_params Γ (H.tag_of 3) (b ^ (1 + ((23 + 1) * b + (23 + 1) + 2) + 1))
    (fun γ (p : ((Fin H.n ⊕ Fin D.n) ⊕ Fin D.n) × Fin D.n) => p.1.elim (fun s => (δ γ).1 *ᵥ v γ s) (fun i j => (δ γ).1 i j % M) p.2) (by
      rintro γ ⟨s | i, j⟩
      · rw [Nat.cast_pow]; exact (congrArg abs (coe_vec_apply_eq _ j)).ge.trans (d2 γ s j)
      have M0 : (0 : ℤ) < M := Nat.cast_pos.2 lv.1
      have := (abs_of_nonneg (Int.emod_nonneg ((δ γ).1 i j) M0.ne')).trans_le ((Int.emod_lt_of_pos _ M0).le.trans
        (Nat.cast_le.2 ((lv.2.2.trans (by omega : R ≤ b)).trans (Nat.le_self_pow (Nat.succ_ne_zero (1 + ((23 + 1) * b + (23 + 1) + 2))) b))))
      exact_mod_cast this) fun γ γ' h => by
      have h1 : ∀ s, ((δ γ)⁻¹ * δ γ').1 *ᵥ v γ' s = v γ s := fun s => by
        rw [Units.val_mul, ← mulVec_mulVec, ← show (δ γ).1 *ᵥ v γ s = (δ γ').1 *ᵥ v γ' s from funext fun j => congrFun h (.inl s, j),
          mulVec_mulVec, (δ γ).inv_mul, one_mulVec]
      refine ⟨mul_mem γ.2 (inv_mem γ'.2), (δ γ)⁻¹ * δ γ', ((field_property_instance D M).1 _).2 ⟨(((field_property_instance D 3).1 _).1
        (mul_mem (inv_mem (d1 γ)) (d1 γ'))).1, fun i j => ?_⟩, ?_, fun t c => ?_⟩
      · rw [Units.val_mul, ← (δ γ).inv_mul, ← mul_sub, Matrix.mul_apply]
        exact Finset.dvd_sum fun l _ => (Int.ModEq.dvd (show (δ γ).1 l j % M = (δ γ').1 l j % M from congrFun h (.inr l, j))).mul_left _
      · generalize (δ γ)⁻¹ * δ γ' = ε at h1
        have h2 : ε.1 * A * γ'.1.1 = A * γ.1.1 := ext_of_mulVec_single fun j => by
          rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact h1 (.inl j)
        have h3 : ε.1 * A = A * (γ.1 * γ'.1⁻¹).1 := by
          rw [Units.val_mul, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, γ'.1.mul_inv, Matrix.mul_one]
        have : (ε.1 * A).map (Int.castRingHom ℚ) = (A * (γ.1 * γ'.1⁻¹).1).map (Int.castRingHom ℚ) := by rw [h3]
        rw [Matrix.map_mul, Matrix.map_mul, integral_closure_with_rationals, Matrix.mul_smul, Matrix.smul_mul] at this
        exact smul_right_injective _ d0 this
      obtain ⟨c, rfl⟩ := a2 t fun p => by rw [c]; rfl
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => (mulVec_smul ..).trans (congrArg _ (funext fun i => ?_))
      exact ((Int.castRingHom ℚ).map_mulVec _ (a j) i).symm.trans (congrArg Int.cast (congrFun (h1 (.inr j)) i))
  refine ⟨Γ, ⟨fun _ m => m.1, i_two_ge_one, inv_gamma_mul_eq_one.trans (le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) ?_) square_cubic_bound)⟩, fun _ m => m.2⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul (by omega) bound_on_exponential_expression

end fast_growing_bounds_algebraic.irreducible_triple_structure.flattening_exists

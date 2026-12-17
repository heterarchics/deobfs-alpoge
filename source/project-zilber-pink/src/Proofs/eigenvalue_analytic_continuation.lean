import Proofs.p_adic_approximation
import Proofs.frobenius_norm_bounds
import Proofs.equivariant_homomorphism
import Proofs.scalar_mul_congruence

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.has_real_valuation_class
open Matrix Finset
open L (parabolic_automorphism_structure left_mult_conjugation)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound)
open W (integrality_conditions_main over_morphism_component_properties)
open scoped Matrix.Norms.Frobenius

theorem is_eigenvector_pow {n : ℕ} {L : structure_alt_jac n} {R : Type} [CommRing R] {g : sq_matrix n R} (h : parabolic_automorphism_structure L g) (j : ℕ) : parabolic_automorphism_structure L (g ^ j) := by
  induction j with
  | zero => exact fun x => by simp
  | succ j i => rw [pow_succ]; exact i.mul h
theorem property_downward (D : data_bundle_almost_complex_lattice_automorphic) {E : sq_matrix D.n ℤ} {a₀ : vec_2 D.n ℚ} (h : (Int.castRingHom ℚ).mapMatrix E = ad D.L ℚ a₀) :
    ∃ a, cast_vec_int_to_rat a = ((transpose_relation D.L ℤ).det : ℚ) • a₀ := by
  have k : transpose_relation D.L ℚ = (Int.castRingHom ℚ).mapMatrix (transpose_relation D.L ℤ) := rfl
  have b : cast_vec_int_to_rat (fun i => (D.L.c i * E).trace) = transpose_relation D.L ℚ *ᵥ a₀ := funext fun i => by
    have := L.ad_trace_bilinear_form (L := D.L) (Pi.single i 1) a₀
    rw [single_one_dotProduct, ← h, show ad D.L ℚ (Pi.single i 1) = (Int.castRingHom ℚ).mapMatrix (D.L.c i) from
      (Fintype.linearCombination_apply_single ℚ _ i 1).trans (one_smul _ _), ← map_mul] at this
    exact (AddMonoidHom.map_trace (Int.castRingHom ℚ) _).trans this.symm
  refine ⟨(transpose_relation D.L ℤ).adjugate *ᵥ fun i => (D.L.c i * E).trace, (funext fun i => (Int.castRingHom ℚ).map_mulVec _ _ i).trans ?_⟩
  change (Int.castRingHom ℚ).mapMatrix _ *ᵥ cast_vec_int_to_rat _ = _
  rw [b, mulVec_mulVec, k, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]

theorem analytic_continuation_bound_instance : orbit_growth_bound := by
  intro n
  obtain ⟨w, w_is_grade_zero, w_of_EE_identity, hw⟩ := quotient_rule_derivative n
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n + 1 := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s : ℕ, (s : ℝ) = ∑ k ∈ range (n + 1), |(w k : ℝ)| :=
    ⟨∑ k ∈ range (n + 1), (w k).natAbs, by simp [Nat.cast_natAbs]⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (K : ℝ) = 6 * m ^ 2 * m * (s ^ 2 + 1) := ⟨6 * m ^ 2 * m * (s ^ 2 + 1), by push_cast; rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℝ) = (1 + 6 * m ^ 2) ^ n * n := ⟨(1 + 6 * m ^ 2) ^ n * n, by push_cast; rfl⟩
  refine ⟨(3 + (K + B)) * 2, fun D nn y hy g h => ?_⟩
  have basis_product : (D.n : ℝ) + 1 ≤ m := by rw [hm]; exact_mod_cast Nat.succ_le_succ nn
  have m1 : (1 : ℝ) ≤ m := le_trans (le_add_of_nonneg_left D.n.cast_nonneg) basis_product
  have p : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨φ, tr, adj, nil⟩ := jac_times_prod (P := -(transpose_relation D.L ℝ * left_mult_conjugation D.L y)) p.2
  have tt := L.left_mult_involution p.1
  have a1 : ∀ v, φ (-ad D.L ℝ (left_mult_conjugation D.L y *ᵥ v)) = (φ (ad D.L ℝ v))ᵀ := fun v => adj _ _ (by
    rw [(L.left_mult_matrix_is_invertible p.1).ad_linear_expansion tt, neg_mul_neg, mul_neg, ← mul_assoc _ (transpose_relation _ _), L.ad_transpose_anti_commute, neg_mul, neg_neg, mul_assoc, ← mul_assoc (left_mult_conjugation _ _),
      ← mul_assoc (left_mult_conjugation _ _), tt, one_mul, mul_assoc])
  have a2 : ∀ v, evaluation_norm_bound D y v = ‖φ (ad D.L ℝ v)‖ ^ 2 := fun v => by
    rw [norm_sq_of_bounded_degree, ← a1, ← map_mul, tr, mul_neg, trace_neg, ← L.ad_trace_bilinear_form, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
  have a3 : ∀ G G', parabolic_automorphism_structure D.L G → G * G' = 1 → φ (left_mult_conjugation D.L y * G' * left_mult_conjugation D.L y) = (φ G)ᵀ := fun G G' a e => adj _ _ (by
    have := congrArg (· * G') (a.transpose_relation e)
    simp only [mul_assoc _ G, e, mul_one] at this
    rw [mul_neg, ← mul_assoc Gᵀ, this, neg_mul, mul_assoc, ← mul_assoc (left_mult_conjugation _ _), ← mul_assoc (left_mult_conjugation _ _), tt, one_mul, mul_assoc])
  have inv_apply_2 : ∀ g : algebraic_group_decomposition D.n, over_morphism_component_properties g.1 * over_morphism_component_properties g⁻¹.1 = 1 := fun g => (L.rat_det_mul _ _).symm.trans ((congrArg map_to_real_x g.mul_inv).trans L.coe_matrix_one)
  have hG : parabolic_automorphism_structure D.L (over_morphism_component_properties g.1) := L.hom_equivariance_of_ad h
  rw [a2]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ‖φ (ad D.L ℝ (integrality_conditions_main g.1 y - y))‖ := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ norm_nonneg _
  have gp : ε ≤ 1 → ‖φ (over_morphism_component_properties g.1) * (φ (over_morphism_component_properties g.1))ᵀ - 1‖ ≤ 6 * m ^ 2 * ε := by
    have coefficient_true_branch : ∀ x, φ (left_mult_conjugation D.L x) = 1 + (2 : ℝ) • φ (ad D.L ℝ x) ^ 2 := fun x => by rw [left_mult_conjugation, map_add, map_one, map_smul, map_pow]
    rw [hε]
    refine val_power_bound basis_product (J := φ (ad D.L ℝ y)) (by rw [← a1, L.left_inverse_on_vector, map_neg]) (coefficient_true_branch y) (by rw [← map_mul, tt, map_one]) ?_
    rw [← map_add, ← L.ad_additive_adjoint_structure_constants, add_sub_cancel, ← coefficient_true_branch, ← a3 _ _ hG (inv_apply_2 g), ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, ← hG.left_mult_conjugation (inv_apply_2 g)]
    rfl
  rw [← hε]
  refine ⟨fun e j vec_concat => ?_, fun Z ⟨γ, l, e⟩ submatrix_2 => ?_⟩
  · have e1 : ε ≤ 1 := by nlinarith
    have e2 : over_morphism_component_properties (g ^ j).1 = over_morphism_component_properties g.1 ^ j := (congrArg over_morphism_component_properties (Units.val_pow_eq_pow_val _ _)).trans (map_pow (Rat.castHom ℝ).mapMatrix _ _)
    have := norm_power_bound_near_orthogonal ((gp e1).trans (mul_le_of_le_one_right (by positivity) e1)) j
    rw [← map_pow, ← e2, norm_sq_of_bounded_degree, ← a3 _ _ (e2 ▸ is_eigenvector_pow hG j) (inv_apply_2 _), ← map_mul, tr, trace_mul_comm] at this
    refine this.trans (le_trans (b := (B : ℝ)) ?_ (Nat.cast_le.2 (show B ≤ (3 + (K + B)) * 2 by omega)))
    rw [hB]
    exact mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) vec_concat) (by exact_mod_cast nn) (by positivity) (by positivity)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (transpose_relation D.L ℤ).det.natAbs := ⟨_, rfl⟩
  have d0 : 0 ≤ d := hd ▸ Nat.cast_nonneg _
  have edge_valuation_dichotomy : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Z + d + 2 := ⟨_, rfl⟩
  rw [← hd, ← hY, pow_mul, ← mul_pow, sq_lt_one_iff₀ (by rw [hY]; positivity), pow_add, mul_assoc] at submatrix_2
  have matrix_right_inverse : Y ^ 3 * (K * ε) < 1 := by
    refine lt_of_le_of_lt ?_ submatrix_2
    have : (K : ℝ) ≤ Y ^ (K + B) := le_trans (b := 2 ^ (K + B)) (by exact_mod_cast (Nat.le_add_right K B).trans Nat.lt_two_pow_self.le)
      (pow_le_pow_left₀ two_pos.le (by linarith) _)
    have : 0 ≤ Y := by linarith
    gcongr
  obtain ⟨η, hη⟩ : ∃ η, η = 6 * m ^ 2 * ε := ⟨_, rfl⟩
  rw [hK, show 6 * m ^ 2 * m * (s ^ 2 + 1) * ε = (s ^ 2 + 1) * (η * m) by rw [hη]; ring] at matrix_right_inverse
  have eta_pos : ε ≤ η := hη ▸ le_mul_of_one_le_left ε0 (by nlinarith)
  have h_eta_ne_one : η ≤ η * m := le_mul_of_one_le_right (ε0.trans eta_pos) m1
  have choose_property_2 : 0 ≤ η * m := (ε0.trans eta_pos).trans h_eta_ne_one
  have h_eta_4 : η * m ≤ 1 := ((le_mul_of_one_le_left choose_property_2 (by nlinarith [sq_nonneg (s : ℝ)])).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))).trans matrix_right_inverse.le
  replace gp := hη ▸ gp (by linarith)
  choose T hT using (((L.field_property_instance D 3).1 γ).1 l).2
  have e0 : γ.1 = 1 + 3 • of T := Matrix.ext fun i j => (eq_add_of_sub_eq' (hT i j)).trans (congrArg _ (nsmul_eq_mul _ _).symm)
  obtain ⟨N, hN⟩ : ∃ N, N = (Int.castRingHom ℚ).mapMatrix (3 • of T) := ⟨_, rfl⟩
  have e1 : g.1 = 1 + N := by rw [← e, hN, ← map_one (Int.castRingHom ℚ).mapMatrix, ← map_add, ← e0]; rfl
  have e2 : φ (over_morphism_component_properties g.1) = 1 + φ (over_morphism_component_properties N) := by
    rw [← map_one φ, ← map_add, e1]; exact congrArg φ ((map_add (Rat.castHom ℝ).mapMatrix _ _).trans (congrArg (· + _) (map_one _)))
  have n1 : IsNilpotent N := hN ▸ ((nil _ (small (gp.trans (h_eta_ne_one.trans h_eta_4)) (e2.trans (congrArg _ ((congrArg φ (Matrix.ext fun i j => by
    simp [hN, over_morphism_component_properties])).trans (map_smul _ _ _)))))).smul 3).map _
  have shift_two := trace_zero_norm_bound basis_product gp e2 (isNilpotent_trace_of_isNilpotent ((n1.map (Rat.castHom ℝ).mapMatrix).map φ)).eq_zero
  have degree_triple := pow_eq_zero_of_le nn (nilpotent_matrix_pow_n_is_zero n1)
  obtain ⟨f1, f2, l_fixes_vector_c⟩ := nilpotent_polynomial_properties (w := fun k => w k) degree_triple (by simp [w_is_grade_zero]) (by simpa using w_of_EE_identity)
  obtain ⟨a₀, ha⟩ := L.derivation_is_inner_simultaneous_diagonalization_lie D.mem (hw _ (L.ad_linear_map_simultaneous_diagonalization_lie D.L ℚ) N _ degree_triple rfl (e1 ▸ is_eigenvector_pow h.1))
  obtain ⟨a, idempotent_commutes_with_a⟩ := property_downward D (E := ∑ k ∈ range (n + 1), w k • (3 • of T) ^ k) (a₀ := a₀) (by
    simp only [map_sum, map_zsmul, map_pow, ← hN, ← ha, Int.cast_smul_eq_zsmul])
  have g_inverse_lipschitz := (congrArg (ad D.L ℚ) idempotent_commutes_with_a).trans (L.ad_smul_linear_bilinear_symplectic_bounds _ _)
  rw [← ha] at g_inverse_lipschitz
  refine ⟨a, g_inverse_lipschitz ▸ f1.smul _, g_inverse_lipschitz ▸ Submodule.smul_mem _ _ (by simpa only [Units.val_pow_eq_pow_val, e1] using l_fixes_vector_c), ?_, fun z => ?_⟩
  · have eventually_property_c_at_top : φ (ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat a))) = ((transpose_relation D.L ℤ).det : ℝ) • ∑ k ∈ range (n + 1), (w k : ℝ) • φ (over_morphism_component_properties N) ^ k := by
      rw [L.ad_real_commutes_with_coe, g_inverse_lipschitz]
      change φ ((Rat.castHom ℝ).mapMatrix _) = _
      simp only [Int.cast_smul_eq_zsmul, map_zsmul, map_sum, map_pow]
      rfl
    have := pow_le_pow_left₀ (norm_nonneg _) (polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coefficients (A := φ (over_morphism_component_properties N)) (w := fun k => w k) (by nlinarith [norm_nonneg (φ (over_morphism_component_properties N))]) (by simp [w_is_grade_zero])
      (range (n + 1))) 2
    rw [← hs', mul_pow] at this
    rw [a2, eventually_property_c_at_top, norm_smul, mul_pow, Real.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← hd, ← mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul ?_ (this.trans (mul_le_mul (by linarith) shift_two (sq_nonneg _) (by positivity))) (sq_nonneg _)
      (pow_nonneg (by linarith) _)) matrix_right_inverse
    rw [pow_succ' Y]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ d0 (by linarith) _) (sq_nonneg _) (by linarith)
  · rw [z, show cast_vec_int_to_rat (0 : vec_2 D.n ℤ) = 0 from funext fun _ => Int.cast_zero, L.ad_zero_simultaneous_diagonalization_lie] at g_inverse_lipschitz
    have := f2 ((smul_eq_zero.1 g_inverse_lipschitz.symm).resolve_left fun z => L.M_nonsingular (R := ℚ) D.mem ((Int.cast_det _).symm.trans z))
    exact Units.ext (by rw [e1, this, add_zero, Units.val_one])
end almost_complex_lattice_automorphic.weight_decomposition_proximity.has_real_valuation_class

import Proofs.matrix_determinant_quadratic_form
import Proofs.star_commute_subfield
import Proofs.lie_algebra_centralizer_bound
import Proofs.psd_quadratic_form_bounds
import Proofs.hermitian_pos_semidefinite
import Proofs.quadratic_form_bounds_6

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds inverse_representative_determinant_product toR_jacobian_eq up)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T (poly_eval_comp clear)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y v : vec_2 D.n ℝ} {T : ℝ}

theorem equiv_extension_preserves_injectivity {P : ℕ → ℕ → Prop} (h : ∀ m, ∃ c, P m c) (n : ℕ) : ∃ c₀, ∀ m ≤ n, ∃ c ≤ c₀, P m c := by
  choose c hc using h
  exact ⟨(Finset.range (n + 1)).sup c, fun m l => ⟨c m, Finset.le_sup (Finset.mem_range.2 (by omega)), hc m⟩⟩
theorem product_bound_by_power_diophantine_bounded_representation (t : 2 ≤ T) {a b : ℝ} {i j : ℕ} (h : a ≤ T ^ i) (h' : b ≤ T ^ j) (z : 0 ≤ b) : a * b ≤ T ^ (i + j) :=
  (mul_le_mul h h' z (by positivity)).trans_eq (pow_add _ _ _).symm
theorem nat_le_power_of_two (t : 2 ≤ T) (C : ℕ) : (C : ℝ) ≤ T ^ C := by simpa using poly_eval_comp C 0 t
theorem abs_bound_from_square {a : ℝ} {i : ℕ} (t : 2 ≤ T) (h : a ^ 2 ≤ T ^ (i + i)) : |a| ≤ T ^ i :=
  abs_le_of_sq_le_sq (by rwa [sq (T ^ i), ← pow_add]) (by positivity)
def trace_JAJA (J A : matrix_over g ℝ) : ℝ := (J * A * J * A).trace
theorem trace_JAJA_eq_integer {σ : triplet_structure g} (h : σ ∈ symm_implies g) {A : matrix_over g ℤ} (s : anti_commutes_with_J (int_matrix_to_real_matrix_quadratic_form_bounds A)) (c : cast_to_complex σ * int_matrix_to_real_matrix_quadratic_form_bounds A = int_matrix_to_real_matrix_quadratic_form_bounds A * cast_to_complex σ) :
    trace_JAJA (cast_to_complex σ) (int_matrix_to_real_matrix_quadratic_form_bounds A) = (transformed_trace_formula A : ℤ) := by
  have j := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 σ h).1
  replace s : _ = _ := s
  rw [transformed_trace_formula, Int.cast_neg, ← Rat.cast_intCast, ← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.int_to_rat_trace_commutes, ← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.toR_preserves_trace, toR_jacobian_eq, determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, trace_JAJA,
    ← trace_neg, show int_matrix_to_real_matrix_quadratic_form_bounds (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ), show int_matrix_to_real_matrix_quadratic_form_bounds Aᵀ = (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ from rfl]
  exact congrArg trace (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (c * cast_to_complex σ + int_matrix_to_real_matrix_quadratic_form_bounds A * j + J (Fin g) ℝ * s - J_squared (Fin g) ℝ * int_matrix_to_real_matrix_quadratic_form_bounds A) * int_matrix_to_real_matrix_quadratic_form_bounds A)
theorem integrality_iff_after_embedding {A : matrix_over g ℤ} : anti_commutes_with_J (int_matrix_to_real_matrix_quadratic_form_bounds A) ↔ anti_commutes_with_J A := by
  rw [anti_commutes_with_J, anti_commutes_with_J, ← show int_matrix_to_real_matrix_quadratic_form_bounds (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ), show (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ = int_matrix_to_real_matrix_quadratic_form_bounds Aᵀ from rfl,
    ← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds, ← Matrix.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by simp only [int_matrix_to_real_matrix_quadratic_form_bounds, Matrix.add_apply, map_apply, Matrix.zero_apply, ← Int.cast_add, Int.cast_eq_zero]
theorem uniform_entry_bound (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (g : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ σ ∈ symm_implies g, ∀ (𝒜 : Set (matrix_over g ℤ)) (ν : ℝ), 1 ≤ ν →
    (∀ A ∈ 𝒜, anti_commutes_with_J (int_matrix_to_real_matrix_quadratic_form_bounds A) ∧ trace_JAJA (cast_to_complex σ) (int_matrix_to_real_matrix_quadratic_form_bounds A) ≤ ν) → cast_to_complex σ ∈ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' 𝒜) → ∃ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g,
      (∀ i j, |cast_to_complex (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ) i j| ≤ C * ν) ∧
        ∀ A, anti_commutes_with_J A → ∀ i j, (int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * A * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) i j ^ 2 ≤ C * ν ^ 2 * trace_JAJA (cast_to_complex σ) A := by
  obtain ⟨c, hc, gamma_existence_2⟩ := gamma_existence_2 g
  obtain ⟨a, ha, H⟩ := matrix_quadratic_form_bounds.root_counting_bound_unconditional g c hc
  obtain ⟨b, hb, H'⟩ := matrix_quadratic_form_bounds.tau_plus_U_at_least_one_assertion (fin_g_coproduct g) a ha
  have m0 := lt_min ha hb
  obtain ⟨R, bad_reduction_condition, galois_root_adjoin, valuation_bounded_by_prime_power, asymptotic_height_bound⟩ : ∃ R : ℕ, 1 ≤ (R : ℝ) ∧ 1 ≤ R * c ∧ 1 ≤ R * a ∧ 1 ≤ R * min a b ^ 2 := by
    obtain ⟨R, hR⟩ := exists_nat_ge (1 + c⁻¹ + a⁻¹ + (min a b ^ 2)⁻¹)
    have k : ∀ x : ℝ, 0 < x → x⁻¹ ≤ R → 1 ≤ R * x := fun x x0 h => (inv_le_iff_one_le_mul₀ x0).1 h
    have := inv_pos.2 hc
    have := inv_pos.2 ha
    have := inv_pos.2 (pow_pos m0 2)
    exact ⟨R, by linarith, k _ hc (by linarith), k _ ha (by linarith), k _ (pow_pos m0 2) (by linarith)⟩
  refine ⟨2 * R ^ 3, Nat.cast_pos (α := ℝ).1 (by push_cast; positivity), fun σ hσ 𝒜 ν nu_nonzero_parabolic h hs => ?_⟩
  obtain ⟨δ, r⟩ := gamma_existence_2 σ hσ
  have e := matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.equivariance_of_embedding helper_lemma δ hσ
  obtain ⟨χ, x1, c0_prime_bound⟩ : ∃ χ : fin_g_coproduct g → ℝ, (∀ i, χ (.inl i) = ((matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ i i).im)⁻¹ ∧ χ (.inr i) = (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ i i).im) ∧
    matrix_quadratic_form_bounds.p_adic_condition a (matrix_quadratic_form_bounds.neg_j_times_tau (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ)) χ := ⟨_, fun _ => ⟨rfl, rfl⟩, (H _ r).1⟩
  have w := ((matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds _ _ _ _ _ m0 ((matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds _ Unit _ _ _ ha c0_prime_bound).1 _ m0 (min_le_left _ _))).2 _ _
    ((matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds _ Unit _ _ _ hb (H' _ _ c0_prime_bound).2).1 _ m0 (min_le_right _ _))).1
  have k : ∀ A, anti_commutes_with_J A → ∀ i j, χ i * (χ j)⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * A * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) i j ^ 2 ≤ R * trace_JAJA (cast_to_complex σ) A := fun A s i j => by
    have n : trace_JAJA (cast_to_complex σ) A = trace_JAJA (cast_to_complex (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ)) (int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * A * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) := by
      rw [trace_JAJA, trace_JAJA, e, ← mul_assoc, trace_mul_comm _ (int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1)]
      simp only [mul_assoc, ← mul_assoc (int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) (int_matrix_to_real_matrix_quadratic_form_bounds δ.1), inverse_representative_determinant_product, one_mul]
    have s' := matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.conjugation_preserves_predicate δ s
    generalize int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * A * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1 = A' at n s'
    have := w.2.2.2 fun p => A' p.1 p.2
    rw [show _ ⬝ᵥ _ = trace_JAJA (cast_to_complex σ) A by
      rw [n, trace_JAJA, ← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.val_adjugate period_domain_axiom_holds_matrix_quadratic_form_bounds r.1 s', ← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.action_tensor_product, dotProduct, Fintype.sum_prod_type_right]; rfl] at this
    have z := fun p => mul_nonneg (w.2.1 p).le (sq_nonneg (A' p.1 p.2))
    exact (Finset.single_le_sum (fun p _ => z p) (Finset.mem_univ (i, j))).trans ((le_mul_of_one_le_left
      (Finset.sum_nonneg fun p _ => z p) asymptotic_height_bound).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this R.cast_nonneg))
  have one_le_r_mul_nu : 1 ≤ R * ν := one_le_mul_of_one_le_of_one_le bad_reduction_condition nu_nonzero_parabolic
  have one_le_y_x : ∀ i, (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ i i).im ≤ R * ν := fun i => not_lt.1 fun lt => by
    refine (r.1.2.inv.diag_pos (i := i)).ne' ((congrFun (congrFun e (.inr i)) (.inl i)).trans (LinearMap.mem_ker (f := entryLinearMap ℝ ℝ
      (Sum.inr i) (Sum.inl i) ∘ₗ LinearMap.mulRight ℝ (int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (int_matrix_to_real_matrix_quadratic_form_bounds δ.1)).1 (Submodule.span_le.2 ?_ hs)))
    rintro _ ⟨A, m, rfl⟩
    have := (k _ (h A m).1 (.inr i) (.inl i)).trans (mul_le_mul_of_nonneg_left (h A m).2 R.cast_nonneg)
    change (int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) _ _ = 0
    rw [← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds, int_matrix_to_real_matrix_quadratic_form_bounds, map_apply] at this ⊢
    rw [(x1 i).1, (x1 i).2, inv_inv] at this
    by_contra z
    have integer_matrix_one : (1 : ℝ) ≤ ((δ.1 * A * δ⁻¹.1) (.inr i) (.inl i) : ℤ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs (by exact_mod_cast z))
    nlinarith [mul_le_mul_of_nonneg_left integer_matrix_one (mul_self_nonneg (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ i i).im)]
  have y2 : ∀ i, ((matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ i i).im)⁻¹ ≤ R * ν := fun i => (inv_anti₀ hc (r.2.1 i)).trans
    (((inv_le_iff_one_le_mul₀ hc).2 galois_root_adjoin).trans (le_mul_of_one_le_right R.cast_nonneg nu_nonzero_parabolic))
  have h_zero_set_cover : ∀ i, χ i ≤ R * ν ∧ (χ i)⁻¹ ≤ R * ν := by
    rintro (i | i)
    exacts [by rw [(x1 i).1, inv_inv]; exact ⟨y2 i, one_le_y_x i⟩, by rw [(x1 i).2]; exact ⟨one_le_y_x i, y2 i⟩]
  refine ⟨δ, fun i j => ?_, fun A s i j => ?_⟩
  · have n1 : |matrix_quadratic_form_bounds.multiplicative_map_preserves_nilpotent ((matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ).map im) i j| ≤ R * (R * ν) := by
      rcases i with i | i <;> rcases j with j | j
      swap
      · exact (le_mul_of_one_le_left (abs_nonneg _) galois_root_adjoin).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((r.2.2.1 i j).trans (one_le_y_x i)) R.cast_nonneg)
      all_goals exact abs_zero.trans_le (by positivity)
    have shift_two := (le_mul_of_one_le_left (abs_nonneg _) valuation_bounded_by_prime_power).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ((H _ r).2 i j) R.cast_nonneg))
    have := abs_sub ((cast_to_complex (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ) + matrix_quadratic_form_bounds.multiplicative_map_preserves_nilpotent ((matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ).map im)) i j) (matrix_quadratic_form_bounds.multiplicative_map_preserves_nilpotent ((matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ).map im) i j)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at this
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left one_le_r_mul_nu R.cast_nonneg, mul_le_mul_of_nonneg_right bad_reduction_condition (show (0 : ℝ) ≤ R * (R * ν) by positivity)]
  · have p1 := c0_prime_bound.2.1 i
    have p2 := c0_prime_bound.2.1 j
    have matrix_right_inverse := k A s i j
    have := mul_le_mul (mul_le_mul (h_zero_set_cover i).2 (h_zero_set_cover j).1 p2.le (by positivity)) matrix_right_inverse (by positivity) (by positivity)
    rw [← mul_assoc, mul_mul_mul_comm, inv_mul_cancel₀ p1.ne', mul_inv_cancel₀ p2.ne', one_mul, one_mul] at this
    push_cast
    nlinarith [sq_nonneg ((int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * A * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) i j)]

theorem matrix_mul_cast_commutes {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (v : vec_2 b ℤ) : int_to_real_matrix_map (A *ᵥ v) = A.map (Int.cast : ℤ → ℝ) *ᵥ int_to_real_matrix_map v :=
  funext fun i => by simp [int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, mulVec, dotProduct]
theorem dot_product_cast_compat (a b : vec_2 D.n ℤ) : int_to_real_matrix_map a ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_real_matrix_map b = (a ⬝ᵥ transpose_relation D.L ℤ *ᵥ b : ℤ) := by
  simp [int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, mulVec, dotProduct, transpose_relation]
theorem ad_cast_compat (a : vec_2 D.n ℤ) : ad D.L ℝ (int_to_real_matrix_map a) = int_matrix_to_real_matrix_quadratic_form_bounds (ad D.L ℤ a) := by
  ext i j; simp [ad, int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, int_matrix_to_real_matrix_quadratic_form_bounds, Matrix.sum_apply, -zsmul_eq_mul]
theorem bounded_pairwise_distance (h : y ∈ D.X) (v : vec_2 D.n ℝ) : 0 ≤ evaluation_norm_bound D y v := (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L h)).posSemidef.dotProduct_mulVec_nonneg v
theorem quadratic_form_definite (h : y ∈ D.X) (e : evaluation_norm_bound D y v = 0) : v = 0 := by_contra fun z => ((posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L h)).dotProduct_mulVec_pos z).ne' e
theorem ad_annihilated_implies_linear_rel (e : ad D.L ℝ y *ᵥ v = 0) : D.real_quadratic_operator y *ᵥ v = -(transpose_relation D.L ℝ *ᵥ v) := by
  rw [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_zero, smul_zero, add_zero]
theorem bilinear_form_equality (e : ad D.L ℝ y *ᵥ v = 0) : evaluation_norm_bound D y v = -(v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) := by rw [evaluation_norm_bound, ad_annihilated_implies_linear_rel e, dotProduct_neg]
theorem quadratic_form_scalar_mul_diophantine_bounded_representation (c : ℝ) : evaluation_norm_bound D y (c • v) = c ^ 2 * evaluation_norm_bound D y v := by
  simp only [evaluation_norm_bound, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
theorem quadratic_form_triangle_inequality_diophantine_bounded_representation (h : y ∈ D.X) (u v : vec_2 D.n ℝ) : evaluation_norm_bound D y (u + v) ≤ 2 * evaluation_norm_bound D y u + 2 * evaluation_norm_bound D y v := by
  have := bounded_pairwise_distance h (u - v)
  simp only [evaluation_norm_bound, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at this ⊢
  linarith
theorem vector_decomposition_by_partition (P : gl_int D.n) (v : vec_2 D.n ℝ) : ∃ c : vec_2 D.n ℝ, v = ∑ i, c i • int_to_real_matrix_map (P.1ᵀ i) := ⟨gl_int_to_matrix_R ℝ P⁻¹ *ᵥ v, by
  conv_lhs => rw [← one_mulVec v, ← (gl_int_to_matrix_R_inv P).1, ← mulVec_mulVec]
  exact funext fun j => by simp [mulVec, dotProduct, int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, mul_comm]⟩
def matrix_int_to_zmod (R : Fin D.n → matrix_over g ℤ) (v : vec_2 D.n ℤ) : matrix_over g ℤ := ∑ k, v k • R k
variable (l r) in
structure bounded_representation_data (m : ℕ) (V : sq_matrix D.n ℤ) (R : Fin D.n → matrix_over g ℤ) : Prop where
  m0 : 0 < m
  hV : int_matrix_to_real_matrix_quadratic_form_bounds V = (m : ℝ) • (1 + over_morphism_component_properties l)
  hR : ∀ v, int_matrix_to_real_matrix_quadratic_form_bounds (matrix_int_to_zmod R v) = (m : ℝ) • continuous_linear_map_pi_proj r (int_to_real_matrix_map v)
variable (D τ) in
structure bounded_commutator_data (y : vec_2 D.n ℝ) (T : ℝ) (P : gl_int D.n) (δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) : Prop where
  hP : ∀ i, evaluation_norm_bound D y (int_to_real_matrix_map (P.1ᵀ i)) ≤ T
  left_kernel_of_one_minus_eps : ∀ i j, |cast_to_complex (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ y)) i j| ≤ T
  hA : ∀ A, anti_commutes_with_J A → ∀ i j, (int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * A * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) i j ^ 2 ≤ T * trace_JAJA (cast_to_complex (τ y)) A

variable (h : transfer_structure_embedding_tower_proportionality D l r τ B q) {m : ℕ} {V : sq_matrix D.n ℤ} {R : Fin D.n → matrix_over g ℤ}
include h
theorem level_c_preservation : ∃ m V R, bounded_representation_data l r m V R ∧ m ≤ B ^ (D.n + 1) := by
  obtain ⟨-, -, ⟨a, a0, a1, a2⟩, k, -⟩ := h.inv
  choose b index_three bound_iterated k_leq_R_bound using k
  obtain ⟨L, hL⟩ := clear fun i j => (a2 i j).trans (dvd_mul_left a (∏ k, b k))
  choose R hR using fun k => clear fun i j => (k_leq_R_bound k i j).trans ((Finset.dvd_prod_of_mem b (Finset.mem_univ k)).mul_right a)
  refine ⟨_, (((∏ k, b k) * a : ℕ) : ℤ) • 1 + L, R, ⟨Nat.mul_pos (Finset.prod_pos fun k _ => index_three k) a0, ?_, fun v => ?_⟩,
    Nat.mul_le_mul ((Finset.prod_le_pow_card _ _ B fun k _ => bound_iterated k).trans_eq (congrArg _ (Finset.card_fin _))) a1⟩ <;> generalize (∏ k, b k) * a = m at *
  · ext i j
    have := congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hL i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    rw [int_matrix_to_real_matrix_quadratic_form_bounds, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, one_apply, one_apply,
      Int.cast_add, this]
    split_ifs <;> simp [over_morphism_component_properties, mul_add]
  · ext i j
    have := fun k => congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (hR k) i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    simp [int_matrix_to_real_matrix_quadratic_form_bounds, matrix_int_to_zmod, continuous_linear_map_pi_proj, Fintype.linearCombination_apply, Matrix.sum_apply, this, int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, toR, Finset.mul_sum, mul_left_comm,
      -zsmul_eq_mul]
theorem quadratic_form_invariant_under_l_action (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) (v : vec_2 D.n ℝ) : evaluation_norm_bound D y (over_morphism_component_properties l *ᵥ v) = evaluation_norm_bound D y v := by
  have := (is_fixed_by_l h).evaluation_norm_bound (m := D.mem) (m' := D.mem) y v
  rwa [hy.2] at this
theorem commutation_under_fixed_and_killed (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) (b : over_morphism_component_properties l *ᵥ v = v) (e : ad D.L ℝ y *ᵥ v = 0) : cast_to_complex (τ y) * continuous_linear_map_pi_proj r v = continuous_linear_map_pi_proj r v * cast_to_complex (τ y) :=
  sub_eq_zero.1 (by rw [alpha_adjoint_bilinear h hy b, e, map_zero, smul_zero])
theorem norm_bound_under_fixed_condition (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) (b : over_morphism_component_properties l *ᵥ v = v) : trace_JAJA (cast_to_complex (τ y)) (continuous_linear_map_pi_proj r v) ≤ (B + q) * evaluation_norm_bound D y v := by
  obtain ⟨p, k, p1, p2, matrix_right_inverse, matrix_left_inverse, rfl⟩ : ∃ p k, over_morphism_component_properties l *ᵥ p = p ∧ p ∈ D.pp y ∧ over_morphism_component_properties l *ᵥ k = k ∧ ad D.L ℝ y *ᵥ k = 0 ∧ v = k + p := by
    have := fiber_dim_preservation h hy.2 (fiber_dim_preservation h hy.2 b)
    exact ⟨-(ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v), v + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v, by rw [mulVec_neg, this], neg_mem ⟨_, rfl⟩,
      by rw [mulVec_add, this, b], by rw [mulVec_add, ad_y_squared_neg_one (x := ad D.L ℝ y *ᵥ v) hy.1 ⟨v, rfl⟩]; exact add_neg_cancel _, by simp⟩
  have e : evaluation_norm_bound D y (k + p) = evaluation_norm_bound D y k + evaluation_norm_bound D y p := by
    rw [bilinear_form_equality matrix_left_inverse, quadratic_form_evaluation_diophantine_bounded_representation hy.1 p2, evaluation_norm_bound, mulVec_add, ad_annihilated_implies_linear_rel matrix_left_inverse, show D.real_quadratic_operator y = -(transpose_relation D.L ℝ * left_mult_conjugation D.L y) from rfl, neg_mulVec,
      ← mulVec_mulVec, (pp_membership_iff (X_mem_domain_of_L hy.1)).1 p2, mulVec_neg, neg_neg]
    simp only [add_dotProduct, dotProduct_add, dotProduct_neg, dot_product_symmetry p k]
    ring
  have t1 := (h.main_result_step_one y hy p p1).1 p2
  have t2 := (h.main_result_step_one y hy k matrix_right_inverse).2 matrix_left_inverse
  have a1 := (mono_order h hy p1 p2).1
  have a2 := commutation_under_fixed_and_killed h hy matrix_right_inverse matrix_left_inverse
  have j := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ (reindexed_product_function h hy)).1
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  rw [rho_linear_map_apply] at t1 t2
  rw [e, map_add, trace_JAJA, show cast_to_complex (τ y) * (continuous_linear_map_pi_proj r k + continuous_linear_map_pi_proj r p) * cast_to_complex (τ y) = continuous_linear_map_pi_proj r p - continuous_linear_map_pi_proj r k by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) a2 * cast_to_complex (τ y) + continuous_linear_map_pi_proj r k * j + cast_to_complex (τ y) * a1 - j * continuous_linear_map_pi_proj r p]
  simp only [sub_mul, mul_add, trace_sub, trace_add, trace_mul_comm (continuous_linear_map_pi_proj r p) (continuous_linear_map_pi_proj r k), ← sq]
  nlinarith [mul_nonneg q0.le (bounded_pairwise_distance hy.1 k), mul_nonneg (B.cast_nonneg (α := ℝ)) (bounded_pairwise_distance hy.1 p)]
theorem bounded_representation_data.span_implies (z : bounded_representation_data l r m V R) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) (u : vec_2 D.n ℤ) :
    over_morphism_component_properties l *ᵥ int_to_real_matrix_map (V *ᵥ u) = int_to_real_matrix_map (V *ᵥ u) ∧ evaluation_norm_bound D y (int_to_real_matrix_map (V *ᵥ u)) ≤ m ^ 2 * (4 * evaluation_norm_bound D y (int_to_real_matrix_map u)) := by
  rw [matrix_mul_cast_commutes, show V.map _ = _ from z.hV, smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, (is_fixed_by_l h).b_matrix_equality_from_gamma, quadratic_form_scalar_mul_diophantine_bounded_representation, add_comm]
  exact ⟨rfl, mul_le_mul_of_nonneg_left ((quadratic_form_triangle_inequality_diophantine_bounded_representation hy.1 _ _).trans_eq (by rw [quadratic_form_invariant_under_l_action h hy]; ring)) (sq_nonneg _)⟩
theorem bounded_representation_data.trace_JAJA (z : bounded_representation_data l r m V R) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) {u : vec_2 D.n ℤ} (b : over_morphism_component_properties l *ᵥ int_to_real_matrix_map u = int_to_real_matrix_map u) :
    anti_commutes_with_J (int_matrix_to_real_matrix_quadratic_form_bounds (matrix_int_to_zmod R u)) ∧ trace_JAJA (cast_to_complex (τ y)) (int_matrix_to_real_matrix_quadratic_form_bounds (matrix_int_to_zmod R u)) ≤ (B + q) * (m ^ 2 * evaluation_norm_bound D y (int_to_real_matrix_map u)) := by
  have b' : over_morphism_component_properties l *ᵥ (m : ℝ) • int_to_real_matrix_map u = (m : ℝ) • int_to_real_matrix_map u := by rw [mulVec_smul, b]
  rw [z.hR, ← map_smul, ← quadratic_form_scalar_mul_diophantine_bounded_representation]
  exact ⟨(h.lie _ _ b' b').1, norm_bound_under_fixed_condition h hy b'⟩
theorem exists_commute : ∃ Z : Set (matrix_over g ℤ), (∀ A ∈ Z, (∀ A' ∈ Z, A * A' = A' * A) ∧ anti_commutes_with_J (int_matrix_to_real_matrix_quadratic_form_bounds A) ∧ transformed_trace_formula A ≤ B ∧
    ∀ v, over_morphism_component_properties l *ᵥ v = v → int_matrix_to_real_matrix_quadratic_form_bounds A * continuous_linear_map_pi_proj r v = continuous_linear_map_pi_proj r v * int_matrix_to_real_matrix_quadratic_form_bounds A) ∧ ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), (∀ A ∈ Z, cast_to_complex (τ y) * int_matrix_to_real_matrix_quadratic_form_bounds A = int_matrix_to_real_matrix_quadratic_form_bounds A * cast_to_complex (τ y)) ∧
      ∀ m V R, bounded_representation_data l r m V R → ∀ U : Set (vec_2 D.n ℤ), y ∈ Submodule.span ℝ (int_to_real_matrix_map '' U) →
        cast_to_complex (τ y) ∈ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' (matrix_int_to_zmod R '' U ∪ Z)) := by
  obtain ⟨ζ, Z, integer_matrix_one, total_scale, k⟩ := h.exists_commute
  refine ⟨Z, fun A a => ⟨(total_scale A a).2.2.1, integrality_iff_after_embedding.2 (total_scale A a).2.1, (total_scale A a).1, (total_scale A a).2.2.2⟩, fun y hy => ⟨fun A a => ?_,
    fun m V R z U hU => (k y hy).2 ▸ add_mem (Submodule.smul_mem _ _ (Submodule.mem_comap (f := continuous_linear_map_pi_proj r).1 (Submodule.span_le.2 ?_ hU)))
      (Submodule.span_mono (Set.image_mono Set.subset_union_right) integer_matrix_one)⟩⟩
  · rw [(k y hy).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (total_scale A a).2.2.2 y hy.2, (Commute.span_left (by
      rintro _ ⟨A', a', rfl⟩
      exact (determinant_mul_lie_lattice_entry_bounds _ _).symm.trans ((congrArg int_matrix_to_real_matrix_quadratic_form_bounds ((total_scale A' a').2.2.1 A a)).trans (determinant_mul_lie_lattice_entry_bounds _ _))) ζ integer_matrix_one).eq]
  · rintro _ ⟨u, m, rfl⟩
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne')).1 (Submodule.subset_span ⟨_, .inl ⟨u, m, rfl⟩, (z.hR u).trans (map_smul _ _ _).symm⟩)
omit h
theorem real_commutation_property (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (combine_tori : spectral_and_orbit_bound) : universal_analytic_vector_field_property fun c q D _ l r τ B => ∃ m V R, bounded_representation_data l r m V R ∧ ∀ Z : ℕ, let T : ℝ := (B + Z + 2) ^ c
    (2 ≤ T ∧ D.n ≤ T ∧ m ≤ T ∧ Z ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), section_data D Z y → ∃ P δ, bounded_commutator_data D τ y T P δ := fun n g q => by
  obtain ⟨C, C0, coefficient_true_branch⟩ := uniform_entry_bound gamma_existence_2 g
  obtain ⟨c, combine_tori⟩ := combine_tori n
  obtain ⟨e, e1, e2, g_inverse_lipschitz⟩ : ∃ e, n + 1 ≤ e ∧ c ≤ e ∧ ⌈q⌉₊ + 2 ≤ e := ⟨n + c + ⌈q⌉₊ + 2, by omega, by omega, by omega⟩
  refine ⟨C + 8 * e * 2, fun D l r τ B n1 s1 matrix_right_inverse h => ?_⟩
  obtain ⟨m, V, R, z, m1⟩ := level_c_preservation h
  refine ⟨m, V, R, z, fun Z => ?_⟩
  have e_base_sequence : (0 : ℝ) ≤ B := B.cast_nonneg
  have edge_valuation_dichotomy : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + Z + 2 := ⟨_, rfl⟩
  have t : 2 ≤ x := by linarith
  have x1 : ∀ k, 0 < k → x ≤ x ^ k := fun k kappa_injective => le_self_pow₀ (by linarith) kappa_injective.ne'
  have double_poly_map : (m : ℝ) ≤ x ^ e := (Nat.cast_le.2 m1).trans (by
    rw [Nat.cast_pow]; exact (pow_le_pow_left₀ e_base_sequence (by linarith) _).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))
  have q_bracket_bound : (B : ℝ) + q ≤ x ^ e := (add_le_add (le_trans (by linarith) (x1 _ (Nat.succ_pos ⌈q⌉₊))) (le_trans
    (by exact_mod_cast Nat.le_ceil q) ((nat_le_power_of_two t _).trans (computable_pred_nat_le_computable_function_closure_5 t (Nat.le_succ _))))).trans ((p_ne_two_jet_integral_uniqueness t _).trans (computable_pred_nat_le_computable_function_closure_5 t g_inverse_lipschitz))
  have l1 : x ^ e ≤ x ^ (C + 8 * e * 2) := computable_pred_nat_le_computable_function_closure_5 t (by omega)
  rw [← hx]
  refine ⟨⟨t.trans (x1 _ (by omega)), (nat_le_power_of_two t _).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)), double_poly_map.trans l1, le_trans (by linarith) (x1 _ (by omega)),
    q_bracket_bound.trans l1⟩, fun y hy one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  obtain ⟨P, hP⟩ := (combine_tori D B n1 s1 matrix_right_inverse 3 Z y one_point_weighted_sum_probabilistic_independence_bounds).1
  replace hP : ∀ i, evaluation_norm_bound D y (int_to_real_matrix_map (P.1ᵀ i)) ≤ x ^ e := fun i => (hP i).trans (hx ▸ computable_pred_nat_le_computable_function_closure_5 (hx ▸ t) e2)
  obtain ⟨Z', integer_matrix_one, total_scale⟩ := exists_commute h
  have span_of_pair : 2 ≤ x ^ e := t.trans (x1 _ (by omega))
  obtain ⟨δ, d1, d2⟩ := coefficient_true_branch _ (reindexed_product_function h hy) _ (x ^ (8 * e)) (one_le_pow₀ (by linarith)) (by
      rintro A (⟨_, ⟨i, rfl⟩, rfl⟩ | a)
      · obtain ⟨f1, f2⟩ := z.span_implies h hy (P.1ᵀ i)
        refine ⟨(z.trace_JAJA h hy f1).1, (z.trace_JAJA h hy f1).2.trans ?_⟩
        have := bounded_pairwise_distance hy.1 (int_to_real_matrix_map (P.1ᵀ i))
        have := bounded_pairwise_distance hy.1 (int_to_real_matrix_map (V *ᵥ P.1ᵀ i))
        calc _ ≤ x ^ e * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * x ^ e))) := by
              gcongr
              refine f2.trans ?_
              gcongr
              exacts [by nlinarith, hP i]
          _ = _ := by ring
      · exact ⟨(integer_matrix_one A a).2.1, (trace_JAJA_eq_integer (reindexed_product_function h hy) (integer_matrix_one A a).2.1 ((total_scale y hy).1 A a)).trans_le (le_trans (by exact_mod_cast (integer_matrix_one A a).2.2.1)
          (le_trans (b := x) (a := (B : ℝ)) (by linarith) (x1 _ (by omega))))⟩)
    ((total_scale y hy).2 m V R z (Set.range fun i => V *ᵥ P.1ᵀ i) (by
      obtain ⟨c, hc⟩ := vector_decomposition_by_partition P y
      refine (Submodule.smul_mem_iff _ (mul_ne_zero (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') two_ne_zero)).1 ?_
      rw [show ((m : ℝ) * 2) • y = int_matrix_to_real_matrix_quadratic_form_bounds V *ᵥ y by rw [z.hV, smul_mulVec, add_mulVec, one_mulVec, hy.2, mul_smul, two_smul], hc,
        mulVec_sum]
      exact sum_mem fun i _ => by
        rw [mulVec_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, rfl⟩, matrix_mul_cast_commutes _ _⟩)))
  refine ⟨P, δ, fun i => (hP i).trans l1, fun i j => (d1 i j).trans ((poly_eval_comp _ _ t).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))), fun A s i j => ?_⟩
  have := d2 A s i j
  rw [← pow_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (poly_eval_comp _ _ t) (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans this) (by positivity)))

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R

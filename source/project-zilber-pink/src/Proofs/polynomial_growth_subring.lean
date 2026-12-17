import Proofs.period_points_embedding
import Proofs.ergodic_subsequential_limit
import Proofs.posdef_matrix_determinant_bounds
import Proofs.separation_minimal_condition

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
open Matrix Complex Set Filter Topology automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.gram_matrix_invariance
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level shift_le_out)
open automorphic_forms.integer_matrix_properties
open automorphic_forms.complex_factorization (separation_iff_pointwise)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up)
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {f f' : vec_2 D.n ℝ → ℂ} {Γ : Subgroup (gl_int D.n)} {k : ℕ}

def growth_subalgebra {n : ℕ} (S : Set (vec_2 n ℝ)) (K : Type) [NormedField K] : Subring (vec_2 n ℝ → K) where
  carrier := {f | ∃ (C : ℝ) (k : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
  one_mem' := ⟨1, 0, fun _ _ => by simp⟩
  zero_mem' := ⟨0, 0, fun _ _ => by simp⟩
  neg_mem' := fun ⟨C, k, h⟩ => ⟨C, k, fun y u => (norm_neg _).trans_le (h y u)⟩
  mul_mem' := fun ⟨C, k, h⟩ ⟨C', k', h'⟩ => ⟨C * C', k + k', fun y u => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h y u) (h' y u) (norm_nonneg _) ((norm_nonneg _).trans (h y u))⟩
  add_mem' := fun ⟨C, k, h⟩ ⟨C', k', h'⟩ => ⟨|C| + |C'|, k + k', fun y u => by
    have q : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h y u).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ q (k.le_add_right k')) (by positivity) (abs_nonneg _)))
      ((h' y u).trans (mul_le_mul (le_abs_self C') (pow_le_pow_right₀ q (k'.le_add_left k)) (by positivity)
        (abs_nonneg _))))⟩
section
variable {n : ℕ} {S : Set (vec_2 n ℝ)} {K a b a' : Type} [NormedField K]
theorem constant_in_growth_subring (z : K) : (fun _ => z) ∈ growth_subalgebra S K := ⟨‖z‖, 0, fun _ _ => by simp⟩
theorem sum_preserves_S {A ι : Type} {R : Subring (A → K)} {s : Finset ι} {g : ι → A → K} (h : ∀ i ∈ s, g i ∈ R) :
    (fun y => ∑ i ∈ s, g i y) ∈ R := Finset.sum_fn s g ▸ R.sum_mem h
theorem prod_preserves_S {A ι : Type} {R : Subring (A → K)} {s : Finset ι} {g : ι → A → K} (h : ∀ i ∈ s, g i ∈ R) :
    (fun y => ∏ i ∈ s, g i y) ∈ R := Finset.prod_fn s g ▸ R.prod_mem h
def matrix_structured_properties (S : Set (vec_2 n ℝ)) (A : vec_2 n ℝ → Matrix a b K) : Prop := ∀ i j, (fun y => A y i j) ∈ growth_subalgebra S K
theorem matrix_structured_properties.c (A : Matrix a b K) : matrix_structured_properties S fun _ => A := fun _ _ => constant_in_growth_subring _
theorem matrix_structured_properties.mul [Fintype b] {A : vec_2 n ℝ → Matrix a b K} {B : vec_2 n ℝ → Matrix b a' K} (h : matrix_structured_properties S A) (h' : matrix_structured_properties S B) :
    matrix_structured_properties S fun y => A y * B y := fun i j => sum_preserves_S fun l _ => mul_mem (h i l) (h' l j)
theorem matrix_structured_properties.linear_combination_of_evaluations {A B : vec_2 n ℝ → Matrix a b K} (h : matrix_structured_properties S A) (z : K) (h' : matrix_structured_properties S B) : matrix_structured_properties S fun y => A y + z • B y :=
  fun i j => add_mem (h i j) (mul_mem (constant_in_growth_subring z) (h' i j))
theorem matrix_structured_properties.ad (L : structure_alt_jac n) {v : vec_2 n ℝ → vec_2 n K} (h : ∀ y i, ‖v y i‖ ≤ ‖y i‖) : matrix_structured_properties S fun y => ad L K (v y) := fun i j => by
  simp only [almost_complex_lattice_automorphic.ad, Matrix.sum_apply]
  exact sum_preserves_S fun l _ => mul_mem ⟨1, 1, fun y _ => (h y l).trans ((norm_le_pi_norm y l).trans (by simp))⟩ (constant_in_growth_subring _)
end
theorem inverse_of_nonvanishing_diff (h : D.smooth_decay_condition f) (h0 : ∀ y ∈ D.X, f y ≠ 0) : D.smooth_decay_condition f⁻¹ :=
  let ⟨φ, a, b⟩ := h
  ⟨φ⁻¹, a.inv (forall_mem_image.2 fun y u => b y u ▸ h0 y u), fun y u => congrArg Inv.inv (b y u)⟩
def jet_implies (D : data_bundle_almost_complex_lattice_automorphic) : Subring (vec_2 D.n ℝ → ℂ) where
  carrier := {f | D.smooth_decay_condition f}
  one_mem' := ⟨1, differentiableOn_const _, fun _ _ => rfl⟩
  zero_mem' := ⟨0, differentiableOn_const _, fun _ _ => rfl⟩
  neg_mem' := fun ⟨φ, a, b⟩ => ⟨-φ, a.neg, fun y u => congrArg Neg.neg (b y u)⟩
  mul_mem' := fun ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ => ⟨φ * ψ, a.mul a', fun y u => congrArg₂ (· * ·) (b y u) (b' y u)⟩
  add_mem' := fun ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ => ⟨φ + ψ, a.add a', fun y u => congrArg₂ (· + ·) (b y u) (b' y u)⟩
def product_height (D : data_bundle_almost_complex_lattice_automorphic) : Subring (vec_2 D.n ℝ → ℂ) := jet_implies D ⊓ growth_subalgebra D.X ℂ
theorem const_mem_bounded_diff_on (z : ℂ) : (fun _ => z) ∈ product_height D := ⟨⟨fun _ => z, differentiableOn_const _, fun _ _ => rfl⟩, constant_in_growth_subring z⟩
theorem mvpoly_eval_mem_bounded_diff_on {κ : Type} {θ : vec_2 D.n ℝ → κ → ℂ} (h : ∀ i, (fun y => θ y i) ∈ product_height D) (P : MvPolynomial κ ℂ) :
    (fun y => MvPolynomial.eval (θ y) P) ∈ product_height D := by
  simp only [MvPolynomial.eval_eq]
  exact sum_preserves_S fun _ _ => mul_mem (const_mem_bounded_diff_on _) (prod_preserves_S fun i _ => pow_mem (h i) _)
theorem action_composition_group_action_height_bounds_2 {n : ℕ} (γ δ : gl_int n) (y) : multiplicative_action_instance (γ * δ) y = multiplicative_action_instance γ (multiplicative_action_instance δ y) :=
  (congrArg (· *ᵥ y) (gl_int_to_matrix_R_mul γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem gl_rep_one {n : ℕ} (y) : multiplicative_action_instance (1 : gl_int n) y = y := (congrArg (· *ᵥ y) gl_int_to_matrix_R_one).trans (one_mulVec y)
theorem action_inv_right {n : ℕ} (γ : gl_int n) (y) : multiplicative_action_instance γ⁻¹ (multiplicative_action_instance γ y) = y := by rw [← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one]
theorem gamma_in_level3_implies_L_property (lv : F.theta_abelian_variety_heights) {M : ℕ} {γ : gl_int D.n} (h : γ ∈ D.tag_of M) : preserves_structure D.L D.y₀ γ := (((lv D M).1 γ).1 h).1
theorem group_action_preserves_subset (lv : F.theta_abelian_variety_heights) {M : ℕ} {γ : gl_int D.n} (h : γ ∈ D.tag_of M) (u : y ∈ D.X) : multiplicative_action_instance γ y ∈ D.X :=
  (gamma_in_level3_implies_L_property lv h).2.le ⟨y, u, rfl⟩
theorem congruent_implies_filtration_one (lv : F.theta_abelian_variety_heights) {γ : gl_int D.n} (h : preserves_structure D.L D.y₀ γ) : γ ∈ D.tag_of 1 :=
  ((lv D 1).1 γ).2 ⟨h, fun _ _ => one_dvd _⟩
theorem closure_eq_invariant_set {n : ℕ} {Γ : Subgroup (gl_int n)} {W : Set (vec_2 n ℝ)} : jet_universe_contains_special_set Γ W = W ↔ ∀ γ ∈ Γ, ∀ x ∈ W, multiplicative_action_instance γ x ∈ W :=
  ⟨fun e γ u x v => e.le ⟨γ, u, x, v, rfl⟩, fun h => Subset.antisymm (fun _ ⟨γ, u, x, v, e⟩ => e ▸ h γ u x v)
    fun x v => ⟨1, one_mem _, x, v, (gl_rep_one x).symm⟩⟩
theorem compose_group_action_preserves_subring (ho : automorphic_function_algebra) {γ : gl_int D.n} (a : preserves_structure D.L D.y₀ γ) (h : f ∈ product_height D) : (fun y => f (multiplicative_action_instance γ y)) ∈ product_height D := by
  obtain ⟨C, k, b⟩ := h.2
  obtain ⟨B, e_base_sequence, hB⟩ := (gl_int_to_matrix_R ℝ γ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨((ho D).2.1 f h.1).2.2 γ a, |C| * (1 + B) ^ k, k, fun y u => (b _ (a.2.le ⟨y, u, rfl⟩)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  have : ‖multiplicative_action_instance γ y‖ ≤ B * ‖y‖ := hB y
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg _)

theorem cocycle_property (fr : realization_and_frame_condition) {γ : gl_int D.n} (a : preserves_structure D.L D.y₀ γ) (u : y ∈ D.X) :
    ‖D.twisted_determinant (integer_cast_bound_at_level D γ) y‖ ^ 2 * inner_product_of_Z_up D (multiplicative_action_instance γ y) = inner_product_of_Z_up D y ∧ ∀ g, D.twisted_determinant (g * integer_cast_bound_at_level D γ) y = D.twisted_determinant g (multiplicative_action_instance γ y) * D.twisted_determinant (integer_cast_bound_at_level D γ) y := by
  obtain ⟨B, _, d, c, c0, -, ⟨E, e⟩, h⟩ := fr D
  obtain ⟨f, -, -, g1, delta_x_expansion_sum, -⟩ := h y u
  obtain ⟨-, -, -, g2, delta_eq_difference, k⟩ := h _ (a.2.le ⟨y, u, rfl⟩)
  obtain ⟨w, -, w_of_EE_identity, w_of_WEx_identity⟩ := (k _ (GL_action_preserves_form a f)).2
  replace w_of_EE_identity : gl_int_to_matrix_R ℂ γ * special_theta_set D B y = special_theta_set D B (multiplicative_action_instance γ y) * w := w_of_EE_identity
  replace e : ∀ F : Matrix (Fin D.n) (Fin (good_dim D.L D.y₀)) ℂ, d F = (E * F).det := e
  clear h k
  rw [(delta_x_expansion_sum (integer_cast_bound_at_level D γ)).symm.trans w_of_WEx_identity]
  refine ⟨mul_left_cancel₀ c0.ne' (by rw [← g1, ← GL_action_preserves_gram_matrix a, w_of_EE_identity, automorphic_forms_lie_algebra.gram_matrix_invariance.inner_product_of_Z_up, g2, mul_left_comm]), fun g => ?_⟩
  rw [← delta_x_expansion_sum, ← delta_eq_difference, e, e, ← det_mul]
  exact congrArg det (show E * (g * gl_int_to_matrix_R ℂ γ * special_theta_set D B y) = E * (g * special_theta_set D B (multiplicative_action_instance γ y)) * w by
    simp only [Matrix.mul_assoc, w_of_EE_identity])
theorem rational_num_bound : growth_bound_implies_main_condition := fun lv cone fr D => by
  obtain ⟨-, -, -, -, C, c, c1, -⟩ := cone D
  refine ⟨⟨C, c, fun y u => (c1 y u).2.2.2.1.trans_eq (mul_right_comm _ _ _)⟩, fun Γ le =>
    ⟨fun γ _ u => group_action_preserves_subset lv (le γ.2) u, fun y _ => gl_rep_one y, fun γ δ y u => ⟨action_composition_group_action_height_bounds_2 _ _ y,
    (congrArg (D.twisted_determinant · y) (gl_int_to_matrix_R_mul γ.1 δ.1)).trans ((cocycle_property fr (gamma_in_level3_implies_L_property lv (le δ.2)) u).2 _)⟩, fun γ y u => ?_,
    fun y u => ⟨Real.sqrt_pos.2 (c1 y u).1, le_add_of_nonneg_right (norm_nonneg y)⟩, ⟨1 + C, 2, two_pos, fun y u => ?_⟩, ?_⟩⟩
  · rw [← (cocycle_property fr (gamma_in_level3_implies_L_property lv (le γ.2)) u).1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sq_sqrt (c1 y u).1.le, mul_add, mul_one, mul_comm]
    exact add_le_add (c1 y u).2.1 (c1 y u).2.2.1
  clear c1
  have a : matrix_structured_properties D.X (ad D.L ℝ) := matrix_structured_properties.ad D.L fun _ _ => le_rfl
  have t := (matrix_structured_properties.c 1).linear_combination_of_evaluations 2 (a.mul a)
  obtain ⟨B, k, hB⟩ := sum_preserves_S (s := Finset.univ) fun i _ => add_mem ((matrix_structured_properties.c (-transpose_relation D.L ℝ)).mul t i i)
    (t.mul (matrix_structured_properties.c (-(transpose_relation D.L ℝ)⁻¹)) i i)
  have b : ∀ y ∈ D.X, ∀ i, D.real_quadratic_operator y i i ≤ |B| * (1 + ‖y‖) ^ k ∧ (D.real_quadratic_operator y)⁻¹ i i ≤ |B| * (1 + ‖y‖) ^ k := fun y u i => by
    have p : (D.real_quadratic_operator y).PosDef := (scaled_y0 u).2
    have e : (D.real_quadratic_operator y)⁻¹ = (1 + (2 : ℝ) • (ad D.L ℝ y * ad D.L ℝ y)) * -(transpose_relation D.L ℝ)⁻¹ := inv_eq_left_inv (by
      have := (scaled_y0 u).1
      rw [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, mul_assoc, neg_mul_neg, nonsing_inv_mul_cancel_left _ _ (M_nonsingular D.mem).isUnit, two_smul, two_smul]
      linear_combination (norm := noncomm_ring) 4 * ad D.L ℝ y * this)
    have q := (le_abs_self _).trans ((hB y u).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)))
    simp only [Pi.add_apply, ← e, neg_mul] at q
    rw [← sq] at q
    have r := (Finset.single_le_sum (fun l _ => (add_pos p.diag_pos p.inv.diag_pos).le) (Finset.mem_univ i)).trans q
    exact ⟨by linarith [p.inv.diag_pos (i := i)], by linarith [p.diag_pos (i := i)]⟩
  have r : ∀ γ : Γ, 0 ≤ ∑ p : Fin D.n × Fin D.n, |(γ.1.1 p.1 p.2 : ℝ)| := fun γ => by positivity
  obtain ⟨m, hm⟩ := summable_power_decay (fun (γ : Γ) (p : Fin D.n × Fin D.n) => γ.1.1 p.1 p.2)
    (fun _ _ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))) _ 1 1
    (fun γ => le_add_of_nonneg_right (r γ)) fun γ p => by
      linarith [Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ p)]
  refine ⟨k * m, _, hm.mul_left ((1 + Fintype.card (Fin D.n × Fin D.n) * (2 * |B|)) ^ m), fun γ y u => ?_⟩
  have property_N := gamma_in_level3_implies_L_property lv (le γ.2)
  have u' := group_action_preserves_subset lv (le γ.2) u
  have e : (gl_int_to_matrix_R ℝ γ.1)ᵀ * (D.real_quadratic_operator (multiplicative_action_instance γ.1 y) * gl_int_to_matrix_R ℝ γ.1) = D.real_quadratic_operator y := by
    have := ad_int_equivariance (R := ℝ) property_N y
    conv_rhs => rw [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, ← M_invariant_under_int_symplectic property_N]
    simp only [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, sq, neg_mul, mul_neg, mul_assoc, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm]
    rw [← mul_assoc (gl_int_to_matrix_R ℝ γ.1), this, mul_assoc, this]
    rfl
  have p1 := one_le_pow₀ (n := k) (le_add_of_nonneg_right (norm_nonneg y))
  have p2 := one_le_pow₀ (n := k) (le_add_of_nonneg_right (norm_nonneg (multiplicative_action_instance γ.1 y)))
  have two_pow_le_ack_three := r γ
  have pow_four_le_two_pow := Finset.sum_le_card_nsmul Finset.univ (fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|)
    (2 * |B| * ((1 + ‖y‖) ^ k * (1 + ‖multiplicative_action_instance γ.1 y‖) ^ k)) fun p _ => by
      have c := coordinate_bound_by_quadratic_form_poincare_series_automorphic (Q := D.real_quadratic_operator (multiplicative_action_instance γ.1 y)) (scaled_y0 u').2 (gl_int_to_matrix_R ℝ γ.1 *ᵥ Pi.single p.2 1) p.1
      rw [mulVec_mulVec, ← vecMul_transpose (gl_int_to_matrix_R ℝ γ.1), ← dotProduct_mulVec, mulVec_mulVec, e, single_dotProduct,
        one_mul, mulVec_single_one, col_apply, vecMul_transpose, mulVec_single_one] at c
      refine c.trans ((add_le_add (b _ u' _).2 (b _ u _).1).trans ?_)
      nlinarith [mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.2 p1) (zero_le_one.trans p2)),
        mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.2 p2) (zero_le_one.trans p1))]
  rw [Finset.card_univ, nsmul_eq_mul] at pow_four_le_two_pow
  rw [pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [inv_pow, mul_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_mul_of_one_le_of_one_le p1 p2]

theorem membership_in_function_space (nu : ackermann_growth_bounds_3) (h : D.smooth_decay_condition f) (b : shift_le_out D k f) : f ∈ product_height D := by
  obtain ⟨C, n, hν⟩ := (nu D).1
  obtain ⟨B, b⟩ := b
  refine ⟨h, 1 + B * C ^ k, n * k, fun x v => ?_⟩
  have card_le_two_pow_T := one_le_pow₀ (n := n * k) (le_add_of_nonneg_right (norm_nonneg x))
  have block_matrix_assembly : 0 < C := pos_of_mul_pos_left (pos_of_mul_pos_left (one_pos.trans_le (hν x v)) (by positivity)) (norm_nonneg _)
  have le_two_pow_T := (le_mul_of_one_le_right (sq_nonneg ‖f x‖) (one_le_pow₀ (n := k) (hν x v))).trans (le_of_eq_of_le
    (by rw [mul_pow, mul_pow, ← pow_mul]; ring) (mul_le_mul_of_nonneg_right (b x v)
      (show 0 ≤ C ^ k * (1 + ‖x‖) ^ (n * k) by positivity)))
  nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]
theorem matrix_bounded_iff_entrywise : shift_le_out D k f ↔ ∃ B : ℝ, ∀ y ∈ D.X, ‖f y‖ * √(inner_product_of_Z_up D y) ^ k ≤ B := by
  have e : ∀ y, ‖f y‖ ^ 2 * inner_product_of_Z_up D y ^ k = (‖f y‖ * √(inner_product_of_Z_up D y) ^ k) ^ 2 := fun y => by
    rw [mul_pow, pow_right_comm, Real.sq_sqrt (show 0 ≤ inner_product_of_Z_up D y from norm_nonneg _)]
  simp only [shift_le_out, e]
  exact ⟨fun ⟨B, h⟩ => ⟨√B, fun y u => Real.le_sqrt_of_sq_le (h y u)⟩,
    fun ⟨B, h⟩ => ⟨B ^ 2, fun y u => pow_le_pow_left₀ (by positivity) (h y u) 2⟩⟩
theorem constant_function_in_space (z : ℂ) : (fun _ => z) ∈ alternating_form D Γ := ⟨0, (const_mem_bounded_diff_on z).1, fun _ _ _ _ => by simp, ‖z‖ ^ 2, fun _ _ => by simp⟩
theorem product_closed_in_function_space (h : f ∈ alternating_form D Γ) (h' : f' ∈ alternating_form D Γ) : f * f' ∈ alternating_form D Γ := by
  obtain ⟨k, a, b, C, c⟩ := h
  obtain ⟨k', a', b', C', c'⟩ := h'
  refine ⟨k + k', (jet_implies D).mul_mem a a', fun γ u y v => by rw [Pi.mul_apply, b γ u y v, b' γ u y v, Pi.mul_apply]; ring,
    C * C', fun y v => ?_⟩
  have : 0 ≤ inner_product_of_Z_up D y := norm_nonneg _
  rw [Pi.mul_apply, norm_mul, mul_pow, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c y v) (c' y v) (by positivity) (le_trans (by positivity) (c y v))
theorem map_complement (ch : domain_topology_conditions) (hx : x ∈ D.X) {T : Set (vec_2 D.n ℝ)} (hT : T.Finite) :
    T ⊆ D.X → ∃ f ∈ product_height D, f x ≠ 0 ∧ ∀ y ∈ T, y ≠ x → f y = 0 := fun s => by
  classical
  obtain ⟨-, b, -, -, ψ, -, c⟩ := ch D
  obtain ⟨B, hB⟩ := b.exists_norm_le
  have : ∀ y ∈ T, ∃ f ∈ product_height D, f x ≠ 0 ∧ (y ≠ x → f y = 0) := fun y u => by
    by_cases e : y = x
    · exact ⟨1, one_mem _, one_ne_zero, fun n => absurd e n⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun z : D.co D.y₀ x = D.co D.y₀ y => e (by rw [← c y (s u), ← z, c x hx])
    exact ⟨_, (product_height D).sub_mem (x := fun z => D.co D.y₀ z i) ⟨⟨_, (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩, B, 0,
      fun z v => by simpa using (norm_le_pi_norm _ i).trans (hB _ ⟨z, v, rfl⟩)⟩ (const_mem_bounded_diff_on (D.co D.y₀ y i)),
      sub_ne_zero.2 hi, fun _ => sub_self _⟩
  choose! g g1 g2 eta2_over_eta3_cubed using this
  exact ⟨_, prod_preserves_S (s := hT.toFinset) fun y u => g1 y (hT.mem_toFinset.1 u),
    Finset.prod_ne_zero_iff.2 fun y u => g2 y (hT.mem_toFinset.1 u),
    fun y u n => Finset.prod_eq_zero (hT.mem_toFinset.2 u) (eta2_over_eta3_cubed y u n)⟩
theorem lift_preserves_property_probabilistic_independence_bounds (lv : F.theta_abelian_variety_heights) (ho : automorphic_function_algebra) (nu : ackermann_growth_bounds_3) (le : Γ ≤ D.tag_of 1) (h : f ∈ product_height D) : ∀ᶠ k in atTop, final_property D Γ k f ∈ D.tempered_analytic_functions ∧
    hensel_structure D Γ k (final_property D Γ k f) ∧ shift_le_out D k (final_property D Γ k f) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => f (multiplicative_action_instance γ.1 y) / D.twisted_determinant (integer_cast_bound_at_level D γ.1) y ^ k := by
  have K := (nu D).2 Γ le
  obtain ⟨C, n, hν⟩ := (nu D).1
  filter_upwards [K.bounded_on h.2, K.real_quadratic_operator h.2] with k matrix_left_inverse unit_shift_lemma
  have m : ∀ R : ℝ, ∃ u : Γ → ℝ, Summable u ∧ ∀ γ, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R →
      ‖f (multiplicative_action_instance γ.1 y) / D.twisted_determinant (integer_cast_bound_at_level D γ.1) y ^ k‖ ≤ u γ := fun R => by
    obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := unit_shift_lemma R
    refine ⟨_, w_of_EE_identity.mul_right (√(C * R ^ n) ^ k), fun γ y t r => ?_⟩
    have main_result_step_three : 1 ≤ √(inner_product_of_Z_up D y) * √(C * R ^ n) := by
      rw [← Real.sqrt_mul (show 0 ≤ inner_product_of_Z_up D y from norm_nonneg _), Real.one_le_sqrt, ← mul_assoc, mul_comm (inner_product_of_Z_up D y)]
      exact (hν y t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r n)
        (pos_of_mul_pos_left (one_pos.trans_le (hν y t)) (by positivity)).le)
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) main_result_step_three)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (w_of_WEx_identity γ y t r) (by positivity)
  exact ⟨membership_in_function_space nu ((ho D).2.2 Γ _ (fun γ => (jet_implies D).mul_mem (compose_group_action_preserves_subring ho (gamma_in_level3_implies_L_property lv (le γ.2)) h).1
    (inverse_of_nonvanishing_diff ((jet_implies D).pow_mem ((ho D).1 (integer_cast_bound_at_level D γ.1)) k) fun y t => pow_ne_zero _ (K.nonvanishing_of_jacobian γ t))) m) (matrix_bounded_iff_entrywise.2 matrix_left_inverse),
    fun γ v y t => K.measure_m_equals_opaque_constant k ⟨γ, v⟩ t, matrix_bounded_iff_entrywise.2 matrix_left_inverse, fun y t => (m _).elim fun u a =>
      a.1.of_norm_bounded fun γ => a.2 γ y t le_rfl⟩
theorem convergence_implies_main_condition_instance : convergence_implies_main_condition := fun lv ch ho nu D Γ le => ⟨fun _ h => lift_preserves_property_probabilistic_independence_bounds lv ho nu le h, fun p hp => by
  have K := (nu D).2 Γ le
  obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := map_complement ch hp ((K.fin hp).image fun γ : Γ => multiplicative_action_instance γ.1 p) (forall_mem_image.2 fun γ _ => K.mem γ p hp)
  obtain ⟨e, c, e0, c0, l⟩ := K.ultralimit hp
  exact ⟨Q, q_bracket_bound, e, e0, fun h u => ⟨(product_height D).mul_mem u q_bracket_bound, fun h0 => (l _ ((product_height D).mul_mem u q_bracket_bound).2 fun γ a b =>
    mul_eq_zero_of_right _ (ev_negation_identity _ ⟨γ, a, rfl⟩ b)).eventually_ne (mul_ne_zero c0 (mul_ne_zero h0 pm_identity))⟩⟩⟩
theorem analytic_implies_invariance_instance : separation_implies_main_condition := fun lv ch ho nu D Γ le => by
  have K := (nu D).2 Γ le
  have s : alternating_form D Γ ⊆ D.tempered_analytic_functions := fun f ⟨_, a, _, b⟩ => membership_in_function_space nu a b
  refine ⟨s, fun W => ⟨fun ⟨T, t, e⟩ => ⟨⟨T, t.trans s, e⟩, closure_eq_invariant_set.2 fun γ u x v => e.ge ⟨K.mem ⟨γ, u⟩ x (e.le v).1,
    fun f b => (t b).elim fun k c => by rw [c.2.1 γ u x (e.le v).1, (e.le v).2 f b, mul_zero]⟩⟩, fun ⟨h, e⟩ =>
      separation_iff_pointwise.2 ⟨(separation_iff_pointwise.1 h).1, fun x u z => ?_⟩⟩, fun y hy T t1 t2 n => ?_⟩
  · obtain ⟨f, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (separation_iff_pointwise.1 h).2 x u z
    obtain ⟨Q, -, d, d0, q⟩ := (convergence_implies_main_condition_instance lv ch ho nu D Γ le).2 x u
    obtain ⟨m, m1, double_poly_map⟩ := (((q f bound_iterated).2 k_leq_R_bound).and ((tendsto_id.const_mul_atTop' d0).eventually
      (lift_preserves_property_probabilistic_independence_bounds lv ho nu le (q f bound_iterated).1))).exists
    exact ⟨_, ⟨_, double_poly_map.1.1, double_poly_map.2.1, double_poly_map.2.2.1⟩, m1, fun y t => (tsum_congr fun γ : Γ => div_eq_zero_iff.2
      (.inl (mul_eq_zero_of_left (card_le_two_pow_T _ (closure_eq_invariant_set.1 e γ.1 γ.2 y t)) _))).trans tsum_zero⟩
  have : ∀ t ∈ T, ∃ f ∈ alternating_form D Γ, f y ≠ 0 ∧ f t = 0 := fun t u => by
    have ht := t1 u
    have F := ((K.fin hy).image fun γ : Γ => multiplicative_action_instance γ.1 y).union ((K.fin ht).image fun γ : Γ => multiplicative_action_instance γ.1 t)
    have F' := union_subset (forall_mem_image.2 fun γ (_ : γ ∈ {γ : Γ | √(inner_product_of_Z_up D y) ≤ √(inner_product_of_Z_up D (multiplicative_action_instance γ.1 y))}) => K.mem γ y hy)
      (forall_mem_image.2 fun γ (_ : γ ∈ {γ : Γ | √(inner_product_of_Z_up D t) ≤ √(inner_product_of_Z_up D (multiplicative_action_instance γ.1 t))}) => K.mem γ t ht)
    obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := map_complement ch hy F F'
    obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := map_complement ch ht F F'
    obtain ⟨d, c, d0, c0, l⟩ := K.ultralimit hy
    obtain ⟨e, c', e0, h_obtained_2, l'⟩ := K.ultralimit ht
    have n1 : ∀ γ : Γ, multiplicative_action_instance γ.1 t ≠ y := fun γ z => n ⟨γ.1, γ.2, t, u, z.symm⟩
    have i := tendsto_id.const_mul_atTop' d0
    have i' := tendsto_id.const_mul_atTop' e0
    have a := (((l' Q q_bracket_bound.2 fun γ a => ev_negation_identity _ (.inr ⟨γ, a, rfl⟩)).comp i).mul
      ((l P p1.2 fun γ a => two_pow_le_ack_three _ (.inl ⟨γ, a, rfl⟩)).comp i')).sub
      (((l' P p1.2 fun γ a _ => two_pow_le_ack_three _ (.inr ⟨γ, a, rfl⟩) (n1 γ)).comp i).mul
      ((l Q q_bracket_bound.2 fun γ a _ => ev_negation_identity _ (.inl ⟨γ, a, rfl⟩) fun z => n1 γ⁻¹ (z ▸ action_inv_right γ.1 y)).comp i'))
    rw [two_pow_le_ack_three t (.inr ⟨1, (congrArg (fun z => √(inner_product_of_Z_up D z)) (gl_rep_one t)).ge, gl_rep_one t⟩) (gl_rep_one t ▸ n1 1 :), mul_zero,
      zero_mul, sub_zero] at a
    obtain ⟨m, m1, ⟨a1, a2, a3, -⟩, bound_iterated, k_leq_R_bound, card_le_two_pow_T, -⟩ := ((a.eventually_ne (mul_ne_zero (mul_ne_zero h_obtained_2 pm_identity)
      (mul_ne_zero c0 p2))).and ((i.comp i').eventually ((lift_preserves_property_probabilistic_independence_bounds lv ho nu le p1).and (lift_preserves_property_probabilistic_independence_bounds lv ho nu le q_bracket_bound)))).exists
    simp only [Function.comp, id, mul_left_comm e] at m1 a1 a2 a3 bound_iterated k_leq_R_bound card_le_two_pow_T
    obtain ⟨A, a3⟩ := matrix_bounded_iff_entrywise.1 a3
    obtain ⟨B, card_le_two_pow_T⟩ := matrix_bounded_iff_entrywise.1 card_le_two_pow_T
    generalize d * (e * m) = k at *
    refine ⟨fun z => final_property D Γ k Q t * final_property D Γ k P z - final_property D Γ k P t * final_property D Γ k Q z, ⟨k, (jet_implies D).sub_mem
      ((jet_implies D).mul_mem (const_mem_bounded_diff_on _).1 a1.1) ((jet_implies D).mul_mem (const_mem_bounded_diff_on _).1 bound_iterated.1), fun γ v z w => by
        simp only [a2 γ v z w, k_leq_R_bound γ v z w]; ring, matrix_bounded_iff_entrywise.2 ⟨‖final_property D Γ k Q t‖ * A + ‖final_property D Γ k P t‖ * B, fun z w => ?_⟩⟩, m1,
      sub_eq_zero.2 (mul_comm _ _)⟩
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
    rw [norm_mul, norm_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (a3 z w) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (card_le_two_pow_T z w) (norm_nonneg _))
  clear t1 n
  induction T, t2 using Set.Finite.induction_on with
  | empty => exact ⟨_, constant_function_in_space 1, one_ne_zero, nofun⟩
  | insert _ _ ih =>
    obtain ⟨⟨f, a, b, c⟩, h⟩ := forall_mem_insert.1 this
    obtain ⟨f', a', b', c'⟩ := ih h
    exact ⟨_, product_closed_in_function_space a a', mul_ne_zero b b', forall_mem_insert.2 ⟨mul_eq_zero_of_left c _,
      fun t u => mul_eq_zero_of_right _ (c' t u)⟩⟩
theorem power_preserves_weight_condition (h : hensel_structure D Γ k f) (n : ℕ) : hensel_structure D Γ (n * k) (f ^ n) := fun γ u y v => by
  rw [Pi.pow_apply, h γ u y v, Pi.pow_apply]
  ring
theorem weight_ker_subgroup : separation_implies := fun lv embed_to_r_vector D M κ _ θ 𝒯 _ _ b W => by
  obtain ⟨s, c, -⟩ := embed_to_r_vector D (D.tag_of M) fun _ u => congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv u)
  obtain ⟨k, kappa_injective, triple_y_one_one_y_inv⟩ := b.full
  refine ⟨fun ⟨T, t, e⟩ => ⟨⟨T, fun f u => ?_, e⟩, closure_eq_invariant_set.2 fun γ u x v => e.ge ⟨group_action_preserves_subset lv u (e.le v).1, fun f z => ?_⟩⟩,
    fun h => separation_iff_pointwise.2 ⟨(separation_iff_pointwise.1 h.1).1, fun x u z => ?_⟩⟩
  · obtain ⟨j, P, p, -, rfl⟩ := t u
    exact ((triple_y_one_one_y_inv j _).2 ⟨P, p, fun _ _ => rfl⟩).1
  · obtain ⟨j, P, p, -, rfl⟩ := t z
    exact (((triple_y_one_one_y_inv j _).2 ⟨P, p, fun _ _ => rfl⟩).2 γ u x (e.le v).1).trans (mul_eq_zero_of_right _ ((e.le v).2 _ z))
  · obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := (separation_iff_pointwise.1 ((c W).2 h)).2 x u z
    obtain ⟨j, -, l, -⟩ := id f1
    obtain ⟨P, p, e⟩ := (triple_y_one_one_y_inv j (f ^ k)).1 ⟨(product_height D).pow_mem (s f1) k, power_preserves_weight_condition l k⟩
    exact ⟨_, ⟨j, P, p, fun _ => trivial, rfl⟩, (e x u).symm.trans_ne (pow_ne_zero k f2), fun y v =>
      (e y ((separation_iff_pointwise.1 h.1).1 v)).symm.trans ((pow_eq_zero_iff kappa_injective.ne').2 (l_fixes_vector_c y v))⟩

theorem lifted_char_poly_eval : local_global_equivalence_theorem := fun lv fr ho D Γ le W => by
  obtain ⟨B, T, d, c, c0, analytic, ⟨E, e⟩, h⟩ := fr D
  have good_dim : ∀ (F : Matrix (Fin D.n) (Fin (almost_complex_lattice_automorphic.good_dim D.L D.y₀)) ℂ) (u : sq_matrix (almost_complex_lattice_automorphic.good_dim D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  have up : ∀ f k, modular_form_structure D.L D.y₀ Γ k f → (fun y => f (special_theta_set D B y)) ∈ alternating_form D Γ ∧ ∀ y ∈ D.X, f (special_theta_set D B y) = 0 ↔
      ∀ F, matrix_factorization_of_submodule D.L D.y₀ y F → f F = 0 := fun f k a => by
    obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨k, ⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((analytic_matrix_coefficient ξ).mul (automorphic_forms_lie_algebra.complex_structure_analytic_matrices.matrix_entrywise_analytic_complex_structure_analytic_matrices.const _)).iInf_mem_x.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩,
      fun y u => ⟨fun z F b => ?_, fun z => z _ (h y u).1⟩⟩
    · have u' := group_action_preserves_subset lv (le v) u
      obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := ((h _ u').2.2.2.2.2 _ (GL_action_preserves_form (gamma_in_level3_implies_L_property lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w w_is_grade_zero).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (w_of_WEx_identity.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f w_of_EE_identity.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
    · obtain ⟨w, w_is_grade_zero, w_of_EE_identity, -⟩ := ((h y u).2.2.2.2.2 F b).2
      exact (congrArg f w_of_EE_identity).trans ((mul_eq_zero_iff_right (pow_ne_zero k w_is_grade_zero)).1 ((a.wt _ _ (h y u).1 w w_is_grade_zero).trans z))
  have bounded_of_succ : ∀ f ∈ alternating_form D Γ, ∃ f' k, modular_form_structure D.L D.y₀ Γ k f' ∧ ∀ y ∈ D.X, f y = 0 ↔ f' (special_theta_set D B y) = 0 := by
    rintro f ⟨k, a, l, C, hC⟩
    obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
    have v : ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
      have := (h y b.1).2.2.2.2.2 F b
      ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
    refine ⟨fun F => φ (T F) / d F ^ k, k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
      ((analytic F).2 (v y F b).2)).div ((analytic F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
      fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y u => ?_⟩
    · rw [(v y _ (invertible_matrix_preserves_form b u0)).1, (v y F b).1, good_dim, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
      rfl
    · obtain ⟨w, -, w_of_EE_identity, w_of_WEx_identity⟩ := ((h y b.1).2.2.2.2.2 F b).2
      obtain ⟨a1, a2⟩ := v _ _ (GL_action_preserves_form (gamma_in_level3_implies_L_property lv (le t)) b)
      have a3 : d (gl_int_to_matrix_R ℂ γ * of F :) = D.twisted_determinant (integer_cast_bound_at_level D γ) y * d F :=
        (congrArg d ((congrArg (gl_int_to_matrix_R ℂ γ * ·) w_of_EE_identity).trans (Matrix.mul_assoc _ _ w).symm)).trans
          ((good_dim _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) w_of_WEx_identity.symm))
      rw [a3] at a2
      rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
    · obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := ((h y b.1).2.2.2.2.2 F b).2
      have := norm_pos_iff.2 w_is_grade_zero
      have g : ‖((of F)ᴴ * transpose_relation D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y) :=
        (congrArg (fun G : Matrix (Fin D.n) (Fin (almost_complex_lattice_automorphic.good_dim D.L D.y₀)) ℂ => ‖(Gᴴ * transpose_relation D.L ℂ * G).det‖) w_of_EE_identity).trans
          ((automorphic_forms_lie_algebra.gram_matrix_invariance.inner_product_of_Z_up (special_theta_set D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
      have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
      show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * transpose_relation D.L ℂ * of F).det‖ ^ k ≤ _
      rw [(v y F b).1, g, w_of_WEx_identity, norm_div, norm_pow]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
      rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    · simp only [(v y _ (h y u).1).1, div_eq_zero_iff, pow_ne_zero k (v y _ (h y u).1).2, or_false]
  refine ⟨fun ⟨S, s, e⟩ => ⟨(fun f y => f (special_theta_set D B y)) '' S, forall_mem_image.2 fun f u => (s f u).elim fun k a =>
    (up f k a).1, e.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩, fun ⟨S, s, e⟩ => ?_⟩
  · rw [forall_mem_image]
    exact forall₂_congr fun f v => (s f v).elim fun k a => ((up f k a).2 y u).symm
  · choose! g k g1 g2 using bounded_of_succ
    refine ⟨g '' S, forall_mem_image.2 fun f u => ⟨_, g1 f (s u)⟩, e.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩
    rw [forall_mem_image]
    exact forall₂_congr fun f v => (g2 f (s v) y u).trans ((up _ _ (g1 f (s v))).2 y u)

end almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers

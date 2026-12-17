import Proofs.bilinear_form_matrix
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section galois_span
variable {R : Type} [NormedCommRing R] [NormOneClass R]
def with_gamma_bound (K : ℝ) (E : Module.End R (indexed_function g R)) : Prop := ∀ μ y, shift_le_out μ y → shift_le_out (K * μ) (E y)
omit [NormOneClass R] in
theorem with_gamma_bound.mono {K K' : ℝ} {E : Module.End R (indexed_function g R)} (h : with_gamma_bound K E) (hK : K ≤ K') : with_gamma_bound K' E :=
  fun μ y hy p q => (h μ y hy p q).trans (mul_le_mul_of_nonneg_right hK ((norm_nonneg _).trans (hy p q)))
omit [NormOneClass R] in
theorem with_gamma_bound.mul {K K' : ℝ} {E E' : Module.End R (indexed_function g R)} (h : with_gamma_bound K E) (h' : with_gamma_bound K' E') : with_gamma_bound (K * K') (E * E') :=
  fun μ y hy => by rw [mul_assoc]; exact h _ _ (h' μ y hy)
omit [NormOneClass R] in
theorem with_gamma_bound.add {K K' : ℝ} {E E' : Module.End R (indexed_function g R)} (h : with_gamma_bound K E) (h' : with_gamma_bound K' E') : with_gamma_bound (K + K') (E + E') :=
  fun μ y hy => by rw [add_mul]; exact entrywise_bound_add_group_action_estimates (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem with_gamma_bound.sub_2 {K K' : ℝ} {E E' : Module.End R (indexed_function g R)} (h : with_gamma_bound K E) (h' : with_gamma_bound K' E') : with_gamma_bound (K + K') (E - E') :=
  fun μ y hy => by rw [add_mul]; exact entrywise_bound_sub_group_action_estimates (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem with_gamma_bound.smul {K : ℝ} {E : Module.End R (indexed_function g R)} (h : with_gamma_bound K E) (r : R) : with_gamma_bound (‖r‖ * K) (r • E) :=
  fun μ y hy p q => by
    rw [mul_assoc]
    exact (norm_mul_le r (E y p q)).trans (mul_le_mul_of_nonneg_left (h μ y hy p q) (norm_nonneg _))
omit [NormOneClass R] in
theorem norm_bound_one : with_gamma_bound 1 (1 : Module.End R (indexed_function g R)) := fun μ y hy => by rwa [one_mul]
theorem norm_bound_commutator_sq {a : ℝ} {x : matrix_over g R} (h : shift_le_out a x) : with_gamma_bound (4 * Fintype.card (fin_g_coproduct g × fin_g_coproduct g) * a) (diophantine_approx_class x x) :=
  fun μ y hy => bound_mono_real (entrywise_bound_sub_group_action_estimates (mul_closed_in (entrywise_bound_triangle_ineq h) hy) (mul_closed_in hy (entrywise_bound_triangle_ineq h))) (le_of_eq (by ring))
end galois_span

theorem norm_bound_cubic_shift {K : ℝ} {E : Module.End ℂ (indexed_function g ℂ)} (h : with_gamma_bound K E) : with_gamma_bound ((K + 4) ^ 3) (cubic_annihilator E) := by
  have h0 : with_gamma_bound (K + 4) E := h.mono (by linarith)
  have h1 : with_gamma_bound (K + 4) (E - (2 * I) • 1) := (h.sub_2 (norm_bound_one.smul _)).mono (by simp; norm_num)
  have h2 : with_gamma_bound (K + 4) (E - (4 * I) • 1) := (h.sub_2 (norm_bound_one.smul _)).mono (by simp)
  exact ((h0.mul h1).mul h2).mono (le_of_eq (by ring))

theorem commutator_sq_identity {R : Type} [CommRing R] (a b : matrix_over g R) :
    diophantine_approx_class a a * diophantine_approx_class b b - diophantine_approx_class b b * diophantine_approx_class a a = diophantine_approx_class (a * b - b * a) (a * b - b * a) := by
  ext1 y
  simp only [LinearMap.sub_apply, Module.End.mul_apply, bracket_expand, polar_comm_x]
  noncomm_ring
theorem commutator_sq_smul {R : Type} [CommRing R] (r : R) (a : matrix_over g R) : diophantine_approx_class (r • a) (r • a) = r • diophantine_approx_class a a := by
  ext1 y
  simp only [LinearMap.smul_apply, bracket_expand, polar_smul_x, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
theorem commutator_sq_map_ofReal (a : matrix_over g ℝ) (y : indexed_function g ℝ) : diophantine_approx_class (toC a) (toC a) (y.map ofReal) = (diophantine_approx_class a a y).map ofReal := by
  have h : (commutator_kronecker a).map ofReal = commutator_kronecker (toC a) := polar_map_commutes ofRealHom a
  have m : ∀ u v : indexed_function g ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal :=
    fun u v => Matrix.map_mul (f := ofRealHom)
  rw [bracket_expand, bracket_expand, ← h, ← m, ← m]
  ext p q
  simp

def multiplicative_map_structure (τ : triplet_structure g) : matrix_over g ℂ := fromBlocks ((-I) • 1) ((2 * I) • τ) 0 (I • 1)

theorem tau_matrix_squared_is_neg_one (τ : triplet_structure g) : multiplicative_map_structure τ * multiplicative_map_structure τ = -1 := by
  rw [multiplicative_map_structure, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    smul_zero, add_zero, zero_add, smul_smul, ← add_smul, neg_zero]
  congr 1
  · rw [neg_mul_neg, I_mul_I, neg_one_smul]
  · rw [show 2 * I * -I + I * (2 * I) = 0 by ring, zero_smul]
  · rw [I_mul_I, neg_one_smul]

theorem tau_matrix_is_symmetric {τ : triplet_structure g} (h : τ.IsSymm) : anti_commutes_with_J (multiplicative_map_structure τ) := by
  rw [anti_commutes_with_J, multiplicative_map_structure, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  simp [h.eq]

theorem tau_matrix_commutator_relation (l1 : inverse_sq_list) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_map_structure τ * toC (cast_to_complex τ) - toC (cast_to_complex τ) * multiplicative_map_structure τ = (2 * I) • (toC (cast_to_complex τ) - multiplicative_map_structure τ) := by
  obtain ⟨-, exists_integer_valued_element_sharing_kernel, -, -, hc⟩ := (l1 g).1 τ hτ
  have h1 : toC (cast_to_complex τ) * fromRows τ (1 : triplet_structure g) = I • fromRows τ (1 : triplet_structure g) := (hc _).2 rfl
  have h2 : multiplicative_map_structure τ + I • 1 = fromRows τ (1 : triplet_structure g) * fromCols (0 : triplet_structure g) ((2 * I) • (1 : triplet_structure g)) := by
    rw [fromRows_mul_fromCols, multiplicative_map_structure, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp [two_mul, add_smul, Matrix.mul_add]
  have h3 : toC (cast_to_complex τ) * (multiplicative_map_structure τ + I • 1) = I • (multiplicative_map_structure τ + I • 1) := by
    rw [h2, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  have left_kernel_of_one_minus_eps : (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite]
  have h4 : (toC (cast_to_complex τ))ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * toC (cast_to_complex τ) = 0 := by
    have := congrArg ofRealHom.mapMatrix (show (cast_to_complex τ)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * cast_to_complex τ = 0 from exists_integer_valued_element_sharing_kernel)
    rw [map_add, map_mul, map_mul, map_zero] at this
    rw [← left_kernel_of_one_minus_eps]
    exact this
  have h5 : (multiplicative_map_structure τ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * multiplicative_map_structure τ = 0 := tau_matrix_is_symmetric hτ.1
  have h_period_domain_exists : J (Fin g) ℂ * J (Fin g) ℂ = -1 := J_squared _ _
  generalize toC (cast_to_complex τ) = a at *
  generalize multiplicative_map_structure τ = b at *
  generalize J (Fin g) ℂ = w at *
  have reduction_coordinate_height_dichotomy : a * b = I • (b - a) - 1 := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, I_mul_I, neg_one_smul] at h3
    rw [smul_sub, eq_sub_of_add_eq h3]
    abel
  have h7 : bᵀ * aᵀ * w = I • (bᵀ * w - aᵀ * w) - w := by
    rw [← transpose_mul, reduction_coordinate_height_dichotomy, transpose_sub, transpose_smul, transpose_sub, transpose_one, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h4, Matrix.mul_neg, ← Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_left h5] at h7
  have z_sub_x_ne_zero : b * a = I • (a - b) - 1 := by
    have h_sub_ne_zero := congrArg (fun z => -(w * z)) h7
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, h_period_domain_exists,
      Matrix.one_mul] at h_sub_ne_zero
    rw [h_sub_ne_zero]
    module
  rw [reduction_coordinate_height_dichotomy, z_sub_x_ne_zero]
  module

def class_bounded_equivalence {m n : Type} (M : upper_triangle_function g → Matrix m n ℂ) : Prop := ∀ p q, Differentiable ℂ fun w => M w p q
theorem class_bounded_equivalence.mul {m n k : Type} [Fintype n] {M : upper_triangle_function g → Matrix m n ℂ} {N : upper_triangle_function g → Matrix n k ℂ} (h : class_bounded_equivalence M) (h' : class_bounded_equivalence N) :
    class_bounded_equivalence fun w => M w * N w := fun p q => by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun i _ => (h p i).mul (h' i q)
theorem sym_is_differentiable : class_bounded_equivalence (sym : upper_triangle_function g → triplet_structure g) := fun i j => by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dif_pos h]; exact differentiable_apply _
  · simp only [sym, of_apply, dif_neg h]; exact differentiable_apply _
theorem tau_matrix_sym_differentiable : class_bounded_equivalence fun w : upper_triangle_function g => commutator_kronecker (multiplicative_map_structure (sym w)) := by
  have h : class_bounded_equivalence fun w : upper_triangle_function g => multiplicative_map_structure (sym w) := by
    rintro (i | i) (j | j)
    · exact differentiable_const _
    · exact (sym_is_differentiable i j).const_mul (2 * I)
    · exact differentiable_const _
    · exact differentiable_const _
  exact fun p q => ((h p.1 q.1).mul_const _).sub ((h q.2 p.2).const_mul _)
theorem class_bounded_equivalence.approximate_function {y : upper_triangle_function g → indexed_function g ℂ} (h : class_bounded_equivalence y) (r : ℂ) :
    class_bounded_equivalence fun w => (diophantine_approx_class (multiplicative_map_structure (sym w)) (multiplicative_map_structure (sym w)) - r • 1 : Module.End ℂ (indexed_function g ℂ)) (y w) :=
  fun p q => ((tau_matrix_sym_differentiable.mul h p q).sub (h.mul tau_matrix_sym_differentiable p q)).sub ((h p q).const_mul r)

theorem main_hypothesis_set_2_holds : main_hypothesis_set_2 := by
  intro l1 equiv_preserves_unit_coordinate _ ⟨r₀, r₁, ops⟩ g
  obtain ⟨C, hC, hE⟩ := equiv_preserves_unit_coordinate g
  set m : ℝ := (Fintype.card (fin_g_coproduct g × fin_g_coproduct g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := exists_nat_ceil_dominates_power ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, fun y => ⟨fun w => cubic_annihilator (diophantine_approx_class (multiplicative_map_structure (sym w)) (multiplicative_map_structure (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : class_bounded_equivalence fun _ : upper_triangle_function g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.approximate_function (4 * I)).approximate_function (2 * I)
    exact fun p q => (tau_matrix_sym_differentiable.mul h1 p q).sub (h1.mul tau_matrix_sym_differentiable p q)
  change (diophantine_approx_class (cast_to_complex (sym w)) (cast_to_complex (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → shift_le_out B (cast_to_complex (sym w)) →
    _ ∧ (_ → shift_le_out _ ((diophantine_approx_class (cast_to_complex (sym w)) (cast_to_complex (sym w)) ^ 2) y))
  have hτ : sym w ∈ symm_implies g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (cast_to_complex τ) * toC (cast_to_complex τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := commutator_sq_identity (multiplicative_map_structure τ) (toC (cast_to_complex τ))
  rw [tau_matrix_commutator_relation l1 hτ, commutator_sq_smul, bracket_sub_bilinear] at hb
  have hr := commutator_sq_map_ofReal (cast_to_complex τ)
  have one_le_I_one : ∀ B, shift_le_out B (cast_to_complex τ) → with_gamma_bound (4 * m * B) (diophantine_approx_class (toC (cast_to_complex τ)) (toC (cast_to_complex τ))) := fun B h => norm_bound_commutator_sq (entrywise_bound_ofReal_iff.2 h)
  have q_bracket_bound := bracket_aa_polynomial_annihilator _ hsq
  have pm_identity := bracket_aa_polynomial_annihilator _ (tau_matrix_squared_is_neg_one τ)
  have one_le_two_pow_nat : ∀ B, shift_le_out B (multiplicative_map_structure τ) → with_gamma_bound (4 * m * B) (diophantine_approx_class (multiplicative_map_structure τ) (multiplicative_map_structure τ)) := fun B h => norm_bound_commutator_sq h
  generalize diophantine_approx_class (toC (cast_to_complex τ)) (toC (cast_to_complex τ)) = D at *
  generalize diophantine_approx_class (multiplicative_map_structure τ) (multiplicative_map_structure τ) = E at *
  generalize diophantine_approx_class (cast_to_complex τ) (cast_to_complex τ) = D₀ at *
  have matrix_right_inverse := ops _ E D q_bracket_bound (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have matrix_left_inverse := ops _ D E pm_identity (by rw [← hb]; noncomm_ring)
  have unit_shift_lemma : cubic_annihilator D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [cubic_annihilator, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB left_kernel_of_one_minus_eps => ?_⟩
  · have z : (0 : indexed_function g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [matrix_right_inverse, Module.End.mul_apply, unit_shift_lemma, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have etale_lifting_3 : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have h_left_kernel := (hE τ hτ).2.1 B (by linarith) left_kernel_of_one_minus_eps
  have h_shift_le_out_2 : shift_le_out (2 * (C * B ^ 2)) (multiplicative_map_structure τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : triplet_structure g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (norm_bound_identity i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [h_left_kernel i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have h_gamma_bound_9 : with_gamma_bound K E := one_le_two_pow_nat _ h_shift_le_out_2
  have h_gamma_bound_8 : with_gamma_bound K D := one_le_I_one _ (bound_mono_real left_kernel_of_one_minus_eps (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have h_one_le_pow : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((norm_bound_cubic_shift h_gamma_bound_9).mono (le_trans ?_ hK1)) μ _ (entrywise_bound_ofReal_iff.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right h_one_le_pow (by nlinarith)
  · have positive_definite_preserved_by := ((norm_bound_cubic_shift h_gamma_bound_8).mul ((norm_bound_one.smul r₀).add (h_gamma_bound_9.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) h_one_le_pow) hK1)
    have h1 := positive_definite_preserved_by μ _ hF p q
    rw [← Module.End.mul_apply, ← matrix_left_inverse, unit_shift_lemma] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]

end matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order

import Proofs.viscosity_solution_equiv
import Proofs.hermitian_matrix_constructions
import Proofs.rank_one_correction_sum
import Proofs.sphere_norm_matrix_eval

noncomputable section

open Metric

namespace bounded_height_framework.main_multivariable_approximation.norm_sq_quadratic_form_identities

open matrix_constructions rank_one_correction

variable {N n R : ℕ}

private theorem norm_sq_eq_re_inner_x (v : complex_vector_main_multivariable_approximation n) : squared_norm_sum_main_multivariable_approximation v = (star v ⬝ᵥ v).re := by
  simp only [squared_norm_sum_main_multivariable_approximation, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem inner_conj_self_is_real (v : complex_vector_main_multivariable_approximation N) : star v ⬝ᵥ v = (squared_norm_sum_main_multivariable_approximation v : ℂ) := by
  simp only [squared_norm_sum_main_multivariable_approximation, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem norm_pos_on_sphere {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem norm_sq_mulvec_eq_conj_transpose (M : Matrix (Fin n) (Fin n) ℂ) (w : complex_vector_main_multivariable_approximation n) :
    squared_norm_sum_main_multivariable_approximation (M.mulVec w) = product_upper_set (M.conjTranspose * M) w := by
  rw [norm_sq_eq_re_inner_x, product_upper_set, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) M.conjTranspose,
    ← Matrix.star_mulVec]

private theorem quadratic_form_conjTranspose_identity (s : Matrix (Fin R) (Fin n) ℂ) (c : Matrix (Fin R) (Fin R) ℂ)
    (w : complex_vector_main_multivariable_approximation n) : product_upper_set (s.conjTranspose * c * s) w = product_upper_set c (s.mulVec w) := by
  simp only [product_upper_set]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) s.conjTranspose,
    ← Matrix.star_mulVec]

private theorem householder_vector_inner (y V : complex_vector_main_multivariable_approximation N) (l : Fin N) :
    rank_one_correction_2 y l ⬝ᵥ V = V l - y l * ((star y ⬝ᵥ V) / (squared_norm_sum_main_multivariable_approximation y : ℂ)) := by
  simp only [rank_one_correction_2, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.star_apply, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem orthogonal_basis_dot_product_vanishes {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) (l : Fin N) : rank_one_correction_2 y l ⬝ᵥ y = 0 := by
  have hm : (squared_norm_sum_main_multivariable_approximation y : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_on_sphere hy).ne'
  rw [householder_vector_inner, inner_conj_self_is_real, div_self hm, mul_one, sub_self]

private theorem norm_ratio_as_sum_of_squares {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) (V : complex_vector_main_multivariable_approximation N) :
    normalized_schur_complement y V = (∑ l, ‖rank_one_correction_2 y l ⬝ᵥ V‖ ^ 2) / squared_norm_sum_main_multivariable_approximation y := by
  have hm := norm_pos_on_sphere hy
  have unitary_inverse_product : (squared_norm_sum_main_multivariable_approximation y : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ((∑ l, ‖rank_one_correction_2 y l ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) =
      (squared_norm_sum_main_multivariable_approximation V : ℂ) - (‖star y ⬝ᵥ V‖ ^ 2 : ℝ) / (squared_norm_sum_main_multivariable_approximation y : ℂ) := by
    rw [← inner_conj_self_is_real V]
    push_cast
    simp_rw [householder_vector_inner, ← Complex.conj_mul', map_sub, map_mul, map_div₀, Complex.conj_ofReal]
    set p := star y ⬝ᵥ V
    have hp : ∑ l, starRingEnd ℂ (y l) * V l = p := rfl
    have hp' : ∑ l, starRingEnd ℂ (V l) * y l = starRingEnd ℂ p := by
      simp [p, dotProduct, map_sum, mul_comm]
    have hy2 : ∑ l, starRingEnd ℂ (y l) * y l = (squared_norm_sum_main_multivariable_approximation y : ℂ) := inner_conj_self_is_real y
    have e1 : ∀ l, (starRingEnd ℂ (V l) - starRingEnd ℂ (y l) * (starRingEnd ℂ p / (squared_norm_sum_main_multivariable_approximation y : ℂ))) *
        (V l - y l * (p / (squared_norm_sum_main_multivariable_approximation y : ℂ))) = starRingEnd ℂ (V l) * V l
          - (starRingEnd ℂ p / (squared_norm_sum_main_multivariable_approximation y : ℂ)) * (starRingEnd ℂ (y l) * V l)
          - (p / (squared_norm_sum_main_multivariable_approximation y : ℂ)) * (starRingEnd ℂ (V l) * y l)
          + (starRingEnd ℂ p / (squared_norm_sum_main_multivariable_approximation y : ℂ)) * (p / (squared_norm_sum_main_multivariable_approximation y : ℂ)) * (starRingEnd ℂ (y l) * y l) := fun l => by ring
    simp_rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hp', hy2]
    have integrality_under_hasse_derivative_property : ∑ l, starRingEnd ℂ (V l) * V l = star V ⬝ᵥ V := rfl
    rw [integrality_under_hasse_derivative_property]
    field_simp
    ring
  have F_a_relation : (∑ l, ‖rank_one_correction_2 y l ⬝ᵥ V‖ ^ 2 : ℝ) = squared_norm_sum_main_multivariable_approximation V - ‖star y ⬝ᵥ V‖ ^ 2 / squared_norm_sum_main_multivariable_approximation y := by
    exact_mod_cast key
  rw [F_a_relation, normalized_schur_complement]
  field_simp

private theorem cone_vector_decomposition (h_regularization : cone_regularization_property) {C : Cone N n} {X : ℂ → complex_vector_main_multivariable_approximation N} {B : ℂ → Fin n → complex_vector_main_multivariable_approximation N}
    {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N} (hX : C.orthonormal_frame X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {V : complex_vector_main_multivariable_approximation N} (hV : C.busemann_retraction_structure (X z) V) :
    V = ∑ a, (L z a ⬝ᵥ V) • (Fin.cons (X z) (B z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) a := by
  obtain ⟨hF, h_matrix_identity_2⟩ := hX z hz
  have h_deformation := ((h_regularization N n C).2.2 (X z) hF.1).2.2.1 _ hF V hV
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_deformation
  have hL : ∀ a, L z a ⬝ᵥ V = μ a := by
    intro a
    rw [← hμ, dotProduct_sum]
    simp_rw [dotProduct_smul, h_matrix_identity_2, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  simp_rw [hL]
  exact hμ.symm

private theorem polynomial_eval_orthogonality_identity (h_regularization : cone_regularization_property) {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ y ∈ C.cone_set, ∀ i, C.busemann_retraction_structure y fun l => MvPolynomial.eval y (σ i l))
    {X : ℂ → complex_vector_main_multivariable_approximation N} {B : ℂ → Fin n → complex_vector_main_multivariable_approximation N} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N} (hX : C.orthonormal_frame X B L)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {ξ : complex_vector_main_multivariable_approximation N} (hξ : ξ ⬝ᵥ X z = 0) :
    (fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      (nonvanishing_extension σ L X z).mulVec fun a => ξ ⬝ᵥ B z a := by
  funext i
  show _ = ∑ a, nonvanishing_extension σ L X z i a * (ξ ⬝ᵥ B z a)
  conv_lhs => rw [cone_vector_decomposition h_regularization hX hz (hσ _ (hX z hz).1.1 i)]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, nonvanishing_extension, Matrix.of_apply]
  rw [dotProduct_add, dotProduct_smul, hξ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

private theorem matrix_mulvec_dot_product_identity (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → complex_vector_main_multivariable_approximation N) (z : ℂ) (ξ : complex_vector_main_multivariable_approximation N) :
    (fun j => ξ ⬝ᵥ matrix_vector_apply_matrix_constructions U B z j) = (Matrix.of (U z)).mulVec fun a => ξ ⬝ᵥ B z a := by
  funext j
  show _ = ∑ a, U z j a * (ξ ⬝ᵥ B z a)
  simp only [matrix_vector_apply_matrix_constructions, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private theorem sum_norm_ratio_identity {X : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (h_log_height_nonneg_2 : X z ≠ 0) (U : ℂ → Fin n → Fin n → ℂ)
    (B : ℂ → Fin n → complex_vector_main_multivariable_approximation N) :
    ∑ j, normalized_schur_complement (X z) (matrix_vector_apply_matrix_constructions U B z j) =
      (∑ l, squared_norm_sum_main_multivariable_approximation ((Matrix.of (U z)).mulVec fun a => rank_one_correction_2 (X z) l ⬝ᵥ B z a)) / squared_norm_sum_main_multivariable_approximation (X z) := by
  simp_rw [norm_ratio_as_sum_of_squares h_log_height_nonneg_2, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← matrix_mulvec_dot_product_identity]
  rfl

private theorem quadratic_form_matrix_identity (h_regularization : cone_regularization_property) {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.cone_set, ∀ i, C.busemann_retraction_structure y fun l => MvPolynomial.eval y (σ i l))
    {X : ℂ → complex_vector_main_multivariable_approximation N} {B : ℂ → Fin n → complex_vector_main_multivariable_approximation N} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N} (hX : C.orthonormal_frame X B L)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (l : Fin N) :
    product_upper_set (Matrix.of (conjugated_product_matrix σ c L X z)) (fun a => rank_one_correction_2 (X z) l ⬝ᵥ B z a) =
      product_upper_set (hermitian_matrix_from_polynomial c (X z)) fun i => rank_one_correction_2 (X z) l ⬝ᵥ fun k => MvPolynomial.eval (X z) (σ i k) := by
  rw [polynomial_eval_orthogonality_identity h_regularization hσ hX hz (orthogonal_basis_dot_product_vanishes (hX z hz).1.1.1 l)]
  exact quadratic_form_conjTranspose_identity _ _ _

theorem norm_bound_from_matrix_inequality {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.cone_set, ∀ i, C.busemann_retraction_structure y fun l => MvPolynomial.eval y (σ i l))
    (h_regularization : cone_regularization_property) {X : ℂ → complex_vector_main_multivariable_approximation N} {B : ℂ → Fin n → complex_vector_main_multivariable_approximation N} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N}
    (hX : C.orthonormal_frame X B L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {β : ℕ}
    (hle : ∀ w, squared_norm_sum_main_multivariable_approximation (X z) ^ β * product_upper_set (Matrix.of (conjugated_product_matrix σ c L X z)) w ≤
      squared_norm_sum_main_multivariable_approximation ((Matrix.of (U z)).mulVec w)) :
    squared_norm_sum_main_multivariable_approximation (X z) ^ β * action_2 σ c (X z) ≤ ∑ j, normalized_schur_complement (X z) (matrix_vector_apply_matrix_constructions U B z j) := by
  have h_log_height_nonneg_2 := (hX z hz).1.1.1
  rw [sum_norm_ratio_identity h_log_height_nonneg_2, action_2, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (norm_pos_on_sphere h_log_height_nonneg_2).le
  rw [← quadratic_form_matrix_identity h_regularization c hσ hX hz l]
  exact hle _

theorem exact_norm_ratio_equality {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.cone_set, ∀ i, C.busemann_retraction_structure y fun l => MvPolynomial.eval y (σ i l))
    (h_regularization : cone_regularization_property) {X : ℂ → complex_vector_main_multivariable_approximation N} {B : ℂ → Fin n → complex_vector_main_multivariable_approximation N} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N}
    (hX : C.orthonormal_frame X B L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (split_witness : (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (conjugated_product_matrix σ c L X z)) :
    ∑ j, normalized_schur_complement (X z) (matrix_vector_apply_matrix_constructions U B z j) = action_2 σ c (X z) := by
  rw [sum_norm_ratio_identity (hX z hz).1.1.1, action_2]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [norm_sq_mulvec_eq_conj_transpose, split_witness, quadratic_form_matrix_identity h_regularization c hσ hX hz l]

private theorem quadratic_form_continuous_at_nonzero (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) :
    ContinuousAt (action_2 σ c) y := by
  have hm : squared_norm_sum_main_multivariable_approximation y ≠ 0 := (norm_pos_on_sphere hy).ne'
  have analytic_at_squared_norm : Continuous fun y : complex_vector_main_multivariable_approximation N => squared_norm_sum_main_multivariable_approximation y := by unfold squared_norm_sum_main_multivariable_approximation; fun_prop
  have h_analytic_at_8 : ∀ i j, ContinuousAt (fun y : complex_vector_main_multivariable_approximation N => hermitian_matrix_from_polynomial c y i j) y := by
    intro i j
    have h := ((sphere_matrix_eval_smoothness.matrix_eval_smooth_on_punctured c).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hy))
    exact (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp h)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ i k, Continuous fun y : complex_vector_main_multivariable_approximation N => MvPolynomial.eval y (σ i k) :=
    fun i k => MvPolynomial.continuous_eval _
  have height_bound_bilinear : ∀ l k, ContinuousAt (fun y : complex_vector_main_multivariable_approximation N => rank_one_correction_2 y l k) y := by
    intro l k
    unfold rank_one_correction_2
    have : ContinuousAt (fun y : complex_vector_main_multivariable_approximation N => ((squared_norm_sum_main_multivariable_approximation y : ℝ) : ℂ)) y :=
      (Complex.continuous_ofReal.comp analytic_at_squared_norm).continuousAt
    refine continuousAt_const.sub (ContinuousAt.div (by fun_prop) this (by exact_mod_cast hm))
  unfold action_2 product_upper_set
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine ContinuousAt.div ?_ analytic_at_squared_norm.continuousAt hm
  fun_prop (disch := assumption)

theorem quadratic_form_bounded_on_cone (h_regularization : cone_regularization_property) (C : Cone N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) :
    ∃ A, ∀ y ∈ C.cone_set, squared_norm_sum_main_multivariable_approximation y = 1 → action_2 σ c y ≤ A := by
  obtain ⟨A, hA⟩ := ((h_regularization N n C).1.bddAbove_image (f := action_2 σ c)
    fun y hy => (quadratic_form_continuous_at_nonzero σ c hy.1.1).continuousWithinAt)
  exact ⟨A, fun y hy h1 => hA ⟨y, ⟨hy, h1⟩, rfl⟩⟩

end bounded_height_framework.main_multivariable_approximation.norm_sq_quadratic_form_identities

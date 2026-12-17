import Proofs.jacobian_gram_matrix
import Proofs.rank_one_correction_sum

noncomputable section

open Metric

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.inner_product_identities_2

open bounded_height_framework.main_multivariable_approximation.rank_one_correction bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.jacobian_and_gram_matrices

variable {N n R P : ℕ}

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

theorem norm_mul_vec_identity (M : Matrix (Fin n) (Fin n) ℂ) (w : complex_vector_main_multivariable_approximation n) :
    squared_norm_sum_main_multivariable_approximation (M.mulVec w) = product_upper_set (M.conjTranspose * M) w := by
  rw [norm_sq_eq_re_inner_x, product_upper_set, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) M.conjTranspose,
    ← Matrix.star_mulVec]

theorem quadratic_form_conjTranspose_identity (s : Matrix (Fin R) (Fin n) ℂ) (h : Matrix (Fin R) (Fin R) ℂ)
    (w : complex_vector_main_multivariable_approximation n) : product_upper_set (s.conjTranspose * h * s) w = product_upper_set h (s.mulVec w) := by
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

theorem field_evaluation_linear_combination {K : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) (u : Fin K → ℂ)
    (b : Fin K → complex_vector_main_multivariable_approximation R) : eval_polynomial_family σ y (∑ a, u a • b a) = ∑ a, u a • eval_polynomial_family σ y (b a) := by
  funext l
  simp only [eval_polynomial_family, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

theorem evaluation_single_basis (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) (i : Fin R) :
    eval_polynomial_family σ y (Pi.single i 1) = fun l => MvPolynomial.eval y (σ i l) := by
  funext l
  simp [eval_polynomial_family, Pi.single_apply]

theorem dual_derivations_linear_independent {k m : ℕ} {v : Fin k → complex_vector_main_multivariable_approximation m} {L : Fin k → complex_vector_main_multivariable_approximation m}
    (h : ∀ a b, L a ⬝ᵥ v b = if a = b then 1 else 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun w => L a ⬝ᵥ w) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

theorem pair_property_at_unit_ball {C : Pair N n} {T : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R}
    {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P} (hX : C.orthonormal_frame_condition T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    C.polynomial_basis_property (X z) (c z) :=
  ⟨(hX.1 z hz).1, dual_derivations_linear_independent (hX.1 z hz).2⟩

theorem value_decomposition_via_coefficients (hPL : regularity_conditions) {C : Pair N n} {T : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R}
    {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P} (hX : C.orthonormal_frame_condition T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (i : Fin C.R) : ∃ a₀ : ℂ, (fun a => MvPolynomial.eval (X z) (C.value i a)) =
      a₀ • C.weierstrass_triple (X z) (c z) 0 + ∑ k, pad_with_one C.value L X z i k • eval_polynomial_family C.value (X z) (c z k) ∧
      (fun l => MvPolynomial.eval (X z) (C.field i l)) =
      a₀ • X z + ∑ k, pad_with_one C.value L X z i k • eval_polynomial_family C.field (X z) (c z k) := by
  have h_matrix_identity_2 := (hX.1 z hz).2
  obtain ⟨a₀, a, fatou_component, hf⟩ := ((hPL N n C (X z) (hX.1 z hz).1).2.1 (c z) (pair_property_at_unit_ball hX hz)).1
    (Pi.single i 1)
  have ha : ∀ k, a k = pad_with_one C.value L X z i k := by
    intro k
    have h1 := congrArg (fun v => L z k.succ ⬝ᵥ v) fatou_component
    have h2 : ∀ j, L z k.succ ⬝ᵥ eval_polynomial_family C.value (X z) (c z j) = if k = j then 1 else 0 := fun j => by
      simpa [Pair.weierstrass_triple, Fin.succ_inj] using h_matrix_identity_2 k.succ j.succ
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, h2, h_matrix_identity_2 k.succ 0, evaluation_single_basis] at h1
    simpa [pad_with_one, Fin.succ_ne_zero] using h1.symm
  refine ⟨a₀, ?_, ?_⟩
  · rw [← evaluation_single_basis, fatou_component]
    simp only [ha]
  · rw [← evaluation_single_basis, hf]
    simp only [ha]

theorem field_orthogonality_matrix_identity (hPL : regularity_conditions) {C : Pair N n} {T : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N}
    {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P} (hX : C.orthonormal_frame_condition T X c L) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {ζ : complex_vector_main_multivariable_approximation N} (hζ : ζ ⬝ᵥ X z = 0) :
    (fun i => ζ ⬝ᵥ fun l => MvPolynomial.eval (X z) (C.field i l)) =
      (pad_with_one C.value L X z).mulVec fun k => ζ ⬝ᵥ eval_polynomial_family C.field (X z) (c z k) := by
  funext i
  obtain ⟨a₀, -, hf⟩ := value_decomposition_via_coefficients hPL hX hz i
  show _ = ∑ k, pad_with_one C.value L X z i k * (ζ ⬝ᵥ eval_polynomial_family C.field (X z) (c z k))
  rw [hf, dotProduct_add, dotProduct_smul, hζ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem value_orthogonality_matrix_identity (hPL : regularity_conditions) {C : Pair N n} {T : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N}
    {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P} (hX : C.orthonormal_frame_condition T X c L) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {ξ : complex_vector_main_multivariable_approximation C.P}
    (hξ : (ξ ⬝ᵥ fun a => MvPolynomial.eval (X z) (C.euler a)) = 0) :
    (fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval (X z) (C.value i a)) =
      (pad_with_one C.value L X z).mulVec fun k => ξ ⬝ᵥ eval_polynomial_family C.value (X z) (c z k) := by
  funext i
  obtain ⟨a₀, fatou_component, -⟩ := value_decomposition_via_coefficients hPL hX hz i
  show _ = ∑ k, pad_with_one C.value L X z i k * (ξ ⬝ᵥ eval_polynomial_family C.value (X z) (c z k))
  have h0 : C.weierstrass_triple (X z) (c z) 0 = fun a => MvPolynomial.eval (X z) (C.euler a) := rfl
  rw [fatou_component, dotProduct_add, dotProduct_smul, h0, hξ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem field_transform_matrix_identity {C : Pair N n} (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R) (z : ℂ)
    (y ζ : complex_vector_main_multivariable_approximation N) : (fun j => ζ ⬝ᵥ eval_polynomial_family C.field y (weighted_sum_by_matrix U c z j)) =
      (Matrix.of (U z)).mulVec fun a => ζ ⬝ᵥ eval_polynomial_family C.field y (c z a) := by
  funext j
  show _ = ∑ a, U z j a * (ζ ⬝ᵥ eval_polynomial_family C.field y (c z a))
  simp only [weighted_sum_by_matrix, field_evaluation_linear_combination, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private theorem sum_ratio_identity_nonzero {C : Pair N n} {X : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (h_log_height_nonneg_3 : X z ≠ 0)
    (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R) :
    ∑ j, normalized_schur_complement (X z) (eval_polynomial_family C.field (X z) (weighted_sum_by_matrix U c z j)) =
      (∑ l, squared_norm_sum_main_multivariable_approximation ((Matrix.of (U z)).mulVec fun a => rank_one_correction_2 (X z) l ⬝ᵥ eval_polynomial_family C.field (X z) (c z a))) /
        squared_norm_sum_main_multivariable_approximation (X z) := by
  simp_rw [norm_ratio_as_sum_of_squares h_log_height_nonneg_3, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← field_transform_matrix_identity]
  rfl

private theorem quadratic_form_matrix_identity (hPL : regularity_conditions) {C : Pair N n} {T : ℝ}
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R}
    {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P} (hX : C.orthonormal_frame_condition T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (l : Fin N) :
    product_upper_set (Matrix.of (gram_matrix_from_jacobian C.value h L X z)) (fun a => rank_one_correction_2 (X z) l ⬝ᵥ eval_polynomial_family C.field (X z) (c z a)) =
      product_upper_set (matrix_constructions.hermitian_matrix_from_polynomial h (X z)) fun i => rank_one_correction_2 (X z) l ⬝ᵥ fun k =>
        MvPolynomial.eval (X z) (C.field i k) := by
  rw [field_orthogonality_matrix_identity hPL hX hz (orthogonal_basis_dot_product_vanishes (hX.1 z hz).1.1 l)]
  exact quadratic_form_conjTranspose_identity _ _ _

theorem norm_bound_via_matrix_inequality (hPL : regularity_conditions) {C : Pair N n} {T : ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ}
    {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P} (hX : C.orthonormal_frame_condition T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {β : ℕ}
    (hle : ∀ w, squared_norm_sum_main_multivariable_approximation (X z) ^ β * product_upper_set (Matrix.of (gram_matrix_from_jacobian C.value h L X z)) w ≤
      squared_norm_sum_main_multivariable_approximation ((Matrix.of (U z)).mulVec w)) :
    squared_norm_sum_main_multivariable_approximation (X z) ^ β * action_2 C.field h (X z) ≤ ∑ j, normalized_schur_complement (X z) (eval_polynomial_family C.field (X z) (weighted_sum_by_matrix U c z j)) := by
  have h_log_height_nonneg_3 := (hX.1 z hz).1.1
  rw [sum_ratio_identity_nonzero h_log_height_nonneg_3, action_2, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (norm_pos_on_sphere h_log_height_nonneg_3).le
  rw [← quadratic_form_matrix_identity hPL h hX hz l]
  exact hle _

theorem exact_norm_ratio_equality (hPL : regularity_conditions) {C : Pair N n} {T : ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ}
    {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P} (hX : C.orthonormal_frame_condition T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (split_witness : (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (gram_matrix_from_jacobian C.value h L X z)) :
    ∑ j, normalized_schur_complement (X z) (eval_polynomial_family C.field (X z) (weighted_sum_by_matrix U c z j)) = action_2 C.field h (X z) := by
  rw [sum_ratio_identity_nonzero (hX.1 z hz).1.1, action_2]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [norm_mul_vec_identity, split_witness, quadratic_form_matrix_identity hPL h hX hz l]

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.inner_product_identities_2

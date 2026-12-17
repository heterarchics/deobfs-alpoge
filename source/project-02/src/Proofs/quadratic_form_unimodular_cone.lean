import Proofs.compatible_morphism_props
import Proofs.scaled_value_vanishing

section

open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def cone_real_matrix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ := U.map Int.cast

def quadratic_form_eval_cone_integer_matrix {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ Y *ᵥ x

theorem integer_to_real_mul {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) :
    cone_real_matrix (U * W) = cone_real_matrix U * cone_real_matrix W := by
  ext i j
  simp [cone_real_matrix, Matrix.mul_apply]

theorem quadratic_form_change_of_basis_cone_integer_matrix {n : ℕ} (Y A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadratic_form_eval_cone_integer_matrix (Aᵀ * Y * A) x = quadratic_form_eval_cone_integer_matrix Y (A *ᵥ x) := by
  unfold quadratic_form_eval_cone_integer_matrix
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem quadratic_form_std_basis {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    quadratic_form_eval_cone_integer_matrix Y (Pi.single i 1) = Y i i := by
  simp [quadratic_form_eval_cone_integer_matrix]

def bounded_below_by_mu {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop :=
  ∀ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U → ∀ i, μ ≤ quadratic_form_eval_cone_integer_matrix Y (cone_real_matrix U *ᵥ Pi.single i 1)

def extend_unimodular (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons 1 s) fun i => Fin.cons 0 (W i))

theorem extend_unimodular_is_unit (s : Fin g → ℤ) {W : Matrix (Fin g) (Fin g) ℤ} (w : IsUnit W) :
    IsUnit (extend_unimodular s W) := by
  rw [Matrix.isUnit_iff_isUnit_det] at w ⊢
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have e : (extend_unimodular s W).submatrix (Fin.succAbove 0) Fin.succ = W := by
    ext i j
    simp [extend_unimodular]
  rw [e]
  simpa [extend_unimodular] using w

theorem extend_unimodular_mul_vec (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (a : ℝ) (y : Fin g →
    ℝ) :
    cone_real_matrix (extend_unimodular s W) *ᵥ (Fin.cons a y : Fin (g + 1) → ℝ) =
      Fin.cons (a + (fun j => (s j : ℝ)) ⬝ᵥ y) (cone_real_matrix W *ᵥ y) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [cone_real_matrix, extend_unimodular, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def unit_selection_matrix (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Fin g → ℝ := fun j => Y 0 j.succ / Y 0 0

def schur_complement_cone_integer_matrix (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  Y.submatrix Fin.succ Fin.succ - Y 0 0 • Matrix.vecMulVec (unit_selection_matrix Y) (unit_selection_matrix Y)

theorem schur_complement_symm {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) :
    (schur_complement_cone_integer_matrix Y).IsSymm := by
  ext i j
  simp [schur_complement_cone_integer_matrix, Matrix.vecMulVec_apply, s.apply, mul_comm]

theorem quadratic_form_schur_decomposition_cone_integer_matrix {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm)
    (m : Y 0 0 ≠ 0) (a : ℝ)
    (y : Fin g → ℝ) :
      quadratic_form_eval_cone_integer_matrix Y (Fin.cons a y) = Y 0 0 * (a + unit_selection_matrix Y ⬝ᵥ y) ^ 2 + quadratic_form_eval_cone_integer_matrix
      (schur_complement_cone_integer_matrix Y) y := by
  have e₁ : quadratic_form_eval_cone_integer_matrix (schur_complement_cone_integer_matrix Y) y = quadratic_form_eval_cone_integer_matrix (Y.submatrix Fin.succ Fin.succ) y - Y 0 0 *
    (unit_selection_matrix Y ⬝ᵥ y) ^ 2 := by
    unfold quadratic_form_eval_cone_integer_matrix schur_complement_cone_integer_matrix
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub,
      dotProduct_smul,
      op_smul_eq_smul, dotProduct_smul, dotProduct_comm y (unit_selection_matrix Y)]
    simp only [smul_eq_mul]
    ring
  have e₂ : Y 0 0 * (unit_selection_matrix Y ⬝ᵥ y) = ∑ j, Y 0 j.succ * y j := by
    unfold dotProduct unit_selection_matrix
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e₃ : quadratic_form_eval_cone_integer_matrix Y (Fin.cons a y) = Y 0 0 * a ^ 2 + 2 * a * (∑ j, Y 0 j.succ * y j) +
      quadratic_form_eval_cone_integer_matrix (Y.submatrix Fin.succ Fin.succ) y := by
    have : ∑ j, y j * (Y j.succ 0 * a) = a * ∑ j, Y 0 j.succ * y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [s.apply 0 j.succ]
      ring
    simp only [quadratic_form_eval_cone_integer_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ,
      Matrix.submatrix_apply, mul_add, Finset.sum_add_distrib]
    rw [this]
    ring
  rw [e₁, e₃, ← e₂]
  ring

theorem exists_bounded_unimodular_decomposition {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm)
    (m : Y 0 0 ≠ 0)
    {W : Matrix (Fin g) (Fin g) ℤ} (w : IsUnit W) :
    ∃ (U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) (t : Fin g → ℝ), IsUnit U ∧ (∀ j, |t j| ≤ 1 / 2) ∧
      ∀ a y, quadratic_form_eval_cone_integer_matrix Y (cone_real_matrix U *ᵥ (Fin.cons a y : Fin (g + 1) → ℝ)) =
        Y 0 0 * (a + t ⬝ᵥ y) ^ 2 + quadratic_form_eval_cone_integer_matrix (schur_complement_cone_integer_matrix Y) (cone_real_matrix W *ᵥ y) := by
  refine ⟨extend_unimodular (fun j => -round ((unit_selection_matrix Y ᵥ* cone_real_matrix W) j)) W,
    (fun j => ((-round ((unit_selection_matrix Y ᵥ* cone_real_matrix W) j) : ℤ) : ℝ)) + unit_selection_matrix Y ᵥ* cone_real_matrix W,
      extend_unimodular_is_unit _ w, fun j => ?_,
    fun a y => ?_⟩
  · have := abs_sub_round ((unit_selection_matrix Y ᵥ* cone_real_matrix W) j)
    simpa [sub_eq_neg_add] using this
  · rw [extend_unimodular_mul_vec, quadratic_form_schur_decomposition_cone_integer_matrix s m, add_dotProduct, Matrix.dotProduct_mulVec,
      add_assoc]

theorem dot_product_squared_bound_cone_integer_matrix {t : Fin g → ℝ} (h : ∀ j, |t j| ≤ 1 / 2) (y : Fin g → ℝ) :
    (t ⬝ᵥ y) ^ 2 ≤ g / 4 * y ⬝ᵥ y := by
  have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t y
  have b : ∑ j, t j ^ 2 ≤ (g : ℝ) / 4 := by
    calc ∑ j, t j ^ 2 ≤ ∑ _j : Fin g, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ => by
          have := h j
          nlinarith [abs_nonneg (t j), sq_abs (t j)]
      _ = g / 4 := by simp; ring
  have c : y ⬝ᵥ y = ∑ j, y j ^ 2 := by simp [dotProduct, sq]
  rw [c]
  exact a.trans (mul_le_mul_of_nonneg_right b (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem inductive_step_reduction (ih : ∀ (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm → ∀ μ,
    0 < μ → bounded_below_by_mu Y μ →
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x,
        μ * x ⬝ᵥ x ≤ (g + 1) ^ g * quadratic_form_eval_cone_integer_matrix Y (cone_real_matrix U *ᵥ x))
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) {μ : ℝ} (p : 0 < μ)
      (h : bounded_below_by_mu Y μ)
    (a : μ ≤ Y 0 0) (b : Y 0 0 ≤ 2 * μ) :
    ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U ∧
      ∀ x, μ * x ⬝ᵥ x ≤ (g + 2) ^ (g + 1) * quadratic_form_eval_cone_integer_matrix Y (cone_real_matrix U *ᵥ x) := by
  have m : Y 0 0 ≠ 0 := (p.trans_le a).ne'
  have h' : bounded_below_by_mu (schur_complement_cone_integer_matrix Y) (μ / 2) := fun W w i => by
    obtain ⟨U, t, u, ht, e⟩ := exists_bounded_unimodular_decomposition s m w
    have k := h U u i.succ
    have : (Pi.single i.succ 1 : Fin (g + 1) → ℝ) = Fin.cons 0 (Pi.single i 1) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [Pi.single_apply, (Fin.succ_ne_zero i).symm]
    rw [this, e] at k
    simp only [dotProduct_single, zero_add, mul_one] at k
    have t2 : t i ^ 2 ≤ 1 / 4 := by
      have := ht i
      nlinarith [abs_nonneg (t i), sq_abs (t i)]
    nlinarith [mul_le_mul_of_nonneg_left t2 (p.trans_le a).le]
  obtain ⟨W, w, k⟩ := ih _ (schur_complement_symm s) _ (half_pos p) h'
  obtain ⟨U, t, u, ht, e⟩ := exists_bounded_unimodular_decomposition s m w
  refine ⟨U, u, fun x => ?_⟩
  rw [← Fin.cons_self_tail x, e]
  generalize x 0 = c
  generalize Fin.tail x = y
  have d : (Fin.cons c y : Fin (g + 1) → ℝ) ⬝ᵥ Fin.cons c y = c ^ 2 + y ⬝ᵥ y := by
    simp [dotProduct, Fin.sum_univ_succ, sq]
  rw [d]
  have k := k y
  have cs := dot_product_squared_bound_cone_integer_matrix ht y
  have residual_vector : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have g_at_base : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have C1 : (1 : ℝ) ≤ (g + 1) ^ g := one_le_pow₀ (by linarith)
  have galois_ring_of_integers : ((g : ℝ) + 1) ^ g ≤ (g + 2) ^ g := pow_le_pow_left₀ (by linarith) (by linarith) g
  generalize quadratic_form_eval_cone_integer_matrix (schur_complement_cone_integer_matrix Y) (cone_real_matrix W *ᵥ y) = q at k ⊢
  generalize y ⬝ᵥ y = n at *
  generalize t ⬝ᵥ y = z at *
  have q0 : 0 ≤ q := by
    by_contra hq
    have := mul_neg_of_pos_of_neg (lt_of_lt_of_le one_pos C1) (not_le.1 hq)
    nlinarith [mul_nonneg (half_pos p).le residual_vector]
  have A : c ^ 2 ≤ 2 * (c + z) ^ 2 + g / 2 * n := by nlinarith [sq_nonneg (c + 2 * z)]
  have B : μ * (c + z) ^ 2 ≤ Y 0 0 * (c + z) ^ 2 := mul_le_mul_of_nonneg_right a (sq_nonneg _)
  have e_base_sequence : 0 ≤ Y 0 0 * (c + z) ^ 2 := mul_nonneg (p.trans_le a).le (sq_nonneg _)
  have D : μ / 2 * n ≤ (g + 2) ^ g * q := k.trans (mul_le_mul_of_nonneg_right galois_ring_of_integers q0)
  have D' := mul_le_mul_of_nonneg_left D (by linarith : (0 : ℝ) ≤ g + 2)
  have E : (2 : ℝ) ≤ (g + 2) ^ g * (g + 2) := by nlinarith
  have E' := mul_le_mul_of_nonneg_right E e_base_sequence
  have A' := mul_le_mul_of_nonneg_left A p.le
  rw [pow_succ ((g : ℝ) + 2)]
  nlinarith

theorem minkowski_reduction_bound (g : ℕ) :
    ∀ (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm → ∀ μ, 0 < μ → bounded_below_by_mu Y μ →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x,
      μ * x ⬝ᵥ x ≤ (g + 1) ^ g * quadratic_form_eval_cone_integer_matrix Y (cone_real_matrix U *ᵥ x) := by
  induction g with
  | zero => exact fun Y _ μ _ _ => ⟨1, isUnit_one, fun x => by simp [quadratic_form_eval_cone_integer_matrix, dotProduct]⟩
  | succ g ih =>
    intro Y s μ p h
    let S : Set ℝ := {v | ∃ (U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) (i : _), IsUnit U ∧
      v = quadratic_form_eval_cone_integer_matrix Y (cone_real_matrix U *ᵥ Pi.single i 1)}
    have ne : S.Nonempty := ⟨_, 1, 0, isUnit_one, rfl⟩
    have lb : ∀ v ∈ S, μ ≤ v := by
      rintro _ ⟨U, i, u, rfl⟩
      exact h U u i
    have l : μ ≤ sInf S := le_csInf ne lb
    have h₀ : bounded_below_by_mu Y (sInf S) := fun U u i => csInf_le ⟨μ, lb⟩ ⟨U, i, u, rfl⟩
    obtain ⟨_, ⟨U, i, u, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne (by linarith : sInf S < 2 * sInf S)
    let U₁ := U.submatrix id (Equiv.swap 0 i)
    have u₁ : IsUnit U₁ := by
      rw [Matrix.isUnit_iff_isUnit_det] at u ⊢
      rw [Matrix.det_permute']
      exact (Units.isUnit _).mul u
    have e : cone_real_matrix U₁ *ᵥ Pi.single 0 1 = cone_real_matrix U *ᵥ Pi.single i 1 := by
      funext j
      simp [cone_real_matrix, U₁]
    have e₀ : ((cone_real_matrix U₁)ᵀ * Y * cone_real_matrix U₁) 0 0 = quadratic_form_eval_cone_integer_matrix Y
      (cone_real_matrix U *ᵥ Pi.single i 1) := by
      rw [← e, ← quadratic_form_change_of_basis_cone_integer_matrix, quadratic_form_std_basis]
    have s₁ : ((cone_real_matrix U₁)ᵀ * Y * cone_real_matrix U₁).IsSymm := by
      unfold Matrix.IsSymm
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, s.eq,
        Matrix.mul_assoc]
    have h₁ : bounded_below_by_mu ((cone_real_matrix U₁)ᵀ * Y * cone_real_matrix U₁) (sInf S) := fun W w j => by
      rw [quadratic_form_change_of_basis_cone_integer_matrix, Matrix.mulVec_mulVec, ← integer_to_real_mul]
      exact h₀ _ (u₁.mul w) j
    obtain ⟨W, w, k⟩ := inductive_step_reduction ih s₁ (p.trans_le l) h₁ (by
      rw [e₀]; exact h₀ U u i) (by rw [e₀]; exact lt.le)
    refine ⟨U₁ * W, u₁.mul w, fun x => ?_⟩
    have k := k x
    rw [quadratic_form_change_of_basis_cone_integer_matrix, Matrix.mulVec_mulVec, ← integer_to_real_mul] at k
    have x0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have c : ((g + 1 : ℕ) : ℝ) + 1 = g + 2 := by push_cast; ring
    rw [c]
    exact (mul_le_mul_of_nonneg_right l x0).trans k

theorem cone_diophantine_approximation_bound (g : ℕ) (Y : Matrix (Fin g) (Fin g) ℝ) (s : Y.IsSymm)
    (μ : ℝ) (m : 0 < μ)
    (h : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U → ∀ i,
      μ ≤ ((U.map Int.cast)ᵀ * Y * U.map Int.cast : Matrix _ _ ℝ) i i) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x : Fin g → ℝ,
      μ * x ⬝ᵥ x ≤ (g + 1) ^ g * x ⬝ᵥ ((U.map Int.cast)ᵀ * Y * U.map Int.cast : Matrix _ _ ℝ) *ᵥ
        x := by
  obtain ⟨U, u, k⟩ := minkowski_reduction_bound g Y s μ m fun U u i => by
    rw [← quadratic_form_change_of_basis_cone_integer_matrix, quadratic_form_std_basis]
    exact h U u i
  refine ⟨U, u, fun x => ?_⟩
  have k := k x
  rw [← quadratic_form_change_of_basis_cone_integer_matrix] at k
  exact k

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

end

end

section

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.meromorphic_analytic_properties

open Filter Topology Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def meromorphic_at_meromorphic_analytic_properties (F : E → ℂ) : Prop := ∀ a, ∃ p q : E → ℂ, AnalyticAt ℂ p a ∧ AnalyticAt ℂ q a ∧
  (∃ᶠ z in 𝓝 a, q z ≠ 0) ∧ ∀ᶠ z in 𝓝 a, q z ≠ 0 → p z = q z * F z

end multivariate_polynomial_homogeneous.gaussian_sum_identities.meromorphic_analytic_properties

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.meromorphic_analytic_properties

open Filter Topology Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {a : E} {q q' : E →
    ℂ}

theorem analytic_nonvanishing_spreads_meromorphic_analytic_properties (h : AnalyticAt ℂ q a) (n : ∃ᶠ z in 𝓝 a, q z ≠ 0) :
    ∀ᶠ w in 𝓝 a, ∃ᶠ z in 𝓝 w, q z ≠ 0 := by
  obtain ⟨r, r₀, b⟩ := h.exists_ball_analyticOnNhd
  filter_upwards [ball_mem_nhds a r₀] with w m
  by_contra c
  obtain ⟨z, x, y⟩ := (n.and_eventually (ball_mem_nhds a r₀)).exists
  exact x (b.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected m
    ((not_frequently.1 c).mono fun _ => not_not.1) y)

theorem analytic_product_nonvanishing_meromorphic_analytic_properties (h : AnalyticAt ℂ q a) (h' : AnalyticAt ℂ q' a) (n : ∃ᶠ z in 𝓝 a,
    q z ≠ 0)
    (n' : ∃ᶠ z in 𝓝 a, q' z ≠ 0) : ∃ᶠ z in 𝓝 a, q z * q' z ≠ 0 := fun c => by
  obtain ⟨w, x, y, z, t⟩ := (n.and_eventually (h.eventually_analyticAt.and
    ((analytic_nonvanishing_spreads_meromorphic_analytic_properties h' n').and c.eventually_nhds))).exists
  obtain ⟨u, i, j, k⟩ := (z.and_eventually ((y.continuousAt.eventually_ne x).and t)).exists
  exact k (mul_ne_zero j i)

theorem quotient_of_analytic_is_meromorphic (h : ∀ a, AnalyticAt ℂ q a) (h' : ∀ a, AnalyticAt ℂ q' a) :
    meromorphic_at_meromorphic_analytic_properties fun z => q z / q' z := fun a => by
  by_cases c : ∀ z, q' z = 0
  · exact ⟨0, 1, analyticAt_const, analyticAt_const, .of_forall fun _ => one_ne_zero,
      .of_forall fun z _ => by simp [c]⟩
  · refine ⟨q, q', h a, h' a, fun e => c fun z => ?_, .of_forall fun z n =>
      (mul_div_cancel₀ _ n).symm⟩
    exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := .univ) (fun x _ =>
      h' x)
      isPreconnected_univ trivial (e.mono fun _ => not_not.1) trivial

theorem existence_of_common_denominator {κ : Type} [Fintype κ] {F : E → κ → ℂ} (h : ∀ j,
    meromorphic_at_meromorphic_analytic_properties (F · j)) (a : E) :
    ∃ (p : E → κ → ℂ) (q : E → ℂ), AnalyticAt ℂ p a ∧ AnalyticAt ℂ q a ∧
      (∃ᶠ z in 𝓝 a, q z ≠ 0) ∧ ∀ᶠ z in 𝓝 a, q z ≠ 0 → p z = q z • F z := by
  classical
  choose p q a₁ a₂ a₃ a₄ using fun j => h j a
  have k (s : Finset κ) : AnalyticAt ℂ (fun z => ∏ j ∈ s, q j z) a ∧ ∃ᶠ z in 𝓝 a, ∏ j ∈ s,
    q j z ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa using analyticAt_const, .of_forall (by simp)⟩
    | insert j s m i =>
      simp only [Finset.prod_insert m]
      exact ⟨(a₂ j).mul i.1, analytic_product_nonvanishing_meromorphic_analytic_properties (a₂ j) i.1 (a₃ j) i.2⟩
  refine ⟨fun z j => p j z * ∏ l ∈ Finset.univ.erase j, q l z, _,
    analyticAt_pi_iff.2 fun j => (a₁ j).mul (k _).1, (k .univ).1, (k _).2, ?_⟩
  filter_upwards [eventually_all.2 a₄] with z e n
  funext j
  rw [e j (Finset.prod_ne_zero_iff.1 n j (Finset.mem_univ j)), Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_right_comm]

theorem analytic_growth_bound_near_nonvanishing (h : AnalyticAt ℂ q a) (n : ∃ᶠ z in 𝓝 a,
    q z ≠ 0) {U : Set E} (u : U ∈ 𝓝 a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ w in 𝓝 a, ∀ (G : E → ℂ) (D : ℕ) (b : ℝ), AnalyticOnNhd ℂ G U →
      (∀ z ∈ U, q z ≠ 0 → ‖q z‖ ^ D * ‖G z‖ ≤ b) → δ ^ D * ‖G w‖ ≤ b := by
  obtain ⟨r, r₀, b⟩ := Metric.eventually_nhds_iff_ball.1 (h.eventually_analyticAt.and u)
  obtain ⟨z, x, y⟩ := (n.and_eventually (ball_mem_nhds a r₀)).exists
  obtain ⟨d, rfl⟩ : ∃ d, z = a + d := ⟨z - a, by simp⟩
  have l (w : E) (s : ℂ) : AnalyticAt ℂ (fun s : ℂ => w + s • d) s := by fun_prop
  have m (s : ℂ) (e : ‖s‖ ≤ 1) : a + s • d ∈ ball a r := by
    rw [add_mem_ball_iff_norm]
    rw [dist_self_add_left] at y
    exact (norm_smul_le s d).trans_lt ((mul_le_of_le_one_left (norm_nonneg d) e).trans_lt y)
  have g : AnalyticOnNhd ℂ (fun s : ℂ => q (a + s • d)) (closedBall 0 1) := fun s e =>
    (b _ (m s (by simpa using e))).1.comp_of_eq (l a s) rfl
  obtain c | c := (g 0 (by simp)).eventually_eq_zero_or_eventually_ne_zero
  · have := g.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
      (by simp) c (show (1 : ℂ) ∈ _ by simp)
    exact (x (by simpa using this)).elim
  obtain ⟨ε, ε₀, c⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 c)
  obtain ⟨ρ, ρ₀, ρ₁⟩ := exists_between (lt_min ε₀ one_pos)
  rw [lt_min_iff] at ρ₁
  have sub : closedBall (0 : ℂ) ρ ⊆ closedBall 0 1 := closedBall_subset_closedBall ρ₁.2.le
  obtain ⟨δ, δ₀, e⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_forall_le'
    (g.continuousOn.norm.mono (sphere_subset_closedBall.trans sub)) fun s o => norm_pos_iff.2
      (c s (sphere_subset_ball ρ₁.1 o) (ne_of_mem_sphere o ρ₀.ne'))
  have norm_ratio_bound_special : Continuous fun t : E × ℂ => t.1 + t.2 • d := by fun_prop
  have v₁ := (isCompact_closedBall (0 : ℂ) ρ).eventually_forall_of_forall_eventually (x₀ := a)
    (P := fun w s => w + s • d ∈ ball a r) fun s o =>
      norm_ratio_bound_special.continuousAt.eventually_mem (isOpen_ball.mem_nhds (m s (by simpa using sub o)))
  have v₂ := (isCompact_sphere (0 : ℂ) ρ).eventually_forall_of_forall_eventually (x₀ := a)
    (P := fun w s => δ / 2 < ‖q (w + s • d)‖) fun s o =>
      continuousAt_const.eventually_lt (ContinuousAt.comp (f := fun t : E × ℂ => t.1 + t.2 • d)
        (b _ (m s (by simpa using sub (sphere_subset_closedBall o)))).1.continuousAt
          norm_ratio_bound_special.continuousAt).norm ((half_lt_self δ₀).trans_le (e s o))
  refine ⟨δ / 2, half_pos δ₀, ?_⟩
  filter_upwards [v₁, v₂] with w w₁ w₂ G D β hG hb
  have p := pow_pos (half_pos δ₀) D
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun s : ℂ => G (w + s • d))
    (C := β / (δ / 2) ^ D) (z := 0) (isBounded_ball (x := 0) (r := ρ))
    (DifferentiableOn.diffContOnCl fun s o =>
      ((hG _ (b _ (w₁ s (closure_ball_subset_closedBall o))).2).comp_of_eq
      (l w s) rfl).differentiableAt.differentiableWithinAt)
    (fun s o => by
      replace o := frontier_ball_subset_sphere o
      have t := w₂ s o
      rw [le_div_iff₀' p]
      refine le_trans ?_ (hb _ (b _ (w₁ s (sphere_subset_closedBall o))).2
        (norm_pos_iff.1 ((half_pos δ₀).trans t)))
      gcongr) (subset_closure (mem_ball_self ρ₀))
  rwa [zero_smul, add_zero, le_div_iff₀' p] at this

end multivariate_polynomial_homogeneous.gaussian_sum_identities.meromorphic_analytic_properties

section
open multivariate_polynomial_homogeneous.bi_arithmetically_definable
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.meromorphic_analytic_properties

open Filter Topology Metric MvPolynomial Asymptotics
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem periodic_analytic_vanishing {A : Finset E} {r : E → ℝ} {q : E → E →
    ℂ} {T : Set E} (poly_f : ∀ a, 0 < r a)
    (and_of_pred : ∀ a, ∀ w ∈ closedBall a (3 * r a), AnalyticAt ℂ (q a) w ∧ ∃ᶠ z in 𝓝 w, q a z ≠ 0)
    (block_to_move_alt : ∀ z, ∃ l ∈ T, ∃ a ∈ A, z + l ∈ ball a (r a)) :
    ∃ L : ℕ, ∀ (D : ℕ) (H : E → ℂ) (G : E → E → ℂ), (∀ l ∈ T, ∀ w, H (w + l) = H w) →
      (∀ a, ∀ w ∈ closedBall a (3 * r a), AnalyticAt ℂ (G a) w ∧
        (q a w ≠ 0 → G a w = q a w ^ D * H w)) →
      (∀ a ∈ A, (fun y => G a (a + y)) =O[𝓝 0] fun y => ‖y‖ ^ (L * D + 1)) →
        ∀ a ∈ A, ∀ w ∈ closedBall a (r a), G a w = 0 := by
  have := FiniteDimensional.proper ℂ E
  have s₁ (a) : closedBall a (r a) ⊆ closedBall a (3 * r a) :=
    closedBall_subset_closedBall (by linarith [poly_f a])
  have s₂ (a) : closedBall a (2 * r a) ⊆ ball a (3 * r a) :=
    closedBall_subset_ball (by linarith [poly_f a])
  have key : ∀ a ∈ A, ∀ᶠ δ : ℝ in 𝓝 0, ∀ w ∈ closedBall a (2 * r a), 0 ≤ δ → ∀ (D : ℕ) (H : E → ℂ)
      (G : E → E → ℂ) (m : ℝ), (∀ l ∈ T, ∀ w, H (w + l) = H w) → (∀ a, ∀ w ∈ closedBall a (3 * r a),
        AnalyticAt ℂ (G a) w ∧ (q a w ≠ 0 → G a w = q a w ^ D * H w)) →
      (∀ b ∈ A, ∀ w ∈ closedBall b (r b), ‖G b w‖ ≤ m) → δ ^ D * ‖G a w‖ ≤ m := fun a _ => by
    refine (isCompact_closedBall a _).eventually_forall_of_forall_eventually fun w hw => ?_
    obtain ⟨l, t, b, m, o⟩ := block_to_move_alt w
    obtain ⟨a₁, a₂⟩ := and_of_pred a w (ball_subset_closedBall (s₂ a hw))
    obtain ⟨b₁, b₂⟩ := and_of_pred b _ (s₁ b (ball_subset_closedBall o))
    have drop_prefix_x : AnalyticAt ℂ (· + l) w := analyticAt_id.add analyticAt_const
    have b₃ : AnalyticAt ℂ (fun z => q b (z + l)) w := b₁.comp (f := (· + l)) drop_prefix_x
    have b₄ : ∃ᶠ z in 𝓝 w, q b (z + l) ≠ 0 := by
      rwa [← map_add_right_nhds, frequently_map] at b₂
    obtain ⟨c, c₁, c₂⟩ : ∃ c : ℂ, ‖c * q a w ^ 2‖ < 1 ∧ c ≠ 0 :=
      ((((continuous_mul_const _).norm.tendsto' 0 0 (by
        simp)).eventually_lt_const one_pos).filter_mono
        (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin |>.exists
    obtain ⟨δ, d₀, d⟩ := analytic_growth_bound_near_nonvanishing (analyticAt_const.mul (a₁.mul b₃))
      ((analytic_product_nonvanishing_meromorphic_analytic_properties a₁ b₃ a₂ b₄).mono fun z h => mul_ne_zero c₂ h)
      (U := {z | z ∈ ball a (3 * r a) ∧ z + l ∈ ball b (r b) ∧ ‖c * q a z ^ 2‖ < 1})
      (Eventually.and (isOpen_ball.mem_nhds (s₂ a hw))
        ((drop_prefix_x.continuousAt.eventually (isOpen_ball.mem_nhds o)).and
        (((a₁.continuousAt.tendsto.pow 2).const_mul c).norm.eventually_lt_const c₁)))
    rw [nhds_prod_eq]
    refine ((eventually_le_nhds d₀).prod_mk d).mono fun x h x₀ D H G n p g k => ?_
    refine le_trans (by gcongr; exact h.1) (h.2 (G a) D n
      (fun z u => (g a z (ball_subset_closedBall u.1)).1) fun z u y => ?_)
    have y' := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 y).2
    have e := k b m _ (ball_subset_closedBall u.2.1)
    rw [(g b _ (s₁ b (ball_subset_closedBall u.2.1))).2 y'.2, p l t] at e
    rw [(g a z (ball_subset_closedBall u.1)).2 y'.1]
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (n := D) (norm_nonneg _) u.2.2.le)).trans e)
    simp only [Pi.mul_apply, norm_mul, norm_pow]
    ring
  obtain ⟨L, hL⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).eventually ((eventually_all_finset A).2 key)).exists
  refine ⟨L, fun D H G p g o b hb => ?_⟩
  choose z z₁ z₂ using fun a => (isCompact_closedBall a (r a)).exists_isMaxOn (f := fun w =>
    ‖G a w‖)
    (nonempty_closedBall.2 (poly_f a).le) fun w h =>
      (g a w (s₁ a h)).1.continuousAt.norm.continuousWithinAt
  obtain ⟨a, ha, interleave_sequences_transcendental_element_existence⟩ := A.exists_max_image (fun a => ‖G a (z a)‖) ⟨b, hb⟩
  have build_step_result : ∀ b ∈ A, ∀ w ∈ closedBall b (r b), ‖G b w‖ ≤ ‖G a (z a)‖ := fun b m w h =>
    le_trans (z₂ b h) (interleave_sequences_transcendental_element_existence b m)
  have H' : G a =O[𝓝 a] fun w => ‖w - a‖ ^ (L * D + 1) := by
    have := (o a ha).comp_tendsto (k := fun w => w - a) (l' := 𝓝 a)
      (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have g_at_base : G a a = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := G a) (R₁ := 2 * r a)
    (R₂ := ‖G a (z a)‖ / (1 / 2) ^ (L * D)) (n := L * D)
    (fun w hw => (g a w (ball_subset_closedBall (s₂ a (ball_subset_closedBall
      hw)))).1.differentiableAt.differentiableWithinAt)
    (fun w hw => by
      rw [g_at_base, mem_closedBall_zero_iff, le_div_iff₀' (by positivity), pow_mul]
      exact hL a ha w (ball_subset_closedBall hw) (by positivity) D H G _ p g build_step_result)
    (by
      simp only [g_at_base, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow (L * D).lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (closedBall_subset_ball (by linarith [poly_f a]) (z₁ a))
  have d : dist (z a) a / (2 * r a) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith [poly_f a])]
    linarith [mem_closedBall.1 (z₁ a)]
  have := poly_f a
  rw [g_at_base, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d _)
    (by positivity))
  rw [pow_succ, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at S
  exact fun w h => norm_le_zero_iff.1 (by linarith [build_step_result b hb w h])

theorem meromorphic_dependence_multivariate_polynomial {κ : Type} [Fintype κ] (c : Module.finrank ℂ E < Fintype.card κ)
    {F : E → κ → ℂ}
    (h : ∀ j, meromorphic_at_meromorphic_analytic_properties (F · j)) {K : Set E} (k : IsCompact K) (p : ∀ z, ∃ l, z + l ∈ K ∧ ∀ w,
      F (w + l) = F w) :
    ∃ P : MvPolynomial κ ℂ, P ≠ 0 ∧ ∀ z, ContinuousAt F z → eval (F z) P = 0 := by
  classical
  have := FiniteDimensional.complete ℂ E
  choose s q s₁ q₁ q₂ e using existence_of_common_denominator h
  choose r' poly_f hr using fun a => nhds_basis_closedBall.eventually_iff.1
    (((q₁ a).eventually_analyticAt.and (analytic_nonvanishing_spreads_meromorphic_analytic_properties (q₁ a) (q₂ a))).and
      ((s₁ a).eventually_analyticAt.and (e a)))
  obtain ⟨r, rfl⟩ : ∃ r : E → ℝ, r' = fun a => 3 * r a :=
    ⟨fun a => r' a / 3, funext fun a => by ring⟩
  replace poly_f (a) : 0 < r a := by linarith [poly_f a]
  obtain ⟨A, -, hA⟩ :=
    k.elim_nhds_subcover (fun a => ball a (r a)) fun a _ => ball_mem_nhds a (poly_f a)
  have block_to_move_alt (z) : ∃ l ∈ {l | ∀ w, F (w + l) = F w}, ∃ a ∈ A, z + l ∈ ball a (r a) :=
    (p z).imp fun l t => ⟨t.2, by simpa using hA t.1⟩
  obtain ⟨L, H⟩ := periodic_analytic_vanishing poly_f (fun a w m => (hr a m).1) block_to_move_alt
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card κ = d := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, A.card * (L * d + 1) ^ Module.finrank ℂ E = n := ⟨_, rfl⟩
  let g : E → (κ → Fin (n + 1)) → E → ℂ := fun a β z => ∏ j, q a z ^ (n - β j) * s a z j ^ (β j).1
  have ga (a β) (w) (m : w ∈ closedBall a (3 * r a)) : AnalyticAt ℂ (g a β) w :=
    Finset.analyticAt_fun_prod _ fun j _ => ((hr a m).1.1.pow _).mul
      ((analyticAt_pi_iff.1 (hr a m).2.1 j).pow _)
  choose D hD using fun a => analytic_linear_combination_big_O_nullstellensatz_parametrization (g a) (a := a)
    (fun β => ga a β a (mem_closedBall_self (by linarith [poly_f a]))) (L * (n * d) + 1)
  let T : Matrix (A × (Fin (Module.finrank ℂ E) → Fin (L * (n * d) + 1))) (κ → Fin (n + 1)) ℂ :=
    fun x β => D x.1 x.2 β
  obtain ⟨y, y₁, y₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun]
      calc _ ≤ A.card * ((L * d + 1) * (n + 1)) ^ Module.finrank ℂ E := by
            gcongr
            nlinarith [Nat.zero_le (L * d), Nat.zero_le n]
        _ = n * (n + 1) ^ Module.finrank ℂ E := by rw [mul_pow, ← mul_assoc, hn]
        _ < (n + 1) ^ (Module.finrank ℂ E + 1) := by
            rw [pow_succ']
            exact Nat.mul_lt_mul_of_pos_right n.lt_succ_self (by positivity)
        _ ≤ _ := Nat.pow_le_pow_right n.succ_pos c))
  let x : (κ → Fin (n + 1)) → κ →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have frobenius_twist_def : Function.Injective x := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (x β) (y β), fun z => y₀ (funext fun β => ?_), fun z hz => ?_⟩
  · simpa [coeff_sum, coeff_monomial, frobenius_twist_def.eq_iff] using congrArg (fun q : MvPolynomial _ _ =>
      q.coeff (x β)) z
  generalize hP : ∑ β, monomial (x β) (y β) = P
  have v (a w) (m : w ∈ closedBall a (3 * r a)) (o : q a w ≠ 0) :
      ∑ β, y β * g a β w = q a w ^ (n * d) * eval (F w) P := by
    simp only [← hP, map_sum, eval_monomial, Finset.mul_sum, g, (hr a m).2.2 o]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_left_comm, Finsupp.prod_fintype _ _ (by simp), pow_mul, ← hd, ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Nat.lt_succ_iff.1 (β j).2)]
    rfl
  have z₀ := H (n * d) (fun w => eval (F w) P) (fun a w => ∑ β, y β * g a β w)
    (fun l t w => by rw [t w]) (fun a w m => ⟨Finset.analyticAt_fun_sum _ fun β _ =>
      analyticAt_const.mul (ga a β w m), v a w m⟩) fun a m => hD a y fun α =>
        (Finset.sum_congr rfl fun β _ => mul_comm _ _).trans
          (congrFun (LinearMap.mem_ker.1 y₁) (⟨a, m⟩, α))
  obtain ⟨l, t, a, m, o⟩ := block_to_move_alt z
  have eval_sum_poly : ball a (r a) ⊆ closedBall a (3 * r a) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [poly_f a]))
  have f := (hr a (eval_sum_poly o)).1.2.and_eventually (isOpen_ball.mem_nhds o)
  rw [← map_add_right_nhds, frequently_map] at f
  by_contra b
  obtain ⟨w, ⟨w₁, w₂⟩, w₃⟩ := (f.and_eventually
    ((P.continuous_eval.continuousAt.comp hz).eventually_ne b)).exists
  have := (v a _ (eval_sum_poly w₂) w₁).symm.trans (z₀ a m _ (ball_subset_closedBall w₂))
  rw [t w] at this
  exact mul_ne_zero (pow_ne_zero _ w₁) w₃ this

end multivariate_polynomial_homogeneous.gaussian_sum_identities.meromorphic_analytic_properties

end

end

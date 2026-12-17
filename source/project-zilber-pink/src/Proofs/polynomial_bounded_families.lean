import Proofs.analytic_chart_transfer
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
open MvPolynomial (eval)

def polynomial_growth_bound_matrix_dominated_growth {ι E : Type} [Norm E] (B : ι → ℝ) (f : ι → E) : Prop := ∃ c : ℕ, ∀ i, ‖f i‖ ≤ B i ^ c
def matrix_entrywise_polynomial_growth_bound {ι m n E : Type} [Norm E] (B : ι → ℝ) (F : ι → Matrix m n E) : Prop := ∀ p q, polynomial_growth_bound_matrix_dominated_growth B fun i => F i p q
section
variable {ι E E' m n l k : Type} {B : ι → ℝ} [NormedRing E] [NormedRing E'] {f f' : ι → E}
theorem polynomial_growth_bound_matrix_dominated_growth.Le_antitone {f' : ι → E'} (h : polynomial_growth_bound_matrix_dominated_growth B f) (e : ∀ i, ‖f' i‖ ≤ ‖f i‖) : polynomial_growth_bound_matrix_dominated_growth B f' :=
  let ⟨c, h⟩ := h; ⟨c, fun i => (e i).trans (h i)⟩
theorem polynomial_growth_bound_matrix_dominated_growth.self (h : ∀ i, ‖f i‖ ≤ B i) : polynomial_growth_bound_matrix_dominated_growth B f := ⟨1, fun i => by simpa using h i⟩
theorem polynomial_growth_bound_matrix_dominated_growth.mul (h : polynomial_growth_bound_matrix_dominated_growth B f) (h' : polynomial_growth_bound_matrix_dominated_growth B f') : polynomial_growth_bound_matrix_dominated_growth B fun i => f i * f' i :=
  let ⟨c, h⟩ := h; let ⟨c', h'⟩ := h'
  ⟨c + c', fun i => (norm_mul_le _ _).trans (by
    rw [pow_add]; exact mul_le_mul (h i) (h' i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))⟩
theorem matrix_entrywise_polynomial_growth_bound.congr {F F' : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound B F) (e : ∀ i, F' i = F i) : matrix_entrywise_polynomial_growth_bound B F' := by rwa [funext e]
theorem matrix_entrywise_polynomial_growth_bound.neg_2 {F : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound B F) : matrix_entrywise_polynomial_growth_bound B fun i => -F i := fun p q =>
  (h p q).Le_antitone fun _ => (norm_neg _).le
theorem matrix_entrywise_polynomial_growth_bound.transpose_2 {F : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound B F) : matrix_entrywise_polynomial_growth_bound B fun i => (F i)ᵀ := fun p q => h q p
theorem matrix_entrywise_polynomial_growth_bound.sub' {F : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound B F) (a : l → m) (b : k → n) : matrix_entrywise_polynomial_growth_bound B fun i => (F i).submatrix a b :=
  fun _ _ => h _ _
theorem matrix_entrywise_polynomial_growth_bound.map {F : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound B F) {φ : E → E'} (e : ∀ x, ‖φ x‖ ≤ ‖x‖) : matrix_entrywise_polynomial_growth_bound B fun i => (F i).map φ :=
  fun p q => (h p q).Le_antitone fun _ => e _
theorem matrix_entrywise_polynomial_growth_bound.fin_curry_equiv {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} {F₃ : ι → Matrix l n E} {F₄ : ι → Matrix l k E}
    (h₁ : matrix_entrywise_polynomial_growth_bound B F₁) (h₂ : matrix_entrywise_polynomial_growth_bound B F₂) (h₃ : matrix_entrywise_polynomial_growth_bound B F₃) (h₄ : matrix_entrywise_polynomial_growth_bound B F₄) : matrix_entrywise_polynomial_growth_bound B fun i => fromBlocks (F₁ i) (F₂ i) (F₃ i) (F₄ i) := by
  rintro (p | p) (q | q)
  exacts [h₁ p q, h₂ p q, h₃ p q, h₄ p q]
theorem matrix_entrywise_polynomial_growth_bound.growth_from_cols {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} (h₁ : matrix_entrywise_polynomial_growth_bound B F₁) (h₂ : matrix_entrywise_polynomial_growth_bound B F₂) :
    matrix_entrywise_polynomial_growth_bound B fun i => fromCols (F₁ i) (F₂ i) := by
  rintro p (q | q)
  exacts [h₁ p q, h₂ p q]
variable (hB : ∀ i, 2 ≤ B i)
include hB
theorem polynomial_growth_bound_matrix_dominated_growth.const (x : E) : polynomial_growth_bound_matrix_dominated_growth B fun _ => x :=
  let ⟨c, h⟩ := pow_unbounded_of_one_lt ‖x‖ (one_lt_two (α := ℝ))
  ⟨c, fun i => h.le.trans (pow_le_pow_left₀ zero_le_two (hB i) c)⟩
theorem polynomial_growth_bound_matrix_dominated_growth.add (h : polynomial_growth_bound_matrix_dominated_growth B f) (h' : polynomial_growth_bound_matrix_dominated_growth B f') : polynomial_growth_bound_matrix_dominated_growth B fun i => f i + f' i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun i => (norm_add_le _ _).trans ?_⟩
  have bound_iterated : 1 ≤ B i := one_le_two.trans (hB i)
  have a1 := (h i).trans (pow_le_pow_right₀ bound_iterated (Nat.le_add_right c c'))
  have a2 := (h' i).trans (pow_le_pow_right₀ bound_iterated (Nat.le_add_left c' c))
  rw [pow_succ]
  nlinarith [hB i, (norm_nonneg _).trans a1]
theorem polynomial_growth_bound_matrix_dominated_growth.pow (h : polynomial_growth_bound_matrix_dominated_growth B f) (c : ℕ) : polynomial_growth_bound_matrix_dominated_growth B fun i => f i ^ c := by
  induction c with
  | zero => simpa using polynomial_growth_bound_matrix_dominated_growth.const hB (1 : E)
  | succ c ih => simpa only [pow_succ] using ih.mul h
theorem polynomial_growth_bound_matrix_dominated_growth.height_sum_le_bounded_arithmetic_instances_3 (s : Finset m) {F : m → ι → E} (h : ∀ a, polynomial_growth_bound_matrix_dominated_growth B (F a)) : polynomial_growth_bound_matrix_dominated_growth B fun i => ∑ a ∈ s, F a i := by
  induction s using Finset.cons_induction with
  | empty => simpa using polynomial_growth_bound_matrix_dominated_growth.const hB (0 : E)
  | cons a s ha ih => simpa only [Finset.sum_cons] using polynomial_growth_bound_matrix_dominated_growth.add hB (h a) ih
theorem matrix_entrywise_polynomial_growth_bound.const (A : Matrix m n E) : matrix_entrywise_polynomial_growth_bound B fun _ => A := fun _ _ => polynomial_growth_bound_matrix_dominated_growth.const hB _
theorem matrix_entrywise_polynomial_growth_bound.add {F F' : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound B F) (h' : matrix_entrywise_polynomial_growth_bound B F') : matrix_entrywise_polynomial_growth_bound B fun i => F i + F' i := fun p q =>
  polynomial_growth_bound_matrix_dominated_growth.add hB (h p q) (h' p q)
theorem matrix_entrywise_polynomial_growth_bound.sub_2 {F F' : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound B F) (h' : matrix_entrywise_polynomial_growth_bound B F') : matrix_entrywise_polynomial_growth_bound B fun i => F i - F' i :=
  (matrix_entrywise_polynomial_growth_bound.add hB h h'.neg_2).congr fun _ => sub_eq_add_neg _ _
theorem matrix_entrywise_polynomial_growth_bound.smul (x : E) {F : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound B F) : matrix_entrywise_polynomial_growth_bound B fun i => x • F i := fun p q =>
  (polynomial_growth_bound_matrix_dominated_growth.const hB x).mul (h p q)
theorem matrix_entrywise_polynomial_growth_bound.mul [Fintype n] {F : ι → Matrix m n E} {F' : ι → Matrix n k E} (h : matrix_entrywise_polynomial_growth_bound B F) (h' : matrix_entrywise_polynomial_growth_bound B F') :
    matrix_entrywise_polynomial_growth_bound B fun i => F i * F' i := fun p q =>
  polynomial_growth_bound_matrix_dominated_growth.height_sum_le_bounded_arithmetic_instances_3 hB Finset.univ (F := fun a i => F i p a * F' i a q) fun a => (h p a).mul (h' a q)
theorem matrix_entrywise_polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework [Fintype m] [Fintype n] {F : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound B F) : ∃ c : ℕ, ∀ i, shift_le_out (B i ^ c) (F i) := by
  choose c hc using h
  exact ⟨∑ x : m × n, c x.1 x.2, fun i p q => (hc p q i).trans (pow_le_pow_right₀ (one_le_two.trans (hB i))
    (Finset.single_le_sum (f := fun x : m × n => c x.1 x.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (p, q))))⟩
end

theorem det_norm_mul_vec_bound {n : Type} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.PosDef) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x a, x a ^ 2 ≤ K * (x ⬝ᵥ Q *ᵥ x)) : shift_le_out K Q⁻¹ := by
  intro a j
  have e : (fun a => Q⁻¹ a j) ⬝ᵥ Q *ᵥ (fun a => Q⁻¹ a j) = Q⁻¹ j j := by
    have : (Q *ᵥ fun a => Q⁻¹ a j) = Pi.single j 1 := by
      funext b
      have := congrFun (congrFun (mul_nonsing_inv Q ((isUnit_iff_isUnit_det _).1 hQ.isUnit)) b) j
      rw [Pi.single_apply, ← one_apply, ← this]; rfl
    rw [this, dotProduct_single, mul_one]
  have h1 := h (fun a => Q⁻¹ a j) a
  have h2 := h (fun a => Q⁻¹ a j) j
  rw [e] at h1 h2
  have h3 : Q⁻¹ j j ≤ K := by
    by_contra hc
    push Not at hc
    nlinarith
  exact abs_le_of_sq_le_sq (by nlinarith) hK

theorem seven_arg_bound_le_E2 {n : Type} [Fintype n] {Q : Matrix n n ℝ} {M t : ℝ} (hQ : shift_le_out M Q) {x : n → ℝ} (h : ∀ a, x a ^ 2 ≤ t) :
    x ⬝ᵥ Q *ᵥ x ≤ Fintype.card n * (Fintype.card n * (M * t)) := by
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_card_nsmul _ _ _ fun b _ => ?_
  have h1 : |x a * x b| ≤ t := abs_le.2 ⟨by nlinarith [h a, h b, sq_nonneg (x a + x b)],
    by nlinarith [h a, h b, sq_nonneg (x a - x b)]⟩
  calc x a * (Q a b * x b) = Q a b * (x a * x b) := by ring
    _ ≤ |Q a b| * |x a * x b| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ M * t := mul_le_mul (hQ a b) h1 (abs_nonneg _) ((norm_nonneg _).trans (hQ a b))
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation

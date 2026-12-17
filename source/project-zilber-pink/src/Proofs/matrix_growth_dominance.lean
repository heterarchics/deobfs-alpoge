import Proofs.diophantine_transfer_bounds
import Proofs.matrix_quadratic_bounds_2
import Proofs.approximability_algebraic_ops
import Proofs.uniform_height_decomposition
import Proofs.theta_series_equivalence
import Proofs.good_pair_theta_series
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.N
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
open MvPolynomial (eval)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def (shift_indicator_def general_block_matrix Lie_element_height_bound group_element_height_bound)
variable {g r : ℕ}

def polynomial_growth_bound_matrix_dominated_growth {ι E : Type} [Norm E] (k : ℕ) (B : ι → ℝ) (f : ι → E) : Prop := ∀ i, ‖f i‖ ≤ B i ^ k
def matrix_entrywise_polynomial_growth_bound {ι m n E : Type} [Norm E] (k : ℕ) (B : ι → ℝ) (F : ι → Matrix m n E) : Prop := ∀ p q, polynomial_growth_bound_matrix_dominated_growth k B fun i => F i p q
def height_bound_condition_valuation_equivalence_asymptotics {ι : Type} (R : ℕ) (B : ι → ℝ) : Prop := ∀ i, 2 ≤ B i ∧ (R : ℝ) ≤ B i
section
variable {ι E E' m n l k : Type} {B : ι → ℝ} [NormedRing E] [NormedRing E'] {f f' : ι → E} {a b c d R : ℕ}
theorem polynomial_growth_bound_matrix_dominated_growth.Le_antitone {f' : ι → E'} (h : polynomial_growth_bound_matrix_dominated_growth a B f) (e : ∀ i, ‖f' i‖ ≤ ‖f i‖) : polynomial_growth_bound_matrix_dominated_growth a B f' := fun i => (e i).trans (h i)
theorem polynomial_growth_bound_matrix_dominated_growth.self (h : ∀ i, ‖f i‖ ≤ B i) : polynomial_growth_bound_matrix_dominated_growth 1 B f := fun i => by simpa using h i
theorem polynomial_growth_bound_matrix_dominated_growth.mul (h : polynomial_growth_bound_matrix_dominated_growth a B f) (h' : polynomial_growth_bound_matrix_dominated_growth b B f') : polynomial_growth_bound_matrix_dominated_growth (a + b) B fun i => f i * f' i := fun i => (norm_mul_le _ _).trans (by
  rw [pow_add]; exact mul_le_mul (h i) (h' i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))
theorem polynomial_growth_bound_matrix_dominated_growth.pow {f : ι → ℝ} (h : polynomial_growth_bound_matrix_dominated_growth a B f) (c : ℕ) : polynomial_growth_bound_matrix_dominated_growth (a * c) B fun i => f i ^ c := fun i => by
  rw [norm_pow, pow_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (h i) c
theorem polynomial_growth_bound_matrix_dominated_growth.lift_mul_invariance {x : E} (h : ‖x‖ ≤ 1) : polynomial_growth_bound_matrix_dominated_growth 0 B fun _ => x := fun _ => by rwa [pow_zero]
theorem matrix_entrywise_polynomial_growth_bound.congr {F F' : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound a B F) (e : ∀ i, F' i = F i) : matrix_entrywise_polynomial_growth_bound a B F' := by rwa [funext e]
theorem matrix_entrywise_polynomial_growth_bound.neg_2 {F : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound a B F) : matrix_entrywise_polynomial_growth_bound a B fun i => -F i := fun p q =>
  (h p q).Le_antitone fun _ => (norm_neg _).le
theorem matrix_entrywise_polynomial_growth_bound.transpose_2 {F : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound a B F) : matrix_entrywise_polynomial_growth_bound a B fun i => (F i)ᵀ := fun p q => h q p
theorem matrix_entrywise_polynomial_growth_bound.sub' {F : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound a B F) (x : l → m) (y : k → n) : matrix_entrywise_polynomial_growth_bound a B fun i => (F i).submatrix x y :=
  fun _ _ => h _ _
theorem matrix_entrywise_polynomial_growth_bound.map {F : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound a B F) {φ : E → E'} (e : ∀ x, ‖φ x‖ ≤ ‖x‖) : matrix_entrywise_polynomial_growth_bound a B fun i => (F i).map φ :=
  fun p q => (h p q).Le_antitone fun _ => e _
theorem matrix_entrywise_polynomial_growth_bound.integrable_zero_2 : matrix_entrywise_polynomial_growth_bound 0 B fun _ => (0 : Matrix m n E) := fun _ _ => polynomial_growth_bound_matrix_dominated_growth.lift_mul_invariance (norm_zero.trans_le zero_le_one)
theorem matrix_entrywise_polynomial_growth_bound.one_2 [DecidableEq m] [NormOneClass E] : matrix_entrywise_polynomial_growth_bound 0 B fun _ => (1 : Matrix m m E) := fun p q => polynomial_growth_bound_matrix_dominated_growth.lift_mul_invariance (by
  rw [Matrix.one_apply]; split_ifs <;> simp)
theorem matrix_entrywise_polynomial_growth_bound.pair_element {E : Type} [NormedCommRing E] [NormOneClass E] : matrix_entrywise_polynomial_growth_bound 0 B fun _ => J (Fin g) E := by
  rintro (p | p) (q | q)
  exacts [matrix_entrywise_polynomial_growth_bound.integrable_zero_2 p q, matrix_entrywise_polynomial_growth_bound.one_2.neg_2 p q, matrix_entrywise_polynomial_growth_bound.one_2 p q, matrix_entrywise_polynomial_growth_bound.integrable_zero_2 p q]
theorem matrix_entrywise_polynomial_growth_bound.smul {F : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound a B F) {x : E} (e : ‖x‖ ≤ 1) : matrix_entrywise_polynomial_growth_bound (0 + a) B fun i => x • F i := fun p q =>
  (polynomial_growth_bound_matrix_dominated_growth.lift_mul_invariance e).mul (h p q)
theorem matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational {F : ι → Matrix m n E} {K : ι → ℝ} (h : polynomial_growth_bound_matrix_dominated_growth a B K) (e : ∀ i, shift_le_out (K i) (F i)) :
    matrix_entrywise_polynomial_growth_bound a B F := fun p q => h.Le_antitone fun i => (e i p q).trans (le_abs_self _)
theorem matrix_entrywise_polynomial_growth_bound.replace_form {F : ι → Matrix m n ℂ} (h : matrix_entrywise_polynomial_growth_bound a B F) : matrix_entrywise_polynomial_growth_bound a B fun i => (F i).map re := h.map abs_re_le_norm
theorem matrix_entrywise_polynomial_growth_bound.proj_first_component {F : ι → Matrix m n ℂ} (h : matrix_entrywise_polynomial_growth_bound a B F) : matrix_entrywise_polynomial_growth_bound a B fun i => (F i).map im := h.map abs_im_le_norm
theorem matrix_entrywise_polynomial_growth_bound.real_cast_bound_at_level {F : ι → Matrix m n ℝ} (h : matrix_entrywise_polynomial_growth_bound a B F) : matrix_entrywise_polynomial_growth_bound a B fun i => real_cast_bound_at_level (F i) := h.map fun x => (norm_real x).le
theorem matrix_entrywise_polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework {F : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound a B F) (e : a ≤ 65536 := by decide) :
    ∃ c ≤ 65536, ∀ i, shift_le_out (B i ^ c) (F i) := ⟨a, e, fun i p q => h p q i⟩
variable (hB : height_bound_condition_valuation_equivalence_asymptotics R B)
include hB
theorem polynomial_growth_bound_matrix_dominated_growth.mono (h : polynomial_growth_bound_matrix_dominated_growth a B f) (e : a ≤ b) : polynomial_growth_bound_matrix_dominated_growth b B f := fun i =>
  (h i).trans (pow_le_pow_right₀ (one_le_two.trans (hB i).1) e)
theorem polynomial_growth_bound_matrix_dominated_growth.lift_compat_map_eq (x : E) (c : ℕ) (h : ‖x‖ ≤ c := by norm_num) : polynomial_growth_bound_matrix_dominated_growth c B fun _ => x := fun i =>
  h.trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (hB i).1 c))
theorem polynomial_growth_bound_matrix_dominated_growth.const (x : ℝ) (h0 : 0 ≤ x) (h : x ≤ R) : polynomial_growth_bound_matrix_dominated_growth 1 B fun _ => x := polynomial_growth_bound_matrix_dominated_growth.self fun i =>
  (Real.norm_of_nonneg h0).trans_le (h.trans (hB i).2)
theorem polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth : polynomial_growth_bound_matrix_dominated_growth 1 B B := polynomial_growth_bound_matrix_dominated_growth.self fun i => (Real.norm_of_nonneg (zero_le_two.trans (hB i).1)).le
theorem polynomial_growth_bound_matrix_dominated_growth.add (h : polynomial_growth_bound_matrix_dominated_growth a B f) (h' : polynomial_growth_bound_matrix_dominated_growth b B f') : polynomial_growth_bound_matrix_dominated_growth (a + b + 1) B fun i => f i + f' i := fun i => by
  have a1 := h.mono hB (Nat.le_add_right a b) i
  have a2 := h'.mono hB (Nat.le_add_left b a) i
  refine (norm_add_le _ _).trans ?_
  rw [pow_succ]
  nlinarith [(hB i).1, (norm_nonneg _).trans a1]
theorem matrix_entrywise_polynomial_growth_bound.fin_curry_equiv {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} {F₃ : ι → Matrix l n E} {F₄ : ι → Matrix l k E}
    (h₁ : matrix_entrywise_polynomial_growth_bound a B F₁) (h₂ : matrix_entrywise_polynomial_growth_bound b B F₂) (h₃ : matrix_entrywise_polynomial_growth_bound c B F₃) (h₄ : matrix_entrywise_polynomial_growth_bound d B F₄) :
    matrix_entrywise_polynomial_growth_bound (a + b + c + d) B fun i => fromBlocks (F₁ i) (F₂ i) (F₃ i) (F₄ i) := by
  rintro (p | p) (q | q)
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega), (h₃ p q).mono hB (by omega), (h₄ p q).mono hB (by omega)]
theorem matrix_entrywise_polynomial_growth_bound.growth_from_cols {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} (h₁ : matrix_entrywise_polynomial_growth_bound a B F₁) (h₂ : matrix_entrywise_polynomial_growth_bound b B F₂) :
    matrix_entrywise_polynomial_growth_bound (a + b) B fun i => fromCols (F₁ i) (F₂ i) := by
  rintro p (q | q)
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega)]
theorem matrix_entrywise_polynomial_growth_bound.row_at_label {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix k n E} (h₁ : matrix_entrywise_polynomial_growth_bound a B F₁) (h₂ : matrix_entrywise_polynomial_growth_bound b B F₂) :
    matrix_entrywise_polynomial_growth_bound (a + b) B fun i => fromRows (F₁ i) (F₂ i) := by
  rintro (p | p) q
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega)]
theorem matrix_entrywise_polynomial_growth_bound.add {F F' : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound a B F) (h' : matrix_entrywise_polynomial_growth_bound b B F') : matrix_entrywise_polynomial_growth_bound (a + b + 1) B fun i => F i + F' i :=
  fun p q => polynomial_growth_bound_matrix_dominated_growth.add hB (h p q) (h' p q)
theorem matrix_entrywise_polynomial_growth_bound.sub_2 {F F' : ι → Matrix m n E} (h : matrix_entrywise_polynomial_growth_bound a B F) (h' : matrix_entrywise_polynomial_growth_bound b B F') : matrix_entrywise_polynomial_growth_bound (a + b + 1) B fun i => F i - F' i :=
  (matrix_entrywise_polynomial_growth_bound.add hB h h'.neg_2).congr fun _ => sub_eq_add_neg _ _
theorem matrix_entrywise_polynomial_growth_bound.mul [Fintype n] {F : ι → Matrix m n E} {F' : ι → Matrix n k E} (h : matrix_entrywise_polynomial_growth_bound a B F) (h' : matrix_entrywise_polynomial_growth_bound b B F')
    (e : Fintype.card n ≤ R := by simp only [Fintype.card_sum, Fintype.card_fin]; omega) :
    matrix_entrywise_polynomial_growth_bound (a + b + 1) B fun i => F i * F' i := fun p q i => by
  refine (norm_sum_le_of_le Finset.univ fun x _ => (h p x).mul (h' x q) i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ', Finset.card_univ]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 e).trans (hB i).2) (pow_nonneg (zero_le_two.trans (hB i).1) _)
theorem matrix_entrywise_polynomial_growth_bound.cast_to_complex {τ : ι → triplet_structure g} (h : matrix_entrywise_polynomial_growth_bound a B τ) (h' : matrix_entrywise_polynomial_growth_bound b B fun i => ((τ i).map Complex.im)⁻¹) (e : g + 1 ≤ R := by omega) :
    matrix_entrywise_polynomial_growth_bound (5 * (a + b + 1)) B fun i => cast_to_complex (τ i) := fun p q => (matrix_entrywise_polynomial_growth_bound.fin_curry_equiv hB (h.replace_form.mul hB h')
  (h.proj_first_component.add hB ((h.replace_form.mul hB h').mul hB h.replace_form)).neg_2 h' (h'.mul hB h.replace_form).neg_2 p q).mono hB (by omega)
theorem matrix_entrywise_polynomial_growth_bound.matrix_block_embedding {x : ι → ℂ} (h : polynomial_growth_bound_matrix_dominated_growth a B x) : matrix_entrywise_polynomial_growth_bound (0 + 0 + 0 + (a + 0)) B fun i => corner_pair g (x i • (1 : triplet_structure r)) :=
  (matrix_entrywise_polynomial_growth_bound.fin_curry_equiv hB matrix_entrywise_polynomial_growth_bound.integrable_zero_2 matrix_entrywise_polynomial_growth_bound.integrable_zero_2 matrix_entrywise_polynomial_growth_bound.integrable_zero_2 fun p q => h.mul (matrix_entrywise_polynomial_growth_bound.one_2 p q)).sub' _ _
theorem matrix_entrywise_polynomial_growth_bound.space_nonempty {τ : ι → triplet_structure g} (h : ∀ i, τ i ∈ symm_implies g ∧ shift_le_out (B i) (matrix_quadratic_form_bounds.cast_to_complex (τ i))) (e : g + 1 ≤ R := by omega) :
    matrix_entrywise_polynomial_growth_bound (1 + 1 * 2) B τ := matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational ((polynomial_growth_bound_matrix_dominated_growth.const hB ((g : ℝ) + 1) (by positivity) (by exact_mod_cast e)).mul
  ((polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB).pow 2)) fun i => quadratic_form_bounded_by_scaled_bound _ (h i).1 _ (one_le_two.trans (hB i).1) (h i).2
end
theorem norm_inv_two_complex_le_one : ‖(2 : ℂ)⁻¹‖ ≤ 1 := by norm_num
theorem norm_inv_two_i_complex_le_one : ‖(2 * I)⁻¹‖ ≤ 1 := by norm_num
theorem norm_inv_two_real_le_one : ‖(2 : ℝ)⁻¹‖ ≤ 1 := by norm_num
theorem norm_inv_two_rat_le_one : ‖(2 : ℚ)⁻¹‖ ≤ 1 := by rw [← Rat.norm_cast_real]; norm_num
theorem power_bound_for_large_base_matrix_dominated_growth {B : ℝ} {R : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R) (h : 2 ≤ B) : B ≤ B ^ R ∧ 2 ≤ B ^ R ∧ (R : ℝ) ≤ B ^ R :=
  have a := le_self_pow₀ (one_le_two.trans h) (lt_of_lt_of_le (by norm_num) hR).ne'
  ⟨a, h.trans a, le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h R)⟩
theorem product_bound_by_exponential_application {R c : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R) (h : c ≤ 65536) : R * c ≤ approximation_growth_bounds.E 1 R :=
  approximation_growth_bounds.le_one_of_le_enum hR (approximation_growth_bounds.Le.mul (approximation_growth_bounds.Le.le_of_le_R le_rfl) (approximation_growth_bounds.Le.self_2 h))

theorem main_composition_result_matrix_dominated_growth (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) : Lie_element_height_bound := by
  intro g r R₀ hF₀
  have hl := hF₀.lin
  let ι := {x : ℝ × upper_triangle_function (g + r) × ℝ // x.2.1 ∈ transcendence_flatness_framework (g + r) ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧ |x.1| ≤ x.2.2 ∧ shift_le_out x.2.2 (upper_to_real_block x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : height_bound_condition_valuation_equivalence_asymptotics R₀ B := fun i => i.2.2.1
  let T : ι → triplet_structure (g + r) := fun i => shift_indicator_def i.1.1 i.1.2.1
  have p1 : matrix_entrywise_polynomial_growth_bound _ B T := (matrix_entrywise_polynomial_growth_bound.space_nonempty hB fun i : ι => ⟨i.2.1, i.2.2.2.2⟩).add hB
    (matrix_entrywise_polynomial_growth_bound.matrix_block_embedding hB (polynomial_growth_bound_matrix_dominated_growth.self fun i => by simpa using i.2.2.2.1))
  have p2 : matrix_entrywise_polynomial_growth_bound _ B fun i => delta_i (T i) := p1.sub' _ _
  have two_pow_le_ack_three : matrix_entrywise_polynomial_growth_bound _ B fun i => ((delta_i (T i)).map im)⁻¹ := matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB) fun i => by
    rw [show delta_i (T i) = delta_i (sym i.1.2.1) from proj_invariant_under_embed _ _]
    refine det_norm_mul_vec_bound (implies_height_bounds_and_theta_series_approximation i.2.1).2.2 (zero_le_two.trans (hB i).1) fun x a => ?_
    have := sq_le_B_times_quadratic_form l1 i.2.1 i.2.2.2.2 (Fin.append x 0) (Fin.castAdd r a)
    rwa [append_zero_quadratic_form_eq_submatrix, Fin.append_left] at this
  have pow_four_le_two_pow : matrix_entrywise_polynomial_growth_bound _ B fun i => twist_unit (T i) := p1.sub' _ _
  have ad_H_is_diagonalizable : matrix_entrywise_polynomial_growth_bound _ B fun i => abs_ev (T i) := matrix_entrywise_polynomial_growth_bound.row_at_label hB (pow_four_le_two_pow.replace_form.sub_2 hB (p2.replace_form.mul hB (two_pow_le_ack_three.mul hB pow_four_le_two_pow.proj_first_component))) (two_pow_le_ack_three.mul hB pow_four_le_two_pow.proj_first_component).neg_2
  have hecke_Hv_satisfies_condition : matrix_entrywise_polynomial_growth_bound _ B fun i => real_cast_bound_at_level (abs_ev (T i)).toRows₂ := matrix_entrywise_polynomial_growth_bound.real_cast_bound_at_level fun p q => ad_H_is_diagonalizable (.inr p) q
  have prime_bound_3 : matrix_entrywise_polynomial_growth_bound _ B fun i => at_5 (T i) := (p1.sub' _ _).add hB (((hecke_Hv_satisfies_condition.transpose_2.mul hB pow_four_le_two_pow).add hB (pow_four_le_two_pow.transpose_2.mul hB hecke_Hv_satisfies_condition)).smul norm_inv_two_complex_le_one)
  obtain ⟨c, k₁, hc⟩ := (matrix_entrywise_polynomial_growth_bound.fin_curry_equiv hB (matrix_entrywise_polynomial_growth_bound.fin_curry_equiv hB p1 matrix_entrywise_polynomial_growth_bound.integrable_zero_2 matrix_entrywise_polynomial_growth_bound.integrable_zero_2 prime_bound_3) matrix_entrywise_polynomial_growth_bound.integrable_zero_2 matrix_entrywise_polynomial_growth_bound.integrable_zero_2
    (matrix_entrywise_polynomial_growth_bound.growth_from_cols hB (p2.cast_to_complex hB two_pow_le_ack_three).real_cast_bound_at_level ad_H_is_diagonalizable.real_cast_bound_at_level)).extract_witness_from_existential_bounded_field_degree_framework
  refine ⟨R₀ * c, product_bound_by_exponential_application hF₀.tower_one_lower_bound k₁, fun lam w hw => ⟨add_embed_stays_in_set (implies_height_bounds_and_theta_series_approximation hw) (embed_identity_symmetric _), fun γ hγ => ?_, fun B h1 h2 h3 => ?_⟩⟩
  · rw [shift_indicator_def, shift_indicator_def, sym_commutes_with_projection delta_eq_difference γ w hw, (galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed hγ (implies_height_bounds_and_theta_series_approximation hw)).2.2 _ (embed_identity_symmetric _)]
  · have b := power_bound_for_large_base_matrix_dominated_growth hF₀.tower_one_lower_bound h1
    have := hc ⟨(lam, w, B ^ R₀), hw, b.2, h2.trans b.1, bound_mono_real h3 b.1⟩
    rw [pow_mul]
    exact ⟨fun p q => this (.inl (.inl p)) (.inl (.inl q)), fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inl q))),
      fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inr q))), fun p q => this (.inl (.inr p)) (.inl (.inr q))⟩

theorem existence_of_bounded_exponent_for_relation (l1 : inverse_sq_list) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (g r R₀ : ℕ) (hF₀ : symplectic_change_of_basis (g + r) R₀) : ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
    ∀ T ∈ extended_siegel_domain g r, ∀ lam B : ℝ, 2 ≤ B → |lam + 1| ≤ B →
    pos_semi_def_of_up lam T → shift_le_out B (to_onnf_abbrev T) → shift_le_out (B ^ c) (cast_to_complex (up (lam + 1) T)) := by
  have hl := hF₀.lin
  let ι := {x : ℝ × triplet_structure (g + r) × ℝ // x.2.1 ∈ extended_siegel_domain g r ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧
    |x.1 + 1| ≤ x.2.2 ∧ pos_semi_def_of_up x.1 x.2.1 ∧ shift_le_out x.2.2 (to_onnf_abbrev x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : height_bound_condition_valuation_equivalence_asymptotics R₀ B := fun i => i.2.2.1
  let T : ι → triplet_structure (g + r) := fun i => i.1.2.1
  have hg : ∀ i : ι, shift_le_out (B i) (submodule_of_sub I (real_cast_bound_at_level (cast_to_complex (delta_i (T i)))) (I • real_cast_bound_at_level (abs_ev (T i)) - real_cast_bound_at_level (cast_to_complex (delta_i (T i)) * abs_ev (T i)))
      ((2 * I) • at_5 (T i) - (2 : ℂ)⁻¹ • real_cast_bound_at_level (make_tuple (abs_ev (T i)) (cast_to_complex (delta_i (T i)) * abs_ev (T i))))) := fun i =>
    (galois_division_valuation g r _ i.2.1).2.2.1 ▸ i.2.2.2.2.2
  have bound_iterated : ∀ i, shift_le_out (B i) (cast_to_complex (delta_i (T i))) := fun i p q => by
    have := hg i (g_inverse_lipschitz g r (.inl p)) (g_inverse_lipschitz g r (.inl q))
    rw [(bilinear_form_block_decomposition_height_bounds_and_theta_series_approximation _ _ _ _).1] at this
    exact (norm_real _).ge.trans this
  have p1 : matrix_entrywise_polynomial_growth_bound _ B fun i => cast_to_complex (delta_i (T i)) := matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB) bound_iterated
  have p2 : matrix_entrywise_polynomial_growth_bound _ B fun i => delta_i (T i) := matrix_entrywise_polynomial_growth_bound.space_nonempty hB fun i => ⟨i.2.1.2, bound_iterated i⟩
  have two_pow_le_ack_three : matrix_entrywise_polynomial_growth_bound _ B fun i => abs_ev (T i) := matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB) fun i p q => by
    have := (abs_im_le_norm _).trans (hg i (g_inverse_lipschitz g r (.inl p)) (g_inverse_lipschitz g r (.inr (.inr q))))
    rw [(bilinear_form_block_decomposition_height_bounds_and_theta_series_approximation _ _ _ _).2.1] at this
    simpa [real_cast_bound_at_level] using this
  have pow_four_le_two_pow : matrix_entrywise_polynomial_growth_bound _ B fun i => (2 * I) • at_5 (T i) - (2 : ℂ)⁻¹ • real_cast_bound_at_level (make_tuple (abs_ev (T i)) (cast_to_complex (delta_i (T i)) * abs_ev (T i))) :=
    matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB) fun i p q => by
      have := hg i (g_inverse_lipschitz g r (.inr (.inl p))) (g_inverse_lipschitz g r (.inr (.inr q)))
      rwa [(bilinear_form_block_decomposition_height_bounds_and_theta_series_approximation _ _ _ _).2.2] at this
  have ad_H_is_diagonalizable := p1.mul hB two_pow_le_ack_three
  have hecke_Hv_satisfies_condition : matrix_entrywise_polynomial_growth_bound _ B fun i => make_tuple (abs_ev (T i)) (cast_to_complex (delta_i (T i)) * abs_ev (T i)) :=
    ((ad_H_is_diagonalizable.transpose_2.mul hB matrix_entrywise_polynomial_growth_bound.pair_element).mul hB two_pow_le_ack_three).sub_2 hB ((two_pow_le_ack_three.transpose_2.mul hB matrix_entrywise_polynomial_growth_bound.pair_element).mul hB ad_H_is_diagonalizable)
  have prime_bound_3 : matrix_entrywise_polynomial_growth_bound _ B fun i => at_5 (T i) := ((pow_four_le_two_pow.add hB (hecke_Hv_satisfies_condition.real_cast_bound_at_level.smul norm_inv_two_complex_le_one)).smul norm_inv_two_i_complex_le_one).congr fun i => by
    rw [sub_add_cancel, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]
  have power_eight_le_two_pow : matrix_entrywise_polynomial_growth_bound _ B fun i => tau_matrix (delta_i (T i)) * real_cast_bound_at_level (abs_ev (T i)) := (matrix_entrywise_polynomial_growth_bound.growth_from_cols hB matrix_entrywise_polynomial_growth_bound.one_2 p2.neg_2).mul hB two_pow_le_ack_three.real_cast_bound_at_level
  have lower_bound_9 : matrix_entrywise_polynomial_growth_bound _ B fun i => real_cast_bound_at_level (abs_ev (T i)).toRows₂ := matrix_entrywise_polynomial_growth_bound.real_cast_bound_at_level fun p q => two_pow_le_ack_three (.inr p) q
  have q_bracket_bound : matrix_entrywise_polynomial_growth_bound _ B fun i => scaled_y0 (delta_i (T i)) (abs_ev (T i)) (at_5 (T i)) :=
    (matrix_entrywise_polynomial_growth_bound.fin_curry_equiv hB p2 power_eight_le_two_pow power_eight_le_two_pow.transpose_2 (prime_bound_3.sub_2 hB (((lower_bound_9.transpose_2.mul hB power_eight_le_two_pow).add hB (power_eight_le_two_pow.transpose_2.mul hB lower_bound_9)).smul norm_inv_two_complex_le_one))).sub' _ _
  have pm_identity : matrix_entrywise_polynomial_growth_bound _ B fun i => up (i.1.1 + 1) (T i) := (q_bracket_bound.congr fun i => ((ad_J_is_idempotent_cubed g r).1 _ i.2.1).1.symm).add hB
    (matrix_entrywise_polynomial_growth_bound.matrix_block_embedding hB (polynomial_growth_bound_matrix_dominated_growth.self fun i => by rw [norm_mul, norm_I, mul_one, norm_real]; exact i.2.2.2.1))
  have n1 := polynomial_growth_bound_matrix_dominated_growth.const hB ((g + r : ℕ) : ℝ) (Nat.cast_nonneg _) (Nat.cast_le.2 hF₀.s)
  have ev_negation_identity : matrix_entrywise_polynomial_growth_bound _ B fun i => ((up (i.1.1 + 1) (T i)).map im)⁻¹ := matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational
    ((polynomial_growth_bound_matrix_dominated_growth.lift_compat_map_eq hB 1 1).add hB ((polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB).mul ((polynomial_growth_bound_matrix_dominated_growth.lift_compat_map_eq hB 2 2).add hB ((polynomial_growth_bound_matrix_dominated_growth.lift_compat_map_eq hB 2 2).mul (n1.mul
      (n1.mul ((polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB).pow _))))))) fun i =>
    inverse_bound_explicit l1 i.2.1 i.2.2.2.2.1 (zero_le_two.trans (hB i).1) (pow_nonneg (zero_le_two.trans (hB i).1) _) (bound_iterated i)
      fun p q => pm_identity.proj_first_component p q i
  obtain ⟨c', k₁, hc'⟩ := (pm_identity.cast_to_complex hB ev_negation_identity).extract_witness_from_existential_bounded_field_degree_framework
  refine ⟨R₀ * c', product_bound_by_exponential_application hF₀.tower_one_lower_bound k₁, fun T h1 lam B h2 h3 h4 h5 => ?_⟩
  have b := power_bound_for_large_base_matrix_dominated_growth hF₀.tower_one_lower_bound h2
  rw [pow_mul]
  exact hc' ⟨(lam, T, B ^ R₀), h1, b.2, h3.trans b.1, h4, bound_mono_real h5 b.1⟩

theorem existence_of_bounded_exponent_with_gamma (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (g r R₀ : ℕ) (hF₀ : symplectic_change_of_basis (g + r) R₀) :
    ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧ ∀ T ∈ extended_siegel_domain g r, ∀ (lam B : ℝ)
    (γ : multiplicative_submultiplicative (g + r)), fixes_low_vectors γ → 2 ≤ B → |lam + 1| ≤ B → up lam T ∈ symm_implies (g + r) → shift_le_out B (to_onnf_abbrev (multiplicative_action_instance γ.1 T)) →
    shift_le_out (B ^ c) (cast_to_complex (multiplicative_action_instance γ.1 (up (lam + 1) T))) := by
  obtain ⟨c, k₁, H⟩ := existence_of_bounded_exponent_for_relation l1 ad_J_is_idempotent_cubed galois_division_valuation g r R₀ hF₀
  refine ⟨c, k₁, fun T hT lam B γ hγ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, -, a3⟩ := galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed hγ hT
  have := (group_action_inverse_height_bounds_and_theta_series_approximation_2 choice_q_H_pi_bound γ h3).1
  rw [up, a3 _ (embed_identity_symmetric _)] at this ⊢
  exact H _ a1 lam B h1 h2 (pos_semi_def_of_up_from_positive_definite this) h4

theorem existence_delta_property (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (existence_bound_nat_param : transform_inverse_bound) (g : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hR₀ : approximation_growth_bounds.growth_param_conditions R₀)
    (hg₀ : g ≤ R₀) (hc₀ : c⁻¹ ≤ R₀) : ∃ K : ℝ, K ≤ approximation_growth_bounds.E 3 R₀ ∧ 1 ≤ K ∧ ∀ τ ∈ symm_implies g,
    ∀ (γ : multiplicative_submultiplicative g) (B : ℝ), 1 ≤ B → shift_le_out B (cast_to_complex τ) → hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ) → shift_le_out (K * B) (coord_is_special ℝ γ) := by
  obtain ⟨c', k₁, h', existence_bound_nat_param⟩ := existence_bound_nat_param g c hc R₀ hR₀ hg₀ hc₀
  have matrix_right_inverse : 0 < c⁻¹ / c' := by positivity
  have matrix_left_inverse : 0 < c'⁻¹ / c' := by positivity
  refine ⟨1 + c⁻¹ / c' + c'⁻¹ / c', (by
    have index_three := fun j => approximation_growth_bounds.abs_le_iterated_F.le_of_le_R (j := j) (inv_nonneg.2 h'.le) (approximation_growth_bounds.le_E_up_real (k := 2) k₁)
    have bound_iterated := fun j => approximation_growth_bounds.abs_le_iterated_F.le_of_le_R (j := j) (inv_nonneg.2 hc.le) (approximation_growth_bounds.le_R_implies_le_E_real 2 hc₀)
    refine approximation_growth_bounds.le_E_up_real (approximation_growth_bounds.ninety_nine_le_E_succ (k := 2) hR₀ ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), by linarith, fun τ hτ γ B hB hb hr => ?_⟩
  clear k₁ hc₀ hg₀ hR₀
  obtain ⟨⟨-, -, W_cubed_zero, -⟩, -⟩ := existence_bound_nat_param _ hr
  have y0_in_domain_X : ∀ i, 0 < (multiplicative_action_instance γ.1 τ i i).im := fun i => hc.trans_le (hr.2.1 i)
  have yb : ∀ i, (multiplicative_action_instance γ.1 τ i i).im ≤ c'⁻¹ * B := fun i => by
    have e : coord_is_special ℝ γ *ᵥ coord_is_special ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
      rw [mulVec_mulVec, ← rep_mul_is_mul, mul_inv_cancel, rep_one_is_one, one_mulVec]
    obtain ⟨a, ha⟩ : ∃ a, γ⁻¹.1 a (.inl i) ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [show coord_is_special ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = 0 from funext fun a => by simp only [mulVec_single_one, col_apply, coord_is_special, map_apply, h0, Int.cast_zero, Pi.zero_apply], mulVec_zero] at e
      simpa using congrFun e (.inl i)
    have a1 := (cauchy_schwarz_like_inequality_number_theoretic_transfer l1 τ hτ B hb (coord_is_special ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1) a).2
    rw [← rep_action_invariant_pairing choice_q_H_pi_bound γ τ hτ, e, quadratic_form_single_basis_eq_diagonal, mulVec_single_one] at a1
    have a2 : (1 : ℝ) ≤ (γ⁻¹.1 a (.inl i) : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ha)
    have a3 : c' * neg_j_times_tau (multiplicative_action_instance γ.1 τ) (.inl i) (.inl i) ≤ (multiplicative_action_instance γ.1 τ i i).im⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h'.le).trans (W_cubed_zero (.inl i) (.inl i))
    have a_le_t_minus_invR_times_J_with_Q : c' ≤ B * (multiplicative_action_instance γ.1 τ i i).im⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left (a2.trans a1) h'.le, mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hB)]
    rw [← div_eq_mul_inv, le_div_iff₀ (y0_in_domain_X i)] at a_le_t_minus_invR_times_J_with_Q
    rwa [le_inv_mul_iff₀ h']
  have q_bracket_bound : shift_le_out ((1 + c⁻¹ / c' + c'⁻¹ / c') * B) (neg_j_times_tau (multiplicative_action_instance γ.1 τ)) := by
    rintro (i | i) j
    · have := (le_div_iff₀' h').2 ((W_cubed_zero (.inl i) j).trans (inv_anti₀ hc (hr.2.1 i)))
      exact this.trans (by nlinarith)
    · have := (le_div_iff₀' h').2 ((W_cubed_zero (.inr i) j).trans (yb i))
      exact this.trans (by rw [mul_div_right_comm]; nlinarith)
  have pm_identity := right_J_multiplication _ _ q_bracket_bound
  rw [neg_j_times_tau, mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg] at pm_identity
  have := operator_norm_bound_composition_number_theoretic_transfer l1 τ _ hr.1 _ 1 (coord_is_special ℝ γ) zero_le_one (fun p q => (hb p q).trans (by nlinarith)) pm_identity
    (fun x => by rw [rep_action_invariant_pairing choice_q_H_pi_bound γ τ hτ, one_pow, one_mul]) 1 le_rfl
  rwa [one_mul, mul_one] at this

theorem secondary_composition_result (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (existence_bound_nat_param : transform_inverse_bound) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) : group_element_height_bound := by
  intro g r c hc R₁ hF₁ hc₁
  obtain ⟨K, k₀, hK, H⟩ := existence_delta_property l1 choice_q_H_pi_bound existence_bound_nat_param g hc R₁ hF₁.tower_one_lower_bound hF₁.b_matrix_equality_from_gamma hc₁
  have hF₀ := hF₁.up 3
  rw [← approximation_growth_bounds.E_add_cancel 1 3]
  generalize approximation_growth_bounds.E 3 R₁ = R₀ at k₀ hF₀ ⊢
  have hl := hF₀.lin
  let ι := {x : triplet_structure (g + r) × multiplicative_submultiplicative (g + r) × ℝ // x.1 ∈ extended_siegel_domain g r ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧ general_block_matrix x.2.2 x.1 ∧ fixes_low_vectors x.2.1 ∧
    bounded_element_condition c (multiplicative_action_instance x.2.1.1 x.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : height_bound_condition_valuation_equivalence_asymptotics R₀ B := fun i => i.2.2.1
  choose γ₀ b s e1 e2 g_inverse_lipschitz eventually_property_c_at_top using fun i : ι => decomposition_of_gamma_and_T choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed i.2.2.2.2.1 i.2.1
  have p1 : matrix_entrywise_polynomial_growth_bound _ B fun i => coord_is_special ℝ (γ₀ i) := matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational ((polynomial_growth_bound_matrix_dominated_growth.const hB K (by linarith) k₀).mul (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB)) fun i =>
    H _ i.2.1.2 _ _ (one_le_two.trans (hB i).1) i.2.2.2.1.1 (by have := i.2.2.2.2.2.2.1; rwa [e2 i] at this)
  have p2 := p1.mul hB (matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB) fun i : ι => i.2.2.2.1.2.1)
  have two_pow_le_ack_three : matrix_entrywise_polynomial_growth_bound _ B fun i => map_to_real_x (b i) := ((matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (F := fun i : ι => abs_ev (multiplicative_action_instance i.1.2.1.1 i.1.1)) (polynomial_growth_bound_matrix_dominated_growth.lift_compat_map_eq hB 1 1)
    fun i => i.2.2.2.2.2.2.2.1).sub_2 hB p2).congr g_inverse_lipschitz
  have pow_four_le_two_pow : matrix_entrywise_polynomial_growth_bound _ B fun i => (at_5 (multiplicative_action_instance i.1.2.1.1 i.1.1)).map re := matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (polynomial_growth_bound_matrix_dominated_growth.lift_compat_map_eq hB 1 1) fun i => i.2.2.2.2.2.2.2.2
  have ad_H_is_diagonalizable : matrix_entrywise_polynomial_growth_bound _ B fun i => map_to_real_x (s i) := ((pow_four_le_two_pow.sub_2 hB (matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB) fun i : ι => i.2.2.2.1.2.2).replace_form).sub_2 hB
    ((((p2.transpose_2.mul hB matrix_entrywise_polynomial_growth_bound.pair_element).mul hB two_pow_le_ack_three).sub_2 hB ((two_pow_le_ack_three.transpose_2.mul hB matrix_entrywise_polynomial_growth_bound.pair_element).mul hB p2)).smul norm_inv_two_real_le_one)).congr eventually_property_c_at_top
  have q_bracket_bound : matrix_entrywise_polynomial_growth_bound _ B fun i => omega_is_good (γ₀ i).1 := fun p q => (p1 p q).Le_antitone fun i =>
    ((Int.norm_cast_rat _).trans (Int.norm_cast_real _).symm).le
  have ev_negation_identity : matrix_entrywise_polynomial_growth_bound _ B b := fun p q => (two_pow_le_ack_three p q).Le_antitone fun i => (Rat.norm_cast_real _).ge
  have field_extension_rational_function_closure : matrix_entrywise_polynomial_growth_bound _ B s := fun p q => (ad_H_is_diagonalizable p q).Le_antitone fun i => (Rat.norm_cast_real _).ge
  have pointwise_has_witness := ev_negation_identity.transpose_2.mul hB (matrix_entrywise_polynomial_growth_bound.pair_element (g := g) (E := ℚ))
  have h_mono_bound_4 : matrix_entrywise_polynomial_growth_bound _ B fun i => six_zero_instance (omega_is_good (γ₀ i).1) (b i) (s i) := matrix_entrywise_polynomial_growth_bound.sub' (matrix_entrywise_polynomial_growth_bound.fin_curry_equiv hB q_bracket_bound (matrix_entrywise_polynomial_growth_bound.growth_from_cols hB matrix_entrywise_polynomial_growth_bound.integrable_zero_2 ev_negation_identity)
    (matrix_entrywise_polynomial_growth_bound.row_at_label hB (pointwise_has_witness.mul hB q_bracket_bound).neg_2 matrix_entrywise_polynomial_growth_bound.integrable_zero_2)
    (matrix_entrywise_polynomial_growth_bound.fin_curry_equiv hB matrix_entrywise_polynomial_growth_bound.one_2 (field_extension_rational_function_closure.sub_2 hB ((pointwise_has_witness.mul hB ev_negation_identity).smul norm_inv_two_rat_le_one)) matrix_entrywise_polynomial_growth_bound.integrable_zero_2 matrix_entrywise_polynomial_growth_bound.one_2)) _ _
  have bounded_solvability : matrix_entrywise_polynomial_growth_bound _ B fun i => i.1.2.1.1 := fun p q => ((h_mono_bound_4.congr e1) p q).Le_antitone fun i => (Int.norm_cast_rat _).ge
  have h_nonneg_product_2 : matrix_entrywise_polynomial_growth_bound _ B fun i => i.1.2.1⁻¹.1 := (matrix_entrywise_polynomial_growth_bound.pair_element.neg_2.mul hB bounded_solvability.transpose_2).mul hB matrix_entrywise_polynomial_growth_bound.pair_element
  obtain ⟨e, k₁, he⟩ := (matrix_entrywise_polynomial_growth_bound.growth_from_cols hB bounded_solvability h_nonneg_product_2).extract_witness_from_existential_bounded_field_degree_framework
  refine ⟨R₀ * e, product_bound_by_exponential_application hF₀.tower_one_lower_bound k₁, fun T h1 γ B h2 h3 h4 h5 => ?_⟩
  have x := power_bound_for_large_base_matrix_dominated_growth hF₀.tower_one_lower_bound h2
  have := he ⟨(T, γ, B ^ R₀), h1, x.2, ⟨bound_mono_real h3.1 x.1, bound_mono_real h3.2.1 x.1, bound_mono_real h3.2.2 x.1⟩, h4, h5⟩
  rw [pow_mul]
  exact ⟨fun p q => this p (.inl q), fun p q => this p (.inr q)⟩

theorem existence_of_constant_for_equivalence_bound (choice_q_H_pi_bound : symplectic_action_axiom) (equiv_preserves_unit_coordinate : equivariance_and_bound_property) (G R₀ : ℕ) (hF₀ : symplectic_change_of_basis G R₀) : ∃ C : ℝ, C ≤ approximation_growth_bounds.E 1 R₀ ∧
    1 ≤ C ∧ ∀ τ ∈ symm_implies G, ∀ τ' ∈ symm_implies G, ∀ (α α' κ : multiplicative_submultiplicative G) (B K : ℝ),
    1 ≤ K → shift_le_out B (cast_to_complex (multiplicative_action_instance α.1 τ)) → shift_le_out B (cast_to_complex (multiplicative_action_instance α'.1 τ')) → Eqv K τ' (multiplicative_action_instance κ.1 τ) → shift_le_out (C * B * K) (α' * κ * α⁻¹).1 := by
  obtain ⟨C, k₁, hC, E⟩ := equiv_preserves_unit_coordinate G R₀ hF₀.tower_one_lower_bound hF₀.s
  have am : ∀ (γ : multiplicative_submultiplicative G), ∀ τ ∈ symm_implies G, multiplicative_action_instance γ.1 τ ∈ symm_implies G := fun γ τ h => by
    rw [(choice_q_H_pi_bound G).1]; exact (((choice_q_H_pi_bound G).2.2.2 _ ((choice_q_H_pi_bound G).2.1 γ).1).2 τ h).1
  refine ⟨C, k₁, hC, fun τ h τ' h' α α' κ B K hK bound_iterated k_leq_R_bound e p q => ?_⟩
  have := ((E _ (am α τ h)).2.2.2 _ (am α' τ' h')).1 B K (coord_is_special ℝ (α' * κ * α⁻¹)) (by linarith) bound_iterated k_leq_R_bound (fun x => ?_) p q
  · rw [Int.norm_eq_abs]; exact this
  have a1 := (E τ h).1 α (coord_is_special ℝ α⁻¹ *ᵥ x)
  rw [mulVec_mulVec, ← rep_mul_is_mul, mul_inv_cancel, rep_one_is_one, one_mulVec] at a1
  rw [rep_mul_is_mul, rep_mul_is_mul, ← mulVec_mulVec, ← mulVec_mulVec, (E τ' h').1, a1]
  have a2 : quadratic_form_prop_consequence τ' _ ≤ K * quadratic_form_prop_consequence (multiplicative_action_instance κ.1 τ) _ := (e (coord_is_special ℝ κ *ᵥ coord_is_special ℝ α⁻¹ *ᵥ x)).2
  rw [(E τ h).1] at a2
  exact a2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (nonneg_of τ h _))

theorem existence_of_exponent_for_polynomial_inequality (c₀ c₁ c₂ c₄ : ℕ) (C : ℝ) (R₀ : ℕ) (hR₀ : approximation_growth_bounds.growth_param_conditions R₀) (k₀ : c₀ ≤ R₀) (k₁ : c₁ ≤ R₀) (k₂ : c₂ ≤ R₀)
    (k₄ : c₄ ≤ R₀) (h0 : 0 ≤ C) (h5_witness : C ≤ R₀) : ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧ ∀ X Y : ℝ, 2 ≤ X →
    Y = c₂ * ((X + X ^ c₁) ^ c₀ + X * X ^ c₁ + 1) + 4 * (X ^ c₁ + 2 * X + 2) + C → 2 * (Y + Y ^ c₄) ≤ X ^ c := by
  have hB : height_bound_condition_valuation_equivalence_asymptotics 0 fun i : {X : ℝ // 2 ≤ X} => i.1 := fun i => ⟨i.2, Nat.cast_zero.trans_le (zero_le_two.trans i.2)⟩
  have x := polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB
  have w := x.pow c₁
  have y := (((polynomial_growth_bound_matrix_dominated_growth.lift_compat_map_eq hB (c₂ : ℝ) c₂).mul (((((x.add hB w).pow c₀).add hB (x.mul w))).add hB (polynomial_growth_bound_matrix_dominated_growth.lift_compat_map_eq hB 1 1))).add hB
    ((polynomial_growth_bound_matrix_dominated_growth.lift_compat_map_eq hB 4 4).mul ((w.add hB ((polynomial_growth_bound_matrix_dominated_growth.lift_compat_map_eq hB 2 2).mul x)).add hB (polynomial_growth_bound_matrix_dominated_growth.lift_compat_map_eq hB 2 2)))).add hB
    (polynomial_growth_bound_matrix_dominated_growth.lift_compat_map_eq hB C R₀ ((Real.norm_of_nonneg h0).trans_le h5_witness))
  have hc := (polynomial_growth_bound_matrix_dominated_growth.lift_compat_map_eq hB 2 2).mul (y.add hB (y.pow c₄))
  refine ⟨_, ?_, fun X Y hX e =>
    (congrArg (fun Y => 2 * (Y + Y ^ c₄)) e).trans_le ((le_abs_self _).trans (hc ⟨X, hX⟩))⟩
  exact (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 k₀)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 k₁)
    have k_leq_R_bound := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 k₂)
    have card_le_two_pow_T := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 k₄)
    have block_matrix_assembly := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 (le_refl R₀))
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible exact k_leq_R_bound _
      | with_reducible exact card_le_two_pow_T _
      | with_reducible exact block_matrix_assembly _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done))

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.N

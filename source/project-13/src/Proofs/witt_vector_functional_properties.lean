import Proofs.witt_vector_frobenius_7

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def additive_property_def (ξ : morphism_family_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_over_Zp p)) a b,
    uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def homogeneous_property_def (ξ : morphism_family_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_over_Zp p))
    (t : ℝ≥0) a, uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → ξ Z w (t • a) = t • ξ Z w a

def bilinear_form_property_witt_vector_teichmuller_main_properties (ξ : morphism_family_type W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → product_finite_type → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) a b, uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w →
    inner_product_form (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * measure_minkowski_constructions.inner_product_of_up_maps_formula σ n κ x y * b y

def submatrix_invariance_witt_vector_teichmuller_main_properties (ξ : morphism_family_type W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → product_finite_type → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) (i : τ ↪ σ) a, uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def gaussian_integral_characterization (ξ : morphism_family_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_over_Zp p)) a,
    uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → sub_equiv_mapped_inductive (ξ Z w a)

def unit_row_scaling_invariance (ξ : morphism_family_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_over_Zp p)) a
    (u : σ → witt_vector_over_Zp p), uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def encoding_shift_transport (ξ : morphism_family_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → product_finite_type → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) a (α γ : σ) (i : ℕ) (χ : witt_vector_over_Zp p), α ≠ γ → uniform_random_variable (fun ω α => Z α ω) →
        matrix_submodule_retraction w →
    (∀ m, tag_of (fun j => a (α, j)) (m + i) ≤ tag_of (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : witt_vector_over_Zp p) ^ i * χ) • w γ)) a = ξ Z w a

def perturbation_bound_witt_vector_teichmuller_main_properties (ξ : morphism_family_type W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → product_finite_type → ZMod (p ^ n))
      (v : Matrix Unit A (witt_vector_over_Zp p)) (j : Fin n),
    uniform_random_variable (fun ω α => Z α ω) → uniform_random_variable (fun ω α => Z' α ω) → matrix_submodule_retraction v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(probabilistic_independence_bounds.H fun ω => Z α ω - Z' α ω)

def pair_indicator_matrix_entry {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ)
    (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    Matrix Unit (A ⊕ B) (witt_vector_over_Zp p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x =
      Sum.inl l then (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t else 0

def row_op_closed_property (ξ : morphism_family_type W n) {B : Type} [Fintype B] [DecidableEq B]
    (g : Matrix B B (witt_vector_over_Zp p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → product_finite_type → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)]
      [Finite I]
    (L : ∀ i, Matrix (τ i) B (witt_vector_over_Zp p)) (a : ∀ i, τ i × Fin n → ℝ≥0), uniform_random_variable (fun ω α => Z α ω) →
        (∀ i, matrix_submodule_retraction (L i)) →
    ∃ E : B → product_finite_type → ZMod (p ^ n), uniform_random_variable (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2) (hΦ : finite_strict_complete_distance.preserves_length Φ) (hΨ : finite_strict_complete_distance.preserves_length Ψ),
        (∀ y, map_field_element hΦ (map_field_element hΨ y) = y) ∧ ∀ i,
            witt_congruence_pair (map_field_element hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

def hessenberg_distance_frame : Prop := xi_predicate_quantifier fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  row_op_closed_property ξ (1 : Matrix B B (witt_vector_over_Zp _)) ∧ ∀ g h : Matrix B B (witt_vector_over_Zp _), row_op_closed_property ξ g → row_op_closed_property ξ h →
      row_op_closed_property ξ (g * h)

def congruent_matrix_transfer : Prop := xi_predicate_quantifier fun {p} _ _ {_} {n} _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (witt_vector_over_Zp p)), (∀ a b, (p : witt_vector_over_Zp p) ^ n ∣ g a b - h a b) → row_op_closed_property ξ g → row_op_closed_property ξ h

def transvection_approximation : Prop := xi_predicate_quantifier fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → row_op_closed_property ξ (Matrix.transvection a b (c : witt_vector_over_Zp p))

def diagonal_teichmuller_approximation : Prop := xi_predicate_quantifier fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ), row_op_closed_property ξ
      (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))))

def inclusion_matrix_embedding : Prop := matrix_linear_independence_determinant → xi_predicate_quantifier fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (witt_vector_over_Zp p)), g.det = 1 → row_op_closed_property ξ g) →
      approximation_existence_algebraic_number_theory_minkowski ξ

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

def witt_vector_congruence_property : Prop := p_adic_separation_and_convergence → xi_predicate_quantifier fun _ ξ _ => approximation_existence_algebraic_number_theory_minkowski ξ → additive_property_def ξ ∧ homogeneous_property_def ξ

def analytic_bounds_and_unit_det : Prop := p_adic_separation_and_convergence → xi_predicate_quantifier fun _ ξ κ => approximation_existence_algebraic_number_theory_minkowski ξ → bilinear_form_property_witt_vector_teichmuller_main_properties ξ κ

def valuation_eq_restriction_det : Prop := p_adic_separation_and_convergence → xi_predicate_quantifier fun _ ξ _ => approximation_existence_algebraic_number_theory_minkowski ξ → submatrix_invariance_witt_vector_teichmuller_main_properties ξ

def measure_scalar_approximation : Prop := p_adic_separation_and_convergence → xi_predicate_quantifier fun _ ξ _ => approximation_existence_algebraic_number_theory_minkowski ξ → gaussian_integral_characterization ξ

def left_inverse_property : Prop := p_adic_separation_and_convergence → xi_predicate_quantifier fun {p} _ _ _ {n} ζ ξ _ => approximation_existence_algebraic_number_theory_minkowski ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (witt_vector_over_Zp p)) (a : σ × Fin n → ℝ≥0),
      IsUnit M.det →
    (∀ E : σ → product_finite_type → ZMod (p ^ n), uniform_random_variable (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)),
      uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → ξ Z (M * w) a = ξ Z w a

def teichmuller_diagonal_matrix : Prop := p_adic_separation_and_convergence → xi_predicate_quantifier fun {p} _ _ _ {n} ζ ξ _ => approximation_existence_algebraic_number_theory_minkowski ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a
      (t : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ),
    uniform_random_variable (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) a = ζ E a

def witt_vector_diagonal_congruent_one : Prop := p_adic_separation_and_convergence → xi_predicate_quantifier fun {p} _ _ _ {n} ζ ξ _ => approximation_existence_algebraic_number_theory_minkowski ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a (u : σ → witt_vector_over_Zp p),
    uniform_random_variable (fun ω α => E α ω) → (∀ α, (p : witt_vector_over_Zp p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def teichmuller_unit_factorization : Prop := p_adic_separation_and_convergence → left_inverse_property → teichmuller_diagonal_matrix → witt_vector_diagonal_congruent_one →
  xi_predicate_quantifier fun _ ξ _ => approximation_existence_algebraic_number_theory_minkowski ξ → unit_row_scaling_invariance ξ

def elementary_matrix_witt : Prop := p_adic_separation_and_convergence → xi_predicate_quantifier fun {p} _ _ _ {n} ζ ξ _ => approximation_existence_algebraic_number_theory_minkowski ξ →
    unit_row_scaling_invariance ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : witt_vector_over_Zp p), α ≠ γ →
    uniform_random_variable (fun ω α => E α ω) → (∀ m, tag_of (fun j => a (α, j)) (m + i) ≤ tag_of (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (witt_vector_over_Zp p)).updateRow α (Pi.single α (1 : witt_vector_over_Zp p) + ((p : witt_vector_over_Zp p) ^ i * χ) •
        (Pi.single γ (1 : witt_vector_over_Zp p) : σ → witt_vector_over_Zp p))) a = ζ E a

def elementary_row_addition : Prop := p_adic_separation_and_convergence → left_inverse_property → elementary_matrix_witt → xi_predicate_quantifier fun _ ξ _ =>
    approximation_existence_algebraic_number_theory_minkowski ξ → unit_row_scaling_invariance ξ →
  encoding_shift_transport ξ

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open bounded_height_framework.algebraic_number_theory_minkowski

theorem witt_vector_congruence_main (mul : hessenberg_distance_frame) (congr : congruent_matrix_transfer) (total_variation_distance : transvection_approximation)
    (sc : diagonal_teichmuller_approximation)
    (fin : inclusion_matrix_embedding) : matrix_and_xi_implication_algebraic_number_theory_minkowski_3 := by
  intro feasible_set_def frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (feasible_set_def p n B (fun g => row_op_closed_property ξ g) (fun a b c hab => total_variation_distance p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem witt_gram_schmidt_main (h_witt_congruence : witt_vector_congruence_property) (gram : analytic_bounds_and_unit_det) (sub : valuation_eq_restriction_det) (normal : measure_scalar_approximation)
    (h_unit_det_eq : left_inverse_property)
    (norm_bound_teichmuller : teichmuller_diagonal_matrix) (one : witt_vector_diagonal_congruent_one) (unit : teichmuller_unit_factorization) (elem_matrix_witt : elementary_matrix_witt)
    (shear_map : elementary_row_addition) :
    xi_property_implies := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : unit_row_scaling_invariance ξ := unit lim h_unit_det_eq norm_bound_teichmuller one p W n ζ ξ κ hn hp ex rule tr
  have as : additive_property_def ξ ∧ homogeneous_property_def ξ := h_witt_congruence lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.r_equivariance_under_sl2z, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    shear_map lim h_unit_det_eq elem_matrix_witt p W n ζ ξ κ hn hp ex rule tr u⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

namespace hessenberg_distance_frame

variable {p : ℕ} [Fact p.Prime] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

theorem invertible_matrix_preserves_property_v2 {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (witt_vector_over_Zp p)}
    {g : Matrix B B (witt_vector_over_Zp p)}
    (hL : matrix_submodule_retraction L) (hg : IsUnit g.det) : matrix_submodule_retraction (L * g) := by
  set r : witt_vector_over_Zp p →+* probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold matrix_submodule_retraction
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem evaluation_of_identity_is_self (x : W.M.F) : map_field_element (finite_strict_complete_distance.preserves_length.to_nnreal_instance W.M) x = x := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem hom_comp_evaluation {φ ψ : W.M.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2} (hφ : finite_strict_complete_distance.preserves_length φ) (hψ : finite_strict_complete_distance.preserves_length ψ)
    (x : W.M.F) :
    map_field_element (hφ.comp hψ) x = map_field_element hψ (map_field_element hφ x) := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem distance_self_zero_matrix_homomorphism_evaluation (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : witt_congruence_pair x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem relation_transitive_modular_pair_constructions {x y z : W.M.F} {c c' : ℝ} (h : witt_congruence_pair x y c) (h' : witt_congruence_pair y z c') :
    witt_congruence_pair x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem zero_one_frobenius_weighted_sandwich (ξ : morphism_family_type W n) {B : Type} [Fintype B] [DecidableEq B] :
    row_op_closed_property ξ (1 : Matrix B B (witt_vector_over_Zp p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a morphism_evaluation_at_points _ => ⟨Z, morphism_evaluation_at_points, fun ε hε => ?_⟩⟩
  refine ⟨matroid_structure_entropy_decomposition_determinant_2.Hom.to_nnreal_instance _, matroid_structure_entropy_decomposition_determinant_2.Hom.to_nnreal_instance _, finite_strict_complete_distance.preserves_length.to_nnreal_instance W.M, finite_strict_complete_distance.preserves_length.to_nnreal_instance W.M,
      fun y => by rw [evaluation_of_identity_is_self, evaluation_of_identity_is_self],
    fun i => ?_⟩
  rw [evaluation_of_identity_is_self, Matrix.mul_one]
  exact distance_self_zero_matrix_homomorphism_evaluation _ hε.le

theorem product_preserves_property_matrix_homomorphism_evaluation (ξ : morphism_family_type W n) {B : Type} [Fintype B] [DecidableEq B]
    {g h : Matrix B B (witt_vector_over_Zp p)}
    (hg : row_op_closed_property ξ g) (hh : row_op_closed_property ξ h) : row_op_closed_property ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a morphism_evaluation_at_points hL => ?_⟩
  obtain ⟨poly_map, span_eps_eq_span_h, lie_subalgebra_construction⟩ := hh.2 Z (fun i => L i * g) a morphism_evaluation_at_points (fun i => invertible_matrix_preserves_property_v2 (hL i) hg.1)
  obtain ⟨eval_permuted_u_factorization, h_eval_factorization, term_neg_x⟩ := hg.2 poly_map L a span_eps_eq_span_h hL
  refine ⟨eval_permuted_u_factorization, h_eval_factorization, fun ε hε => ?_⟩
  obtain ⟨lie_subalg_obtain, h_subalgebra_witness, h_subalgebra, mul_le_mul_bound, h_subalgebra_prop, step_conclusion⟩ := lie_subalgebra_construction (ε / 2) (half_pos hε)
  obtain ⟨h_delta, term_neg_bound, h_term_neg_result, h_neg_term_2, h_neg_term, h_term_neg_result_2⟩ := term_neg_x (ε / 2) (half_pos hε)
  refine ⟨lie_subalg_obtain.comp h_delta, term_neg_bound.comp h_subalgebra_witness, h_term_neg_result.comp h_subalgebra, mul_le_mul_bound.comp h_neg_term_2, fun y => ?_, fun i => ?_⟩
  · rw [hom_comp_evaluation mul_le_mul_bound h_neg_term_2, hom_comp_evaluation h_term_neg_result h_subalgebra, h_neg_term, h_subalgebra_prop]
  · have step := relation_transitive_modular_pair_constructions ((module_map_teichmuller.preserved_under_map_module_map_teichmuller_2 h_subalgebra).2 (h_term_neg_result_2 i)) (step_conclusion i)
    rw [add_halves, ← hom_comp_evaluation h_term_neg_result h_subalgebra, Matrix.mul_assoc] at step
    exact step

end hessenberg_distance_frame

theorem trivial_proposition_holds_witt_vector_teichmuller_main_properties : hessenberg_distance_frame := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨hessenberg_distance_frame.zero_one_frobenius_weighted_sandwich ξ, fun _ _ hg hh => hessenberg_distance_frame.product_preserves_property_matrix_homomorphism_evaluation ξ hg hh⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

namespace congruent_matrix_transfer

variable {p : ℕ} [Fact p.Prime]

theorem constant_coeff_congruence_witt_vector_congruence_matrices {n : ℕ} (hn : 0 < n) {x y : witt_vector_over_Zp p}
    (hxy : (p : witt_vector_over_Zp p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : witt_vector_over_Zp p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem witt_const_coeff_map_congruent_matrices {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (witt_vector_over_Zp p)}
    (hgh : ∀ a b, (p : witt_vector_over_Zp p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => constant_coeff_congruence_witt_vector_congruence_matrices hn (hgh a b)

theorem witt_const_coeff_commutes_with_det {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (witt_vector_over_Zp p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem invertible_matrix_preserves_property_v2 {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (witt_vector_over_Zp p)}
    {g : Matrix B B (witt_vector_over_Zp p)}
    (hL : matrix_submodule_retraction L) (hg : IsUnit g.det) : matrix_submodule_retraction (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← witt_const_coeff_commutes_with_det]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g',
        Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold matrix_submodule_retraction
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem matrix_mul_congruence_entrywise {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (witt_vector_over_Zp p))
    {g h : Matrix B B (witt_vector_over_Zp p)}
    (hgh : ∀ a b, (p : witt_vector_over_Zp p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : witt_vector_over_Zp p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end congruent_matrix_transfer

open congruent_matrix_transfer in
theorem congruence_property_instance : congruent_matrix_transfer := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨det_bound_divisibility, homogeneous_component_preserved_under_move⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a morphism_evaluation_at_points hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, witt_const_coeff_commutes_with_det, ← witt_const_coeff_map_congruent_matrices hn hgh,
        ← witt_const_coeff_commutes_with_det]
    exact (det_bound_divisibility.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, box_extension_bound⟩ := homogeneous_component_preserved_under_move Z L a morphism_evaluation_at_points hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h_cone_admissibility⟩ := box_extension_bound ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) morphism_evaluation_at_points (invertible_matrix_preserves_property_v2 (hL i) det_bound_divisibility)
        (matrix_mul_congruence_entrywise (L i) hgh)
    have hi : witt_congruence_pair (map_field_element hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := h_cone_admissibility i
    rw [hc] at hi
    exact hi

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds bounded_height_framework.algebraic_number_theory_minkowski

private theorem transvection_map_int_cast_witt_vector_teichmuller_main_properties_3 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R]
    (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

private def transvection_mul_vec_equiv_witt_vector_teichmuller_main_properties_3 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B}
    (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem scalar_property_instance : transvection_approximation := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x morphism_evaluation_at_points hL
  have hE : uniform_random_variable (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
      Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
        Z β ω) =
        fun ω => transvection_mul_vec_equiv_witt_vector_teichmuller_main_properties_3 hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← transvection_map_int_cast_witt_vector_teichmuller_main_properties_3]
      rfl
    rw [key]
    exact independent_family_measure.measurable_comp_equiv morphism_evaluation_at_points _
  have fiber_product_construction : ∀ y, module_map_teichmuller.map_field_element (finite_strict_complete_distance.preserves_length.to_nnreal_instance W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨matroid_structure_entropy_decomposition_determinant_2.Hom.to_nnreal_instance _, matroid_structure_entropy_decomposition_determinant_2.Hom.to_nnreal_instance _, finite_strict_complete_distance.preserves_length.to_nnreal_instance _, finite_strict_complete_distance.preserves_length.to_nnreal_instance _,
    fun y => by rw [fiber_product_construction, fiber_product_construction], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) morphism_evaluation_at_points hE (hL i)
  rw [transvection_map_int_cast_witt_vector_teichmuller_main_properties_3] at hp
  rw [fiber_product_construction]
  convert module_map_teichmuller.witt_congruence_pair.Le_refl (ξ Z (L i * Matrix.transvection a b (c : witt_vector_over_Zp p)) (x i)) hε.le using 2

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

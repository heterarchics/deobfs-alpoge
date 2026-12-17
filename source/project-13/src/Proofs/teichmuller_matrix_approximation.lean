import Proofs.witt_vector_functional_properties

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

namespace diagonal_teichmuller_approximation

variable {p : ℕ} [Fact p.Prime]

theorem det_diag_update_teichmuller_is_unit {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l
        (WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem matrix_mul_diag_update_eq_column_op {A σ : Type} [Fintype A] [DecidableEq A] (l : A)
    (t : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ)
    (w : Matrix σ A (witt_vector_over_Zp p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) =
        teichmuller_column_update_algebraic_number_theory_minkowski_3 l t w := by
  ext α k
  rw [Matrix.mul_diagonal, teichmuller_column_update_algebraic_number_theory_minkowski_3, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem unit_gives_module_endomorphism {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} (u : (entropy_decomposition_determinant.module_map_teichmuller.weighted_family W.M)ˣ) :
    ∃ (Φ : W.M.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2) (hΦ : finite_strict_complete_distance.preserves_length Φ), ∀ x, map_field_element hΦ x =
        entropy_decomposition_determinant.module_map_teichmuller.units_to_order_iso u • x := by
  obtain ⟨Φ, hΦ, app⟩ := finite_strict_complete_distance.exists_hom_from_unit u
  exact ⟨Φ, hΦ, fun x => step_function_structure_entropy_decomposition_determinant.ext (funext
      fun s => by rw [entropy_decomposition_determinant.module_map_teichmuller.map_field_element_step_eq, entropy_decomposition_determinant.module_map_teichmuller.unit_smul_step_eval, app])⟩

theorem c_over_p_pow_D_tends_to_zero (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop,
    c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end diagonal_teichmuller_approximation

open diagonal_teichmuller_approximation in
theorem diagonal_teichmuller_approximation_top_level : diagonal_teichmuller_approximation := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨det_diag_update_teichmuller_is_unit l t, fun Z I τ _ _ L a morphism_evaluation_at_points hL => ⟨Z, morphism_evaluation_at_points, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, eventual_property_implies_finite_dim_extension⟩ := rule.normalized_weyl_element Z l morphism_evaluation_at_points
  choose c hc using fun i => eventual_property_implies_finite_dim_extension (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and
      (eventually_all.2 fun i => c_over_p_pow_D_tends_to_zero (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, h_diff_at⟩ := unit_gives_module_endomorphism (N.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t))
  obtain ⟨Ψ, hΨ, h_frobenius_lift⟩ := unit_gives_module_endomorphism (N.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [h_frobenius_lift, h_diff_at, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [h_diff_at, matrix_mul_diag_update_eq_column_op]
    exact (hD.1 i).mono (hD.2 i)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)
open entropy_decomposition_determinant.probabilistic_independence_bounds (uniform_random_variable surj_hom_preserves_independence)

namespace inclusion_matrix_embedding

def inclusion_matrix_inclusion_matrix_embedding {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem sum_embedding_coeff_recovers_value {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((inclusion_matrix_inclusion_matrix_embedding i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [inclusion_matrix_inclusion_matrix_embedding]

theorem matrix_mul_embedding_col_inl_eq {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (inclusion_matrix_inclusion_matrix_embedding i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [inclusion_matrix_inclusion_matrix_embedding]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [inclusion_matrix_inclusion_matrix_embedding, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem mul_embedding_preserves_property {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (witt_vector_over_Zp p)} (hM : matrix_submodule_retraction M) :
        matrix_submodule_retraction (M * (inclusion_matrix_inclusion_matrix_embedding i).map (Int.cast : ℤ → witt_vector_over_Zp p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun β =>
      Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (inclusion_matrix_inclusion_matrix_embedding i).map (Int.cast : ℤ → witt_vector_over_Zp p)) γ l).coeff 0) = fun γ β =>
          (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, matrix_mul_embedding_col_inl_eq]
  rw [h]
  exact hM

theorem invertible_matrix_preserves_property_v2 {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (witt_vector_over_Zp p)} {w : Matrix σ A (witt_vector_over_Zp p)}
    (hL : matrix_submodule_retraction L) (hw : matrix_submodule_retraction w) : matrix_submodule_retraction (L * w) := by
  let f : witt_vector_over_Zp p →+* probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l =>
      ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f,
        ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end inclusion_matrix_embedding

open inclusion_matrix_embedding in
theorem special_linear_approximation_implies_base_hypothesis : inclusion_matrix_embedding := by
  intro lattice_relation_polynomial_family p _ _ W n ζ ξ κ _ _ _ rule sieve_swap_invariance A σ I τ _ _ _ _ _ _ Z w L a morphism_evaluation_at_points hw hL
  classical
  obtain ⟨i, g, det_bound_divisibility, hg⟩ := lattice_relation_polynomial_family p A σ w hw
  obtain ⟨V, h_proper_analytic, -, -⟩ := rule.exists_independent_single_family (B := Unit) Z Z morphism_evaluation_at_points morphism_evaluation_at_points
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (witt_vector_over_Zp p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (witt_vector_over_Zp p) := (inclusion_matrix_inclusion_matrix_embedding i).map (Int.cast : ℤ → witt_vector_over_Zp p)
  let Q : Matrix A (A ⊕ Unit) (witt_vector_over_Zp p) :=
      (inclusion_matrix_inclusion_matrix_embedding (Function.Embedding.refl A)).map (Int.cast : ℤ → witt_vector_over_Zp p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, det_bound_divisibility]
  have h_deg_le : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, matrix_mul_embedding_col_inl_eq]
      simp [g', e, P, Matrix.mul_apply, inclusion_matrix_inclusion_matrix_embedding, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, inclusion_matrix_inclusion_matrix_embedding, (hg α).1]
  obtain ⟨-, alg_hom_result⟩ := sieve_swap_invariance g' hdet'
  obtain ⟨E, hE, box_extension_bound⟩ := alg_hom_result (Sum.elim Z V) (fun j => L j * P) a h_proper_analytic fun j =>
      mul_embedding_preserves_property i (hL j)
  have hsub : uniform_random_variable fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (surj_hom_preserves_independence (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := box_extension_bound ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have h_k_exists : (fun α ω => ∑ β, ((inclusion_matrix_inclusion_matrix_embedding i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α =>
      E (Sum.inl (i α)) := by
    funext α ω
    exact sum_embedding_coeff_recovers_value i (fun β => E β ω) α
  have h_inclusion_matrix : (fun ω α => ∑ β, ((inclusion_matrix_inclusion_matrix_embedding i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α =>
      E (Sum.inl (i α)) ω := by
    funext ω α
    exact sum_embedding_coeff_recovers_value i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((inclusion_matrix_inclusion_matrix_embedding (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact sum_embedding_coeff_recovers_value (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have sum_coeff : (fun ω l => ∑ β, ((inclusion_matrix_inclusion_matrix_embedding (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact sum_embedding_coeff_recovers_value (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (inclusion_matrix_inclusion_matrix_embedding i) (L j) (a j) hE (by rw [h_inclusion_matrix]; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (inclusion_matrix_inclusion_matrix_embedding (Function.Embedding.refl A)) (L j * w) (a j) h_proper_analytic
    (by rw [sum_coeff]; exact morphism_evaluation_at_points) (invertible_matrix_preserves_property_v2 (hL j) hw)
  rw [h_k_exists] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← h_deg_le, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

def row_update_property : Prop := p_adic_separation_and_convergence → left_inverse_property → teichmuller_diagonal_matrix →
    xi_predicate_quantifier fun {p} _ _ _ {n} ζ ξ _ =>
  approximation_existence_algebraic_number_theory_minkowski ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a
      (α γ : σ) (i : ℕ)
    (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), α ≠ γ → uniform_random_variable (fun ω α => E α ω) →
        (∀ m, tag_of (fun j => a (α, j)) (m + i) ≤ tag_of (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (witt_vector_over_Zp p)).updateRow α
      (Pi.single α (1 : witt_vector_over_Zp p) + ((p : witt_vector_over_Zp p) ^ i * WittVector.teichmuller p t) •
          (Pi.single γ (1 : witt_vector_over_Zp p) : σ → witt_vector_over_Zp p)))
      a = ζ E a

def good_matrix_transvection_decomposition : Prop := p_adic_separation_and_convergence → witt_vector_congruence_property → valuation_eq_restriction_det → analytic_bounds_and_unit_det → left_inverse_property → teichmuller_diagonal_matrix →
    row_update_property →
  xi_predicate_quantifier fun {p} _ _ _ {n} ζ ξ _ => approximation_existence_algebraic_number_theory_minkowski ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a (u : σ → witt_vector_over_Zp p),
    uniform_random_variable (fun ω α => E α ω) → (∀ α, (p : witt_vector_over_Zp p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open bounded_height_framework.algebraic_number_theory_minkowski

theorem row_and_diag_combine_implies_witt_vector_property (h_witt_congruence : witt_vector_congruence_property) (gram : analytic_bounds_and_unit_det) (sub : valuation_eq_restriction_det) (h_unit_det_eq : left_inverse_property)
    (norm_bound_teichmuller : teichmuller_diagonal_matrix) (h_witt_vector_4 : row_update_property) (one : good_matrix_transvection_decomposition) :
        witt_vector_diagonal_congruent_one :=
  fun lim => one lim h_witt_congruence sub gram h_unit_det_eq norm_bound_teichmuller h_witt_vector_4

theorem full_matrix_property_implies_congruence (h_witt_congruence : witt_vector_congruence_property) (gram : analytic_bounds_and_unit_det) (sub : valuation_eq_restriction_det) (normal : measure_scalar_approximation)
    (h_unit_det_eq : left_inverse_property)
    (norm_bound_teichmuller : teichmuller_diagonal_matrix) (h_witt_vector_4 : row_update_property) (one : good_matrix_transvection_decomposition)
    (unit : teichmuller_unit_factorization)
    (elem_matrix_witt : elementary_matrix_witt) (shear_map : elementary_row_addition) : xi_property_implies :=
  witt_gram_schmidt_main h_witt_congruence gram sub normal h_unit_det_eq norm_bound_teichmuller
    (row_and_diag_combine_implies_witt_vector_property h_witt_congruence gram sub h_unit_det_eq norm_bound_teichmuller h_witt_vector_4 one) unit elem_matrix_witt shear_map

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

private theorem limit_separation (lim : p_adic_separation_and_convergence) {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}
    {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, witt_congruence_pair x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => witt_congruence_pair.Le_refl x (by simp)⟩
      ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem distance_scaling_invariance {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {x y : M.F} {c : ℝ}
    (t : ℝ≥0) (h : witt_congruence_pair x y c) : witt_congruence_pair (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]
    exact witt_congruence_pair.Le_refl _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ht, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem identity_matrix_nonvanishing {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    matrix_submodule_retraction (1 : Matrix σ σ (witt_vector_over_Zp p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (witt_vector_over_Zp p)) α l).coeff 0) = fun α =>
      Pi.basisFun (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold matrix_submodule_retraction
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem witt_vector_congruence_property_holds_unconditionally : witt_vector_congruence_property := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b morphism_evaluation_at_points hw => ?_, fun {A σ} _ _ _ Z w t a morphism_evaluation_at_points hw => ?_⟩
  · obtain ⟨E, hE, of_target⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] morphism_evaluation_at_points hw
      fun _ => identity_matrix_nonvanishing
    refine limit_separation lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := of_target ε hε
    have n0 := hN 0
    have n1 := hN 1
    have shift_two := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 shift_two
    rw [map_field_element, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation] at shift_two
    have := shift_two.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, of_target⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] morphism_evaluation_at_points hw
      fun _ => identity_matrix_nonvanishing
    refine limit_separation lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := of_target ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [map_field_element, finite_strict_complete_distance.isometry_preserves_smul_matroid_filtration_valuation] at n1
    have := n1.symm.trans (distance_scaling_invariance t n0)
    exact this.mono (by nlinarith)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

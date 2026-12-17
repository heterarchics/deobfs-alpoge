module

public import Proofs.matrix_predicate_preservation
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.independent_family_props
public import Proofs.probabilistic_independence

@[expose] public section

open scoped BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive corner_distance_structure transported_element)
open entropy_decomposition_determinant.probabilistic_independence_bounds (uniform_random_variable surjective_add_hom_is_measurable)

namespace special_linear_generates

def inclusion_matrix_inclusion_matrix_embedding {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem inclusion_matrix_row_sum {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A) (x : A ⊕ Unit → R)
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

theorem integral_mul_embedding_preserves_integrality {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (witt_vector_over_Zp p)} (hM : matrix_linear_independent M) : matrix_linear_independent (M * (inclusion_matrix_inclusion_matrix_embedding i).map (Int.cast : ℤ → witt_vector_over_Zp p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) fun β => Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (inclusion_matrix_inclusion_matrix_embedding i).map (Int.cast : ℤ → witt_vector_over_Zp p)) γ l).coeff 0) = fun γ β => (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, matrix_mul_embedding_col_inl_eq]
  rw [h]
  exact hM

theorem integral_mul_preserves_integrality {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (witt_vector_over_Zp p)} {w : Matrix σ A (witt_vector_over_Zp p)}
    (hL : matrix_linear_independent L) (hw : matrix_linear_independent w) : matrix_linear_independent (L * w) := by
  let f : witt_vector_over_Zp p →+* probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l => ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f, ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end special_linear_generates

open special_linear_generates in
theorem main_result_8 : special_linear_generates := by
  intro lattice_relation_polynomial_family p _ _ W n ζ ξ κ _ _ _ rule sieve_swap_invariance A σ I τ _ _ _ _ _ _ Z w L a one_point_weighted_sum_probabilistic_independence_bounds hw hL
  classical
  obtain ⟨i, g, det_bound_divisibility, hg⟩ := lattice_relation_polynomial_family p A σ w hw
  obtain ⟨V, h_proper_analytic_11, -, -⟩ := rule.entropy_dual_neg (B := Unit) Z Z one_point_weighted_sum_probabilistic_independence_bounds one_point_weighted_sum_probabilistic_independence_bounds
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (witt_vector_over_Zp p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (witt_vector_over_Zp p) := (inclusion_matrix_inclusion_matrix_embedding i).map (Int.cast : ℤ → witt_vector_over_Zp p)
  let Q : Matrix A (A ⊕ Unit) (witt_vector_over_Zp p) := (inclusion_matrix_inclusion_matrix_embedding (Function.Embedding.refl A)).map (Int.cast : ℤ → witt_vector_over_Zp p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, det_bound_divisibility]
  have h_deg_le : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, matrix_mul_embedding_col_inl_eq]
      simp [g', e, P, Matrix.mul_apply, inclusion_matrix_inclusion_matrix_embedding, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, inclusion_matrix_inclusion_matrix_embedding, (hg α).1]
  obtain ⟨-, alg_hom_result⟩ := sieve_swap_invariance g' hdet'
  obtain ⟨E, hE, box_extension_bound⟩ := alg_hom_result (Sum.elim Z V) (fun j => L j * P) a h_proper_analytic_11 fun j => integral_mul_embedding_preserves_integrality i (hL j)
  have hsub : uniform_random_variable fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (surjective_add_hom_is_measurable (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := box_extension_bound ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have h_k_exists_2 : (fun α ω => ∑ β, ((inclusion_matrix_inclusion_matrix_embedding i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α => E (Sum.inl (i α)) := by
    funext α ω
    exact inclusion_matrix_row_sum i (fun β => E β ω) α
  have h_inclusion_matrix : (fun ω α => ∑ β, ((inclusion_matrix_inclusion_matrix_embedding i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α => E (Sum.inl (i α)) ω := by
    funext ω α
    exact inclusion_matrix_row_sum i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((inclusion_matrix_inclusion_matrix_embedding (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact inclusion_matrix_row_sum (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have sum_coeff : (fun ω l => ∑ β, ((inclusion_matrix_inclusion_matrix_embedding (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact inclusion_matrix_row_sum (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (inclusion_matrix_inclusion_matrix_embedding i) (L j) (a j) hE (by rw [h_inclusion_matrix]; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (inclusion_matrix_inclusion_matrix_embedding (Function.Embedding.refl A)) (L j * w) (a j) h_proper_analytic_11
    (by rw [sum_coeff]; exact one_point_weighted_sum_probabilistic_independence_bounds) (integral_mul_preserves_integrality (hL j) hw)
  rw [h_k_exists_2] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← h_deg_le, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties

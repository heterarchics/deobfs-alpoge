module

public import Proofs.witt_vector_teichmuller_axioms
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.independent_family_props
public import Proofs.probabilistic_independence

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive corner_distance_structure transported_element)

namespace valuation_eq_restriction_det

variable {p : ℕ} [Fact p.Prime]

theorem ultrametric_separation {L : Type*} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ ε > 0, corner_distance_structure x y ε) : x = y := by
  have le : ∀ {x y : step_function_structure_entropy_decomposition_determinant L}, (∀ ε > 0, corner_distance_structure x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem restriction_preserves_property {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q] {E : σ → product_finite_type → ZMod q}
    (hE : uniform_random_variable fun ω α => E α ω) (i : τ ↪ σ) : uniform_random_variable fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (probabilistic_independence_bounds.surjective_add_hom_is_measurable f hf)

theorem identity_matrix_has_unit_determinant {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ) (M : Matrix τ σ (witt_vector_over_Zp p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : matrix_linear_independent M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold matrix_linear_independent
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end valuation_eq_restriction_det

open valuation_eq_restriction_det in
theorem valuation_subring_transfer_conditions : valuation_eq_restriction_det := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a one_point_weighted_sum_probabilistic_independence_bounds hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let param_power : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (witt_vector_over_Zp p) := fun b => match b with
    | false => (1 : Matrix σ σ (witt_vector_over_Zp p))
    | true => S.map (Int.cast : ℤ → witt_vector_over_Zp p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have partial_update_def_adjugate_partial_update : matrix_linear_independent (S.map (Int.cast : ℤ → witt_vector_over_Zp p)) := identity_matrix_has_unit_determinant i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have one_is_bounded_ratio : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], matrix_linear_independent (1 : Matrix ρ ρ (witt_vector_over_Zp p)) := fun {ρ} _ _ =>
    identity_matrix_has_unit_determinant (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, Z_satisfies_relation⟩ := tr Z w L b one_point_weighted_sum_probabilistic_independence_bounds hw fun b => by cases b; exacts [one_is_bounded_ratio, partial_update_def_adjugate_partial_update]
  have h_eisenstein_data : uniform_random_variable fun ω k => E (i k) ω := restriction_preserves_property hE i
  have flat_case_split : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : uniform_random_variable fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert h_eisenstein_data using 3 with ω k
    exact congrFun (congrFun flat_case_split k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (witt_vector_over_Zp p)) a' hE hU one_is_bounded_ratio
  rw [flat_case_split, rule.base _ a' h_eisenstein_data, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have h_fourth_4 : S.map (Int.cast : ℤ → witt_vector_over_Zp p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine ultrametric_separation fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := Z_satisfies_relation (ε / 2) (half_pos hε)
  have h0 : corner_distance_structure (transported_element hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : corner_distance_structure (transported_element hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → witt_vector_over_Zp p)) a' := sub.trans pulled
    rw [e, ← h_fourth_4]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties

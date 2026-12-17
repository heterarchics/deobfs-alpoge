module
public import Proofs.swap_weight_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_twisted_module_good_reduction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem heq_eq_of_eq_dim {q q' : ℕ} (h : q = q') {A : saturation_set → uniform_ball w.D q} {B : saturation_set → uniform_ball w.D q'} (hAB : HEq A B) :
    w.twisted_module_map 1 A = w.twisted_module_map 1 B := by
  subst h
  rw [eq_of_heq hAB]

open additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction in
theorem field_main {ν : Type} [Fintype ν] [DecidableEq ν] {c₂ : ℕ} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.bounded_family_condition algebraic_closure_Q_in_C a)
    {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} (hX : proper_analytic_action_data fun o γ => X γ o) {x y : ν} {hxy : x ≠ y} {τ : L ≃ₐ[ℚ] L}
    {matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ} {signed_divisors : structured_data w sc g c (composite_structure x y) Unit (dependent_type_on_complement w algebraic_closure_Q_in_C x y) (uniform_ball w.D (algebraic_closure_Q_in_C y)) (algebraic_closure_Q_in_C x) (lifted_weight_fn algebraic_closure_Q_in_C x y)}
    (h_weighted_bound_5 : decomposition_data_prop x y hxy X a τ matrix_entrywise_analytic_analytic_matrix_implicit_function signed_divisors) {h_sigma_map_2 : ν → ℕ} [∀ γ, NeZero (h_sigma_map_2 γ)] (hK' : K.bounded_family_condition h_sigma_map_2 a)
    (hQ : ∀ γ, γ ≠ x → h_sigma_map_2 γ = algebraic_closure_Q_in_C γ) {o : ℝ} (Λ' : w.compatible_family_truncated_gauge_approximation sc ν h_sigma_map_2 a o) (X' : ∀ γ, saturation_set → uniform_ball w.D (h_sigma_map_2 γ))
    (hX' : ∀ γ, proper_analytic_action_data (X' γ)) (h_idempotent_eq : ∀ γ, γ ≠ x → HEq (X' γ) (X γ)) :
    w.good_reduction_element sc signed_divisors.a (fun α => α.elim (w.twisted_module_map 1 (X' x)) fun γ => w.twisted_module_map 1 (signed_divisors.U γ)) (Λ'.scaled_y0 X') := by
  have hω : w.monotone_predicate_le sc.ω := K.jacobian_u_bound_exp.2.2.1.2.1
  have h := main_construction_data_additive_combinatorics_sieve.good_reduction_element.indep_family_reindex w hω (decode_node x y hxy).symm (fun i => (hK'.1 i).1) (Λ'.combine_satisfies_property hX')
  obtain ⟨-, -, -, -, -, hUy, h_open_immersion, ha⟩ := h_weighted_bound_5
  have ha' : signed_divisors.a = fun i => a ((decode_node x y hxy).symm.symm i.1, i.2) := funext ha
  have hV : (fun α : Option (composite_structure x y ⊕ Unit) => α.elim (w.twisted_module_map 1 (X' x)) fun γ => w.twisted_module_map 1 (signed_divisors.U γ)) =
      fun β => w.twisted_module_map 1 (X' ((decode_node x y hxy).symm.symm β)) := by
    funext β
    rcases β with _ | (γ | ⟨⟩)
    · rfl
    · show w.twisted_module_map 1 (signed_divisors.U (.inl γ)) = w.twisted_module_map 1 (X' γ.1)
      rw [h_open_immersion]
      exact (heq_eq_of_eq_dim (hQ γ.1 γ.2.1) (h_idempotent_eq γ.1 γ.2.1)).symm
    · show w.twisted_module_map 1 (signed_divisors.U (.inr ())) = w.twisted_module_map 1 (X' y)
      rw [hUy]
      exact (heq_eq_of_eq_dim (hQ y hxy.symm) (h_idempotent_eq y hxy.symm)).symm
  rw [ha', hV]
  exact h

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_twisted_module_good_reduction

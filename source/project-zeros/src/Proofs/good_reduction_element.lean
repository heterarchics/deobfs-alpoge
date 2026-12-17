module
public import Proofs.weight_swap_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_twisted_module_good_reduction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem heq_eq_of_eq_dim {q q' : ℕ} (h : q = q') {A : product_finite_type → vec_mod_q w.D q} {B : product_finite_type → vec_mod_q w.D q'} (hAB : HEq A B) :
    w.twisted_module_map 1 A = w.twisted_module_map 1 B := by
  subst h
  rw [eq_of_heq hAB]

open additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction in
theorem field_main {ν : Type} [Fintype ν] [DecidableEq ν] {c₂ : ℕ} {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)]
    (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.bounded_family_condition reindexed_Q a)
    {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} (hX : uniform_random_variable fun o γ => X γ o) {x y : ν} {hxy : x ≠ y} {τ : L ≃ₐ[ℚ] L}
    {scaled_power_matrix : ℝ} {theta_automorphic_forms : structured_data w sc g c (ne_pair_subtype x y) Unit (dependent_type_on_complement w reindexed_Q x y) (vec_mod_q w.D (reindexed_Q y)) (reindexed_Q x) (lifted_weight_fn reindexed_Q x y)}
    (h_weighted_bound_4 : decomposition_data_prop x y hxy X a τ scaled_power_matrix theta_automorphic_forms) {h_sigma_map_3 : ν → ℕ} [∀ γ, NeZero (h_sigma_map_3 γ)] (hK' : K.bounded_family_condition h_sigma_map_3 a)
    (hQ : ∀ γ, γ ≠ x → h_sigma_map_3 γ = reindexed_Q γ) {o : ℝ} (Λ' : w.approximation_data_field_sieve_construction sc ν h_sigma_map_3 a o) (X' : ∀ γ, product_finite_type → vec_mod_q w.D (h_sigma_map_3 γ))
    (hX' : ∀ γ, uniform_random_variable (X' γ)) (h_idempotent_eq : ∀ γ, γ ≠ x → HEq (X' γ) (X γ)) :
    w.good_reduction_element sc theta_automorphic_forms.a (fun α => α.elim (w.twisted_module_map 1 (X' x)) fun γ => w.twisted_module_map 1 (theta_automorphic_forms.U γ)) (Λ'.def_height_bounds_and_constructions_3 X') := by
  have hω : w.tendsto_to_zero_transverse_tendsto sc.ω := K.beta_T_bounds.2.2.1.2.1
  have h := main_construction_data_additive_combinatorics_sieve.good_reduction_element.equiv_reindex w hω (decode_node x y hxy).symm (fun i => (hK'.1 i).1) (Λ'.combine_satisfies_property hX')
  obtain ⟨-, -, -, -, -, hUy, h_open_immersion, ha⟩ := h_weighted_bound_4
  have ha' : theta_automorphic_forms.a = fun i => a ((decode_node x y hxy).symm.symm i.1, i.2) := funext ha
  have hV : (fun α : Option (ne_pair_subtype x y ⊕ Unit) => α.elim (w.twisted_module_map 1 (X' x)) fun γ => w.twisted_module_map 1 (theta_automorphic_forms.U γ)) =
      fun β => w.twisted_module_map 1 (X' ((decode_node x y hxy).symm.symm β)) := by
    funext β
    rcases β with _ | (γ | ⟨⟩)
    · rfl
    · show w.twisted_module_map 1 (theta_automorphic_forms.U (.inl γ)) = w.twisted_module_map 1 (X' γ.1)
      rw [h_open_immersion]
      exact (heq_eq_of_eq_dim (hQ γ.1 γ.2.1) (h_idempotent_eq γ.1 γ.2.1)).symm
    · show w.twisted_module_map 1 (theta_automorphic_forms.U (.inr ())) = w.twisted_module_map 1 (X' y)
      rw [hUy]
      exact (heq_eq_of_eq_dim (hQ y hxy.symm) (h_idempotent_eq y hxy.symm)).symm
  rw [ha', hV]
  exact h

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_twisted_module_good_reduction

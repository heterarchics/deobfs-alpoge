module
public import Proofs.shear_matrix_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.matrix_word_data.binary_operation_le

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem indep_group_action {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : product_finite_type → Γ}
    {X : product_finite_type → Δ} (h : uniform_random_variable fun o => (A o, X o)) : uniform_random_variable fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact uniform_random_variable.comp h (equiv_is_valid (Equiv.ofBijective _ hg))

private theorem binary_operation_exchange_law {A : product_finite_type → Γ} {X : product_finite_type → Δ} (h : uniform_random_variable fun o => (A o, X o)) (ξ index_map_x : approximation_data_field_sieve_construction w Γ)
    (y y' : approximation_data_field_sieve_construction w Δ) :
    (ξ.Y A ⊞₂ index_map_x.Y A) ⊞₂ (y.Y X ⊞₂ y'.Y X) = (ξ.Y A ⊞₂ y.Y X) ⊞₂ (index_map_x.Y A ⊞₂ y'.Y X) := by
  obtain ⟨hA, hX, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  have hm : (ξ.Y A ⊞₂ index_map_x.Y A).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ξ.mean A hA, index_map_x.mean A hA, add_zero]
  exact ((pythagorean_indep_families (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hi (zero_norm_implies_special_property (ξ.mean A hA)) (zero_norm_implies_special_property (index_map_x.mean A hA))
    (zero_norm_implies_special_property hm) (ξ.fix A hA) (index_map_x.fix A hA) (y.fix X hX) (y'.fix X hX)).2.2).symm

private theorem binary_operation_associativity_law {A : product_finite_type → Γ} {X : product_finite_type → Δ} (h : uniform_random_variable fun o => (A o, X o)) (ξ : approximation_data_field_sieve_construction w Γ)
    (y p : approximation_data_field_sieve_construction w Δ) : ξ.Y A ⊞₂ (y.Y X ⊞₂ p.Y X) = (ξ.Y A ⊞₂ y.Y X) ⊞₂ p.Y X := by
  obtain ⟨hA, hX, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  exact (dist_add_indep_eq (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hi (zero_norm_implies_special_property (ξ.mean A hA)) (ξ.fix A hA) (y.fix X hX)
    (p.fix X hX)).2

theorem le_additivity {act : Γ → Δ → Γ} {ξ index_map_x : approximation_data_field_sieve_construction w Γ} {y y' : approximation_data_field_sieve_construction w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act index_map_x y' δ') : Le act (add ξ index_map_x) (add y y') (δ + δ') := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  have term_xkzjdq := indep_group_action h.1 h_mul_le_16
  show dist ((ξ.Y A ⊞₂ index_map_x.Y A) ⊞₂ (y.Y X ⊞₂ y'.Y X))
    ((ξ.Y (fun o => act (A o) (X o)) ⊞₂ index_map_x.Y (fun o => act (A o) (X o))) ⊞₂ (y.Y X ⊞₂ y'.Y X)) ≤ δ + δ'
  rw [binary_operation_exchange_law h_mul_le_16, binary_operation_exchange_law term_xkzjdq]
  exact (op_lipschitz _ _ _ _).trans (add_le_add (h.2 A X h_mul_le_16) (h'.2 A X h_mul_le_16))

theorem le_monotone_under_add_right {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (p : approximation_data_field_sieve_construction w Δ) : Le act ξ (add y p) δ := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  have term_xkzjdq := indep_group_action h.1 h_mul_le_16
  show dist (ξ.Y A ⊞₂ (y.Y X ⊞₂ p.Y X)) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ (y.Y X ⊞₂ p.Y X)) ≤ δ
  rw [binary_operation_associativity_law h_mul_le_16, binary_operation_associativity_law term_xkzjdq]
  have h1 := op_lipschitz (ξ.Y A ⊞₂ y.Y X) (p.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) (p.Y X)
  rw [dist_self, add_zero] at h1
  exact h1.trans (h.2 A X h_mul_le_16)

end spectral_character_approximation.matrix_word_data.binary_operation_le

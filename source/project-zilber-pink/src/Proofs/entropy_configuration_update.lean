module
public import Proofs.swap_decomposition_weight_lift

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction.entropy_swap_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]

variable {c₂ cF : ℕ} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type} [Fintype κ] [DecidableEq κ]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ}
  {signed_divisors : structured_data w sc g c (composite_structure x y) Unit (dependent_type_on_complement w algebraic_closure_Q_in_C x y) (uniform_ball w.D (algebraic_closure_Q_in_C y)) (algebraic_closure_Q_in_C x) (lifted_weight_fn algebraic_closure_Q_in_C x y)}

variable {lo hi : ℝ}

variable {lo hi : ℝ}

theorem swap_update_preserves_property (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (hK : K.bounded_family_condition algebraic_closure_Q_in_C a) (hX : proper_analytic_action_data fun o γ => X γ o)
    (h_weighted_bound_5 : decomposition_data_prop x y hxy X a τ matrix_entrywise_analytic_analytic_matrix_implicit_function signed_divisors) {o : ℝ} (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a o) (X' : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C x)) (hX' : proper_analytic_action_data X') :
    w.good_reduction_element sc signed_divisors.a (fun α => α.elim (w.twisted_module_map 1 X') fun γ => w.twisted_module_map 1 (signed_divisors.U γ))
      (Λ.scaled_y0 (Function.update X x X')) := by
  have hω : w.monotone_predicate_le sc.ω := K.jacobian_u_bound_exp.2.2.1.omega_is_valid
  obtain ⟨-, -, -, -, -, u_r_nonneg, h_measure_bound_5, h_pair_7⟩ := h_weighted_bound_5
  have hXm : ∀ γ, proper_analytic_action_data (X γ) := (indep_pi_iff.mp hX).1
  have hU : ∀ γ, proper_analytic_action_data (Function.update X x X' γ) := by
    intro γ
    by_cases h : γ = x
    · subst h; simpa using hX'
    · rw [Function.update_of_ne h]; exact hXm γ
  have h2 := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.good_reduction_element.indep_family_reindex w hω (decode_node x y hxy).symm (fun i => (hK.1 i).1)
    (Λ.combine_satisfies_property hU)
  simp only [Equiv.symm_symm] at h2
  have ha : signed_divisors.a = fun i => a (decode_node x y hxy i.1, i.2) := funext h_pair_7
  have hV : (fun α : Option (composite_structure x y ⊕ Unit) => α.elim (w.twisted_module_map 1 X') fun γ => w.twisted_module_map 1 (signed_divisors.U γ)) =
      fun β => w.twisted_module_map 1 (Function.update X x X' (decode_node x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [decode_node]
    · simp [decode_node, h_measure_bound_5, Function.update_of_ne γ.2.1]
    · cases u; simp [decode_node, u_r_nonneg, Function.update_of_ne hxy.symm]
  rw [ha, hV]
  exact h2

open scoped Classical in
theorem entropy_bound_under_configuration_swap (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (hK : K.bounded_family_condition algebraic_closure_Q_in_C a) (hX : proper_analytic_action_data fun o γ => X γ o)
    (h_weighted_bound_5 : decomposition_data_prop x y hxy X a τ matrix_entrywise_analytic_analytic_matrix_implicit_function signed_divisors) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a' o') :
    w.good_reduction_element sc (signed_divisors.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) signed_divisors.V (Λ'.scaled_y0 X) := by
  have hω : w.monotone_predicate_le sc.ω := K.jacobian_u_bound_exp.2.2.1.omega_is_valid
  obtain ⟨-, -, h_dvd_div, -, -, u_r_nonneg, h_measure_bound_5, h_pair_7⟩ := h_weighted_bound_5
  have hXm : ∀ γ, proper_analytic_action_data (X γ) := (indep_pi_iff.mp hX).1
  have hs : ∀ i, decreasing_truncated_sequence_prop sc.n (a' i) := by
    subst ha'; intro i; exact (hK.1 _).1
  have h2 := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.good_reduction_element.indep_family_reindex w hω (decode_node x y hxy).symm hs (Λ'.combine_satisfies_property hXm)
  simp only [Equiv.symm_symm] at h2
  have hV : signed_divisors.V = fun β => w.twisted_module_map 1 (X (decode_node x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [structured_data.V, decode_node, h_dvd_div]
    · simp [structured_data.V, decode_node, h_measure_bound_5]
    · cases u; simp [structured_data.V, decode_node, u_r_nonneg]
  have hinj : Function.Injective
      (fun j : Option (composite_structure x y ⊕ Unit) × (L ≃ₐ[ℚ] L) => (decode_node x y hxy j.1, j.2)) := by
    rintro ⟨j₁, j₂⟩ ⟨k₁, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((decode_node x y hxy).injective h.1) h.2
  have ha : signed_divisors.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ) = fun i => a' (decode_node x y hxy i.1, i.2) := by
    subst ha'
    funext i
    have theta_series_eq := hinj.map_swap (none, τ) (some (.inr ()), τ) i
    simp only at theta_series_eq
    simp only [Function.comp_apply, h_pair_7]
    rw [theta_series_eq]
    rfl
  rw [ha, hV]
  exact h2

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction.entropy_swap_bounds

module
public import Proofs.swap_decomposition_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction.entropy_swap_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)]

variable {c₂ cF : ℕ} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type} [Fintype κ] [DecidableEq κ]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {scaled_power_matrix : ℝ}
  {theta_automorphic_forms : structured_data w sc g c (ne_pair_subtype x y) Unit (dependent_type_on_complement w reindexed_Q x y) (vec_mod_q w.D (reindexed_Q y)) (reindexed_Q x) (lifted_weight_fn reindexed_Q x y)}

variable {lo hi : ℝ}

variable {lo hi : ℝ}

theorem swap_update_preserves_property (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (hK : K.bounded_family_condition reindexed_Q a) (hX : uniform_random_variable fun o γ => X γ o)
    (h_weighted_bound_4 : decomposition_data_prop x y hxy X a τ scaled_power_matrix theta_automorphic_forms) {o : ℝ} (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a o) (X' : product_finite_type → vec_mod_q w.D (reindexed_Q x)) (hX' : uniform_random_variable X') :
    w.good_reduction_element sc theta_automorphic_forms.a (fun α => α.elim (w.twisted_module_map 1 X') fun γ => w.twisted_module_map 1 (theta_automorphic_forms.U γ))
      (Λ.def_height_bounds_and_constructions_3 (Function.update X x X')) := by
  have hω : w.tendsto_to_zero_transverse_tendsto sc.ω := K.beta_T_bounds.2.2.1.omega_is_valid
  obtain ⟨-, -, -, -, -, u_r_nonneg, h_measure_bound_5, h_pair_9⟩ := h_weighted_bound_4
  have hXm : ∀ γ, uniform_random_variable (X γ) := (indep_pi_iff.mp hX).1
  have hU : ∀ γ, uniform_random_variable (Function.update X x X' γ) := by
    intro γ
    by_cases h : γ = x
    · subst h; simpa using hX'
    · rw [Function.update_of_ne h]; exact hXm γ
  have h2 := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.good_reduction_element.equiv_reindex w hω (decode_node x y hxy).symm (fun i => (hK.1 i).1)
    (Λ.combine_satisfies_property hU)
  simp only [Equiv.symm_symm] at h2
  have ha : theta_automorphic_forms.a = fun i => a (decode_node x y hxy i.1, i.2) := funext h_pair_9
  have hV : (fun α : Option (ne_pair_subtype x y ⊕ Unit) => α.elim (w.twisted_module_map 1 X') fun γ => w.twisted_module_map 1 (theta_automorphic_forms.U γ)) =
      fun β => w.twisted_module_map 1 (Function.update X x X' (decode_node x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [decode_node]
    · simp [decode_node, h_measure_bound_5, Function.update_of_ne γ.2.1]
    · cases u; simp [decode_node, u_r_nonneg, Function.update_of_ne hxy.symm]
  rw [ha, hV]
  exact h2

open scoped Classical in
theorem entropy_bound_under_configuration_swap (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (hK : K.bounded_family_condition reindexed_Q a) (hX : uniform_random_variable fun o γ => X γ o)
    (h_weighted_bound_4 : decomposition_data_prop x y hxy X a τ scaled_power_matrix theta_automorphic_forms) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.approximation_data_field_sieve_construction sc ν reindexed_Q a' o') :
    w.good_reduction_element sc (theta_automorphic_forms.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) theta_automorphic_forms.V (Λ'.def_height_bounds_and_constructions_3 X) := by
  have hω : w.tendsto_to_zero_transverse_tendsto sc.ω := K.beta_T_bounds.2.2.1.omega_is_valid
  obtain ⟨-, -, h_dvd_div, -, -, u_r_nonneg, h_measure_bound_5, h_pair_9⟩ := h_weighted_bound_4
  have hXm : ∀ γ, uniform_random_variable (X γ) := (indep_pi_iff.mp hX).1
  have hs : ∀ i, decreasing_truncated_sequence_prop sc.n (a' i) := by
    subst ha'; intro i; exact (hK.1 _).1
  have h2 := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.good_reduction_element.equiv_reindex w hω (decode_node x y hxy).symm hs (Λ'.combine_satisfies_property hXm)
  simp only [Equiv.symm_symm] at h2
  have hV : theta_automorphic_forms.V = fun β => w.twisted_module_map 1 (X (decode_node x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [structured_data.V, decode_node, h_dvd_div]
    · simp [structured_data.V, decode_node, h_measure_bound_5]
    · cases u; simp [structured_data.V, decode_node, u_r_nonneg]
  have hinj : Function.Injective
      (fun j : Option (ne_pair_subtype x y ⊕ Unit) × (L ≃ₐ[ℚ] L) => (decode_node x y hxy j.1, j.2)) := by
    rintro ⟨j₁, j₂⟩ ⟨k₁, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((decode_node x y hxy).injective h.1) h.2
  have ha : theta_automorphic_forms.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ) = fun i => a' (decode_node x y hxy i.1, i.2) := by
    subst ha'
    funext i
    have theta_series_eq := hinj.map_swap (none, τ) (some (.inr ()), τ) i
    simp only at theta_series_eq
    simp only [Function.comp_apply, h_pair_9]
    rw [theta_series_eq]
    rfl
  rw [ha, hV]
  exact h2

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction.entropy_swap_bounds

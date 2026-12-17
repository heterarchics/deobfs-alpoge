module
public import Proofs.field_element_construction
public import Proofs.galois_approximation
public import Proofs.zmod_approximation_lift
public import Proofs.discriminant_embedding_bound
public import Proofs.shift_map_error_bound
public import Proofs.index_split_composition

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

def field_main_construction_recursive_approximation (lie_exp_nilpotent_decomposition : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  span_of_finset_pairwise Finset.univ fun τ' => (lie_exp_nilpotent_decomposition G.n 0 τ').Y fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.M 0) (G.lambda_at_least_100 0 o)

def field_secondary_construction (lie_exp_nilpotent_decomposition : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  span_of_finset_pairwise ((Finset.range G.n \ {0}) ×ˢ Finset.univ) fun computable_tau =>
    (lie_exp_nilpotent_decomposition (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.M computable_tau.1) (G.lambda_at_least_100 computable_tau.1 o)

theorem field_distance_bound_recursive_approximation {g : Parameters} {p₀ : place_type_measure_minkowski_constructions L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : filtration_data_field_galois_approximation g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ}
    (hF : G.parameter_constraints_modular_lift_approximations w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (quadratic_form_real_part_nonnegativity : 0 < G.n)
    (lie_exp_nilpotent_decomposition : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω τ' (G.M k) sc.n (C.S r τ').iterative_join G₀ G₀ e₀ sc.τ ε₀) :
    dist (G.family_from_modified_indexed_data w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition)
      (G.field_main_construction_recursive_approximation w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition ⊞₂ G.field_secondary_construction w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition) ≤
      20 * sc.e := by
  classical
  have hω : w.tendsto_to_zero_transverse_tendsto sc.ω := hF.beta_T_bounds.2.2.1.2.1
  have moller_column_decomposition : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_D_at_least_one
  have moller_character_formula : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by linarith
  have supported_by_k_3 : (1 : ℝ) ≤ w.supported_by_K_only := moller_column_decomposition.trans w.card_D_le_bound
  have hc : w.supported_by_K_only ≤ sc.T := by
    have eval_sum_result : w.supported_by_K_only ^ 10 ≤ sc.T := hF.beta_T_bounds.2.2.2
    have : w.supported_by_K_only ≤ w.supported_by_K_only ^ 10 := le_self_pow₀ supported_by_k_3 (by norm_num)
    linarith
  have h_extra_35 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.card_D_eq_finrank, ← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have h_growth_bound_8 : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let combined_structural_conditions_analytic_coordinate_subalgebra : ∀ k, product_finite_type → vec_mod_q w.D (G.M k) := fun k o => basis_repr_to_zmod (w.basis_poly_term 1) (G.M k) (G.lambda_at_least_100 k o)
  have h_combined_conditions : ∀ k, k ≤ G.n → uniform_random_variable (combined_structural_conditions_analytic_coordinate_subalgebra k) := fun k hk => G.m_k_valid_for_k_le_n hk
  have hε₀ : 0 ≤ ε₀ := le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P)
    ((lie_exp_nilpotent_decomposition (G.n - 0) 0 1).names (combined_structural_conditions_analytic_coordinate_subalgebra 0) (h_combined_conditions 0 (Nat.zero_le _)))
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i => (C.S (G.n - i.1) i.2).iterative_join
  let V : Fin G.n → product_finite_type → 𝓞 L := fun α => G.lambda_at_least_100 α
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun computable_tau => (if h : computable_tau.1 < G.n then ⟨computable_tau.1, h⟩ else ⟨0, quadratic_form_real_part_nonnegativity⟩, computable_tau.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω (e i).2 (G.M i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i => lie_exp_nilpotent_decomposition (G.n - ((e i).1 : ℕ)) i.1 i.2
  have ha : ∀ α, decreasing_truncated_sequence_prop sc.n (a α) := fun α => C.s_sequence_nonneg _ _
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.card_D_pos.ne')
  have h_root_card_bound := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [h_root_card_bound, h_growth_bound_8, moller_character_formula]
  have hJ2 : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L),
      (J (k, τ')).Y (combined_structural_conditions_analytic_coordinate_subalgebra k) = (lie_exp_nilpotent_decomposition (G.n - k) k τ').Y (combined_structural_conditions_analytic_coordinate_subalgebra k) := by
    intro k hk τ'
    show (lie_exp_nilpotent_decomposition (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (combined_structural_conditions_analytic_coordinate_subalgebra k) = _
    rw [he k hk τ']
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.cubic_bound_7]
  have h4 : 50 * w.supported_by_K_only * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.cubic_bound_3]
  have trace_preserves_adic_condition : w.good_reduction_element sc a V (G.family_from_modified_indexed_data w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition) := by
    let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
    have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi => Finset.mem_range.1 (Finset.mem_product.1 hi).1
    have existence_special_eigenvector : (span_of_finset_pairwise s fun i => (J i).Y (combined_structural_conditions_analytic_coordinate_subalgebra i.1)) = G.family_from_modified_indexed_data w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition := by
      refine finset_sum_congr_modular_pair_constructions fun i hi => ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (hmem _ hi) τ'
    have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ hα
      refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
      rw [he k k.2]
    have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
      rw [Finset.card_product, Finset.card_range, Finset.card_univ, h_extra_35]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hZ' : ∀ i ∈ s, uniform_random_variable (combined_structural_conditions_analytic_coordinate_subalgebra i.1) := fun i hi => h_combined_conditions i.1 (hmem i hi).le
    have hV' : ∀ i ∈ s, V (e i).1 = w.twisted_module_map 1 (combined_structural_conditions_analytic_coordinate_subalgebra i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (hmem _ hi)]
      exact (G.proj_k (hmem _ hi).le).symm
    have key := w.main_approximation_theorem_field_galois_approximation_3 (sc := sc) (q := fun i => G.M i.1) s hcard hN1 e hinj a ha0 ha J
      hω hε₀ (fun i => combined_structural_conditions_analytic_coordinate_subalgebra i.1) hZ' V hV' hF.e_positive h1 h2 hF.g0_lower_bound hF.log_ratio_bound h3 h4
    rw [existence_special_eigenvector] at key
    exact key
  have membership_transfer_between_jets : w.good_reduction_element sc a V
      (G.field_main_construction_recursive_approximation w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition ⊞₂ G.field_secondary_construction w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition) := by
    let s₂ : Finset (ℕ × (L ≃ₐ[ℚ] L)) := (Finset.range G.n \ {0}) ×ˢ Finset.univ
    have pair_in_set : ∀ i ∈ s₂, i.1 < G.n ∧ i.1 ≠ 0 := by
      intro i hi
      have h := (Finset.mem_product.1 hi).1
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at h
      exact h
    let e₁ : (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) := fun τ' => (⟨0, quadratic_form_real_part_nonnegativity⟩, τ')
    let J₁ : ∀ τ' : L ≃ₐ[ℚ] L, w.approximation_structure_field_sieve_construction sc.ω (e₁ τ').2 (G.M 0) sc.n (a (e₁ τ')) G₀ G₀ e₀ sc.τ ε₀ :=
      fun τ' => lie_exp_nilpotent_decomposition G.n 0 τ'
    have h_eq_exp : (span_of_finset_pairwise s₂ fun i => (J i).Y (combined_structural_conditions_analytic_coordinate_subalgebra i.1)) = G.field_secondary_construction w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition := by
      refine finset_sum_congr_modular_pair_constructions fun i hi => ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (pair_in_set _ hi).1 τ'
    have frame_height_bound : (span_of_finset_pairwise Finset.univ fun τ' => (J₁ τ').Y (combined_structural_conditions_analytic_coordinate_subalgebra 0)) = G.field_main_construction_recursive_approximation w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition :=
      rfl
    have he₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        e₁ i = e₁ j → i = j := by
      intro i _ j _ hij
      simp only [e₁, Prod.mk.injEq] at hij
      exact hij.2
    have he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (pair_in_set _ hi).1, he l (pair_in_set _ hj).1] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have h_neq_embed : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ s₂, e₁ i ≠ e j := by
      rintro τ' _ ⟨k, τ''⟩ hj hij
      rw [he k (pair_in_set _ hj).1] at hij
      simp only [e₁, Prod.mk.injEq, Fin.mk.injEq] at hij
      exact (pair_in_set _ hj).2 hij.1.symm
    have ha0 : ∀ α, (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), e₁ i ≠ α) → (∀ j ∈ s₂, e j ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ h₁ h₂
      by_cases hk : (k : ℕ) = 0
      · refine absurd ?_ (h₁ τ' (Finset.mem_univ _))
        simp only [e₁, Prod.mk.injEq, and_true]
        exact Fin.ext hk.symm
      · refine absurd ?_ (h₂ ((k : ℕ), τ') (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩))
        · rw [he k k.2]
        · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
          exact ⟨k.2, hk⟩
    have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card + s₂.card ≤ (G.n + 1) * Fintype.card w.D := by
      have pfaffian_as_determinant_of_submatrix : s₂.card ≤ G.n * Fintype.card w.D := by
        rw [Finset.card_product, Finset.card_univ, h_extra_35]
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
      rw [Finset.card_univ, h_extra_35]
      nlinarith
    have hV₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), V (e₁ i).1 = w.twisted_module_map 1 (combined_structural_conditions_analytic_coordinate_subalgebra 0) :=
      fun _ _ => (G.proj_k (Nat.zero_le _)).symm
    have hV₂ : ∀ i ∈ s₂, V (e i).1 = w.twisted_module_map 1 (combined_structural_conditions_analytic_coordinate_subalgebra i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (pair_in_set _ hi).1]
      exact (G.proj_k (pair_in_set _ hi).1.le).symm
    have h2' : 3600 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
      push_cast; linarith [hF.cubic_bound_5]
    have h_a4_ne_zero : (50 * w.supported_by_K_only * ((((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G := by
      push_cast; linarith [hF.h_cubic_bound_6]
    have key := additive_combinatorics_sieve.Field.field_galois_approximation.discriminant_embedding_estimates.sum_of_embeddings_estimate w (sc := sc) (q₁ := fun _ => G.M 0)
      (q₂ := fun i => G.M i.1) Finset.univ s₂ hcard hN1 e₁ e he₁ he₂ h_neq_embed a ha0 ha J₁ J hω hε₀
      (fun _ => combined_structural_conditions_analytic_coordinate_subalgebra 0) (fun _ _ => h_combined_conditions 0 (Nat.zero_le _)) (fun i => combined_structural_conditions_analytic_coordinate_subalgebra i.1)
      (fun i hi => h_combined_conditions i.1 (pair_in_set i hi).1.le) V hV₁ hV₂ hF.e_positive h1 h2' hF.g0_lower_bound hF.log_ratio_bound h3 h_a4_ne_zero
    rw [frame_height_bound, h_eq_exp] at key
    exact key
  refine additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.good_reduction_element.limit_is_lipschitz w trace_preserves_adic_condition membership_transfer_between_jets hω hc (fun α => ?_)
    (additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.encoding_existence.main_existence_of_encoding w G hF quadratic_form_real_part_nonnegativity)
  have h0 : probability_x (fun o => V α o ≠ V α o) = 0 := by
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.prob_of_false fun o h => h rfl
  rw [h0]
  linarith [sc.tau_positive_2]

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois

import Proofs.equiv_polynomial_axioms
import Proofs.measurable_composition_laws

set_option autoImplicit false

noncomputable section

open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence derivation_frame_existence.primcodable_structure derivation_frame_existence.primcodable_structure.measurability_and_transfer

namespace ideal_saturation_main_theorems.E

attribute [local irreducible] coefficient_set_matrix_factorization row_op_closed_property enriched_data.main_structure_unitary_approximation_setup herbrand_method_condition complex_interpolation_data_existence

theorem def_reindex_slice.F_b_relation (K : full_closure_structure) (ge : pointwise_method) (go : coefficient_matrix_factorization_property) (equiv_fin_to_finsupp : pointwise_linear_combination) (R : ℕ → Prop)
    (hR : ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (b : Γ.α → ℕ), prime_ideal_with_homogeneous_conditions Γ b → formula_in_context Γ fun z => R (b z)) (Q : ∀ T p : ℕ, ℕ → ℕ → (Fin T → ℂ) → (Fin p → ℂ) → Prop)
    (hQ : ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (T E b p : Γ.α → ℕ) (y : ∀ a, Fin (T a) → ℂ) (τ : ∀ a, Fin (p a) → ℂ), prime_ideal_with_homogeneous_conditions Γ T → prime_ideal_with_homogeneous_conditions Γ E → prime_ideal_with_homogeneous_conditions Γ b → prime_ideal_with_homogeneous_conditions Γ p →
      vec_2 Γ y → vec_2 Γ τ → formula_in_context Γ fun a => Q (T a) (p a) (E a) (b a) (y a) (τ a)) :
    universal_pointwise_predicate fun D k E => 0 < D.a ∧ R D.b → D.main_structure_unitary_approximation_setup k → coefficient_set_matrix_factorization (zero_adjoined_range D.y) (D.N - (D.n + 1)) D.e (matrix_determinant_polynomial_ideal_saturation_main_theorems D.G) →
      ∃ p ≤ k, ∃ τ : Fin p → ℂ, Q D.T p E k D.y τ ∧ row_op_closed_property k (matrix_determinant_polynomial_ideal_saturation_main_theorems D.G) D.y τ := by
  intro Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have h1 : formula_in_context Γ fun z => 0 < (D z).a ∧ R (D z).b := and_of_pred K (nat_val_le_is_prop K (const_nat_is_pred 1) ha) (hR Γ _ hb)
  have h2 := ge Γ D k hs hN hn hd ha hb he hT hk hG hy hg
  have h3 := go Γ D (fun z => (D z).N - ((D z).n + 1)) hs hN hn hd ha hb he hT (nat_val_sub K hN (nat_val_add K hn (const_nat_is_pred 1))) hG hy hg
  have h5 : ∀ (Θ : low_rank_decomposition_circuit_complexity_encoding_3) (σ : Θ.α → Γ.α), homogeneous_injective_system Γ Θ σ → ∀ (p : Θ.α → ℕ) (τ : ∀ c, Fin (p c) → ℂ), prime_ideal_with_homogeneous_conditions Θ p → vec_2 Θ τ → formula_in_context Θ fun c =>
      Q (D (σ c)).T (p c) (E (σ c)) (k (σ c)) (D (σ c)).y (τ c) ∧ row_op_closed_property (k (σ c)) (matrix_determinant_polynomial_ideal_saturation_main_theorems (D (σ c)).G) (D (σ c)).y (τ c) := by
    intro Θ σ m p τ hp hτ
    have m' : homogeneous_injective_system (Γ.index_reindexing_map fun z => Fin ((D z).s + 1)) (Θ.index_reindexing_map fun c => Fin ((D (σ c)).s + 1)) fun b => ⟨σ b.1, b.2⟩ :=
      ((K.mor Γ fun z => Fin ((D z).s + 1)).2.2.2.2.2 _ _ (morphism_composition_predicate_morphism_family_closure K m (left_projection_relation K Θ fun c => Fin ((D (σ c)).s + 1)))).2.1 _
        (snd_on_left_injection K Θ fun c => Fin ((D (σ c)).s + 1))
    have g1 : approximation_transfer_3 Θ fun c => (D (σ c)).G := (analytic_shift K m' hG :)
    have g2 : vec_2 Θ fun c => (D (σ c)).y := (analytic_shift_preservation K m hy :)
    have eta2_over_eta3_cubed : vec_2 Θ fun c (u : Fin (D (σ c)).N × Fin (D (σ c)).N) => (D (σ c)).g u.1 u.2 := (analytic_shift_preservation K m hg :)
    exact and_of_pred K (hQ Θ _ _ _ p _ τ (natural_transform_pullback_morphism K m hT) (natural_transform_pullback_morphism K m hE) (natural_transform_pullback_morphism K m hk) hp g2 hτ)
      (equiv_fin_to_finsupp Θ (fun c => D (σ c)) (fun c => k (σ c)) (natural_transform_pullback_morphism K m hs) (natural_transform_pullback_morphism K m hN) (natural_transform_pullback_morphism K m hn) (natural_transform_pullback_morphism K m hd) (natural_transform_pullback_morphism K m ha) (natural_transform_pullback_morphism K m hb)
        (natural_transform_pullback_morphism K m he) (natural_transform_pullback_morphism K m hT) (natural_transform_pullback_morphism K m hk) g1 g2 eta2_over_eta3_cubed p τ hp hτ)
  have h4 : formula_in_context Γ fun z => ∃ p ≤ k z, ∃ τ : Fin p → ℂ, Q (D z).T p (E z) (k z) (D z).y τ ∧ row_op_closed_property (k z) (matrix_determinant_polynomial_ideal_saturation_main_theorems (D z).G) (D z).y τ :=
    bounded_nat_quantifier_transfer K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, Q (D z).T p (E z) (k z) (D z).y τ ∧ row_op_closed_property (k z) (matrix_determinant_polynomial_ideal_saturation_main_theorems (D z).G) (D z).y τ)
      fun Δ σ m p hp => a2_2 K (filtered_measure K hp) (Φ := fun b τ => Q (D (σ b)).T (p b) (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
        row_op_closed_property (k (σ b)) (matrix_determinant_polynomial_ideal_saturation_main_theorems (D (σ b)).G) (D (σ b)).y τ) fun Θ σ' m' τ hτ =>
          h5 Θ (fun c => σ (σ' c)) (morphism_composition_predicate_morphism_family_closure K m m') (fun c => p (σ' c)) τ (natural_transform_pullback_morphism K m' hp) hτ
  exact implies_of_pred K h1 (implies_of_pred K h2 (implies_of_pred K h3 h4))

theorem main_consequence_main_implication_chain_5 : analytic_data → pointwise_method → coefficient_matrix_factorization_property → pointwise_linear_combination → universal_pointwise_predicate case_a_positive_b_zero_interpolation ∧ (pointwise_local_condition → universal_pointwise_predicate case_a_positive_b_positive_interpolation) := fun f ge go equiv_fin_to_finsupp =>
  ⟨def_reindex_slice.F_b_relation f.tofull_closure_structure ge go equiv_fin_to_finsupp (· = 0) (fun _ _ h => pred_iff_subst (nat_val_le_is_prop f.tofull_closure_structure h (const_nat_is_pred 0)) fun _ => Nat.le_zero.symm)
      (fun _ _ E k y τ => herbrand_method_condition E k y τ) fun Γ _ E b p y τ hT => f.power_series_closure_2 Γ _ (filtered_measure f.tofull_closure_structure hT) E b p y τ,
    fun t => def_reindex_slice.F_b_relation f.tofull_closure_structure ge go equiv_fin_to_finsupp (0 < ·) (fun _ _ h => nat_val_le_is_prop f.tofull_closure_structure (const_nat_is_pred 1) h)
      (fun _ _ E k y τ => complex_interpolation_data_existence E k y τ) fun Γ _ E b p y τ hT => t Γ _ (filtered_measure f.tofull_closure_structure hT) E b p y τ⟩

end ideal_saturation_main_theorems.E

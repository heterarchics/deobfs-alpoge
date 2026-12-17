import Proofs.measurable_composition_laws

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E.prime_ideal_from_open_set
open MvPolynomial arithmetical_definability arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure.measurability_and_transfer

variable (K : full_closure_structure) {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {J V : Γ.α → Type} [∀ a, has_injective_code (J a)] [∀ a, has_injective_code (V a)] {n e N : Γ.α → ℕ} {Z : Γ.α → Set ℂ} {t : Γ.α → ℂ}
include K
theorem section_map_morphism_pullback (G : ∀ a, J a → MvPolynomial (V a) ℂ) (m : homogeneous_injective_system Γ Δ σ) (h : transcendence_period_bounds (Γ.index_reindexing_map J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : flatness_data Δ j) : transcendence_period_bounds Δ fun b => G (σ b) (j b) :=
  (analytic_shift K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem nonvanishing_reindexed (G : ∀ a, J a → MvPolynomial (V a) ℂ) (m : homogeneous_injective_system Γ Δ σ) (h : transcendence_period_bounds (Γ.index_reindexing_map J) fun z => G z.1 z.2) : transcendence_period_bounds (Δ.index_reindexing_map fun b => J (σ b)) fun z => G (σ z.1) z.2 :=
  (section_map_morphism_pullback K G (morphism_composition_predicate_morphism_family_closure K m (left_projection_relation K Δ fun b => J (σ b))) h (snd_on_left_injection K Δ fun b => J (σ b)) :)
theorem bounded_predicate_induction_step (hn : prime_ideal_with_homogeneous_conditions Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ (Δ : low_rank_decomposition_circuit_complexity_encoding_3) (σ : Δ.α → Γ.α), homogeneous_injective_system Γ Δ σ → ∀ m : Δ.α → ℕ, prime_ideal_with_homogeneous_conditions Δ m → formula_in_context Δ fun b => Φ (σ b) (m b)) :
    formula_in_context Γ fun a => ∀ m ≤ n a, Φ a m :=
  pred_iff_subst (analytic_not K (bounded_nat_quantifier_transfer K hn (Φ := fun a m => ¬ Φ a m) fun Δ σ m k hk => analytic_not K (h Δ σ m k hk))) fun _ => by simp
theorem Q_a_le_J (h : prime_ideal_with_homogeneous_conditions Γ n) : prime_ideal_with_homogeneous_conditions Γ fun a => n a + 1 := (nat_val_add K h (const_nat_is_pred 1) :)
theorem trivial_membership_property (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : valuation_compatible_data Γ fun _ => {u : Unit → ℂ | u () ∈ (Set.univ : Set ℂ)} := pred_iff_subst (eq K (constant_bound_in_T K _) (constant_bound_in_T K _)) fun _ => by simp
theorem membership_implies_pointwise (h : valuation_compatible_data Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (ht : bounded_degree_condition_witness_weighted_valuation Γ t) : formula_in_context Γ fun a => t a ∈ Z a :=
  (mem_2 K (unit_is_type_valued K Γ) h (x := fun a _ => t a) (prime_ideal K (left_projection_relation K Γ fun _ => Unit) ht) :)
theorem product_powers (h : valuation_compatible_data Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (he : prime_ideal_with_homogeneous_conditions Γ e) (ht : bounded_degree_condition_witness_weighted_valuation Γ t) :
    formula_in_context Γ fun a => ∃ c : Fin (e a + 1) → ℂ, (∀ k, c k ∈ Z a) ∧ t a ^ (e a + 1) = ∑ k, c k * t a ^ (k : ℕ) := by
  have e1 := Q_a_le_J K he
  refine a2_2 K (filtered_measure K e1) (Φ := fun a c => (∀ k, c k ∈ Z a) ∧ t a ^ (e a + 1) = ∑ k, c k * t a ^ (k : ℕ)) fun Δ σ m c hc => ?_
  have y := filtered_measure K (natural_transform_pullback_morphism K m e1)
  have a := forall_measurable K y (Φ := fun b k => c b k ∈ Z (σ b)) fun Θ τ m' k hk => membership_implies_pointwise K (Z := fun b => Z (σ (τ b))) (pS K (morphism_composition_predicate_morphism_family_closure K m m') h) (analytic_apply_shift K m' hc hk)
  have b := sum_is_type_fn K y (F := fun z => c z.1 z.2 * t (σ z.1) ^ (z.2 : ℕ)) (sigma_fst_U K hc (power_sum_product_bound K (prime_ideal K (morphism_composition_predicate_morphism_family_closure K m (left_projection_relation K Δ _)) ht) (vec_val_fin_to_nat_valued K (snd_on_left_injection K Δ _))))
  exact and_of_pred K a (eq K (power_sum_product_bound K (prime_ideal K m ht) (natural_transform_pullback_morphism K m e1)) b)
theorem matrix_factorization_consequence [∀ a, Fintype (J a)] (y : adic_completion_fundamentals Γ J) (hN : prime_ideal_with_homogeneous_conditions Γ N) (G : ∀ a, J a → MvPolynomial (Fin (N a)) ℂ) (hG : transcendence_period_bounds (Γ.index_reindexing_map J) fun z => G z.1 z.2) (R : Γ.α → ℂ → Prop)
    (hR : ∀ (Δ : low_rank_decomposition_circuit_complexity_encoding_3) (σ : Δ.α → Γ.α), homogeneous_injective_system Γ Δ σ → ∀ t, bounded_degree_condition_witness_weighted_valuation Δ t → formula_in_context Δ fun b => R (σ b) (t b)) : formula_in_context Γ fun a => ∃ P P' : Matrix (Fin (N a)) (Fin (N a)) ℂ, P * P' = 1 ∧
      ∀ i, (∀ j, eval (P i) (G a j) = 0) ∧ ∀ j, R a (P i j) ∧ R a (P' i j) := by
  have v := filtered_measure K hN
  refine pred_iff_subst (a2_2 K (fin_suffix K v v) (Φ := fun a p => ∃ p' : Fin (N a) × Fin (N a) → ℂ, ∀ i, (∀ j, eval (fun l => p (i, l)) (G a j) = 0) ∧
    ∀ j, (∑ l, p (i, l) * p' (l, j) = if i = j then 1 else 0) ∧ R a (p (i, j)) ∧ R a (p' (i, j))) fun Δ σ m p hp => ?_) fun a =>
      ⟨fun ⟨P, P', e, h⟩ => ⟨fun u => P u.1 u.2, fun u => P' u.1 u.2, fun i => ⟨(h i).1, fun j => ⟨congrFun (congrFun e i) j, (h i).2 j⟩⟩⟩,
        fun ⟨p, p', h⟩ => ⟨.of fun i j => p (i, j), .of fun i j => p' (i, j), Matrix.ext fun i j => ((h i).2 j).1, fun i => ⟨(h i).1, fun j => ((h i).2 j).2⟩⟩⟩
  refine a2_2 K (indexed_family_pullback_along_sigma K m (fin_suffix K v v)) (Φ := fun b p' => ∀ i, (∀ j, eval (fun l => p b (i, l)) (G (σ b) j) = 0) ∧
    ∀ j, (∑ l, p b (i, l) * p' (l, j) = if i = j then 1 else 0) ∧ R (σ b) (p b (i, j)) ∧ R (σ b) (p' (i, j))) fun Δ₁ σ₁ m₁ p' hp' => ?_
  have m1 := morphism_composition_predicate_morphism_family_closure K m m₁
  refine forall_measurable K (indexed_family_pullback_along_sigma K m1 v) (Φ := fun b i => (∀ j, eval (fun l => p (σ₁ b) (i, l)) (G (σ (σ₁ b)) j) = 0) ∧
    ∀ j, (∑ l, p (σ₁ b) (i, l) * p' b (l, j) = if i = j then 1 else 0) ∧ R (σ (σ₁ b)) (p (σ₁ b) (i, j)) ∧ R (σ (σ₁ b)) (p' b (i, j))) fun Δ₂ σ₂ m₂ i hi => ?_
  have rho_inv_mul_eq_one := morphism_composition_predicate_morphism_family_closure K m1 m₂
  have row := measurable_partial_application K (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K m₁ m₂) hp) hi
  have a := forall_measurable K (indexed_family_pullback_along_sigma K rho_inv_mul_eq_one y) (Φ := fun b j => eval (fun l => p (σ₁ (σ₂ b)) (i b, l)) (G (σ (σ₁ (σ₂ b))) j) = 0) fun h_eval_zero_11 σ₃ m₃ j hj =>
    eq K (approx_eq_base_case K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K rho_inv_mul_eq_one m₃) v) (section_map_morphism_pullback K G (morphism_composition_predicate_morphism_family_closure K rho_inv_mul_eq_one m₃) hG hj) (analytic_shift_preservation K m₃ row)) (constant_bound_in_T K _)
  refine and_of_pred K a (forall_measurable K (indexed_family_pullback_along_sigma K rho_inv_mul_eq_one v) (Φ := fun b j => (∑ l, p (σ₁ (σ₂ b)) (i b, l) * p' (σ₂ b) (l, j) = if i b = j then 1 else 0) ∧
    R (σ (σ₁ (σ₂ b))) (p (σ₁ (σ₂ b)) (i b, j)) ∧ R (σ (σ₁ (σ₂ b))) (p' (σ₂ b) (i b, j))) fun h_eval_zero_11 σ₃ m₃ j hj => ?_)
  have implication_chain_14 := morphism_composition_predicate_morphism_family_closure K rho_inv_mul_eq_one m₃
  have w := left_projection_relation K h_eval_zero_11 fun b => Fin (N (σ (σ₁ (σ₂ (σ₃ b)))))
  have b := sum_is_type_fn K (indexed_family_pullback_along_sigma K implication_chain_14 v) (F := fun z => p (σ₁ (σ₂ (σ₃ z.1))) (i (σ₃ z.1), z.2) * p' (σ₂ (σ₃ z.1)) (z.2, j z.1))
    (sigma_fst_U K (analytic_shift_preservation K m₃ row) (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K (morphism_composition_predicate_morphism_family_closure K m₂ m₃) w) hp' (vec_val_pair K (snd_on_left_injection K h_eval_zero_11 _) (value_function_pullback_along_sigma K w hj))))
  have choice_lower_bound := value_function_pullback_along_sigma K m₃ hi
  have c := (K.morphism_encodability_closure.1 h_eval_zero_11 _ _ (analytic_one K h_eval_zero_11) (constant_bound_in_T K h_eval_zero_11)).2.2.2.2.2 (fun b => i (σ₃ b) = j b) (vec_val_eq_is_prop K choice_lower_bound hj)
  exact and_of_pred K (eq K b c) (and_of_pred K (hR _ _ implication_chain_14 _ (analytic_apply_shift K m₃ row hj)) (hR _ _ implication_chain_14 _ (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K m₂ m₃) hp' (vec_val_pair K choice_lower_bound hj))))
end ideal_saturation_main_theorems.E.prime_ideal_from_open_set

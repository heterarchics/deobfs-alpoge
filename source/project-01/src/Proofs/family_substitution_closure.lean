import Proofs.equiv_polynomial_axioms
import Proofs.definable_vanishing_property
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ideal_saturation_main_theorems.E.isderm_structure_2
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms derivation_frame_existence.primcodable_structure.parametric_vanishing_property

theorem fin_cons_index_decomposition {V : Type} {c : ℕ} (f : MvPolynomial V ℂ) (G : Fin c → MvPolynomial V ℂ) (i : Fin (c + 1)) :
    C (if (i : ℕ) = 0 then 1 else 0) * f + ∑ j : Fin c, C (if (i : ℕ) = j + 1 then 1 else 0) * G j = (Fin.cons f G : Fin (c + 1) → MvPolynomial V ℂ) i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.val_inj, apply_ite C]
theorem pderiv_cons_index {V : Type} {c : ℕ} (f : MvPolynomial V ℂ) (j : V) (κ : Fin c → V) (i : Fin (c + 1)) :
    (Fin.cons (pderiv j f) fun k => pderiv (κ k) f : Fin (c + 1) → MvPolynomial V ℂ) i = pderiv ((Fin.cons j κ : Fin (c + 1) → V) i) f :=
  Fin.cases rfl (fun _ => rfl) i

variable {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {J J' V : Γ.α → Type} [∀ a, has_injective_code (J a)] [∀ a, has_injective_code (J' a)] [∀ a, has_injective_code (V a)] {G : ∀ a, J a → MvPolynomial (V a) ℂ}
  {f g : ∀ a, MvPolynomial (V a) ℂ} {n u c : Γ.α → ℕ} {F : Γ.α → ℂ}
section
variable (K : full_closure_structure)
include K
theorem family_closed_under_substitution (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i : ∀ b, J (σ b), flatness_data Δ i → transcendence_period_bounds Δ fun b => G (σ b) (i b)) : approximation_transfer_3 Γ G := h _ _ (sigma_fst_is_nat_fn K) _ (projection_preserves_finite K)
theorem step_construction (m : homogeneous_injective_system Γ Δ σ) (h : approximation_transfer_3 Γ G) {i : ∀ b, J (σ b)} (hi : flatness_data Δ i) : transcendence_period_bounds Δ fun b => G (σ b) (i b) := by
  have a := mv_polynomial_family_pullback_morphism K (index_reindexing_map K m hi) h
  exact a
theorem family_diagonal_apply (h : approximation_transfer_3 Γ G) {i : ∀ a, J a} (hi : flatness_data Γ i) : transcendence_period_bounds Γ fun a => G a (i a) := step_construction K (identity_is_finite_morphism K) h hi
theorem family_compose_substitution (m : homogeneous_injective_system Γ Δ σ) (h : approximation_transfer_3 Γ G) : approximation_transfer_3 Δ fun b => G (σ b) :=
  family_closed_under_substitution K (G := fun b => G (σ b)) fun Θ θ μ i hi => by
    have a := step_construction K (morphism_composition_predicate_morphism_family_closure K m μ) h hi
    exact a
theorem set_family_substitution (m : homogeneous_injective_system Γ Δ σ) {Z : Γ.α → Set ℂ} (h : poly_bound_inductive Γ Z) : poly_bound_inductive Δ fun b => Z (σ b) := by
  have a := succ_from_bound K m h
  exact a
theorem family_precompose (h : approximation_transfer_3 Γ G) {ι : ∀ a, Fin (c a) → J a} (hι : flatness_data Γ ι) : approximation_transfer_3 Γ fun a => G a ∘ ι a :=
  family_closed_under_substitution K (G := fun a => G a ∘ ι a) fun Δ σ μ i hi => by
    have s := reindex_preserves_finite K μ hι
    have d := definable_apply K s hi
    have a := step_construction K μ h d
    exact a
theorem index_inr_sum {v : ∀ a, J a} (h : flatness_data Γ v) : flatness_data Γ fun a => (.inr (v a) : J' a ⊕ J a) := ((K.bprime_vanishes_on_shifted_rep Γ J J' fun _ => 0).2.2.2.2.2.2.1 v h).2.2.1
theorem zero_function_is_primitive_recursive_approximation_2 : bounded_degree_condition_witness_weighted_valuation Γ fun _ => (0 : ℂ) := vanishing_property_congruence (K.morphism_encodability_closure.2.1 Γ (fun _ => 0) (commutator_N_d (0 : ℤ))) fun _ => Int.cast_zero
theorem eq_indicator_valid (h : prime_ideal_with_homogeneous_conditions Γ n) (h' : prime_ideal_with_homogeneous_conditions Γ u) : bounded_degree_condition_witness_weighted_valuation Γ fun a => if n a = u a then 1 else 0 :=
  (K.morphism_encodability_closure.1 Γ _ _ (definable_complex_one K) (zero_function_is_primitive_recursive_approximation_2 K)).2.2.2.2.2 (fun a => n a = u a) (definable_index_eq K (ι := fun _ => ℕ) h h')
theorem integer_family_sub (h : prime_ideal_with_homogeneous_conditions Γ n) (h' : prime_ideal_with_homogeneous_conditions Γ u) : prime_ideal_with_homogeneous_conditions Γ fun a => n a - u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_sub
end

variable [∀ a, Fintype (V a)] [∀ a, Fintype (J a)]
section
variable (P : equiv_ring_operations_closed) (t : adic_completion_fundamentals Γ V)
include P t
theorem fin_prefix {i : ∀ a, V a} (h : flatness_data Γ i) : transcendence_period_bounds Γ fun a => (X (i a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).1 i h
theorem mv_polynomial_C_valid (h : bounded_degree_condition_witness_weighted_valuation Γ F) : transcendence_period_bounds Γ fun a => (C (F a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).2.1 F h
theorem mv_polynomial_add_valid (h : transcendence_period_bounds Γ f) (h' : transcendence_period_bounds Γ g) : transcendence_period_bounds Γ fun a => f a + g a := ((P.1 Γ V t).2.2.1 f g h h').1
theorem mv_polynomial_mul_valid (h : transcendence_period_bounds Γ f) (h' : transcendence_period_bounds Γ g) : transcendence_period_bounds Γ fun a => f a * g a := ((P.1 Γ V t).2.2.1 f g h h').2.1
theorem mv_polynomial_sub_valid (h : transcendence_period_bounds Γ f) (h' : transcendence_period_bounds Γ g) : transcendence_period_bounds Γ fun a => f a - g a := ((P.1 Γ V t).2.2.1 f g h h').2.2.1
theorem mv_polynomial_pow_valid (h : transcendence_period_bounds Γ f) (h' : prime_ideal_with_homogeneous_conditions Γ n) : transcendence_period_bounds Γ fun a => f a ^ n a := ((P.1 Γ V t).2.2.1 f f h h).2.2.2.1 n h'
theorem det_matrix_poly_definable (hn : prime_ideal_with_homogeneous_conditions Γ n) {A : ∀ a, Fin (n a) × Fin (n a) → MvPolynomial (V a) ℂ} (h : approximation_transfer_3 Γ A) : transcendence_period_bounds Γ fun a => (Matrix.of fun i j => A a (i, j)).det :=
  (P.1 Γ V t).2.2.2.1 n A hn h
theorem sum_poly_definable (t' : adic_completion_fundamentals Γ J) (h : approximation_transfer_3 Γ G) : transcendence_period_bounds Γ fun a => ∑ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).1
theorem prod_poly_definable (t' : adic_completion_fundamentals Γ J) (h : approximation_transfer_3 Γ G) : transcendence_period_bounds Γ fun a => ∏ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).2.1
theorem sum_elim_poly_definable (t' : adic_completion_fundamentals Γ J) (h : approximation_transfer_3 Γ G) {G' : ∀ a, J' a → MvPolynomial (V a) ℂ} (h' : approximation_transfer_3 Γ G') : approximation_transfer_3 Γ fun a => Sum.elim (G a) (G' a) :=
  ((P.1 Γ V t).2.2.2.2 J G t' h).2.2.2 J' G' h'
end

variable (K : full_closure_structure) (P : equiv_ring_operations_closed)
include K P
theorem fin_cons_eval_definable (t : adic_completion_fundamentals Γ V) (hc : prime_ideal_with_homogeneous_conditions Γ c) (hf : transcendence_period_bounds Γ f) {H : ∀ a, Fin (c a) → MvPolynomial (V a) ℂ} (hH : approximation_transfer_3 Γ H) {i : ∀ a, Fin (c a + 1)} (hi : flatness_data Γ i) :
    transcendence_period_bounds Γ fun a => (Fin.cons (f a) (H a) : Fin (c a + 1) → MvPolynomial (V a) ℂ) (i a) := by
  have i₁ : prime_ideal_with_homogeneous_conditions Γ fun a => (i a).1 := (fin_val_definable_iff K (n := fun a => c a + 1)).1 hi
  have c₁ := fin_is_finite_family K hc
  have e₁ := eq_indicator_valid K i₁ (const_nat_is_pred 0)
  have a1 := mv_polynomial_mul_valid P t (mv_polynomial_C_valid P t e₁) hf
  have a2 : approximation_transfer_3 Γ fun a (j : Fin (c a)) => C (if (i a : ℕ) = j + 1 then 1 else 0) * H a j :=
    family_closed_under_substitution K (G := fun a (j : Fin (c a)) => C (if (i a : ℕ) = j + 1 then 1 else 0) * H a j) fun Δ σ μ j hj => by
      have t₂ := index_family_pullback_morphism K μ t
      have i₂ := natural_transform_pullback_morphism K μ i₁
      have j₁ : prime_ideal_with_homogeneous_conditions Δ fun b => (j b).1 := (fin_val_definable_iff K (n := fun b => c (σ b))).1 hj
      have e₂ := eq_indicator_valid K i₂ (succ_of_pred j₁)
      have h₂ := step_construction K μ hH hj
      have a := mv_polynomial_mul_valid P t₂ (mv_polynomial_C_valid P t₂ e₂) h₂
      exact a
  have a := mv_polynomial_add_valid P t a1 (sum_poly_definable P t c₁ a2)
  exact definable_mv_poly_congr a fun b => fin_cons_index_decomposition (f b) (H b) (i b)
theorem pderiv_fin_cons_definable (t : adic_completion_fundamentals Γ V) (hc : prime_ideal_with_homogeneous_conditions Γ c) (hf : transcendence_period_bounds Γ f) {j : ∀ a, V a} (hj : flatness_data Γ j) {κ : ∀ a, Fin (c a) → V a} (hκ : flatness_data Γ κ) {i : ∀ a, Fin (c a + 1)} (hi : flatness_data Γ i) :
    transcendence_period_bounds Γ fun a => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → V a) (i a)) (f a) := by
  have a1 := definable_partial_derivative K t hf hj
  have a2 : approximation_transfer_3 Γ fun a (k : Fin (c a)) => pderiv (κ a k) (f a) :=
    family_closed_under_substitution K (G := fun a (k : Fin (c a)) => pderiv (κ a k) (f a)) fun Δ σ μ k hk => by
      have t₂ := index_family_pullback_morphism K μ t
      have f₂ := mv_polynomial_family_pullback_morphism K μ hf
      have κ₂ := reindex_preserves_finite K μ hκ
      have d := definable_apply K κ₂ hk
      have a := definable_partial_derivative K t₂ f₂ d
      exact a
  have a := fin_cons_eval_definable K P t hc a1 a2 hi
  exact definable_mv_poly_congr a fun b => pderiv_cons_index (f b) (j b) (κ b) (i b)

variable {N : Γ.α → ℕ} (hN : prime_ideal_with_homogeneous_conditions Γ N) (hc : prime_ideal_with_homogeneous_conditions Γ c) {H : ∀ a, Fin (c a) → exponential_map_posdef (N a) ℂ} (hH : approximation_transfer_3 Γ H) {κ : ∀ a, Fin (c a) → Fin (N a)} (hκ : flatness_data Γ κ)
include hN hc hH hκ
theorem h_kappa_j_x_definable {j s : ∀ a, Fin (N a)} (hj : flatness_data Γ j) (hs : flatness_data Γ s) : transcendence_period_bounds Γ fun a => extended_jacobian_entry (H a) (κ a) (j a) (X (s a)) := by
  have t := fin_is_finite_family K hN
  have x := fin_prefix P t hs
  have A : approximation_transfer_3 Γ fun a (q : Fin (c a + 1) × Fin (c a + 1)) => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → Fin (N a)) q.2)
      ((Fin.cons (X (s a)) (H a) : Fin (c a + 1) → exponential_map_posdef (N a) ℂ) q.1) :=
    family_closed_under_substitution K (G := fun a (q : Fin (c a + 1) × Fin (c a + 1)) => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → Fin (N a)) q.2)
      ((Fin.cons (X (s a)) (H a) : Fin (c a + 1) → exponential_map_posdef (N a) ℂ) q.1)) fun Δ σ μ q hq => by
      have d := (pair_definable_iff K).1 hq
      have t₂ := index_family_pullback_morphism K μ t
      have c₂ := natural_transform_pullback_morphism K μ hc
      have x₂ := mv_polynomial_family_pullback_morphism K μ x
      have H₂ := family_compose_substitution K μ hH
      have j₂ := reindex_preserves_finite K μ hj
      have κ₂ := reindex_preserves_finite K μ hκ
      have b := fin_cons_eval_definable K P t₂ c₂ x₂ H₂ d.1
      have a := pderiv_fin_cons_definable K P t₂ c₂ b j₂ κ₂ d.2
      exact a
  have a := det_matrix_poly_definable P t (succ_of_pred hc) A
  exact a
theorem det_product_definable (hn : prime_ideal_with_homogeneous_conditions Γ n) (hu : prime_ideal_with_homogeneous_conditions Γ u) {ν : ∀ a, Fin (n a) → Fin (N a)} (hν : flatness_data Γ ν) {S : ∀ a, Fin (u a) → Fin (n a) → Fin (N a)} (hS : flatness_data Γ S) :
    transcendence_period_bounds Γ fun a => ∏ r, (Matrix.of fun i j => extended_jacobian_entry (H a) (κ a) (ν a i) (X (S a r j))).det := by
  have t := fin_is_finite_family K hN
  have A : approximation_transfer_3 Γ fun a (r : Fin (u a)) => (Matrix.of fun i j => extended_jacobian_entry (H a) (κ a) (ν a i) (X (S a r j))).det :=
    family_closed_under_substitution K (G := fun a (r : Fin (u a)) => (Matrix.of fun i j => extended_jacobian_entry (H a) (κ a) (ν a i) (X (S a r j))).det) fun Δ σ μ r hr => by
      have t₂ := index_family_pullback_morphism K μ t
      have n₂ := natural_transform_pullback_morphism K μ hn
      have S₂ := reindex_preserves_finite K μ hS
      have S₃ := definable_apply K S₂ hr
      have B : approximation_transfer_3 Δ fun b (q : Fin (n (σ b)) × Fin (n (σ b))) => extended_jacobian_entry (H (σ b)) (κ (σ b)) (ν (σ b) q.1) (X (S (σ b) (r b) q.2)) :=
        family_closed_under_substitution K (G := fun b (q : Fin (n (σ b)) × Fin (n (σ b))) => extended_jacobian_entry (H (σ b)) (κ (σ b)) (ν (σ b) q.1) (X (S (σ b) (r b) q.2))) fun Θ θ μ' q hq => by
          have M := morphism_composition_predicate_morphism_family_closure K μ μ'
          have d := (pair_definable_iff K).1 hq
          have N₃ := natural_transform_pullback_morphism K M hN
          have c₃ := natural_transform_pullback_morphism K M hc
          have H₃ := family_compose_substitution K M hH
          have κ₃ := reindex_preserves_finite K M hκ
          have h_qprime_prop := reindex_preserves_finite K M hν
          have S₄ := reindex_preserves_finite K μ' S₃
          have j := definable_apply K h_qprime_prop d.1
          have s := definable_apply K S₄ d.2
          have a := h_kappa_j_x_definable K P N₃ c₃ H₃ κ₃ j s
          exact a
      have a := det_matrix_poly_definable P t₂ n₂ B
      exact a
  have a := prod_poly_definable P t (fin_is_finite_family K hu) A
  exact a
theorem rel_definable (hn : prime_ideal_with_homogeneous_conditions Γ n) (hu : prime_ideal_with_homogeneous_conditions Γ u) {e : Γ.α → ℕ} (he : prime_ideal_with_homogeneous_conditions Γ e) {γ : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a)) → exponential_map_posdef (N a) ℂ} (hγ : approximation_transfer_3 Γ γ)
    {ν : ∀ a, Fin (n a + 1) → Fin (N a)} (hν : flatness_data Γ ν) {v w : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a))} (ratio_le_sum_cross : flatness_data Γ v) (hw : flatness_data Γ w) :
    transcendence_period_bounds Γ fun a => rel (e a) (fun l S => γ a (l, S)) (H a) (κ a) (ν a) (v a).1 (w a).1 (v a).2 (w a).2 := by
  have t := fin_is_finite_family K hN
  have n₁ := succ_of_pred hn
  have d := (pair_definable_iff K).1 ratio_le_sum_cross
  have d' := (pair_definable_iff K).1 hw
  have p := det_product_definable K P hN hc hH hκ n₁ hu hν d.2
  have p' := det_product_definable K P hN hc hH hκ n₁ hu hν d'.2
  have x := mv_polynomial_pow_valid P t (fin_prefix P t d.1) he
  have x' := mv_polynomial_pow_valid P t (fin_prefix P t d'.1) he
  have g₁ := family_diagonal_apply K hγ ratio_le_sum_cross
  have g₂ := family_diagonal_apply K hγ hw
  have a := mv_polynomial_sub_valid P t (mv_polynomial_mul_valid P t (mv_polynomial_mul_valid P t x' p') g₁) (mv_polynomial_mul_valid P t (mv_polynomial_mul_valid P t x p) g₂)
  exact a

end ideal_saturation_main_theorems.E.isderm_structure_2

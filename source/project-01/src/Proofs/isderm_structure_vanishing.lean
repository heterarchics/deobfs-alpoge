import Proofs.family_substitution_closure
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ideal_saturation_main_theorems.E
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms derivation_frame_existence.primcodable_structure.parametric_vanishing_property
namespace isderm_structure_2

structure isderm_structure (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (J : Γ.α → Type) [∀ a, has_injective_code (J a)] (N : Γ.α → ℕ) (G : ∀ a, J a → exponential_map_posdef (N a) ℂ) (Z : Γ.α → Set ℂ) (e : Γ.α → ℕ) : Prop where
  t : adic_completion_fundamentals Γ J
  hN : prime_ideal_with_homogeneous_conditions Γ N
  hG : approximation_transfer_3 Γ G
  morphism_evaluation_at_points : poly_bound_inductive Γ Z
  he : prime_ideal_with_homogeneous_conditions Γ e
def auxiliary_sequence_data {N c : ℕ} {J : Type} [Fintype J] (Z : Set ℂ) (e : ℕ) (G : J → exponential_map_posdef N ℂ) (l : Fin N) (h : (Fin c → J) × (Fin c → Fin N) → exponential_map_posdef N ℂ) : Prop :=
  (∀ u, closure_under_ops_analytic_closure_operations Z e (h u) ∧ ∀ j, divisibility_condition_construction_data Z e (G ∘ u.1) (h u * G j)) ∧ ∃ k ≤ e, divisibility_condition_construction_data Z e G (X l ^ k - ∑ u, h u * det_update_col_def G u.1 u.2)

variable {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ a, has_injective_code (J a)] [∀ a, Fintype (J a)] {N e c n u b e' : Γ.α → ℕ} {G : ∀ a, J a → exponential_map_posdef (N a) ℂ} {Z : Γ.α → Set ℂ}
  {f : ∀ a, exponential_map_posdef (N a) ℂ} {l : ∀ a, Fin (N a)} (K : full_closure_structure) (P : equiv_ring_operations_closed) (M : equiv_main_axioms) (D : isderm_structure Γ J N G Z e)
include K D in
theorem isderm_pullback (μ : homogeneous_injective_system Γ Δ σ) : isderm_structure Δ (fun z => J (σ z)) (fun z => N (σ z)) (fun z => G (σ z)) (fun z => Z (σ z)) fun z => e (σ z) :=
  ⟨(index_family_pullback_morphism K μ D.t :), (natural_transform_pullback_morphism K μ D.hN :), (family_compose_substitution K μ D.hG :), (set_family_substitution K μ D.morphism_evaluation_at_points :), (natural_transform_pullback_morphism K μ D.he :)⟩
include M D in
theorem isderm_implies_vanishing (hf : transcendence_period_bounds Γ f) : formula_in_context Γ fun a => divisibility_condition_construction_data (Z a) (e a) (G a) (f a) := M.2.1 Γ J D.t N G D.hN D.hG Z e f D.morphism_evaluation_at_points D.he hf
include K P M D
theorem isderm_implies (hf : transcendence_period_bounds Γ f) : formula_in_context Γ fun a => closure_under_ops_analytic_closure_operations (Z a) (e a) (f a) := ((M.1 Γ _ (fin_is_finite_family K D.hN)).2 Z f e D.morphism_evaluation_at_points hf D.he).2.1
theorem isderm_implies_homogeneity (hf : transcendence_period_bounds Γ f) (hb : prime_ideal_with_homogeneous_conditions Γ b) : formula_in_context Γ fun a => (f a).IsHomogeneous (b a) := ((M.1 Γ _ (fin_is_finite_family K D.hN)).2 Z f b D.morphism_evaluation_at_points hf hb).2.2.1
theorem isderm_power_vanishing (hl : flatness_data Γ l) {Φ : ∀ a, exponential_map_posdef (N a) ℂ → exponential_map_posdef (N a) ℂ}
    (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ q : ∀ z, exponential_map_posdef (N (σ z)) ℂ, transcendence_period_bounds Δ q → transcendence_period_bounds Δ fun z => Φ (σ z) (q z)) :
    formula_in_context Γ fun a => ∃ k ≤ e a, divisibility_condition_construction_data (Z a) (e a) (G a) (Φ a (X (l a) ^ k)) :=
  bounded_nat_existence_transfer K D.he (Φ := fun a k => divisibility_condition_construction_data (Z a) (e a) (G a) (Φ a (X (l a) ^ k))) fun Δ σ μ k hk => by
    have D' := isderm_pullback K D μ
    have t := fin_is_finite_family K D'.hN
    have l' := reindex_preserves_finite K μ hl
    have x := mv_polynomial_pow_valid P t (fin_prefix P t l') hk
    have y := h Δ σ μ _ x
    have a := isderm_implies_vanishing M D' y
    exact a
theorem isderm_condition_holds (hc : prime_ideal_with_homogeneous_conditions Γ c) (hl : flatness_data Γ l) {h : ∀ a, (Fin (c a) → J a) × (Fin (c a) → Fin (N a)) → exponential_map_posdef (N a) ℂ} (hh : approximation_transfer_3 Γ h) :
    formula_in_context Γ fun a => auxiliary_sequence_data (Z a) (e a) (G a) (l a) (h a) := by
  have t := fin_is_finite_family K D.hN
  have y := product_preserves_finite_family K (pi_fin_is_finite_family K D.t hc) (pi_fin_is_finite_family K t hc)
  have a1 : formula_in_context Γ fun a => ∀ v, closure_under_ops_analytic_closure_operations (Z a) (e a) (h a v) ∧ ∀ j, divisibility_condition_construction_data (Z a) (e a) (G a ∘ v.1) (h a v * G a j) :=
    decidable_forall_sigma K y (Φ := fun a v => closure_under_ops_analytic_closure_operations (Z a) (e a) (h a v) ∧ ∀ j, divisibility_condition_construction_data (Z a) (e a) (G a ∘ v.1) (h a v * G a j)) fun Δ σ μ v ratio_le_sum_cross => by
      have D' := isderm_pullback K D μ
      have d := (pair_definable_iff K).1 ratio_le_sum_cross
      have h₁ := step_construction K μ hh ratio_le_sum_cross
      have c₁ := natural_transform_pullback_morphism K μ hc
      have g₁ := family_precompose K D'.hG d.1
      have E : isderm_structure Δ (fun z => Fin (c (σ z))) (fun z => N (σ z)) (fun z => G (σ z) ∘ (v z).1) (fun z => Z (σ z)) fun z => e (σ z) :=
        ⟨(fin_is_finite_family K c₁ :), D'.hN, (g₁ :), D'.morphism_evaluation_at_points, D'.he⟩
      have box_power := isderm_implies K P M D' h₁
      have box_scalar_multiple : formula_in_context Δ fun z => ∀ j, divisibility_condition_construction_data (Z (σ z)) (e (σ z)) (G (σ z) ∘ (v z).1) (h (σ z) (v z) * G (σ z) j) :=
        decidable_forall_sigma K D'.t (Φ := fun z j => divisibility_condition_construction_data (Z (σ z)) (e (σ z)) (G (σ z) ∘ (v z).1) (h (σ z) (v z) * G (σ z) j)) fun Θ θ μ' j hj => by
          have E' := isderm_pullback K E μ'
          have t₂ := fin_is_finite_family K E'.hN
          have h₂ := mv_polynomial_family_pullback_morphism K μ' h₁
          have g₂ := step_construction K μ' D'.hG hj
          have m := mv_polynomial_mul_valid P t₂ h₂ g₂
          have a := isderm_implies_vanishing M E' m
          exact a
      have a := and_of_pred K box_power box_scalar_multiple
      exact a
  have sg : approximation_transfer_3 Γ fun a => extended_generator_family (c a) (G a) := (P.2 Γ J D.t N G D.hN D.hG).2 c hc
  have A : approximation_transfer_3 Γ fun a (v : (Fin (c a) → J a) × (Fin (c a) → Fin (N a))) => h a v * det_update_col_def (G a) v.1 v.2 :=
    family_closed_under_substitution K (G := fun a (v : (Fin (c a) → J a) × (Fin (c a) → Fin (N a))) => h a v * det_update_col_def (G a) v.1 v.2) fun Δ σ μ v ratio_le_sum_cross => by
      have t₂ := index_family_pullback_morphism K μ t
      have h₁ := step_construction K μ hh ratio_le_sum_cross
      have i := index_inr_sum K (J' := fun z => J (σ z)) ratio_le_sum_cross
      have s := step_construction K μ sg i
      have a := mv_polynomial_mul_valid P t₂ h₁ s
      exact a
  have s := sum_poly_definable P t y A
  have a2 := isderm_power_vanishing K P M D hl (Φ := fun a q => q - ∑ v, h a v * det_update_col_def (G a) v.1 v.2) fun Δ σ μ q hq => by
    have t₂ := index_family_pullback_morphism K μ t
    have s₂ := mv_polynomial_family_pullback_morphism K μ s
    have a := mv_polynomial_sub_valid P t₂ hq s₂
    exact a
  have a := and_of_pred K a1 a2
  exact a
theorem isderm_condition_exists (hc : prime_ideal_with_homogeneous_conditions Γ c) (hl : flatness_data Γ l) : formula_in_context Γ fun a => ∃ h : (Fin (c a) → J a) × (Fin (c a) → Fin (N a)) → exponential_map_posdef (N a) ℂ, auxiliary_sequence_data (Z a) (e a) (G a) (l a) h := by
  have y := product_preserves_finite_family K (pi_fin_is_finite_family K D.t hc) (pi_fin_is_finite_family K (fin_is_finite_family K D.hN) hc)
  have a := M.2.2 Γ _ y N e (fun a h => auxiliary_sequence_data (Z a) (e a) (G a) (l a) h) D.hN D.he fun Δ σ q μ hq => by
    have D' := isderm_pullback K D μ
    have c' := natural_transform_pullback_morphism K μ hc
    have l' := reindex_preserves_finite K μ hl
    have a := isderm_condition_holds K P M D' c' l' hq
    exact a
  exact pred_iff_subst a fun _ => exists_congr fun _ => ⟨fun h => h.2, fun h => ⟨fun v => (h.1 v).1.1, h⟩⟩

variable (hn : prime_ideal_with_homogeneous_conditions Γ n) (hu : prime_ideal_with_homogeneous_conditions Γ u) (coroot_commutes_with_other_e : prime_ideal_with_homogeneous_conditions Γ e') {γ : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a)) → exponential_map_posdef (N a) ℂ} (hγ : approximation_transfer_3 Γ γ)
include hn hu coroot_commutes_with_other_e hγ
theorem isderm_relation_vanishing (hc : prime_ideal_with_homogeneous_conditions Γ c) (hl : flatness_data Γ l) : formula_in_context Γ fun a => ∀ (ι : Fin (c a) → J a) κ ν l₁ l₂ S S', ∃ k ≤ e a,
    divisibility_condition_construction_data (Z a) (e a) (G a) (X (l a) ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ ι) κ ν l₁ l₂ S S') := by
  have t := fin_is_finite_family K D.hN
  have y₁ := product_preserves_finite_family K (pi_fin_is_finite_family K D.t hc) (pi_fin_is_finite_family K t hc)
  have y₂ := pi_fin_is_finite_family K t (succ_of_pred hn)
  have y₃ := product_preserves_finite_family K t (pi_fin_is_finite_family K y₂ hu)
  have y := product_preserves_finite_family K (product_preserves_finite_family K y₁ y₂) (product_preserves_finite_family K y₃ y₃)
  have a := decidable_forall_sigma K y (Φ := fun a q => ∃ k ≤ e a, divisibility_condition_construction_data (Z a) (e a) (G a)
      (X (l a) ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ q.1.1.1) q.1.1.2 q.1.2 q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2)) fun Δ σ μ q hq => by
    have D' := isderm_pullback K D μ
    have d := (pair_definable_iff K).1 hq
    have d₁ := (pair_definable_iff K).1 d.1
    have d₂ := (pair_definable_iff K).1 d.2
    have d₃ := (pair_definable_iff K).1 d₁.1
    have t' := index_family_pullback_morphism K μ t
    have c' := natural_transform_pullback_morphism K μ hc
    have n' := natural_transform_pullback_morphism K μ hn
    have u' := natural_transform_pullback_morphism K μ hu
    have e₁ := natural_transform_pullback_morphism K μ coroot_commutes_with_other_e
    have l' := reindex_preserves_finite K μ hl
    have γ' := family_compose_substitution K μ hγ
    have g := family_precompose K D'.hG d₃.1
    have r := rel_definable K P D'.hN c' g d₃.2 n' u' e₁ γ' d₁.2 d₂.1 d₂.2
    have a := isderm_power_vanishing K P M D' l' (Φ := fun z p => p * rel (e' (σ z)) (fun l S => γ (σ z) (l, S)) (G (σ z) ∘ (q z).1.1.1) (q z).1.1.2 (q z).1.2
      (q z).2.1.1 (q z).2.2.1 (q z).2.1.2 (q z).2.2.2) fun Θ θ μ' p hp => by
      have t₂ := index_family_pullback_morphism K μ' t'
      have r₂ := mv_polynomial_family_pullback_morphism K μ' r
      have a := mv_polynomial_mul_valid P t₂ hp r₂
      exact a
    exact a
  exact pred_iff_subst a fun _ => ⟨fun h ι κ ν l₁ l₂ S S' => h (((ι, κ), ν), (l₁, S), (l₂, S')), fun h q => h _ _ _ _ _ _ _⟩
theorem isderm_gamma_condition (hb : prime_ideal_with_homogeneous_conditions Γ b) : formula_in_context Γ fun a => gamma_degree_bound_with_ideal_conditions (Z a) (n a) (u a) (b a) (e a) (e' a) (G a) fun l S => γ a (l, S) := by
  have t := fin_is_finite_family K D.hN
  have y := product_preserves_finite_family K t (pi_fin_is_finite_family K (pi_fin_is_finite_family K t (succ_of_pred hn)) hu)
  have hc := integer_family_sub K D.hN (succ_of_pred hn)
  have hd := nat_add_definable K (nat_add_definable K coroot_commutes_with_other_e (nat_mul_definable K hu (succ_of_pred hn))) hb
  have a1 : formula_in_context Γ fun a => ∀ v, (γ a v).IsHomogeneous (e' a + u a * (n a + 1) + b a) ∧ closure_under_ops_analytic_closure_operations (Z a) (e a) (γ a v) :=
    decidable_forall_sigma K y (Φ := fun a v => (γ a v).IsHomogeneous (e' a + u a * (n a + 1) + b a) ∧ closure_under_ops_analytic_closure_operations (Z a) (e a) (γ a v)) fun Δ σ μ v ratio_le_sum_cross => by
      have D' := isderm_pullback K D μ
      have g := step_construction K μ hγ ratio_le_sum_cross
      have d := natural_transform_pullback_morphism K μ hd
      have a := and_of_pred K (isderm_implies_homogeneity K P M D' g d) (isderm_implies K P M D' g)
      exact a
  have el := sum_elim_poly_definable P t D.t D.hG hγ
  have E : isderm_structure Γ (fun a => J a ⊕ Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a))) N (fun a => Sum.elim (G a) (γ a)) Z e :=
    ⟨(sum_is_type_fn K D.t y :), D.hN, (el :), D.morphism_evaluation_at_points, D.he⟩
  have a2 := decidable_forall_sigma K t (Φ := fun a l => (∃ h : (Fin (N a - (n a + 1)) → J a) × (Fin (N a - (n a + 1)) → Fin (N a)) → exponential_map_posdef (N a) ℂ, auxiliary_sequence_data (Z a) (e a) (G a) l h) ∧
      (∃ k ≤ e a, divisibility_condition_construction_data (Z a) (e a) (Sum.elim (G a) (γ a)) (X l ^ k)) ∧ ∀ (ι : Fin (N a - (n a + 1)) → J a) κ ν l₁ l₂ S S', ∃ k ≤ e a,
        divisibility_condition_construction_data (Z a) (e a) (G a) (X l ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ ι) κ ν l₁ l₂ S S')) fun Δ σ μ l hl => by
    have D' := isderm_pullback K D μ
    have E' := isderm_pullback K E μ
    have c' := natural_transform_pullback_morphism K μ hc
    have n' := natural_transform_pullback_morphism K μ hn
    have u' := natural_transform_pullback_morphism K μ hu
    have e₁ := natural_transform_pullback_morphism K μ coroot_commutes_with_other_e
    have γ' := family_compose_substitution K μ hγ
    have box_power := isderm_condition_exists K P M D' c' hl
    have box_scalar_multiple := isderm_power_vanishing K P M E' hl (Φ := fun _ p => p) fun _ _ _ _ hp => hp
    have card_le_two_pow_threshold := isderm_relation_vanishing K P M D' n' u' e₁ γ' c' hl
    have a := and_of_pred K box_power (and_of_pred K box_scalar_multiple card_le_two_pow_threshold)
    exact a
  exact pred_iff_subst (and_of_pred K a1 a2) fun _ => and_congr Prod.forall Iff.rfl
end isderm_structure_2
open isderm_structure_2

theorem three_hypothesis_to_conclusion_in_module : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → pointwise_witness_main_property := by
  intro f M P Γ J _ _ t N G hN hG Z n u b e e' morphism_evaluation_at_points hn hu hb he coroot_commutes_with_other_e
  have K := f.tofull_closure_structure
  have D : isderm_structure Γ J N G Z e := ⟨t, hN, hG, morphism_evaluation_at_points, he⟩
  have y := product_preserves_finite_family K (fin_is_finite_family K hN) (pi_fin_is_finite_family K (pi_fin_is_finite_family K (fin_is_finite_family K hN) (succ_of_pred hn)) hu)
  have a := M.2.2 Γ _ y N e (fun a γ => gamma_degree_bound_with_ideal_conditions (Z a) (n a) (u a) (b a) (e a) (e' a) (G a) fun l S => γ (l, S)) hN he fun Δ σ q μ hq => by
    have D' := isderm_pullback K D μ
    have n' := natural_transform_pullback_morphism K μ hn
    have u' := natural_transform_pullback_morphism K μ hu
    have b' := natural_transform_pullback_morphism K μ hb
    have e₁ := natural_transform_pullback_morphism K μ coroot_commutes_with_other_e
    have a := isderm_gamma_condition K P M D' n' u' e₁ hq b'
    exact a
  exact pred_iff_subst a fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h.2⟩, fun ⟨γ, h⟩ => ⟨fun v => γ v.1 v.2, fun v => (h.1 v.1 v.2).2.1, h⟩⟩

end ideal_saturation_main_theorems.E

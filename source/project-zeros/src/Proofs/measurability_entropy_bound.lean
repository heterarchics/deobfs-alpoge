module

public import Proofs.convex_sum_pairing_bounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem measurable_pair_function_composition {α β γ : Type} {A : product_finite_type → α} {B : product_finite_type → β} {Z : product_finite_type → γ} (ha : measurable_wrt A Z)
    (hb : measurable_wrt B Z) : measurable_wrt (shifted_pair A B) Z :=
  fun ω ω' e => Prod.ext (ha ω ω' e) (hb ω ω' e)

theorem measurability_wrt_transitive {α β γ : Type} {A : product_finite_type → α} {B : product_finite_type → β} {Z : product_finite_type → γ} (h₁ : measurable_wrt A B)
    (h₂ : measurable_wrt B Z) : measurable_wrt A Z :=
  fun ω ω' e => h₁ ω ω' (h₂ ω ω' e)

theorem mutual_relation_implies_equal_entropy {α β : Type} {A : product_finite_type → α} {B : product_finite_type → β} (hA : Loc A) (hB : Loc B) (h₁ : measurable_wrt A B)
    (h₂ : measurable_wrt B A) : H A = H B :=
  le_antisymm (entropy_deterministic_map hB h₁) (entropy_deterministic_map hA h₂)

theorem relation_range_cardinality_bound {α β : Type} {A : product_finite_type → α} {Z : product_finite_type → β} (h : measurable_wrt A Z)
    [Finite (Set.range Z)] : (Set.range A).ncard ≤ (Set.range Z).ncard := by
  have e : Set.range A = Set.range (fun c : Set.range Z => A c.2.choose) := by
    ext a
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨⟨Z ω, ω, rfl⟩, h _ _ (⟨Z ω, ω, rfl⟩ : Set.range Z).2.choose_spec⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, rfl⟩
  rw [e, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Finite.card_range_le _

theorem dist_bound_via_approximate_bijections {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {q D Ω P : ℕ} [NeZero q] [NeZero D]
    {X'' : product_finite_type → ZMod q} {Y₀ : product_finite_type → ZMod D} (hU : uniform_random_variable (shifted_pair X'' Y₀)) (C : product_finite_type → ℕ) (Y' : product_finite_type → ZMod D)
    (hC : measurable_wrt C (shifted_pair X'' Y₀))
    (hY' : measurable_wrt Y' (shifted_pair (fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)) Y₀)) {τ₀ : ℝ} (hτ : τ₀ ≤ 1 / 2)
    (f : ZMod q × ℕ → ZMod P × ℕ × ZMod D) (g : ZMod P × ℕ × ZMod D → ZMod q × ℕ)
    (hf : probability_x (fun ω => f (X'' ω, C ω) ≠
      ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω, Y' ω)) ≤ τ₀)
    (hg : probability_x (fun ω => g ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω, Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀) :
    dist (kernel_quotient_path_construction W (shifted_pair X'' C))
      (kernel_quotient_path_construction W (shifted_pair (fun ω => ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω)) Y')) ≤
      2 * entropy_growth_bound τ₀ (Real.log q + Real.log D) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : product_finite_type → ZMod q, X = fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q) := ⟨_, rfl⟩
  have h_basis_repr_eq : ∀ ω, X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q) = X ω := fun ω => by rw [hX]
  simp only [h_basis_repr_eq] at hf hg ⊢
  rw [← hX] at hY'
  set V : product_finite_type → ZMod q × ZMod D := shifted_pair X'' Y₀ with hV
  have hL : Loc V := hU.1
  have h_last_mul_zero : measurable_wrt X V := fun ω ω' e => by
    simp only [hX]; simp only [hV, Prod.ext_iff] at e; rw [e.1, e.2]
  set bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo : product_finite_type → ZMod P × ℕ := fun ω => (((X ω).val : ZMod P), (X ω).val / Ω) with h_proper_analytic_38
  set Z₁ : product_finite_type → ZMod q × ℕ := shifted_pair X'' C with finite_reindex_prop
  set Z₂ : product_finite_type → (ZMod P × ℕ) × ZMod D := shifted_pair bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo Y' with h_decay
  have h_measurable_29 : measurable_wrt Z₁ V := measurable_pair_function_composition (fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.1) hC
  have measurable_wrt_bound : measurable_wrt bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo V := fun ω ω' e => by
    have h := h_last_mul_zero ω ω' e
    simp only [h_proper_analytic_38, h]
  have measurable_wrt_3 : measurable_wrt Y' V :=
    measurability_wrt_transitive hY' (measurable_pair_function_composition h_last_mul_zero fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.2)
  have h_measurable_wrt_10 : measurable_wrt Z₂ V := measurable_pair_function_composition measurable_wrt_bound measurable_wrt_3
  have hL₁ : Loc Z₁ := hL.pair_relation_base h_measurable_29
  have hL₂ : Loc Z₂ := hL.pair_relation_base h_measurable_wrt_10
  have h_loc_9 : Loc (shifted_pair Z₁ Z₂) := hL₁.shifted_pair hL₂
  have hcard : ∀ {α : Type} (A : product_finite_type → α), measurable_wrt A V → (Set.range A).ncard ≤ q * D := by
    intro α A hA
    refine (relation_range_cardinality_bound hA).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hN : (Set.range (shifted_pair Z₁ Z₂)).ncard ≤ q * D := hcard _ (measurable_pair_function_composition h_measurable_29 h_measurable_wrt_10)
  set is_algebraic_int : product_finite_type → ZMod q × ℕ := fun ω => g ((bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo ω).1, (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo ω).2, Y' ω) with h_sigma_4
  set expression_valuation_geometric_conditions_7 : product_finite_type → (ZMod P × ℕ) × ZMod D := fun ω => (((f (X'' ω, C ω)).1, (f (X'' ω, C ω)).2.1),
    (f (X'' ω, C ω)).2.2) with z_eq_eval_sum
  have h_measurable_wrt_2 : measurable_wrt is_algebraic_int Z₂ := fun ω ω' e => by
    simp only [h_decay, Prod.ext_iff] at e; simp only [h_sigma_4, h_proper_analytic_38] at e ⊢
    rw [e.1.1, e.1.2, e.2]
  have measurable_z : measurable_wrt expression_valuation_geometric_conditions_7 Z₁ := fun ω ω' e => by
    simp only [finite_reindex_prop, Prod.ext_iff] at e; simp only [z_eq_eval_sum]; rw [e.1, e.2]
  have hpg : probability_x (fun ω => shifted_pair Z₁ Z₂ ω ≠ shifted_pair is_algebraic_int Z₂ ω) ≤ τ₀ := by
    refine le_of_eq_of_le (probability_congr fun ω => ?_) hg
    simp only [finite_reindex_prop, h_decay, h_sigma_4, h_proper_analytic_38, ne_eq, Prod.ext_iff, and_true]
    exact ⟨fun h h' => h ⟨h'.1.symm, h'.2.symm⟩, fun h h' => h ⟨h'.1.symm, h'.2.symm⟩⟩
  have hpf : probability_x (fun ω => shifted_pair Z₁ Z₂ ω ≠ shifted_pair Z₁ expression_valuation_geometric_conditions_7 ω) ≤ τ₀ := by
    refine le_of_eq_of_le (probability_congr fun ω => ?_) hf
    simp only [finite_reindex_prop, h_decay, z_eq_eval_sum, h_proper_analytic_38, ne_eq, Prod.ext_iff, true_and]
    constructor
    · intro h h'; exact h ⟨⟨h'.1.symm, h'.2.1.symm⟩, h'.2.2.symm⟩
    · intro h h'; exact h ⟨h'.1.1.symm, h'.1.2.symm, h'.2.symm⟩
  have h_indicator_sum : Loc (shifted_pair is_algebraic_int Z₂) := (hL₂.pair_relation_base h_measurable_wrt_2).shifted_pair hL₂
  have spectral_diophantine_witness : Loc (shifted_pair Z₁ expression_valuation_geometric_conditions_7) := hL₁.shifted_pair (hL₁.pair_relation_base measurable_z)
  have hA := entropy_difference_bound_probabilistic_independence_bounds h_loc_9 h_indicator_sum hN
  have hB := entropy_difference_bound_probabilistic_independence_bounds h_loc_9 spectral_diophantine_witness hN
  have spec_inclusion_localization : measurable_wrt (shifted_pair is_algebraic_int Z₂) (shifted_pair Z₁ Z₂) := fun ω ω' e => by
    have e2 : Z₂ ω = Z₂ ω' := (Prod.ext_iff.1 e).2
    exact Prod.ext (h_measurable_wrt_2 ω ω' e2) e2
  have spec_inclusion_to_invertible_subalgebra : measurable_wrt (shifted_pair Z₁ expression_valuation_geometric_conditions_7) (shifted_pair Z₁ Z₂) := fun ω ω' e => by
    have e1 : Z₁ ω = Z₁ ω' := (Prod.ext_iff.1 e).1
    exact Prod.ext e1 (measurable_z ω ω' e1)
  have height_invariance : H (shifted_pair (shifted_pair Z₁ Z₂) (shifted_pair is_algebraic_int Z₂)) = H (shifted_pair Z₁ Z₂) :=
    mutual_relation_implies_equal_entropy (h_loc_9.shifted_pair h_indicator_sum) h_loc_9 (fun ω ω' e => Prod.ext e (spec_inclusion_localization ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have h_shifted_eq_2 : H (shifted_pair is_algebraic_int Z₂) = H Z₂ :=
    mutual_relation_implies_equal_entropy h_indicator_sum hL₂ (fun ω ω' e => Prod.ext (h_measurable_wrt_2 ω ω' e) e) (fun ω ω' e => (Prod.ext_iff.1 e).2)
  have h_shifted_eq : H (shifted_pair (shifted_pair Z₁ Z₂) (shifted_pair Z₁ expression_valuation_geometric_conditions_7)) = H (shifted_pair Z₁ Z₂) :=
    mutual_relation_implies_equal_entropy (h_loc_9.shifted_pair spectral_diophantine_witness) h_loc_9 (fun ω ω' e => Prod.ext e (spec_inclusion_to_invertible_subalgebra ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have h_shift_invariant : H (shifted_pair Z₁ expression_valuation_geometric_conditions_7) = H Z₁ :=
    mutual_relation_implies_equal_entropy spectral_diophantine_witness hL₁ (fun ω ω' e => Prod.ext e (measurable_z ω ω' e)) (fun ω ω' e => (Prod.ext_iff.1 e).1)
  rw [height_invariance, h_shifted_eq_2] at hA
  rw [h_shifted_eq, h_shift_invariant] at hB
  set T : ℝ := Real.log q + Real.log D with hT
  have log_bound_26 : Real.log ((q * D : ℕ) : ℝ) = T := by
    rw [hT, Nat.cast_mul, Real.log_mul (by exact_mod_cast NeZero.ne q) (by exact_mod_cast NeZero.ne D)]
  have h_log_nonneg_59 : 0 ≤ T := by rw [← log_bound_26]; exact Real.log_natCast_nonneg _
  have mono : ∀ perm_cond_apply : ℝ, perm_cond_apply = probability_x (fun ω => shifted_pair Z₁ Z₂ ω ≠ shifted_pair is_algebraic_int Z₂ ω) ∨
      perm_cond_apply = probability_x (fun ω => shifted_pair Z₁ Z₂ ω ≠ shifted_pair Z₁ expression_valuation_geometric_conditions_7 ω) → perm_cond_apply ≤ τ₀ →
      Real.binEntropy perm_cond_apply + perm_cond_apply * Real.log ((q * D : ℕ) : ℝ) ≤ Real.binEntropy τ₀ + τ₀ * T := by
    intro perm_cond_apply hpe hle
    have perm_cond_nonneg : 0 ≤ perm_cond_apply := by
      rcases hpe with rfl | rfl <;> exact nonneg_modular_update_probability _
    have g_nonzero_tau : 0 ≤ τ₀ := perm_cond_nonneg.trans hle
    have h_binomial_expansion : Real.binEntropy perm_cond_apply ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨perm_cond_nonneg, by linarith⟩ ⟨g_nonzero_tau, by linarith⟩ hle
    rw [log_bound_26]
    nlinarith
  have hA' : H (shifted_pair Z₁ Z₂) - H Z₂ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hA.trans (mono _ (Or.inl rfl) hpg)
  have hB' : H (shifted_pair Z₁ Z₂) - H Z₁ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hB.trans (mono _ (Or.inr rfl) hpf)
  calc dist (kernel_quotient_path_construction W Z₁) (kernel_quotient_path_construction W Z₂) ≤ √(H (shifted_pair Z₁ Z₂) - H Z₂) + √(H (shifted_pair Z₁ Z₂) - H Z₁) := dist_W_triangle_bound hL₁ hL₂
    _ ≤ entropy_growth_bound τ₀ T + entropy_growth_bound τ₀ T := add_le_add (Real.sqrt_le_sqrt hA') (Real.sqrt_le_sqrt hB')
    _ = 2 * entropy_growth_bound τ₀ T := by ring

end additive_combinatorics_sieve

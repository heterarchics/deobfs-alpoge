module
public import Proofs.basis_repr_zmod_quotient
public import Proofs.convex_sum_rearrangement

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem pairwise_orthogonal_implies_pair_orthogonal {α β γ : Type} {A : saturation_set → α} {B : saturation_set → β} {Z : saturation_set → γ} (ha : measurable_wrt A Z)
    (hb : measurable_wrt B Z) : measurable_wrt (pair_height_add A B) Z :=
  fun ω ω' e => Prod.ext (ha ω ω' e) (hb ω ω' e)

theorem orthogonality_transitive {α β γ : Type} {A : saturation_set → α} {B : saturation_set → β} {Z : saturation_set → γ} (h₁ : measurable_wrt A B)
    (h₂ : measurable_wrt B Z) : measurable_wrt A Z :=
  fun ω ω' e => h₁ ω ω' (h₂ ω ω' e)

theorem mutual_orthogonality_implies_same_H {α β : Type} {A : saturation_set → α} {B : saturation_set → β} (hA : Loc A) (hB : Loc B) (h₁ : measurable_wrt A B)
    (h₂ : measurable_wrt B A) : H A = H B :=
  le_antisymm (entropy_deterministic_map hB h₁) (entropy_deterministic_map hA h₂)

theorem orthogonality_range_card_bound {α β : Type} {A : saturation_set → α} {Z : saturation_set → β} (h : measurable_wrt A Z)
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

theorem approximation_distance_bound_field_valuation_galois {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (π : O) {q is_clearable_by_scaling Ω : ℕ} [NeZero q] [NeZero is_clearable_by_scaling]
    {X'' : saturation_set → uniform_ball D q} {Y₀ : saturation_set → uniform_ball D is_clearable_by_scaling} (hU : proper_analytic_action_data (pair_height_add X'' Y₀)) (C : saturation_set → ℕ) (Y' : saturation_set → uniform_ball D is_clearable_by_scaling)
    (hC : measurable_wrt C (pair_height_add X'' Y₀))
    (hY' : measurable_wrt Y' (pair_height_add (fun ω => X'' ω - basis_repr_to_zmod b q (π * inv_apply_2 b (Y₀ ω))) Y₀)) {τ₀ : ℝ} (hτ : τ₀ ≤ 1 / 2)
    (f : uniform_ball D q × ℕ → ((O ⧸ 𝔫) × (D → ℕ)) × uniform_ball D is_clearable_by_scaling) (g : ((O ⧸ 𝔫) × (D → ℕ)) × uniform_ball D is_clearable_by_scaling → uniform_ball D q × ℕ)
    (hf : probability_x (fun ω => f (X'' ω, C ω) ≠
      ((Ideal.Quotient.mk 𝔫 (inv_apply_2 b (X'' ω - basis_repr_to_zmod b q (π * inv_apply_2 b (Y₀ ω)))),
        quotient_by_omega Ω (X'' ω - basis_repr_to_zmod b q (π * inv_apply_2 b (Y₀ ω)))), Y' ω)) ≤ τ₀)
    (hg : probability_x (fun ω => g ((Ideal.Quotient.mk 𝔫 (inv_apply_2 b (X'' ω - basis_repr_to_zmod b q (π * inv_apply_2 b (Y₀ ω)))),
        quotient_by_omega Ω (X'' ω - basis_repr_to_zmod b q (π * inv_apply_2 b (Y₀ ω)))), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀) :
    dist (gamma_condition W (pair_height_add X'' C))
      (gamma_condition W (pair_height_add (fun ω => (Ideal.Quotient.mk 𝔫 (inv_apply_2 b (X'' ω - basis_repr_to_zmod b q (π * inv_apply_2 b (Y₀ ω)))),
        quotient_by_omega Ω (X'' ω - basis_repr_to_zmod b q (π * inv_apply_2 b (Y₀ ω))))) Y')) ≤
      2 * mutual_info_fano_fintype τ₀ (Fintype.card D * Real.log q + Fintype.card D * Real.log is_clearable_by_scaling) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : saturation_set → uniform_ball D q, X = fun ω => X'' ω - basis_repr_to_zmod b q (π * inv_apply_2 b (Y₀ ω)) := ⟨_, rfl⟩
  have h_basis_repr_eq : ∀ ω, X'' ω - basis_repr_to_zmod b q (π * inv_apply_2 b (Y₀ ω)) = X ω := fun ω => by rw [hX]
  simp only [h_basis_repr_eq] at hf hg ⊢
  rw [← hX] at hY'
  set V : saturation_set → uniform_ball D q × uniform_ball D is_clearable_by_scaling := pair_height_add X'' Y₀ with hV
  have hL : Loc V := hU.1
  have h_last_mul_zero : measurable_wrt X V := fun ω ω' e => by
    simp only [hX]; simp only [hV, Prod.ext_iff] at e; rw [e.1, e.2]
  set bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound : saturation_set → (O ⧸ 𝔫) × (D → ℕ) := fun ω => (Ideal.Quotient.mk 𝔫 (inv_apply_2 b (X ω)), quotient_by_omega Ω (X ω)) with h_proper_analytic_20
  set Z₁ : saturation_set → uniform_ball D q × ℕ := pair_height_add X'' C with finite_reindex_prop
  set Z₂ : saturation_set → ((O ⧸ 𝔫) × (D → ℕ)) × uniform_ball D is_clearable_by_scaling := pair_height_add bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound Y' with h_decay
  have h_measurable_19 : measurable_wrt Z₁ V :=
    pairwise_orthogonal_implies_pair_orthogonal (fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.1) hC
  have measurable_wrt_bound : measurable_wrt bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound V := fun ω ω' e => by
    have h := h_last_mul_zero ω ω' e
    simp only [h_proper_analytic_20, h]
  have measurable_wrt_3 : measurable_wrt Y' V :=
    orthogonality_transitive hY' (pairwise_orthogonal_implies_pair_orthogonal h_last_mul_zero fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.2)
  have h_measurable_wrt_6 : measurable_wrt Z₂ V := pairwise_orthogonal_implies_pair_orthogonal measurable_wrt_bound measurable_wrt_3
  have hL₁ : Loc Z₁ := hL.pair_relation_base h_measurable_19
  have hL₂ : Loc Z₂ := hL.pair_relation_base h_measurable_wrt_6
  have h_loc_3 : Loc (pair_height_add Z₁ Z₂) := hL₁.pair_height_add hL₂
  set N : ℕ := q ^ Fintype.card D * is_clearable_by_scaling ^ Fintype.card D with card_def_2
  have hcard : ∀ {α : Type} (A : saturation_set → α), measurable_wrt A V → (Set.range A).ncard ≤ N := by
    intro α A hA
    refine (orthogonality_range_card_bound hA).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_zmod,
      Nat.card_eq_fintype_card]
  have hN : (Set.range (pair_height_add Z₁ Z₂)).ncard ≤ N := hcard _ (pairwise_orthogonal_implies_pair_orthogonal h_measurable_19 h_measurable_wrt_6)
  set is_algebraic_int : saturation_set → uniform_ball D q × ℕ := fun ω => g (Z₂ ω) with h_sigma_8
  set expression_valuation_geometric_conditions_7 : saturation_set → ((O ⧸ 𝔫) × (D → ℕ)) × uniform_ball D is_clearable_by_scaling := fun ω => f (Z₁ ω) with z_eq_eval_sum
  have h_measurable_wrt_2 : measurable_wrt is_algebraic_int Z₂ := fun ω ω' e => by
    show g (Z₂ ω) = g (Z₂ ω')
    rw [e]
  have measurable_z : measurable_wrt expression_valuation_geometric_conditions_7 Z₁ := fun ω ω' e => by
    show f (Z₁ ω) = f (Z₁ ω')
    rw [e]
  have hpg : probability_x (fun ω => pair_height_add Z₁ Z₂ ω ≠ pair_height_add is_algebraic_int Z₂ ω) ≤ τ₀ := by
    refine le_of_eq_of_le (probability_congr fun ω => ?_) hg
    constructor
    · intro h h'
      exact h (show (Z₁ ω, Z₂ ω) = (is_algebraic_int ω, Z₂ ω) by rw [show is_algebraic_int ω = Z₁ ω from h'])
    · intro h h'
      exact h (Prod.ext_iff.1 h').1.symm
  have hpf : probability_x (fun ω => pair_height_add Z₁ Z₂ ω ≠ pair_height_add Z₁ expression_valuation_geometric_conditions_7 ω) ≤ τ₀ := by
    refine le_of_eq_of_le (probability_congr fun ω => ?_) hf
    constructor
    · intro h h'
      exact h (show (Z₁ ω, Z₂ ω) = (Z₁ ω, expression_valuation_geometric_conditions_7 ω) by rw [show expression_valuation_geometric_conditions_7 ω = Z₂ ω from h'])
    · intro h h'
      exact h (Prod.ext_iff.1 h').2.symm
  have h_indicator_sum : Loc (pair_height_add is_algebraic_int Z₂) := (hL₂.pair_relation_base h_measurable_wrt_2).pair_height_add hL₂
  have spectral_diophantine_witness : Loc (pair_height_add Z₁ expression_valuation_geometric_conditions_7) := hL₁.pair_height_add (hL₁.pair_relation_base measurable_z)
  have hA := entropy_difference_bound_probabilistic_independence_bounds h_loc_3 h_indicator_sum hN
  have hB := entropy_difference_bound_probabilistic_independence_bounds h_loc_3 spectral_diophantine_witness hN
  have theta_composed_with_alpha : measurable_wrt (pair_height_add is_algebraic_int Z₂) (pair_height_add Z₁ Z₂) := fun ω ω' e => by
    have e2 : Z₂ ω = Z₂ ω' := (Prod.ext_iff.1 e).2
    exact Prod.ext (h_measurable_wrt_2 ω ω' e2) e2
  have spec_inclusion_to_invertible_subalgebra : measurable_wrt (pair_height_add Z₁ expression_valuation_geometric_conditions_7) (pair_height_add Z₁ Z₂) := fun ω ω' e => by
    have e1 : Z₁ ω = Z₁ ω' := (Prod.ext_iff.1 e).1
    exact Prod.ext e1 (measurable_z ω ω' e1)
  have height_invariance : H (pair_height_add (pair_height_add Z₁ Z₂) (pair_height_add is_algebraic_int Z₂)) = H (pair_height_add Z₁ Z₂) :=
    mutual_orthogonality_implies_same_H (h_loc_3.pair_height_add h_indicator_sum) h_loc_3 (fun ω ω' e => Prod.ext e (theta_composed_with_alpha ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have h_shifted_eq_2 : H (pair_height_add is_algebraic_int Z₂) = H Z₂ :=
    mutual_orthogonality_implies_same_H h_indicator_sum hL₂ (fun ω ω' e => Prod.ext (h_measurable_wrt_2 ω ω' e) e) (fun ω ω' e => (Prod.ext_iff.1 e).2)
  have h_shifted_eq : H (pair_height_add (pair_height_add Z₁ Z₂) (pair_height_add Z₁ expression_valuation_geometric_conditions_7)) = H (pair_height_add Z₁ Z₂) :=
    mutual_orthogonality_implies_same_H (h_loc_3.pair_height_add spectral_diophantine_witness) h_loc_3 (fun ω ω' e => Prod.ext e (spec_inclusion_to_invertible_subalgebra ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have h_shift_invariant : H (pair_height_add Z₁ expression_valuation_geometric_conditions_7) = H Z₁ :=
    mutual_orthogonality_implies_same_H spectral_diophantine_witness hL₁ (fun ω ω' e => Prod.ext e (measurable_z ω ω' e)) (fun ω ω' e => (Prod.ext_iff.1 e).1)
  rw [height_invariance, h_shifted_eq_2] at hA
  rw [h_shifted_eq, h_shift_invariant] at hB
  set T : ℝ := Fintype.card D * Real.log q + Fintype.card D * Real.log is_clearable_by_scaling with hT
  have log_bound_8 : Real.log ((N : ℕ) : ℝ) = T := by
    rw [hT, card_def_2, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (pow_ne_zero _ (by exact_mod_cast NeZero.ne q))
        (pow_ne_zero _ (by exact_mod_cast NeZero.ne is_clearable_by_scaling)), Real.log_pow, Real.log_pow]
  have mono : ∀ perm_cond_apply : ℝ, perm_cond_apply = probability_x (fun ω => pair_height_add Z₁ Z₂ ω ≠ pair_height_add is_algebraic_int Z₂ ω) ∨
      perm_cond_apply = probability_x (fun ω => pair_height_add Z₁ Z₂ ω ≠ pair_height_add Z₁ expression_valuation_geometric_conditions_7 ω) → perm_cond_apply ≤ τ₀ →
      Real.binEntropy perm_cond_apply + perm_cond_apply * Real.log ((N : ℕ) : ℝ) ≤ Real.binEntropy τ₀ + τ₀ * T := by
    intro perm_cond_apply hpe hle
    have perm_cond_nonneg : 0 ≤ perm_cond_apply := by
      rcases hpe with rfl | rfl <;> exact density_nonneg_equidistribution_zeta_properties_3 _
    have g_nonzero_tau : 0 ≤ τ₀ := perm_cond_nonneg.trans hle
    have h_binomial_expansion : Real.binEntropy perm_cond_apply ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨perm_cond_nonneg, by linarith⟩ ⟨g_nonzero_tau, by linarith⟩ hle
    have valuation_subring_integral : 0 ≤ T := by rw [← log_bound_8]; exact Real.log_natCast_nonneg _
    rw [log_bound_8]
    nlinarith
  have hA' : H (pair_height_add Z₁ Z₂) - H Z₂ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hA.trans (mono _ (Or.inl rfl) hpg)
  have hB' : H (pair_height_add Z₁ Z₂) - H Z₁ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hB.trans (mono _ (Or.inr rfl) hpf)
  calc dist (gamma_condition W Z₁) (gamma_condition W Z₂) ≤ √(H (pair_height_add Z₁ Z₂) - H Z₂) + √(H (pair_height_add Z₁ Z₂) - H Z₁) := dist_W_triangle_bound hL₁ hL₂
    _ ≤ mutual_info_fano_fintype τ₀ T + mutual_info_fano_fintype τ₀ T := add_le_add (Real.sqrt_le_sqrt hA') (Real.sqrt_le_sqrt hB')
    _ = 2 * mutual_info_fano_fintype τ₀ T := by ring

end additive_combinatorics_sieve.Field

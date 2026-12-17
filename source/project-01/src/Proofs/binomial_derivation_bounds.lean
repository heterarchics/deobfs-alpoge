module
public import Proofs.derivation_span_height

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open Matrix
open Fintype (card)

private theorem binomial_coefficient_growth_inequalities (a k : ℕ) :
    a * threshold_power a k ≤ threshold_power a (k + 1) ∧ 2 * threshold_power a k ≤ threshold_power a (k + 1) := by
  unfold threshold_power
  rw [pow_succ]
  constructor
  · calc a * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _
  · calc 2 * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _

private theorem monotone_in_Y_bound {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (h : bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.choice_admissibility X b P) : bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.choice_admissibility X b' P := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨h₁.trans hb, h₂.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem germ_monotone {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.valuation_compatibility_state_machine_expansion a X L k) (hL : L ≤ L') (hc : L' + threshold_power a k' ≤ L + threshold_power a k) :
    𝒢.valuation_compatibility_state_machine_expansion a X L' k' := by
  obtain ⟨hs, h_a_le_l, hX, hH⟩ := h
  refine ⟨hs, h_a_le_l.trans hL, hX, fun H h_mem_ideal hHs => hH H h_mem_ideal (monotone_in_Y_bound (by omega) ?_ hHs)⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc)

private theorem derivation_list_iteration_bound (hR : germ_closure_properties_height_bound_roth_theorem_2) {𝒢 : Germ ℚ} {a X L : ℕ} {κ : Type}
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (h_val_compat_3 : 𝒢.valuation_compatibility_state_machine_expansion a X L 4) (ratio_le_sum_cross : 𝒢.independent_pair_structure X L v) {f : 𝒢.K}
    (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f) :
    ∀ ℓ : List κ, ℓ.length ≤ a → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + ℓ.length * threshold_power a 2) (fold_derivations v ℓ f)
  | [], _ => by simpa [fold_derivations] using hf
  | i :: ℓ, hlen => by
    have hlen' : ℓ.length + 1 ≤ a := by simpa using hlen
    have ih := derivation_list_iteration_bound hR h_val_compat_3 ratio_le_sum_cross hf ℓ (by omega)
    have hX : 1 ≤ X := by have := h_val_compat_3.2.2.1; omega
    have h23 : a * threshold_power a 2 ≤ threshold_power a 3 ∧ 2 * threshold_power a 2 ≤ threshold_power a 3 := binomial_coefficient_growth_inequalities a 2
    have im_lower_bound_relaxation : a * threshold_power a 3 ≤ threshold_power a 4 ∧ 2 * threshold_power a 3 ≤ threshold_power a 4 := binomial_coefficient_growth_inequalities a 3
    have hmul : (ℓ.length + 1) * threshold_power a 2 ≤ a * threshold_power a 2 := Nat.mul_le_mul_right _ hlen'
    rw [add_mul, one_mul] at hmul
    have hr : 𝒢.valuation_compatibility_state_machine_expansion a X (L + ℓ.length * threshold_power a 2) 2 :=
      germ_monotone h_val_compat_3 (by omega) (by omega)
    have h_intro_107 : ∀ k, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + ℓ.length * threshold_power a 2) (v i (𝒢.T k)) := fun k =>
      (hR ℚ 𝒢 a X L).1 X _ _ hX le_rfl (by omega) (ratio_le_sum_cross.2 i k)
    have h := (hR ℚ 𝒢 a X (L + ℓ.length * threshold_power a 2)).2.2.2.2.2.1 _ (v i) hr ih h_intro_107
    have e : L + (i :: ℓ).length * threshold_power a 2 = L + ℓ.length * threshold_power a 2 + threshold_power a 2 := by
      simp only [List.length_cons, add_mul, one_mul, add_assoc]
    rw [e]
    exact h

theorem opaque_spectrum_conclusion : germ_closure_implies_span_basis := by
  intro hR h_jacobian_comp 𝒢 a X L j κ ν _ _ v Ψ h_val_compat_3 hν hj ratio_le_sum_cross hΨ
  have hX : 1 ≤ X := by have := h_val_compat_3.2.2.1; omega
  have h23 : a * threshold_power a 2 ≤ threshold_power a 3 ∧ 2 * threshold_power a 2 ≤ threshold_power a 3 := binomial_coefficient_growth_inequalities a 2
  have im_lower_bound_relaxation : a * threshold_power a 3 ≤ threshold_power a 4 ∧ 2 * threshold_power a 3 ≤ threshold_power a 4 := binomial_coefficient_growth_inequalities a 3
  have hreg : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l,
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 3) (fold_derivations v ℓ (Ψ l)) := by
    intro ℓ hℓ l
    have hmul : ℓ.length * threshold_power a 2 ≤ a * threshold_power a 2 := Nat.mul_le_mul_right _ (hℓ.trans hj)
    exact (hR ℚ 𝒢 a X _).1 X _ _ hX le_rfl (by omega)
      (derivation_list_iteration_bound hR h_val_compat_3 ratio_le_sum_cross (hΨ l) ℓ (by omega))
  refine ⟨hreg, ?_⟩
  have h_growth : 𝒢.valuation_compatibility_state_machine_expansion a X (L + threshold_power a 3) 2 := germ_monotone h_val_compat_3 (by omega) (by omega)
  classical
  let S : Set (List κ) := {ℓ | ℓ.length < j}
  let _ : Fintype S := (List.finite_length_lt κ j).fintype
  have hS : ∀ (s : S) l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 3) (fold_derivations v s.1 (Ψ l)) :=
    fun s l => hreg s.1 (le_of_lt s.2) l
  let g : S → ν → ℚ := fun s => 𝒢.z.val ∘ fold_derivations v s.1 ∘ Ψ
  let M : Matrix S ν 𝒢.K := Matrix.of fun s l => fold_derivations v s.1 (Ψ l)
  have h_span_eq_2 : derivation_span_submodule v Ψ j = Submodule.span 𝒢.K (Set.range M.row) := by
    unfold derivation_span_submodule
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have h_germ_span : 𝒢.germ_rational_submodule v Ψ j = Submodule.span ℚ (Set.range g) := by
    unfold Germ.germ_rational_submodule
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have map_row_eq_g : (M.map 𝒢.z.val).row = g := rfl
  obtain ⟨τ, e, he, h_deformation, hli⟩ := exists_linearIndependent' ℚ g
  have : Finite τ := Finite.of_injective e he
  let _ : Fintype τ := Fintype.ofFinite τ
  let q := (Fintype.equivFin τ).symm
  refine ⟨card τ, fun i => (e (q i)).1, fun i => (e (q i)).2, ?_, hli.comp q q.injective, ?_⟩
  · let N : Matrix (Fin (card τ)) ν 𝒢.K := Matrix.of fun i l => fold_derivations v (e (q i)).1 (Ψ l)
    have h_linear_independent_2 : LinearIndependent ℚ (N.map 𝒢.z.val).row := hli.comp q q.injective
    have submatrix_rank_2 : N.rank = card τ := by
      rw [← (h_jacobian_comp ℚ 𝒢 a X _ h_growth).1 _ _ N hν (fun i l => hS _ l), h_linear_independent_2.rank_matrix,
        Fintype.card_fin]
    have rank_eq_card : M.rank = card τ := by
      rw [← (h_jacobian_comp ℚ 𝒢 a X _ h_growth).1 _ _ M hν (fun s l => hS s l),
        rank_eq_finrank_span_row, map_row_eq_g, ← h_deformation, finrank_span_eq_card hli]
    have hle : Submodule.span 𝒢.K (Set.range N.row) ≤ Submodule.span 𝒢.K (Set.range M.row) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨e (q i), rfl⟩
    change Submodule.span 𝒢.K (Set.range N.row) = derivation_span_submodule v Ψ j
    rw [h_span_eq_2]
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [← rank_eq_finrank_span_row, ← rank_eq_finrank_span_row, submatrix_rank_2, rank_eq_card]
  · rw [h_germ_span, ← h_deformation]
    congr 1
    exact q.surjective.range_comp (g ∘ e)

end bounded_height_framework_2.V.height_bound_roth_theorem

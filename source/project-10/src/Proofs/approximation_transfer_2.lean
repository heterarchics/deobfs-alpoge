module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open Set

private theorem monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem grow_at_least_double_plus_two {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem approximant_is_algebraic {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : K} (hx : bounded_dependence_with_constant g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (range y)) x := by
  obtain ⟨H, hH, -, hz⟩ := hx
  by_contra h
  have hi := (hy.option_iff_transcendental x).2 h
  refine hH (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_)
  refine hi ?_
  rw [map_zero, map_zero, ← hz]
  exact MvPolynomial.aeval_map_algebraMap ℚ _ H

private theorem transcendence_basis_approximation_transfer {G : ℕ → ℕ} (h_intro_ctx : size_bound_class.non_indep_bounded_is_small G)
    (E : alg_indep_data_algebraic_independence_bounding) {σ : Type} [Fintype σ] {y' : σ → E.K} (hy' : IsTranscendenceBasis ℚ y') {g : ℕ}
    (hτ : Fintype.card E.τ ≤ g) (hσ : Fintype.card σ + 1 ≤ g) (hs : ∀ k, bounded_dependence_with_constant g E.y (y' k))
    {x : E.K} (hx : bounded_dependence_with_constant g E.y x) : bounded_dependence_with_constant (G g) y' x := by
  refine h_intro_ctx E g (Option σ) (fun o => o.elim x y') ⟨hτ, by simpa using hσ, ?_⟩ ?_
  · rintro (_ | k)
    exacts [hx, hs k]
  · rw [hy'.1.option_iff_transcendental]
    exact fun h => h (hy'.isAlgebraic.isAlgebraic x)

private theorem adjoin_is_algebraic_under_height_condition {g : ℕ} {X : transcendence_data_diophantine_approximation_framework_2} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : field_extension_data g X y c w) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (range (Sum.elim c X.T))) X.K := by
  refine ⟨fun a => ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff]
  have hle : (Algebra.adjoin X.κ (range X.T)).restrictScalars ℚ ≤
      (gen (Sum.elim c X.T)).toSubalgebra := by
    intro b hb
    replace hb : b ∈ Algebra.adjoin X.κ (range X.T) := hb
    change b ∈ gen (Sum.elim c X.T)
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      exact IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩
    | algebraMap r =>
      have hr : (r : X.K) ∈ gen c := hS.base ▸ r.2
      exact IntermediateField.adjoin.mono ℚ (range c) (range (Sum.elim c X.T))
        (fun _ ⟨j, hj⟩ => ⟨.inl j, hj⟩) hr
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  exact (X.basis.isAlgebraic.isAlgebraic a).tower_top_of_subalgebra_le hle

theorem field_lift_preserves_derivation_closure : transcendence_basis_growth_transfer := by
  classical
  intro G G' hG hL g X τ γ ι _ _ _ y c w D hS hdc_2 h_d_in_adjoin x hx
  obtain ⟨hAdd, -, h_intro_ctx, -, -, -, -, h_theta_transform, -⟩ := hL
  have := adjoin_is_algebraic_under_height_condition hS
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (range (Sum.elim c X.T))
  have : Fintype t := ((finite_range _).subset height_one_spectrum_of_maximal).fintype
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := τ, y := y, indep := hS.indep }
  let E' : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := t, y := Subtype.val, indep := ht.1 }
  have ht' : IsTranscendenceBasis ℚ E'.y := ht
  have hsize : ∀ k : E'.τ, bounded_dependence_with_constant g y (E'.y k) ∧ bounded_dependence_with_constant g y (D (E'.y k)) := by
    rintro ⟨_, hk⟩
    obtain ⟨j | i, rfl⟩ := height_one_spectrum_of_maximal hk
    exacts [⟨hS.size.1 j, hdc_2 j⟩, ⟨hS.size.2.2 i, h_d_in_adjoin i⟩]
  have hy : IsTranscendenceBasis ℚ E.y := hS.indep.isTranscendenceBasis_iff_isAlgebraic.2 <|
    (ht'.isAlgebraic_iff (S := Algebra.adjoin ℚ (range y))).2 fun k =>
      approximant_is_algebraic hS.indep (hsize k).1
  have hct : Fintype.card E'.τ ≤ g := by
    have := Fintype.card_le_of_injective (fun k : E'.τ => (height_one_spectrum_of_maximal k.2).choose) fun k l h =>
      Subtype.ext ((height_one_spectrum_of_maximal k.2).choose_spec.symm.trans
        ((congrArg (Sum.elim c X.T) h).trans (height_one_spectrum_of_maximal l.2).choose_spec))
    have := hS.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at *
    omega
  have hτ : Fintype.card E.τ ≤ g := by have := hS.card_le; exact (by omega : Fintype.card τ ≤ g)
  have h₀ := grow_at_least_double_plus_two hG.1 g
  have h₁ := grow_at_least_double_plus_two hG.1 (G g)
  have h₂ := grow_at_least_double_plus_two hG.1 (G (G g))
  have h₃ := grow_at_least_double_plus_two hG.1 (G (G (G g)))
  have hbasis : ∀ {u}, bounded_dependence_with_constant (G g) y u → bounded_dependence_with_constant (G (G g)) E'.y u := fun hu =>
    transcendence_basis_approximation_transfer h_intro_ctx E ht' (by omega) (by omega)
      (fun k => monotone_in_degree_parameter_height_bound_implication_chain (by omega) (hsize k).1) hu
  have rep_zero_witness : bounded_dependence_with_constant (G (G (G g))) E'.y (D x) :=
    h_theta_transform E' (G (G g)) D x
      ⟨by omega, by omega, fun k => hbasis (monotone_in_degree_parameter_height_bound_implication_chain (by omega) (hsize k).2)⟩
      (hbasis (monotone_in_degree_parameter_height_bound_implication_chain (by omega) hx))
  refine monotone_in_degree_parameter_height_bound_implication_chain ?_ (transcendence_basis_approximation_transfer h_intro_ctx E' hy (by omega) (by omega)
    (fun i => monotone_in_degree_parameter_height_bound_implication_chain (by omega) (hbasis ((hAdd E g x x hx hx).2.2.2.2.1 i))) rep_zero_witness)
  exact (hG.1.1.monotone_iterate_of_le_map (by omega) (by norm_num : 4 ≤ 99)).trans (hG.2 g)

end bounded_height_framework.V.algebraic_independence_bounding.Field

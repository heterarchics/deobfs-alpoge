module
public import Proofs.geometric_height_statements
public import Proofs.vandermonde_derivation_ratio
public import Proofs.derivation_valuation_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements.transcendence_degree_wronskian_bounds
open diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem exists_nonvanishing_tuple_with_valuation_bound (P : Pair) (O : ValuationSubring P.K) {S : Set P.K} (hS : S.Finite)
    {τ : Fin P.n → P.K} (h_tau_in_s : ∀ c, τ c ∈ S) (hτ : P.determinant_ratio τ ≠ 0) :
    ∃ u : Fin P.n → P.K, (∀ l, u l ∈ S) ∧ P.determinant_ratio u ≠ 0 ∧
      ∀ l, ∀ a ∈ S, derivation_valuation_main.gaussian_space_structure.pair_derivation P u l a / a ∈ O := by
  have : Finite S := hS.to_subtype
  have : Nonempty (Fin P.n → S) := ⟨fun c => ⟨τ c, h_tau_in_s c⟩⟩
  obtain ⟨w, hw⟩ := Finite.exists_max fun w : Fin P.n → S =>
    O.valuation (P.determinant_ratio fun l => (w l : P.K))
  have kernel_nonzero : P.determinant_ratio (fun l => (w l : P.K)) ≠ 0 := by
    intro h0
    have h₁ := hw fun c => ⟨τ c, h_tau_in_s c⟩
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hτ h₁
  refine ⟨fun l => w l, fun l => (w l).2, kernel_nonzero, fun l a ha => ?_⟩
  have h := derivation_valuation_main.gaussian_space_structure.vandermonde_update_formula P (fun l => (w l : P.K)) kernel_nonzero l a
  have hmax := hw (Function.update w l ⟨a, ha⟩)
  have bound_monotone_exponent : (fun m => ((Function.update w l ⟨a, ha⟩ m : S) : P.K)) =
      Function.update (fun m => (w m : P.K)) l a := by
    funext m
    by_cases hm : m = l
    · subst hm
      simp
    · simp [hm]
  rw [bound_monotone_exponent] at hmax
  rw [← O.valuation_le_one_iff, eq_div_of_mul_eq kernel_nonzero h.symm, map_div₀]
  exact div_le_one_of_le₀ hmax zero_le

theorem polynomial_eval_at_composed_map {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : height_bound_implication_chain.pair_orthogonality_condition P T) :
    P.determinant_ratio (P.x ∘ T) = ∏ c, (P.x (T c))⁻¹ := by
  have h : (Matrix.of fun i j => P.shift_deriv j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun c => (P.x (T c))⁻¹ := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, Matrix.diagonal_apply, hT i j]
    split_ifs <;> simp
  rw [Pair.determinant_ratio, h, Matrix.det_diagonal]

theorem composed_map_is_transcendence_basis {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : pair_good_condition g P T) : IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := h
  set F := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  have hF : ∀ b, IsAlgebraic F (P.x b) := fun b =>
    derivation_valuation_main.gaussian_space_structure.algebraic_over_adjoin_range hind (halg b)
  have htop : algebraicClosure F P.K = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        (algebraicClosure F P.K).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun b =>
        mem_algebraicClosure_iff.2 (hF b))
    exact hle (P.adjoin_eq_top ▸ IntermediateField.mem_top)
  have : Algebra.IsAlgebraic F P.K := (algebraicClosure.eq_top_iff F P.K).1 htop
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (P.x ∘ T))) P.K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 this
  exact hind.isTranscendenceBasis_iff_isAlgebraic.2 this

theorem gen_is_finite_gen (P : Pair) : (⊤ : IntermediateField ℚ P.K).FG :=
  ⟨(Set.finite_range P.x).toFinset, by rw [Set.Finite.coe_toFinset, P.adjoin_eq_top]⟩

end bounded_height_framework.distance_completeness.geometric_height_bound_statements.transcendence_degree_wronskian_bounds

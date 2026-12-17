import Mathlib
import Proofs.weighted_norm_convergence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.B.slice_evaluation_convergence

open scoped NNReal ENNReal
open ideal_geometry_conjectures.B

theorem monomial_multiplicativity_on_sum {Λ X : Type} [Fintype Λ] [Fintype X] (lam : Λ → ℂ) (x : X → ℂ)
    (γ : Λ →₀ ℕ) (β : X →₀ ℕ) :
    monomial_product_monomial_span_quadratic_relation (Sum.elim lam x) (sum_finsupp_equiv γ β) = monomial_product_monomial_span_quadratic_relation lam γ * monomial_product_monomial_span_quadratic_relation x β := by
  simp only [monomial_product_monomial_span_quadratic_relation, sum_finsupp_equiv, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

theorem monomial_map_norm_bound {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (y : σ → ℂ)
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (α : σ →₀ ℕ) :
    ‖monomial_product_monomial_span_quadratic_relation y α‖ ≤ (wt ρ α).toReal := by
  rw [monomial_product_monomial_span_quadratic_relation, norm_prod, wt, ENNReal.toReal_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow, ENNReal.toReal_pow, ENNReal.coe_toReal]
  exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _

theorem summable_monomial_series {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ)
    (hf : weighted_norm_sum ρ f < ⊤) (y : σ → ℂ) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) :
    Summable (fun α : σ →₀ ℕ => MvPowerSeries.coeff α f • monomial_product_monomial_span_quadratic_relation y α) := by
  have hs : Summable (fun α : σ →₀ ℕ =>
      ((‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α).toReal) :=
    ENNReal.summable_toReal hf.ne
  refine Summable.of_norm_bounded hs fun α => ?_
  rw [norm_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm]
  exact mul_le_mul_of_nonneg_left (monomial_map_norm_bound ρ y hy α) (norm_nonneg _)

theorem discr_prime_dichotomy : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (h_obtain_5 : Λ → ℝ≥0) (rho_inr : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), weighted_norm_sum (Sum.elim h_obtain_5 rho_inr) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (h_obtain_5 i : ℝ)) → (∀ i, ‖x i‖ ≤ (rho_inr i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * monomial_product_monomial_span_quadratic_relation x β) (ev f (Sum.elim lam x)) := by
  intro Λ X _ _ h_obtain_5 rho_inr f hf lam x is_homogeneous_2 hx
  have hy : ∀ i, ‖Sum.elim lam x i‖ ≤ ((Sum.elim h_obtain_5 rho_inr i : ℝ≥0) : ℝ) := by
    intro i
    cases i with
    | inl i => exact is_homogeneous_2 i
    | inr i => exact hx i
  have hsum := summable_monomial_series (Sum.elim h_obtain_5 rho_inr) f hf (Sum.elim lam x) hy
  set g : (Λ ⊕ X →₀ ℕ) → ℂ :=
    fun α => MvPowerSeries.coeff α f • monomial_product_monomial_span_quadratic_relation (Sum.elim lam x) α with hg
  let E : (X →₀ ℕ) × (Λ →₀ ℕ) ≃ (Λ ⊕ X →₀ ℕ) :=
    (Equiv.prodComm (X →₀ ℕ) (Λ →₀ ℕ)).trans
      (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).symm
  have hE : ∀ p : (X →₀ ℕ) × (Λ →₀ ℕ), E p = sum_finsupp_equiv p.2 p.1 := fun p => rfl
  have hG : HasSum (g ∘ E) (ev f (Sum.elim lam x)) := by
    rw [E.hasSum_iff]
    exact hsum.hasSum
  have last_component_5 : ∀ β : X →₀ ℕ,
      HasSum (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) (ev (slice f β) lam * monomial_product_monomial_span_quadratic_relation x β) := by
    intro β
    have hs := hG.summable.prod_factor β
    have heq : (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) =
        fun γ => (MvPowerSeries.coeff γ (slice f β) • monomial_product_monomial_span_quadratic_relation lam γ) * monomial_product_monomial_span_quadratic_relation x β := by
      funext γ
      have hc : MvPowerSeries.coeff γ (slice f β) = MvPowerSeries.coeff (sum_finsupp_equiv γ β) f := by
        rw [MvPowerSeries.coeff_apply]
        rfl
      simp only [Function.comp_apply, hE, hg, monomial_multiplicativity_on_sum, hc, smul_eq_mul, mul_assoc]
    rw [heq] at hs ⊢
    have h1 := hs.hasSum
    rw [tsum_mul_right] at h1
    exact h1
  exact hG.prod_fiberwise last_component_5

theorem slice_evaluation_invariance : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ)
      (lam : Λ → ℂ) (x : X → ℂ), ev (embed_no_x_vars (X := X) a) (Sum.elim lam x) = ev a lam := by
  intro Λ X _ _ a lam x
  classical
  have hinj : Function.Injective (fun γ : Λ →₀ ℕ => sum_finsupp_equiv γ (0 : X →₀ ℕ)) := by
    intro γ γ' h
    have := congrArg (fun δ => (Finsupp.sumFinsuppEquivProdFinsupp δ).1) h
    simpa [sum_finsupp_equiv] using this
  have hsupp : Function.support (fun δ : Λ ⊕ X →₀ ℕ =>
      MvPowerSeries.coeff δ (embed_no_x_vars (X := X) a) • monomial_product_monomial_span_quadratic_relation (Sum.elim lam x) δ) ⊆
      Set.range (fun γ : Λ →₀ ℕ => sum_finsupp_equiv γ (0 : X →₀ ℕ)) := by
    intro δ hδ
    by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp δ).2 = 0
    · refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp δ).1, ?_⟩
      apply (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).injective
      simp only [sum_finsupp_equiv, Equiv.apply_symm_apply]
      exact Prod.ext rfl h2.symm
    · exfalso
      apply hδ
      have hc : MvPowerSeries.coeff δ (embed_no_x_vars (X := X) a) = 0 := by
        rw [MvPowerSeries.coeff_apply]
        simp only [embed_no_x_vars, if_neg h2]
      simp [hc]
  unfold ev eval_general
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun γ => ?_
  have hc : MvPowerSeries.coeff (sum_finsupp_equiv γ (0 : X →₀ ℕ)) (embed_no_x_vars (X := X) a) =
      MvPowerSeries.coeff γ a := by
    rw [MvPowerSeries.coeff_apply]
    simp only [embed_no_x_vars, sum_finsupp_equiv, Equiv.apply_symm_apply, if_pos]
  have h0 : monomial_product_monomial_span_quadratic_relation x (0 : X →₀ ℕ) = 1 := by simp [monomial_product_monomial_span_quadratic_relation]
  simp only [hc, monomial_multiplicativity_on_sum, h0, mul_one]

theorem reindex_evaluation_equivariance : ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ)
      (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (equiv_reindex_power_series e f) y = ev f (fun i => y (e i)) := by
  intro σ τ _ _ e f y
  unfold ev eval_general
  rw [← (Finsupp.equivCongrLeft (M := ℕ) e).tsum_eq]
  refine tsum_congr fun α => ?_
  have hα : Finsupp.equivMapDomain e.symm (Finsupp.equivCongrLeft (M := ℕ) e α) = α := by
    ext s
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  have hc : MvPowerSeries.coeff (Finsupp.equivCongrLeft (M := ℕ) e α) (equiv_reindex_power_series e f) =
      MvPowerSeries.coeff α f := by
    rw [MvPowerSeries.coeff_apply]
    simp only [equiv_reindex_power_series]
    rw [hα]
  have hx : monomial_product_monomial_span_quadratic_relation y (Finsupp.equivCongrLeft (M := ℕ) e α) = monomial_product_monomial_span_quadratic_relation (fun i => y (e i)) α := by
    unfold monomial_product_monomial_span_quadratic_relation
    refine (Fintype.prod_equiv e (fun s => y (e s) ^ α s) _ fun s => ?_).symm
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  rw [hc, hx]

theorem base_instance_holds : ideal_geometry_conjectures.B.slice_evaluation_and_reindex_laws := ⟨discr_prime_dichotomy, slice_evaluation_invariance, reindex_evaluation_equivariance⟩

end ideal_geometry_conjectures.B.slice_evaluation_convergence

import Proofs.multiplicity_chart_invariance
import Proofs.bounded_degree_monomials

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)
open bounded_degree_monomials_and_linear_independence

private theorem bounded_product_preserves_order {n : ℕ} {X : Type} (U : structure_with_polynomial_data X n) {f g : X → ℂ} {ξ : complex_vector_main_multivariable_approximation n} {N : ℕ}
    (hf : U.witt_vanishing_criterion f ξ N) (B : complex_vector_main_multivariable_approximation n → ℝ) (hB : ContinuousAt B ξ) (hg : ∀ y ∈ U.Ω, ‖g y‖ ≤ B (U.p y)) :
    U.witt_vanishing_criterion (fun y => f y * g y) ξ N := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C * (|B ξ| + 1), ?_⟩
  have hB' : ∀ᶠ ζ in 𝓝 ξ, B ζ < |B ξ| + 1 :=
    hB.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self _) (lt_add_one _)))
  filter_upwards [hC, hB'] with ζ hζ h_pow_in_b y hy
  have h1 := hζ y hy
  have h2 : ‖g y‖ ≤ |B ξ| + 1 := by
    have := hg y hy.1
    rw [show U.p y = ζ from hy.2] at this
    linarith
  rw [norm_mul]
  calc ‖f y‖ * ‖g y‖ ≤ ‖f y‖ * (|B ξ| + 1) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ C * ‖ζ - ξ‖ ^ N * (|B ξ| + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C * (|B ξ| + 1) * ‖ζ - ξ‖ ^ N := by ring

private theorem finite_sum_preserves_order {n : ℕ} {X : Type} (U : structure_with_polynomial_data X n) {κ : Type} (t : Finset κ) (f : κ → X → ℂ)
    {ξ : complex_vector_main_multivariable_approximation n} {N : ℕ} (hf : ∀ i ∈ t, U.witt_vanishing_criterion (f i) ξ N) :
    U.witt_vanishing_criterion (fun y => ∑ i ∈ t, f i y) ξ N := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, Filter.Eventually.of_forall fun ζ y _ => by simp⟩
  | insert a t ha ih =>
    obtain ⟨C, hC⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨D, hD⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with ζ hζ hζ' y hy
    rw [Finset.sum_insert ha]
    calc ‖f a y + ∑ i ∈ t, f i y‖ ≤ ‖f a y‖ + ‖∑ i ∈ t, f i y‖ := norm_add_le _ _
      _ ≤ C * ‖ζ - ξ‖ ^ N + D * ‖ζ - ξ‖ ^ N := add_le_add (hζ y hy) (hζ' y hy)
      _ = (C + D) * ‖ζ - ξ‖ ^ N := by ring

private theorem partition_of_unity_coefficients_vanish {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {ι : Type} [Fintype ι]
    [DecidableEq ι] (O : Set (complex_vector_main_multivariable_approximation n)) (σ : ι → complex_vector_main_multivariable_approximation n → X) (hσ : ∀ b, U.local_section O (σ b)) (ξ : complex_vector_main_multivariable_approximation n)
    (hξ : ξ ∈ O) (N : ℕ) (s : X → ℂ) (hs : U.holomorphic_on_chart s) (hs0 : ∀ b, s (σ b ξ) ≠ 0) (e : ι → X → ℂ)
    (he : ∀ a, U.holomorphic_on_chart (e a)) (he0 : ∀ a b, e a (σ b ξ) = if a = b then 1 else 0) (g : ι → bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence n N → ℂ)
    (fatou_component : U.witt_vanishing_criterion (fun y => s y * ∑ a, e a y * ∑ α, g a α * monomial_eval_bounded_degree_monomials_and_linear_independence α.1 (U.p y - ξ)) ξ N) :
    ∀ a α, g a α = 0 := by
  intro a α
  classical
  let c : ι → (Fin n →₀ ℕ) → ℂ := fun a β => if h : β ∈ bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence n N then g a ⟨β, h⟩ else 0
  have hsum : ∀ a z, ∑ β ∈ bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence n N, c a β * monomial_eval_bounded_degree_monomials_and_linear_independence β z = ∑ β, g a β * monomial_eval_bounded_degree_monomials_and_linear_independence β.1 z := by
    intro a z
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp [c, β.2]
  suffices h : ∀ a, ∀ β ∈ bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence n N, c a β = 0 by
    have := h a α.1 α.2
    simpa [c, α.2] using this
  intro a
  refine monomial_linear_independence_bounded_degree_monomials_and_linear_independence (c a) fun v => ?_
  rw [hsum]
  obtain ⟨C, hC⟩ := fatou_component
  let ℓ : ℂ → complex_vector_main_multivariable_approximation n := fun t => ξ + t • v
  have h_continuous : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have nonneg_l : ℓ 0 = ξ := by simp [ℓ]
  have h_tendsto_8 : Tendsto ℓ (𝓝 0) (𝓝 ξ) := nonneg_l ▸ h_continuous.tendsto 0
  have hO : ∀ᶠ t in 𝓝 (0 : ℂ), ℓ t ∈ O := h_tendsto_8 (((hσ a).1).mem_nhds hξ)
  let q : ι → Polynomial ℂ := fun a =>
    ∑ β, Polynomial.C (g a β * monomial_eval_bounded_degree_monomials_and_linear_independence β.1 v) * Polynomial.X ^ (∑ i, β.1 i)
  have h_approx_2 : ∀ a t, (q a).eval t = ∑ β, g a β * monomial_eval_bounded_degree_monomials_and_linear_independence β.1 (t • v) := by
    intro a t
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, monomial_homogeneity]
    exact Finset.sum_congr rfl fun β _ => by ring
  have hcont : ∀ (f : X → ℂ), U.holomorphic_on_chart f → ∀ b, ContinuousAt (fun t => f (σ b (ℓ t))) 0 := by
    intro f hf b
    have h1 : ContinuousAt (f ∘ σ b) ξ :=
      ((hf O (σ b) (hσ b)).continuousOn).continuousAt (((hσ b).1).mem_nhds hξ)
    exact h1.comp_of_eq h_continuous.continuousAt nonneg_l
  have key := vanishing_polynomial_system N q ?_ (fun b t => s (σ b (ℓ t))) (fun a b t => e a (σ b (ℓ t)))
    (fun b => hcont s hs b) (fun b => by simpa [nonneg_l] using hs0 b) (fun a b => hcont (e a) (he a) b)
    (fun a b => by simpa [nonneg_l] using he0 a b) ?_ a
  · have := congrArg (Polynomial.eval 1) key
    rw [h_approx_2] at this
    simpa using this
  · intro a d hd
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun β _ => ?_
    have := (mem_bounded_degree_iff_bounded_degree_monomials_and_linear_independence β.1).1 β.2
    simp [show d ≠ ∑ i, (β : Fin n →₀ ℕ) i by omega]
  · intro b
    refine ⟨C * ‖v‖ ^ N, ?_⟩
    filter_upwards [h_tendsto_8.eventually hC, hO] with t ht t_in_o
    have hmem : σ b (ℓ t) ∈ U.fiber_of_p (ℓ t) := ⟨((hσ b).2.2 _ t_in_o).1, ((hσ b).2.2 _ t_in_o).2⟩
    have hp : U.p (σ b (ℓ t)) - ξ = t • v := by
      rw [((hσ b).2.2 _ t_in_o).2]; simp [ℓ]
    have := ht _ hmem
    simp only [hp] at this
    have hlt : ℓ t - ξ = t • v := by simp [ℓ]
    rw [hlt, norm_smul, mul_pow] at this
    simp only [h_approx_2]
    linarith

private theorem linear_independence_of_partition_unity_functions {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {r : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] (N : ℕ) (ξ : Fin r → complex_vector_main_multivariable_approximation n) (O : Fin r → Set (complex_vector_main_multivariable_approximation n))
    (σ : Fin r → ι → complex_vector_main_multivariable_approximation n → X) (hσ : ∀ j b, U.local_section (O j) (σ j b)) (hξ : ∀ j, ξ j ∈ O j)
    (s : Fin r → X → ℂ) (hs : ∀ j, U.holomorphic_on_chart (s j)) (hs0 : ∀ j b, s j (σ j b (ξ j)) ≠ 0)
    (integrality_under_hasse_derivative_property : ∀ i j, i < j → U.witt_vanishing_criterion (s j) (ξ i) N) (e : Fin r → ι → X → ℂ) (he : ∀ j a, U.holomorphic_on_chart (e j a))
    (he0 : ∀ j a b, e j a (σ j b (ξ j)) = if a = b then 1 else 0) (B : Fin r → ι → complex_vector_main_multivariable_approximation n → ℝ)
    (hB : ∀ j a, Continuous (B j a)) (heB : ∀ j a, ∀ y ∈ U.Ω, ‖e j a y‖ ≤ B j a (U.p y)) :
    LinearIndependent ℂ (fun x : Fin r × ι × bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence n N =>
      fun y => s x.1 y * e x.1 x.2.1 y * monomial_eval_bounded_degree_monomials_and_linear_independence x.2.2.1 (U.p y - ξ x.1)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set F : Fin r × ι × bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence n N → X → ℂ :=
    fun x y => s x.1 y * e x.1 x.2.1 y * monomial_eval_bounded_degree_monomials_and_linear_independence x.2.2.1 (U.p y - ξ x.1) with hF
  have hg' : ∀ y, ∑ x, g x * F x y = 0 := by
    intro y
    have := congrFun hg y
    simpa [Finset.sum_apply] using this
  suffices h : ∀ j : Fin r, ∀ a α, g (j, a, α) = 0 by
    intro x; exact h x.1 x.2.1 x.2.2
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  have hsplit : ∀ y, (∑ x, if x.1 = j then g x * F x y else 0) =
      -∑ x, if j < x.1 then g x * F x y else 0 := by
    intro y
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (hg' y)
    rcases lt_trichotomy x.1 j with h | h | h
    · have : g x = 0 := ih x.1 h x.2.1 x.2.2
      simp [this]
    · simp [h]
    · simp [h, h.ne']
  have hH : U.witt_vanishing_criterion (fun y => ∑ x, if j < x.1 then g x * F x y else 0) (ξ j) N := by
    refine finite_sum_preserves_order U _ _ fun x _ => ?_
    by_cases h : j < x.1
    · simp only [h, ↓reduceIte]
      have h1 := bounded_product_preserves_order U (integrality_under_hasse_derivative_property j x.1 h)
        (fun ζ => ‖g x‖ * B x.1 x.2.1 ζ * ‖monomial_eval_bounded_degree_monomials_and_linear_independence x.2.2.1 (ζ - ξ x.1)‖) (by
          refine Continuous.continuousAt ?_
          refine (continuous_const.mul (hB _ _)).mul (continuous_norm.comp ?_)
          unfold monomial_eval_bounded_degree_monomials_and_linear_independence
          fun_prop)
        (g := fun y => g x * e x.1 x.2.1 y * monomial_eval_bounded_degree_monomials_and_linear_independence x.2.2.1 (U.p y - ξ x.1)) (by
          intro y hy
          rw [norm_mul, norm_mul]
          gcongr
          exact heB _ _ y hy)
      refine (congrArg (fun f => U.witt_vanishing_criterion f (ξ j) N) ?_).mp h1
      funext y; simp only [hF]; ring
    · simp only [h, ↓reduceIte]
      exact ⟨0, Filter.Eventually.of_forall fun ζ y _ => by simp⟩
  have hG : U.witt_vanishing_criterion (fun y => s j y * ∑ a, e j a y * ∑ α, g (j, a, α) * monomial_eval_bounded_degree_monomials_and_linear_independence α.1 (U.p y - ξ j))
      (ξ j) N := by
    obtain ⟨C, hC⟩ := hH
    refine ⟨C, ?_⟩
    filter_upwards [hC] with ζ hζ y hy
    have h1 := hζ y hy
    rw [← norm_neg, ← hsplit y] at h1
    convert h1 using 2
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp only [↓reduceIte, Fintype.sum_prod_type, hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => by ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  exact partition_of_unity_coefficients_vanish U (O j) (σ j) (hσ j) (ξ j) (hξ j) N (s j) (hs j) (hs0 j) (e j) (he j) (he0 j)
    (fun a α => g (j, a, α)) hG

private theorem valuation_nonneg_on_module {n : ℕ} {X : Type} (U : structure_with_polynomial_data X n) (x : X) : 0 ≤ U.α x := by
  unfold structure_with_polynomial_data.α
  apply Real.log_nonneg
  have : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private theorem sublevel_set_monotone_valuation_dimension_and_covering_bounds_4 {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {ψ₁ ψ₂ : X → ℝ}
    (h : ∀ x ∈ U.Ω, ψ₁ x ≤ ψ₂ x) : U.adjoin_element_reduction_mod_p ψ₁ ⊆ U.adjoin_element_reduction_mod_p ψ₂ := by
  intro f hf
  obtain ⟨hf, hz, hm⟩ := hf
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold structure_with_polynomial_data.top_val
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  simp only []
  gcongr
  exact h x.1 x.2.1

private theorem lower_bound_on_invariant {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (hl : entropy_admissibility)
    (hU : U.valid_branch_chart) (φ : X → ℝ) (hφ : U.HasGoodLimit φ) (c : ℝ) (k b : ℕ) (hk : 0 < k)
    (hdim : ∀ m : ℕ, 0 < m → c * ((m * k : ℕ) : ℝ) ^ (n + 1) ≤
      (n + 1).factorial * dim (U.cauchy_bounded_distance (((m * k : ℕ) : ℝ) • φ + (b : ℝ) • U.α))) :
    c ≤ U.atom_2 φ := by
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.weakly_differentiable_of_norm_bounded (n + 1) X U hU
  have hfd := (hl.chart_growth_finiteness (n + 1) X U hU).2
  have has_good_limit_4 : U.HasGoodLimit U.α := Submodule.subset_span hα
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  unfold structure_with_polynomial_data.atom_2
  refine le_ciInf fun ε => ?_
  have hε : (0 : ℝ) < ε := ε.2
  have hψ : U.HasGoodLimit (φ + (ε : ℝ) • U.α) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ has_good_limit_4)
  obtain ⟨-, -, -, -, C, hC⟩ := hfd _ hψ
  apply Filter.le_limsup_of_frequently_le
  · rw [Filter.frequently_atTop]
    intro a
    set m : ℕ := ⌈max a ((b + n + 2) / (ε : ℝ))⌉₊ + 1 with h_m_def
    have hm0 : 0 < m := by omega
    have hmax : max a ((b + n + 2) / (ε : ℝ)) ≤ m := by
      rw [h_m_def]; push_cast
      linarith [Nat.le_ceil (max a ((b + n + 2) / (ε : ℝ)))]
    set s : ℝ := ((m * k : ℕ) : ℝ) with h_sigma_over_sqrt_m
    have hms : (m : ℝ) ≤ s := by
      rw [h_sigma_over_sqrt_m]; push_cast
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hs0 : 0 < s := lt_of_lt_of_le (by exact_mod_cast hm0) hms
    have h_second_component_4 : (b + n + 2 : ℝ) ≤ s * ε := by
      have h1 : (b + n + 2) / (ε : ℝ) ≤ s := le_trans (le_trans (le_max_right _ _) hmax) hms
      rwa [div_le_iff₀ hε] at h1
    refine ⟨s, le_trans (le_trans (le_max_left _ _) hmax) hms, ?_⟩
    have psi_zero_eq : U.HasGoodLimit (s • φ + (b : ℝ) • U.α) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ has_good_limit_4)
    have hsub := (hfd _ psi_zero_eq).2.2.2.1
    have hincl : U.cauchy_bounded_distance (s • φ + (b : ℝ) • U.α) ⊆ U.adjoin_element_reduction_mod_p (s • (φ + (ε : ℝ) • U.α)) := by
      refine hsub.trans (sublevel_set_monotone_valuation_dimension_and_covering_bounds_4 U fun x _ => ?_)
      have := valuation_nonneg_on_module U x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      nlinarith
    have hfin := (hfd _ (Submodule.smul_mem _ s hψ)).1
    have h_moller_cond : dim (U.cauchy_bounded_distance (s • φ + (b : ℝ) • U.α)) ≤ dim (U.adjoin_element_reduction_mod_p (s • (φ + (ε : ℝ) • U.α))) :=
      Submodule.finrank_mono (Submodule.span_mono hincl)
    have h1 := hdim m hm0
    rw [le_div_iff₀ (pow_pos hs0 _)]
    calc c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.cauchy_bounded_distance (s • φ + (b : ℝ) • U.α)) := h1
      _ ≤ _ := by
        gcongr
  · refine Filter.isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s ^ (n + 1) := pow_pos (by linarith) _
    rw [div_le_iff₀ hs0]
    have := hC s hs
    have hf : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc ((n + 1).factorial : ℝ) * dim (U.adjoin_element_reduction_mod_p (s • (φ + (ε : ℝ) • U.α)))
        ≤ (n + 1).factorial * (C * s ^ (n + 1)) := mul_le_mul_of_nonneg_left this hf
      _ = _ := by ring

private theorem card_bound_by_sublevel_dim {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) (hl : entropy_admissibility) (hU : U.valid_branch_chart)
    {ψ : X → ℝ} (hψ : U.HasGoodLimit ψ) {κ : Type} [Fintype κ] (F : κ → X → ℂ) (hF : LinearIndependent ℂ F)
    (hmem : ∀ x, F x ∈ U.cauchy_bounded_distance ψ) : Fintype.card κ ≤ dim (U.cauchy_bounded_distance ψ) := by
  have := ((hl.chart_growth_finiteness n X U hU).2 ψ hψ).2.1
  let G : κ → Submodule.span ℂ (U.cauchy_bounded_distance ψ) := fun x => ⟨F x, Submodule.subset_span (hmem x)⟩
  have hG : LinearIndependent ℂ G := LinearIndependent.of_comp (Submodule.span ℂ (U.cauchy_bounded_distance ψ)).subtype hF
  exact hG.fintype_card_le_finrank

private theorem nonneg_valuation_dimension_and_covering_bounds {d : ℕ} (z : complex_vector_main_multivariable_approximation d) : 0 ≤ squared_norm_sum_main_multivariable_approximation z := by
  unfold squared_norm_sum_main_multivariable_approximation; positivity

private theorem monomial_norm_bound_valuation_dimension_and_covering_bounds {d N : ℕ} (α : Fin d →₀ ℕ) (hα : ∑ i, α i ≤ N) (z ξ : complex_vector_main_multivariable_approximation d) :
    ‖monomial_eval_bounded_degree_monomials_and_linear_independence α (z - ξ)‖ ^ 2 ≤ (2 * (1 + squared_norm_sum_main_multivariable_approximation ξ)) ^ N * (1 + squared_norm_sum_main_multivariable_approximation z) ^ N := by
  have hw : ∀ w : complex_vector_main_multivariable_approximation d, ‖monomial_eval_bounded_degree_monomials_and_linear_independence α w‖ ^ 2 ≤ (1 + squared_norm_sum_main_multivariable_approximation w) ^ (∑ i, α i) := by
    intro w
    rw [monomial_eval_bounded_degree_monomials_and_linear_independence, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : ‖w i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation w := by
      unfold squared_norm_sum_main_multivariable_approximation
      exact Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    linarith
  have h2 : 1 + squared_norm_sum_main_multivariable_approximation (z - ξ) ≤ 2 * (1 + squared_norm_sum_main_multivariable_approximation ξ) * (1 + squared_norm_sum_main_multivariable_approximation z) := by
    have h3 : squared_norm_sum_main_multivariable_approximation (z - ξ) ≤ 2 * squared_norm_sum_main_multivariable_approximation z + 2 * squared_norm_sum_main_multivariable_approximation ξ := by
      unfold squared_norm_sum_main_multivariable_approximation
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := norm_sub_le (z i) (ξ i)
      have h0 : 0 ≤ ‖(z - ξ) i‖ := norm_nonneg _
      simp only [Pi.sub_apply] at h0 ⊢
      nlinarith [norm_nonneg (z i), norm_nonneg (ξ i), sq_nonneg (‖z i‖ - ‖ξ i‖)]
    nlinarith [nonneg_valuation_dimension_and_covering_bounds z, nonneg_valuation_dimension_and_covering_bounds ξ, mul_nonneg (nonneg_valuation_dimension_and_covering_bounds z) (nonneg_valuation_dimension_and_covering_bounds ξ)]
  calc ‖monomial_eval_bounded_degree_monomials_and_linear_independence α (z - ξ)‖ ^ 2 ≤ (1 + squared_norm_sum_main_multivariable_approximation (z - ξ)) ^ (∑ i, α i) := hw _
    _ ≤ (1 + squared_norm_sum_main_multivariable_approximation (z - ξ)) ^ N := pow_le_pow_right₀ (by linarith [nonneg_valuation_dimension_and_covering_bounds (z - ξ)]) hα
    _ ≤ (2 * (1 + squared_norm_sum_main_multivariable_approximation ξ) * (1 + squared_norm_sum_main_multivariable_approximation z)) ^ N := pow_le_pow_left₀ (by linarith [nonneg_valuation_dimension_and_covering_bounds (z - ξ)]) h2 _
    _ = (2 * (1 + squared_norm_sum_main_multivariable_approximation ξ)) ^ N * (1 + squared_norm_sum_main_multivariable_approximation z) ^ N := mul_pow _ _ _

private theorem product_in_sublevel_space {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {f g : X → ℂ} {φ ψ : X → ℝ}
    (hf : f ∈ U.cauchy_bounded_distance φ) (hg : U.holomorphic_on_chart g) (hgb : ∃ C : ℝ, ∀ y ∈ U.Ω, ‖g y‖ ^ 2 ≤ C * Real.exp (ψ y)) :
    (fun y => f y * g y) ∈ U.cauchy_bounded_distance (φ + ψ) := by
  obtain ⟨hfh, rational_in_zmultiples_implies_zero, C₁, hC₁⟩ := hf
  obtain ⟨C₂, hC₂⟩ := hgb
  refine ⟨fun O τ hτ => (hfh O τ hτ).mul (hg O τ hτ), fun y hy => by simp [rational_in_zmultiples_implies_zero y hy], C₁ * C₂, fun y hy => ?_⟩
  have h1 := hC₁ y hy
  have h2 := hC₂ y hy
  rw [norm_mul, mul_pow, Pi.add_apply, Real.exp_add]
  calc ‖f y‖ ^ 2 * ‖g y‖ ^ 2 ≤ (C₁ * Real.exp (φ y)) * (C₂ * Real.exp (ψ y)) :=
        mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
    _ = C₁ * C₂ * (Real.exp (φ y) * Real.exp (ψ y)) := by ring

private theorem power_preserves_weighted_class {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {f : X → ℂ} {φ : X → ℝ}
    (hf : f ∈ U.cauchy_bounded_distance φ) (p : ℕ) (hp : 0 < p) : (fun y => f y ^ p) ∈ U.cauchy_bounded_distance ((p : ℝ) • φ) := by
  obtain ⟨hfh, rational_in_zmultiples_implies_zero, C, hC⟩ := hf
  refine ⟨fun O τ hτ => (hfh O τ hτ).pow p, fun y hy => by simp [rational_in_zmultiples_implies_zero y hy, hp.ne'], C ^ p, fun y hy => ?_⟩
  rw [norm_pow, ← pow_mul, pow_mul', Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hC y hy) _

private theorem bounded_by_continuous_on_weighted_class {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {f : X → ℂ} (c : ℕ)
    (hf : f ∈ U.cauchy_bounded_distance ((c : ℝ) • U.α)) :
    ∃ B : complex_vector_main_multivariable_approximation n → ℝ, Continuous B ∧ ∀ y ∈ U.Ω, ‖f y‖ ≤ B (U.p y) := by
  obtain ⟨-, -, C, hC⟩ := hf
  refine ⟨fun ζ => 1 + C * (1 + squared_norm_sum_main_multivariable_approximation ζ) ^ c, by unfold squared_norm_sum_main_multivariable_approximation; fun_prop, fun y hy => ?_⟩
  have h1 := hC y hy
  have h2 : Real.exp (((c : ℝ) • U.α) y) = (1 + squared_norm_sum_main_multivariable_approximation (U.p y)) ^ c := by
    rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, structure_with_polynomial_data.α, Real.exp_log (by linarith [nonneg_valuation_dimension_and_covering_bounds (U.p y)])]
  rw [h2] at h1
  nlinarith [sq_nonneg (‖f y‖ - 1)]

private theorem monomial_shift_weighted_bound {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) (hl : entropy_admissibility) (hU : U.valid_branch_chart)
    {N : ℕ} (α : Fin n →₀ ℕ) (hα : ∑ i, α i ≤ N) (ξ : complex_vector_main_multivariable_approximation n) :
    U.holomorphic_on_chart (fun y => monomial_eval_bounded_degree_monomials_and_linear_independence α (U.p y - ξ)) ∧
      ∃ C : ℝ, ∀ y ∈ U.Ω, ‖monomial_eval_bounded_degree_monomials_and_linear_independence α (U.p y - ξ)‖ ^ 2 ≤ C * Real.exp (((N : ℝ) • U.α) y) := by
  refine ⟨?_, (2 * (1 + squared_norm_sum_main_multivariable_approximation ξ)) ^ N, fun y _ => ?_⟩
  · have h := ((hl.weakly_differentiable_of_norm_bounded n X U hU).1 (∏ i, (MvPolynomial.X i - MvPolynomial.C (ξ i)) ^ (α i))).1
    have heq : (fun y => MvPolynomial.eval (U.p y) (∏ i, (MvPolynomial.X i - MvPolynomial.C (ξ i)) ^ (α i))) =
        fun y => monomial_eval_bounded_degree_monomials_and_linear_independence α (U.p y - ξ) := by
      funext y; simp [monomial_eval_bounded_degree_monomials_and_linear_independence]
    rwa [heq] at h
  · rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, structure_with_polynomial_data.α, Real.exp_log (by linarith [nonneg_valuation_dimension_and_covering_bounds (U.p y)])]
    exact monomial_norm_bound_valuation_dimension_and_covering_bounds α hα _ _

theorem main_result_placeholder : prop_n_analytic_approximation_and_vanishing := by
  intro hl hc _ n μ r X _ U Λ ξ hU hΛ hξ
  classical
  have hS : U.valid_branch_chart := hU.1
  have hαt : U.HasGoodLimit U.α := Submodule.subset_span (hl.weakly_differentiable_of_norm_bounded (n + 1) X U hS).2.2.2.2.2.2.1
  choose hΔ k hk σ' h_sigma_prime xi_witness_2 h_sigma_prop_6 using hξ
  set K₀ := ∏ i, k i with hK₀
  have k0_pos : 0 < K₀ := Finset.prod_pos fun i _ => hk i
  have hex : ∀ i, k i * (K₀ / k i) = K₀ := fun i => Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have h_k0_div_pos : ∀ i, 0 < K₀ / k i := fun i => by
    rcases Nat.eq_zero_or_pos (K₀ / k i) with h | h
    · have := hex i; rw [h, mul_zero] at this; omega
    · exact h
  have hball : ∀ i, ∃ ρ > 0, ∀ ζ ∈ ball (ξ i) ρ, MvPolynomial.eval ζ U.Δ ≠ 0 := fun i =>
    Metric.isOpen_iff.1 (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) (ξ i) (hΔ i)
  choose ρ hρ h_rho_prop using hball
  have h_approx_cond_2 := (hl.lintegral_tsum_ite_eq_change_of_vars (n + 1) X U hS).2.2.1
  choose σ hσ hbij using fun i => h_approx_cond_2 (ball (ξ i) (ρ i)) isOpen_ball (convex_ball _ _) (h_rho_prop i)
  have existence_special_eigenvector : ∀ i b, σ i b (ξ i) ∈ U.fiber_of_p (ξ i) := fun i b =>
    ⟨((hσ i b).2.2 (ξ i) (mem_ball_self (hρ i))).1, ((hσ i b).2.2 (ξ i) (mem_ball_self (hρ i))).2⟩
  obtain ⟨c, hsep⟩ := hc.separation (n + 1) X U hS
  choose e e_in_finite_type he1 he0 using fun i b => hsep (σ i b (ξ i)) (existence_special_eigenvector i b).1
  have e_prime_pos : ∀ i a b, e i a (σ i b (ξ i)) = if a = b then 1 else 0 := by
    intro i a b
    by_cases hab : a = b
    · subst hab; simp [he1]
    · simp only [hab, ↓reduceIte]
      refine he0 i a _ ⟨(existence_special_eigenvector i b).1, ?_⟩ fun h => hab ?_
      · rw [(existence_special_eigenvector i a).2]; exact (existence_special_eigenvector i b).2
      · exact ((hbij i (ξ i) (mem_ball_self (hρ i))).injOn (Set.mem_univ b) (Set.mem_univ a) h).symm
  choose B hBc b_le_g_sub_u using fun i a => bounded_by_continuous_on_weighted_class U c (e_in_finite_type i a)
  have hφ : U.HasGoodLimit (Λ + (μ : ℝ) • U.α) := Submodule.add_mem _ hΛ (Submodule.smul_mem _ _ hαt)
  refine lower_bound_on_invariant U hl hS _ hφ _ K₀ c k0_pos fun m hm => ?_
  set N := m * K₀ * μ with hN
  let s : Fin r → X → ℂ := fun i y => σ' i y ^ (m * (K₀ / k i))
  have aeval_membership : ∀ i, s i ∈ U.cauchy_bounded_distance (((m * K₀ : ℕ) : ℝ) • Λ) := by
    intro i
    have h := power_preserves_weighted_class U (h_sigma_prime i) (m * (K₀ / k i)) (Nat.mul_pos hm (h_k0_div_pos i))
    have hw : ((m * (K₀ / k i) : ℕ) : ℝ) • ((k i : ℝ) • Λ) = ((m * K₀ : ℕ) : ℝ) • Λ := by
      have main_conjunction_third_group_holds : m * (K₀ / k i) * k i = m * K₀ := by rw [mul_assoc, mul_comm (K₀ / k i), hex i]
      rw [smul_smul, ← Nat.cast_mul, main_conjunction_third_group_holds]
    rwa [hw] at h
  have hs0 : ∀ i b, s i (σ i b (ξ i)) ≠ 0 := fun i b => pow_ne_zero _ (xi_witness_2 i _ (existence_special_eigenvector i b))
  have integrality_under_hasse_derivative_property : ∀ i j, i < j → U.witt_vanishing_criterion (s j) (ξ i) N := by
    intro i j hij
    obtain ⟨C, hC⟩ := h_sigma_prop_6 j i hij
    refine ⟨C ^ (m * (K₀ / k j)), ?_⟩
    filter_upwards [hC] with ζ hζ y hy
    have h1 := hζ y hy
    simp only [s, norm_pow]
    calc ‖σ' j y‖ ^ (m * (K₀ / k j)) ≤ (C * ‖ζ - ξ i‖ ^ (k j * μ)) ^ (m * (K₀ / k j)) :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = C ^ (m * (K₀ / k j)) * ‖ζ - ξ i‖ ^ N := by
          rw [mul_pow, ← pow_mul, hN]
          congr 2
          conv_rhs => rw [← hex j]
          ring
  have hli := linear_independence_of_partition_unity_functions U N ξ (fun i => ball (ξ i) (ρ i)) σ hσ (fun i => mem_ball_self (hρ i))
    s (fun i => (aeval_membership i).1) hs0 integrality_under_hasse_derivative_property e (fun i a => (e_in_finite_type i a).1) e_prime_pos B hBc b_le_g_sub_u
  set ψ : X → ℝ := ((m * K₀ : ℕ) : ℝ) • (Λ + (μ : ℝ) • U.α) + (c : ℝ) • U.α with hψ
  have h_tendsto : U.HasGoodLimit ψ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hαt)
  have hmem : ∀ x : Fin r × Fin U.max_fiber_cardinality × bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence (n + 1) N,
      (fun y => s x.1 y * e x.1 x.2.1 y * monomial_eval_bounded_degree_monomials_and_linear_independence x.2.2.1 (U.p y - ξ x.1)) ∈ U.cauchy_bounded_distance ψ := by
    intro x
    have total_coeff_degree : ∑ i, x.2.2.1 i ≤ N := ((mem_bounded_degree_iff_bounded_degree_monomials_and_linear_independence _).1 x.2.2.2).le
    obtain ⟨h_house_bound_m, hmb⟩ := monomial_shift_weighted_bound U hl hS x.2.2.1 total_coeff_degree (ξ x.1)
    obtain ⟨-, -, number_field_discriminant_height_bounds, hCe⟩ := e_in_finite_type x.1 x.2.1
    have h := product_in_sublevel_space U (product_in_sublevel_space U (aeval_membership x.1) (e_in_finite_type x.1 x.2.1).1 ⟨number_field_discriminant_height_bounds, hCe⟩) h_house_bound_m hmb
    have hw : ((m * K₀ : ℕ) : ℝ) • Λ + (c : ℝ) • U.α + (N : ℝ) • U.α = ψ := by
      funext y; simp only [hψ, hN, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rwa [hw] at h
  have hcard := card_bound_by_sublevel_dim U hl hS h_tendsto _ hli hmem
  have h_factorization_11 := power_bound_by_multichoose (n + 1) N (Nat.succ_pos n)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard
  have logHeight_nat_bound : r * U.max_fiber_cardinality * μ ^ (n + 1) * (m * K₀) ^ (n + 1) ≤ (n + 1).factorial * dim (U.cauchy_bounded_distance ψ) := by
    calc r * U.max_fiber_cardinality * μ ^ (n + 1) * (m * K₀) ^ (n + 1) = r * U.max_fiber_cardinality * N ^ (n + 1) := by rw [hN]; ring
      _ ≤ r * U.max_fiber_cardinality * ((n + 1).factorial * (bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence (n + 1) N).card) := Nat.mul_le_mul_left _ h_factorization_11
      _ = (n + 1).factorial * (r * (U.max_fiber_cardinality * (bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence (n + 1) N).card)) := by ring
      _ ≤ (n + 1).factorial * dim (U.cauchy_bounded_distance ψ) := Nat.mul_le_mul_left _ hcard
  exact_mod_cast logHeight_nat_bound

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds

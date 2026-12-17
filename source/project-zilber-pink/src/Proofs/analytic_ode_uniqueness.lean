import Mathlib
import Proofs.analytic_ode_continuation
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private lemma analytic_composition_linear_map_symmetric_matrix_foundation_2 {d n : Type} [Fintype d] [Fintype n] (φ : Matrix n n ℂ →ₗ[ℂ] ℂ)
    (f : (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (u : ℂ) (ha : AnalyticAt ℂ a u)
    (hf : ∀ p q, AnalyticAt ℂ (fun w => f w p q) (a u)) :
    AnalyticAt ℂ (fun s => φ (f (a s))) u := by
  classical
  have hsum : (fun s => φ (f (a s))) =
      fun s => ∑ p, ∑ q, f (a s) p q * φ (Matrix.single p q 1) := by
    funext s
    conv_lhs => rw [Matrix.matrix_eq_sum_single (f (a s))]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hsum]
  refine Finset.analyticAt_fun_sum _ fun p _ => Finset.analyticAt_fun_sum _ fun q _ => ?_
  exact ((hf p q).comp ha).mul analyticAt_const

private lemma derivative_composition_linear_map {d n : Type} [Fintype d] [DecidableEq d] [Fintype n]
    (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) (f : (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (u : ℂ)
    (ha : ∀ i, DifferentiableAt ℂ (fun t => a t i) u)
    (hf : ∀ p q, DifferentiableAt ℂ (fun w => f w p q) (a u)) :
    HasDerivAt (fun s => φ (f (a s)))
      (φ (∑ i, deriv (fun t => a t i) u • matrix_fderiv ℂ f (a u) (Pi.single i 1))) u := by
  classical
  have hsum : ∀ M : Matrix n n ℂ, φ M = ∑ p, ∑ q, M p q * φ (Matrix.single p q 1) := by
    intro M
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hda : HasDerivAt a (∑ i, deriv (fun t => a t i) u • Pi.single i 1) u := by
    have hd : DifferentiableAt ℂ a u := differentiableAt_pi.2 ha
    convert hd.hasDerivAt using 1
    rw [deriv_pi ha]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [show (fun s => φ (f (a s))) = fun s => ∑ p, ∑ q, f (a s) p q * φ (Matrix.single p q 1) from
    funext fun s => hsum _, hsum (∑ i, _)]
  refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ?_
  convert ((hf p q).hasFDerivAt.comp_hasDerivAt u hda).mul_const (φ (Matrix.single p q 1)) using 1
  congr 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_sum, map_smul, smul_eq_mul]
  rfl

private lemma fderiv_sum_product_rule {d n κ : Type} [Fintype d] [Fintype n] [Fintype κ]
    (g : (d → ℂ) → Matrix n n ℂ) (ν : κ → (d → ℂ) → ℂ) (h : κ → (d → ℂ) → Matrix n n ℂ) (w v : d → ℂ)
    (hg : g =ᶠ[𝓝 w] fun x => ∑ k, ν k x • h k x) (hν : ∀ k, DifferentiableAt ℂ (ν k) w)
    (hh : ∀ k p q, DifferentiableAt ℂ (fun x => h k x p q) w) :
    matrix_fderiv ℂ g w v = ∑ k, fderiv ℂ (ν k) w v • h k w + ∑ k, ν k w • matrix_fderiv ℂ (h k) w v := by
  ext p q
  have hpq : (fun x => g x p q) =ᶠ[𝓝 w] fun x => ∑ k, ν k x * h k x p q :=
    hg.mono fun x hx => by simp [hx, Matrix.sum_apply]
  have H : HasFDerivAt (fun x => ∑ k, ν k x * h k x p q)
      (∑ k, (ν k w • fderiv ℂ (fun x => h k x p q) w + h k w p q • fderiv ℂ (ν k) w)) w :=
    HasFDerivAt.fun_sum fun k _ => (hν k).hasFDerivAt.mul (hh k p q).hasFDerivAt
  simp only [matrix_fderiv, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    hpq.fderiv_eq, H.fderiv, _root_.sum_apply, _root_.add_apply,
    _root_.smul_apply, Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma derivative_dependent_basis_formula {d n : Type} [Fintype d] [DecidableEq d] [Fintype n]
    (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) (ω : d → (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (u : ℂ) (K : Finset d)
    (μ : d → K → (d → ℂ) → ℂ) (ha : ∀ i, DifferentiableAt ℂ (fun t => a t i) u)
    (hω : ∀ i p q, DifferentiableAt ℂ (fun w => ω i w p q) (a u))
    (hμ : ∀ i k, DifferentiableAt ℂ (μ i k) (a u))
    (hrep : ∀ᶠ w in 𝓝 (a u), ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w)
    (hli : LinearIndependent ℂ (fun k : K => ω k.1 (a u)))
    (h0 : ∑ i, deriv (fun t => a t i) u • ω i (a u) = 0)
    (hsym : ∀ j, ∑ i, deriv (fun t => a t i) u •
      (matrix_fderiv ℂ (ω j) (a u) (Pi.single i 1) - matrix_fderiv ℂ (ω i) (a u) (Pi.single j 1)) = 0) (k : K) :
    deriv (fun s => φ (ω k.1 (a s))) u = ∑ l : K,
      (∑ i, deriv (fun t => a t i) u * fderiv ℂ (μ i l) (a u) (Pi.single k.1 1)) * φ (ω l.1 (a u)) := by
  classical
  rw [(derivative_composition_linear_map φ (ω k.1) a u ha (hω k.1)).deriv]
  have hswap : ∑ i, deriv (fun t => a t i) u • matrix_fderiv ℂ (ω k.1) (a u) (Pi.single i 1) =
      ∑ i, deriv (fun t => a t i) u • matrix_fderiv ℂ (ω i) (a u) (Pi.single k.1 1) := by
    have := hsym k.1
    simp only [smul_sub, Finset.sum_sub_distrib] at this
    exact sub_eq_zero.1 this
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ l : K, ∑ i, deriv (fun t => a t i) u * μ i l (a u) = 0 := by
    have h1 : ∑ l : K, (∑ i, deriv (fun t => a t i) u * μ i l (a u)) • ω l.1 (a u) = 0 := by
      rw [← h0]
      simp_rw [Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrep.self_of_nhds i, Finset.smul_sum]
    exact Fintype.linearIndependent_iff.1 hli _ h1
  have H_product_rule : ∀ i, matrix_fderiv ℂ (ω i) (a u) (Pi.single k.1 1) =
      ∑ l : K, fderiv ℂ (μ i l) (a u) (Pi.single k.1 1) • ω l.1 (a u) +
        ∑ l : K, μ i l (a u) • matrix_fderiv ℂ (ω l.1) (a u) (Pi.single k.1 1) := fun i =>
    fderiv_sum_product_rule (ω i) (μ i) (fun l => ω l.1) (a u) (Pi.single k.1 1)
      (hrep.mono fun _ hx => hx i) (hμ i) (fun l => hω l.1)
  rw [hswap, Finset.sum_congr rfl fun i _ => by rw [H_product_rule i]]
  simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset K))
    (f := fun i l =>
      (deriv (fun t => a t i) u * μ i l (a u)) • matrix_fderiv ℂ (ω l.1) (a u) (Pi.single k.1 1))]
  simp only [← Finset.sum_smul, house_zero_eq_zero_house_function_and_theta_polynomials, zero_smul, Finset.sum_const_zero, add_zero, map_sum,
    map_smul, smul_eq_mul]

theorem ode_uniqueness_implies_weighted_norm_monotonicity : main_theorem_hypotheses_c := by
  intro hB0 d n _ _ _ ω a double_submodule_via_product K μ ha hω hμ hbasis h_basis_4
  classical
  set V := Submodule.span ℂ (Set.range fun i => ω i (a double_submodule_via_product))
  let b := Module.finBasis ℂ (Matrix n n ℂ ⧸ V)
  have hai : ∀ i, AnalyticAt ℂ (fun t => a t i) double_submodule_via_product := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt _).comp ha
  have analytic_at_point : ∀ i p q, AnalyticAt ℂ (fun w => ω i w p q) (a double_submodule_via_product) := fun i p q =>
    hω i p q (a double_submodule_via_product) rfl
  have box_extension_bound : ∀ᶠ u in 𝓝 double_submodule_via_product, (∀ i, AnalyticAt ℂ (fun t => a t i) u) ∧
      (∀ i p q, AnalyticAt ℂ (fun w => ω i w p q) (a u)) ∧ (∀ i k, AnalyticAt ℂ (μ i k) (a u)) ∧
      ∀ᶠ w in 𝓝 (a u), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧
        ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w := by
    have h1 := Filter.eventually_all.2 fun i => (hai i).eventually_analyticAt
    have h2 := (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun p =>
      Filter.eventually_all.2 fun q => (analytic_at_point i p q).eventually_analyticAt).and
      ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k =>
        (hμ i k).eventually_analyticAt).and (eventually_eventually_nhds.2 hbasis))
    filter_upwards [h1, ha.continuousAt.eventually h2] with u h_first_component_10 h2u
    exact ⟨h_first_component_10, h2u.1, h2u.2.1, h2u.2.2⟩
  set A : ℂ → K → K → ℂ := fun t k l =>
    ∑ i, deriv (fun s => a s i) t * fderiv ℂ (μ i l) (a t) (Pi.single k.1 1)
  have hA : ∀ k l, AnalyticAt ℂ (fun t => A t k l) double_submodule_via_product := by
    intro k l
    refine Finset.analyticAt_fun_sum _ fun i _ => (hai i).deriv.mul ?_
    have hd : AnalyticAt ℂ (fun t => fderiv ℂ (μ i l) (a t)) double_submodule_via_product := (hμ i l).fderiv.comp ha
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k.1 (1 : ℂ))).analyticAt _).comp hd
  have key : ∀ m, ∀ᶠ u in 𝓝 double_submodule_via_product, ∀ k : K, b.coord m (V.mkQ (ω k.1 (a u))) = 0 := by
    intro m
    set φ : Matrix n n ℂ →ₗ[ℂ] ℂ := (b.coord m).comp V.mkQ with hφ
    refine (hB0 K (fun u k => φ (ω k.1 (a u))) A double_submodule_via_product
      (fun k => analytic_composition_linear_map_symmetric_matrix_foundation_2 φ _ a double_submodule_via_product ha (analytic_at_point k.1)) hA ?_ ?_).mono
      fun u hu k => congrFun hu k
    · filter_upwards [box_extension_bound, h_basis_4] with u hu hu'
      obtain ⟨h1, h2, h3, h4⟩ := hu
      intro k
      exact derivative_dependent_basis_formula φ ω a u K μ (fun i => (h1 i).differentiableAt)
        (fun i p q => (h2 i p q).differentiableAt) (fun i k => (h3 i k).differentiableAt)
        (h4.mono fun _ h => h.2) h4.self_of_nhds.1 hu'.1 hu'.2 k
    · funext k
      have hk : V.mkQ (ω k.1 (a double_submodule_via_product)) = 0 :=
        (Submodule.Quotient.mk_eq_zero V).2 (Submodule.subset_span ⟨k.1, rfl⟩)
      simp [hφ, hk]
  filter_upwards [Filter.eventually_all.2 key, ha.continuousAt.eventually hbasis] with u hu hb j
  rw [hb.2 j]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  have hq : V.mkQ (ω k.1 (a u)) = 0 := b.ext_elem fun m => by simpa using hu m k
  simpa using hq

end matrix_quadratic_form_bounds.good_uniformization_hypotheses

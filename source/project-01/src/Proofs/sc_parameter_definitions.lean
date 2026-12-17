module

public import Proofs.probabilistic_independence_bounds_2
public import Proofs.rational_approximation
public import Proofs.approximation_valuation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

namespace Sc
def weight_function_sieve_bilinear_intersection_axioms (s : Sc) (n C₀ k : ℕ) : ℕ := s.lift_to_extended_index n C₀ ^ k + 2
instance (s : Sc) (n C₀ k : ℕ) : NeZero (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) := ⟨Nat.succ_ne_zero _⟩
theorem sc_lower_bound_sc_parameter_definitions (s : Sc) (n C₀ k : ℕ) : 2 ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ k := Nat.le_add_left _ _
def s_eq_lam (s : Sc) : ℝ≥0 := s.lam.toNNReal
def sq_2 (s : Sc) (r : ℕ) : ℝ≥0 := (s.t ^ r).toNNReal
def coefficient_true_branch (s : Sc) (c : ℕ) : ℝ≥0 := (s.sc_inv_lam_pow_c c).toNNReal
def sc_J_pow_floor (s : Sc) (C₀ : ℕ) : ℕ := ⌊s.J ^ (3 * C₀)⌋₊
end Sc
def ex (n j : ℕ) : ℕ := 50 + 2 * (n - j)
def fin_succ_cast_to_field (K : Type) [Field K] {m : ℕ} (i : Fin (m + 1)) : K := (((i : ℕ) + 1 : ℕ) : K)
def Box.Box_g6_eval {q q' : ℕ} (B : Box q q') : product_finite_type → ZMod q := loc_rename (B.g 6) B.X

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η : ℝ} (T : bounded_computable_fn W n lam η)
variable {q : ℕ} [NeZero q]

structure approx_condition_A (j : ℕ) (δ : ℝ) (yo : (product_finite_type → ZMod q) → W.M.F) : Prop where
  eqv : Eqv yo
  eval_composed_with_w_nonzero : ∀ X, proper_analytic_action_data X → approximate_independence_bound δ (T.q j) X (fun x => (x.val : ZMod (p ^ n))) (yo X)
  up : pairwise_approximate_independence δ yo fun X => epsilon_bound_v2 η lam • algebraic_zeros_property W X
def equivariant_projection (s : Sc) (j : ℕ) (δ : ℝ) (q' : ℕ) [NeZero q'] (yo : (product_finite_type → ZMod q) → W.M.F) : Prop :=
  ∀ (X : product_finite_type → ZMod q) (Y : product_finite_type → ZMod q') (E : product_finite_type → ZMod (p ^ n)), proper_analytic_action_data (computable_pair_computable_function_closure_5_2 X Y) → zmod_equidistribution_main s E (term_inv Y) →
    dist (yo (poly_aeval X fun ω => p * term_inv Y ω) ⊞₂ epsilon_bound_v2 η lam • T.G j E) (yo X ⊞₂ epsilon_bound_v2 η lam • T.G j E) ≤ δ
structure approx_condition_C (j : ℕ) (δ m : ℝ) (yo : (product_finite_type → ZMod q) → W.M.F) : Prop where
  one : ∀ (X : product_finite_type → ZMod q) (V : product_finite_type → ℤ), proper_analytic_action_data X → Indep X V → (∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) →
    dist (yo (poly_aeval X V)) (yo X) ≤ δ
  two : ∀ (X : product_finite_type → ZMod q) (E : product_finite_type → ZMod (p ^ n)), proper_analytic_action_data (computable_pair_computable_function_closure_5_2 X E) →
    dist (yo (poly_aeval X fun ω => -(p * term_inv E ω)) ⊞₂ epsilon_bound_v2 η lam • T.G j E) (yo X ⊞₂ epsilon_bound_v2 η lam • T.G j E) ≤ δ
structure approx_condition_D (j : ℕ) (δ : ℝ) (yh : (product_finite_type → ZMod (p ^ n)) → W.M.F) : Prop where
  eqv : Eqv yh
  up : pairwise_approximate_independence δ yh fun E => lam.toNNReal • algebraic_zeros_property W E
  low : pairwise_approximate_independence δ (fun E => lam.toNNReal • T.G (j + 1) E) yh
  high : pairwise_approximate_independence δ yh fun E => lam.toNNReal • T.f j E
def box_theta_transform {q q' : ℕ} (θ : ℝ≥0) (B : Box q q') (z : W.M.F) : W.M.F :=
  step_indicator_diff_orthogonal_pair_lattice_steps W θ (morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) (fun v => B.g (degree_triple v) • z) 6)

variable {T}
theorem approx_condition_A.mono {j δ δ'} {yo : (product_finite_type → ZMod q) → W.M.F} (h : approx_condition_A T j δ yo) (hδ : δ ≤ δ') : approx_condition_A T j δ' yo :=
  ⟨h.eqv, fun X hX E hE hi => (h.eval_composed_with_w_nonzero X hX E hE hi).trans hδ, fun E E' hE => (h.up E E' hE).trans hδ⟩
theorem equivariant_projection.mono {s j δ δ' q'} [NeZero q'] {yo : (product_finite_type → ZMod q) → W.M.F} (h : equivariant_projection T s j δ q' yo) (hδ : δ ≤ δ') :
    equivariant_projection T s j δ' q' yo := fun X Y E h₁ h₂ => (h X Y E h₁ h₂).trans hδ
theorem approx_condition_C.mono {j δ δ' m} {yo : (product_finite_type → ZMod q) → W.M.F} (h : approx_condition_C T j δ m yo) (hδ : δ ≤ δ') :
    approx_condition_C T j δ' m yo :=
  ⟨fun X V h₁ h₂ h₃ => (h.one X V h₁ h₂ h₃).trans hδ, fun X E h₁ => (h.two X E h₁).trans hδ⟩
theorem approx_condition_D.mono {j δ δ'} {yh : (product_finite_type → ZMod (p ^ n)) → W.M.F} (h : approx_condition_D T j δ yh) (hδ : δ ≤ δ') : approx_condition_D T j δ' yh :=
  ⟨h.eqv, fun E E' hE => (h.up E E' hE).trans hδ, fun E E' hE => (h.low E E' hE).trans hδ,
    fun E E' hE => (h.high E E' hE).trans hδ⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds

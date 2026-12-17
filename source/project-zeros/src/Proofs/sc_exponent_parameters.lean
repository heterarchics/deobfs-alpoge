module

public import Proofs.probabilistic_independence_bounds
public import Proofs.rational_approximation_bounds
public import Proofs.probabilistic_independence_bounds_3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

namespace Sc
def S_bound (s : Sc) (n C₀ k : ℕ) : ℕ := s.pred_B n C₀ ^ k + 2
instance (s : Sc) (n C₀ k : ℕ) : NeZero (s.S_bound n C₀ k) := ⟨Nat.succ_ne_zero _⟩
theorem sc_field_size_at_least_two (s : Sc) (n C₀ k : ℕ) : 2 ≤ s.S_bound n C₀ k := le_add_self
def lam_eq (s : Sc) : ℝ≥0 := s.lam.toNNReal
def density_x (s : Sc) (r : ℕ) : ℝ≥0 := (s.t ^ r).toNNReal
def sigma_r_V (s : Sc) (c : ℕ) : ℝ≥0 := (s.sc_inv_lam_pow_c c).toNNReal
def sc_J_pow_floor (s : Sc) (C₀ : ℕ) : ℕ := ⌊s.J ^ (3 * C₀)⌋₊
end Sc
def ex (n j : ℕ) : ℕ := 50 + 2 * (n - j)
def fin_succ_cast_to_field (K : Type) [Field K] {m : ℕ} (i : Fin (m + 1)) : K := (((i : ℕ) + 1 : ℕ) : K)
def Box.Box_g6_eval {q q' : ℕ} (B : Box q q') : product_finite_type → ZMod q := loc_action (B.g 6) B.X

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η : ℝ} (T : flat_sequence W n lam η)
variable {q : ℕ} [NeZero q]

structure approx_condition_A (j : ℕ) (δ : ℝ) (yo : (product_finite_type → ZMod q) → W.M.F) : Prop where
  eqv : Eqv yo
  eval_composed_with_w_nonzero : ∀ X, uniform_random_variable X → approx_shift_invariance δ (T.q j) X (fun x => (x.val : ZMod (p ^ n))) (yo X)
  up : approx_pair_shift_probabilistic_independence_bounds_2 δ yo fun X => epsilon_bound_v2 η lam • kernel_quotient_path_construction W X
def approximation_property_with_shift (s : Sc) (j : ℕ) (δ : ℝ) (q' : ℕ) [NeZero q'] (yo : (product_finite_type → ZMod q) → W.M.F) : Prop :=
  ∀ (X : product_finite_type → ZMod q) (Y : product_finite_type → ZMod q') (E : product_finite_type → ZMod (p ^ n)), uniform_random_variable (shifted_pair X Y) →
    zmod_equidistribution_main s E (lift_vec_to_O Y) →
    dist (yo (shift_label X fun ω => p * lift_vec_to_O Y ω) ⊞₂ epsilon_bound_v2 η lam • T.G j E) (yo X ⊞₂ epsilon_bound_v2 η lam • T.G j E) ≤ δ
structure two_condition_approximation_structure (j : ℕ) (δ m : ℝ) (yo : (product_finite_type → ZMod q) → W.M.F) : Prop where
  one : ∀ (X : product_finite_type → ZMod q) (V : product_finite_type → ℤ), uniform_random_variable X → Indep X V →
    (∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) →
    dist (yo (shift_label X V)) (yo X) ≤ δ
  two : ∀ (X : product_finite_type → ZMod q) (E : product_finite_type → ZMod (p ^ n)), uniform_random_variable (shifted_pair X E) →
    dist (yo (shift_label X fun ω => -(p * lift_vec_to_O E ω)) ⊞₂ epsilon_bound_v2 η lam • T.G j E) (yo X ⊞₂ epsilon_bound_v2 η lam • T.G j E) ≤ δ
structure approx_condition_D (j : ℕ) (δ : ℝ) (yh : (product_finite_type → ZMod (p ^ n)) → W.M.F) : Prop where
  eqv : Eqv yh
  up : approx_pair_shift_probabilistic_independence_bounds_2 δ yh fun E => lam.toNNReal • kernel_quotient_path_construction W E
  low : approx_pair_shift_probabilistic_independence_bounds_2 δ (fun E => lam.toNNReal • T.G (j + 1) E) yh
  high : approx_pair_shift_probabilistic_independence_bounds_2 δ yh fun E => lam.toNNReal • T.f j E
def box_theta_transform {q q' : ℕ} (θ : ℝ≥0) (B : Box q q') (z : W.M.F) : W.M.F :=
  step_indicator_diff_orthogonal_pair_lattice_steps W θ (one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) (fun v => B.g (degree_triple v) • z) 6)

variable {T}
theorem approx_condition_A.mono {j δ δ'} {yo : (product_finite_type → ZMod q) → W.M.F} (h : approx_condition_A T j δ yo) (hδ : δ ≤ δ') :
    approx_condition_A T j δ' yo :=
  ⟨h.eqv, fun X hX E hE hI => (h.eval_composed_with_w_nonzero X hX E hE hI).trans hδ,
    fun E E' hE => (h.up E E' hE).trans hδ⟩
theorem approximation_property_with_shift.mono {s j δ δ' q'} [NeZero q'] {yo : (product_finite_type → ZMod q) → W.M.F} (h : approximation_property_with_shift T s j δ q' yo)
    (hδ : δ ≤ δ') : approximation_property_with_shift T s j δ' q' yo :=
  fun X Y E hU hH => (h X Y E hU hH).trans hδ
theorem two_condition_approximation_structure.mono {j δ δ' m} {yo : (product_finite_type → ZMod q) → W.M.F} (h : two_condition_approximation_structure T j δ m yo)
    (hδ : δ ≤ δ') : two_condition_approximation_structure T j δ' m yo :=
  ⟨fun X V hX hI hV => (h.one X V hX hI hV).trans hδ, fun X E hU => (h.two X E hU).trans hδ⟩
theorem approx_condition_D.mono {j δ δ'} {yh : (product_finite_type → ZMod (p ^ n)) → W.M.F} (h : approx_condition_D T j δ yh) (hδ : δ ≤ δ') :
    approx_condition_D T j δ' yh :=
  ⟨h.eqv, fun E E' hE => (h.up E E' hE).trans hδ, fun E E' hE => (h.low E E' hE).trans hδ,
    fun E E' hE => (h.high E E' hE).trans hδ⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds

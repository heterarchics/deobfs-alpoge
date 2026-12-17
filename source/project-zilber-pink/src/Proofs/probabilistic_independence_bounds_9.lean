module

public import Proofs.probabilistic_independence_4
public import Proofs.rational_approximation_bounds_2
public import Proofs.probabilistic_independence_bounds_4

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (Box zmod_equidistribution_main approx_pair_shift_probabilistic_independence_bounds_2 Sc inv_apply_2 coprimality_of_Z_up)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (iterate_R_ge_two up)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Box
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Box (X Y)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Box
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc (lam)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

namespace Sc
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
def weight_function_sieve_bilinear_intersection_axioms (s : Sc) (n C₀ k : ℕ) : ℕ := s.lift_to_extended_index n C₀ ^ k + 2
instance (s : Sc) (n C₀ k : ℕ) : NeZero (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) := ⟨Nat.succ_ne_zero _⟩
theorem sc_field_size_at_least_two (s : Sc) (n C₀ k : ℕ) : 2 ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ k := le_add_self
def lam_eq (s : Sc) : ℝ≥0 := s.lam.toNNReal
def t_pow_r_eq (s : Sc) (r : ℕ) : ℝ≥0 := (s.t ^ r).toNNReal
def coefficient_true_branch (s : Sc) (c : ℕ) : ℝ≥0 := (s.sc_inv_lam_pow_c c).toNNReal
def sc_J_pow_floor (s : Sc) (C₀ : ℕ) : ℕ := ⌊s.J ^ (3 * C₀)⌋₊
end Sc
def ex (n j : ℕ) : ℕ := 50 + 2 * (n - j)
def fin_succ_cast_to_field (K : Type) [Field K] {m : ℕ} (i : Fin (m + 1)) : K := (((i : ℕ) + 1 : ℕ) : K)
def Box.Box_g6_eval {q q' : ℕ} (B : Box q q') : saturation_set → ZMod q := loc_action (B.g 6) B.X

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η : ℝ} (T : flat_sequence W n lam η)
variable {q : ℕ} [NeZero q]

structure approx_condition_A (j : ℕ) (δ : ℝ) (yo : (saturation_set → ZMod q) → W.M.F) : Prop where
  eqv : Eqv yo
  bounded_of_succ : ∀ X, proper_analytic_action_data X → approx_shift_invariance δ (T.q j) X (fun x => (x.val : ZMod (p ^ n))) (yo X)
  up : approx_pair_shift_probabilistic_independence_bounds_2 δ yo fun X => epsilon_bound_v2 η lam • gamma_condition W X
def equivariant_projection (s : Sc) (j : ℕ) (δ : ℝ) (q' : ℕ) [NeZero q'] (yo : (saturation_set → ZMod q) → W.M.F) : Prop :=
  ∀ (X : saturation_set → ZMod q) (Y : saturation_set → ZMod q') (E : saturation_set → ZMod (p ^ n)), proper_analytic_action_data (pair_height_add X Y) →
    zmod_equidistribution_main s E (inv_apply_2 Y) →
    dist (yo (coprimality_of_Z_up X fun ω => p * inv_apply_2 Y ω) ⊞₂ epsilon_bound_v2 η lam • T.G j E) (yo X ⊞₂ epsilon_bound_v2 η lam • T.G j E) ≤ δ
structure two_condition_approximation_structure (j : ℕ) (δ m : ℝ) (yo : (saturation_set → ZMod q) → W.M.F) : Prop where
  one : ∀ (X : saturation_set → ZMod q) (V : saturation_set → ℤ), proper_analytic_action_data X → Indep X V →
    (∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) →
    dist (yo (coprimality_of_Z_up X V)) (yo X) ≤ δ
  two : ∀ (X : saturation_set → ZMod q) (E : saturation_set → ZMod (p ^ n)), proper_analytic_action_data (pair_height_add X E) →
    dist (yo (coprimality_of_Z_up X fun ω => -(p * inv_apply_2 E ω)) ⊞₂ epsilon_bound_v2 η lam • T.G j E) (yo X ⊞₂ epsilon_bound_v2 η lam • T.G j E) ≤ δ
structure approx_condition_D (j : ℕ) (δ : ℝ) (yh : (saturation_set → ZMod (p ^ n)) → W.M.F) : Prop where
  eqv : Eqv yh
  up : approx_pair_shift_probabilistic_independence_bounds_2 δ yh fun E => lam.toNNReal • gamma_condition W E
  low : approx_pair_shift_probabilistic_independence_bounds_2 δ (fun E => lam.toNNReal • T.G (j + 1) E) yh
  high : approx_pair_shift_probabilistic_independence_bounds_2 δ yh fun E => lam.toNNReal • T.f j E
def box_theta_transform {q q' : ℕ} (θ : ℝ≥0) (B : Box q q') (z : W.M.F) : W.M.F :=
  predicate_monotone_in_radius_v2 W θ (one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) (fun v => B.g (degree_triple v) • z) 6)

variable {T}
theorem approx_condition_A.mono {j δ δ'} {yo : (saturation_set → ZMod q) → W.M.F} (h : approx_condition_A T j δ yo) (hδ : δ ≤ δ') :
    approx_condition_A T j δ' yo :=
  ⟨h.eqv, fun X hX E hE hI => (h.bounded_of_succ X hX E hE hI).trans hδ,
    fun E E' hE => (h.up E E' hE).trans hδ⟩
theorem equivariant_projection.mono {s j δ δ' q'} [NeZero q'] {yo : (saturation_set → ZMod q) → W.M.F} (h : equivariant_projection T s j δ q' yo)
    (hδ : δ ≤ δ') : equivariant_projection T s j δ' q' yo :=
  fun X Y E hU hH => (h X Y E hU hH).trans hδ
theorem two_condition_approximation_structure.mono {j δ δ' m} {yo : (saturation_set → ZMod q) → W.M.F} (h : two_condition_approximation_structure T j δ m yo)
    (hδ : δ ≤ δ') : two_condition_approximation_structure T j δ' m yo :=
  ⟨fun X V hX hI hV => (h.one X V hX hI hV).trans hδ, fun X E hU => (h.two X E hU).trans hδ⟩
theorem approx_condition_D.mono {j δ δ'} {yh : (saturation_set → ZMod (p ^ n)) → W.M.F} (h : approx_condition_D T j δ yh) (hδ : δ ≤ δ') :
    approx_condition_D T j δ' yh :=
  ⟨h.eqv, fun E E' hE => (h.up E E' hE).trans hδ, fun E E' hE => (h.low E E' hE).trans hδ,
    fun E E' hE => (h.high E E' hE).trans hδ⟩
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds

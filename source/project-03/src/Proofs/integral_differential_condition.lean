module
public import Proofs.dual_algebra_valuation

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual.pth_power_valuation
open IntermediateField
open scoped NNReal

namespace dual_def_2

variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F]

theorem kaehler_differential_pow_rule (y : F) (n : ℕ) :
    KaehlerDifferential.D dual_algebraic_closure_Q F (y ^ n) = ((n : F) * y ^ (n - 1)) • KaehlerDifferential.D dual_algebraic_closure_Q F y := by
  rw [Derivation.leibniz_pow, mul_smul, Nat.cast_smul_eq_nsmul]

def good_function_structure_probabilistic_independence_bounds (v : Valuation F ℝ≥0) (N : Submodule v.integer Ω[F⁄dual_algebraic_closure_Q]) (x : F) : Prop :=
  v x ≤ 1 ∧ KaehlerDifferential.D dual_algebraic_closure_Q F x ∈ N

variable {v : Valuation F ℝ≥0} {N : Submodule v.integer Ω[F⁄dual_algebraic_closure_Q]}

theorem smul_by_constant_in_ring {x : F} (hx : v x ≤ 1) {ω : Ω[F⁄dual_algebraic_closure_Q]} (hω : ω ∈ N) : x • ω ∈ N :=
  N.smul_mem (⟨x, (Valuation.mem_integer_iff v x).2 hx⟩ : v.integer) hω

theorem good_function_structure_probabilistic_independence_bounds.add {x z : F} (hx : good_function_structure_probabilistic_independence_bounds v N x) (hz : good_function_structure_probabilistic_independence_bounds v N z) : good_function_structure_probabilistic_independence_bounds v N (x + z) :=
  ⟨(v.map_add x z).trans (max_le hx.1 hz.1), by rw [map_add]; exact N.add_mem hx.2 hz.2⟩

theorem good_function_structure_probabilistic_independence_bounds.mul {x z : F} (hx : good_function_structure_probabilistic_independence_bounds v N x) (hz : good_function_structure_probabilistic_independence_bounds v N z) : good_function_structure_probabilistic_independence_bounds v N (x * z) :=
  ⟨by rw [map_mul]; exact mul_le_one' hx.1 hz.1,
    by rw [Derivation.leibniz]; exact N.add_mem (smul_by_constant_in_ring hx.1 hz.2) (smul_by_constant_in_ring hz.1 hx.2)⟩

theorem approximation_condition_for_constant {c : dual_algebraic_closure_Q} (hc : v (algebraMap dual_algebraic_closure_Q F c) ≤ 1) : good_function_structure_probabilistic_independence_bounds v N (algebraMap dual_algebraic_closure_Q F c) :=
  ⟨hc, by rw [Derivation.map_algebraMap]; exact N.zero_mem⟩

theorem good_function_structure_probabilistic_independence_bounds.pow {x : F} (hx : good_function_structure_probabilistic_independence_bounds v N x) (n : ℕ) : good_function_structure_probabilistic_independence_bounds v N (x ^ n) := by
  induction n with
  | zero => simpa using approximation_condition_for_constant (N := N) (c := 1) (by simp)
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem integral_differential_condition_finset_sum {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ j ∈ s, good_function_structure_probabilistic_independence_bounds v N (f j)) :
    good_function_structure_probabilistic_independence_bounds v N (∑ j ∈ s, f j) :=
  Finset.sum_induction f (good_function_structure_probabilistic_independence_bounds v N) (fun _ _ ha hb => ha.add hb)
    (by simpa using approximation_condition_for_constant (N := N) (c := 0) (by simp)) h

end dual_def_2

open dual_def_2 in
public theorem integral_closure_is_integral_extension : dual_def_2 := by
  intro E F _ _ _ _ _ _ v g p T i y β h_witness_70 hfin hT hy hβ heq hrep
  set valuation_subring_integral : Fin g → F := algebraMap E F ∘ T with valuation_subring_integral_2
  set T' : Fin g → F := Function.update valuation_subring_integral i y with hT'
  let N : Submodule v.integer Ω[F⁄dual_algebraic_closure_Q] := Submodule.span v.integer (Set.range fun k => KaehlerDifferential.D dual_algebraic_closure_Q F (T' k))
  have hmem : ∀ k, v (T' k) ≤ 1 := by
    intro k
    by_cases hk : k = i
    · subst hk; simpa [hT'] using hy
    · simpa [hT', Function.update_of_ne hk, valuation_subring_integral_2, Valuation.comap_apply] using hT.mem k
  have good_func_all_k : ∀ k, good_function_structure_probabilistic_independence_bounds v N (T' k) := fun k => ⟨hmem k, Submodule.subset_span ⟨k, rfl⟩⟩
  have probabilistic_independence : good_function_structure_probabilistic_independence_bounds v N y := by simpa [hT'] using good_func_all_k i
  have h_prob_independence_3 : good_function_structure_probabilistic_independence_bounds v N (valuation_subring_integral i) := by
    have : valuation_subring_integral i = algebraMap E F (T i) := rfl
    rw [this, ← heq]
    exact (probabilistic_independence.pow p).add (integral_differential_condition_finset_sum _ _ fun j hj =>
      (approximation_condition_for_constant (hβ j (Finset.mem_range.1 hj))).mul (probabilistic_independence.pow j))
  have prob_indep_bounds : ∀ k, good_function_structure_probabilistic_independence_bounds v N (valuation_subring_integral k) := by
    intro k
    by_cases hk : k = i
    · subst hk; exact h_prob_independence_3
    · have := good_func_all_k k
      rwa [hT', Function.update_of_ne hk] at this
  have h_good_bounds : ∀ a : E, v (algebraMap E F a) ≤ 1 → good_function_structure_probabilistic_independence_bounds v N (algebraMap E F a) := by
    intro a ha
    obtain ⟨b, hb, hd⟩ := hT.span a (by simpa [Valuation.comap_apply] using ha)
    refine ⟨ha, ?_⟩
    have := congrArg (KaehlerDifferential.map dual_algebraic_closure_Q dual_algebraic_closure_Q E F) hd
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
    rw [this]
    refine N.sum_mem fun k _ => ?_
    rw [← algebraMap_smul F (b k)]
    exact smul_by_constant_in_ring (by simpa [Valuation.comap_apply] using hb k) (prob_indep_bounds k).2
  set h : F := (p : F) * y ^ (p - 1) + ∑ j ∈ Finset.range p, algebraMap dual_algebraic_closure_Q F (β j) * ((j : F) * y ^ (j - 1))
  have h_derivative_extension : KaehlerDifferential.D dual_algebraic_closure_Q F (valuation_subring_integral i) = h • KaehlerDifferential.D dual_algebraic_closure_Q F y := by
    have : valuation_subring_integral i = algebraMap E F (T i) := rfl
    rw [this, ← heq, map_add, map_sum, kaehler_differential_pow_rule, add_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, kaehler_differential_pow_rule]
    simp only [mul_smul]
  have alg_indep_dual : AlgebraicIndependent dual_algebraic_closure_Q valuation_subring_integral :=
    hT.basis.1.map' (f := IsScalarTower.toAlgHom dual_algebraic_closure_Q E F) (algebraMap E F).injective
  have h_schmidt_toolkit : dual_algebraic_independent_finite_adjoin dual_algebraic_closure_Q valuation_subring_integral := by
    refine ⟨alg_indep_dual, ?_⟩
    have := hT.basis.2
    have : Module.Finite (adjoin dual_algebraic_closure_Q (Set.range T)) F := Module.Finite.trans E F
    have e : (adjoin dual_algebraic_closure_Q (Set.range T)).map (IsScalarTower.toAlgHom dual_algebraic_closure_Q E F) = adjoin dual_algebraic_closure_Q (Set.range valuation_subring_integral) := by
      rw [adjoin_map, valuation_subring_integral_2, Set.range_comp]
      rfl
    exact Module.Finite.of_equiv_equiv (((adjoin dual_algebraic_closure_Q (Set.range T)).equivMap
      (IsScalarTower.toAlgHom dual_algebraic_closure_Q E F)).trans (equivOfEq e)).toRingEquiv (RingEquiv.refl F) (RingHom.ext fun _ => rfl)
  set d : Fin g → F := Function.update (fun _ => 1) i h
  have hrel : ∀ k, KaehlerDifferential.D dual_algebraic_closure_Q F (valuation_subring_integral k) =
      ∑ j, Matrix.diagonal d k j • KaehlerDifferential.D dual_algebraic_closure_Q F (T' j) := by
    intro k
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hk : k = i
    · subst hk; simp [d, hT', h_derivative_extension]
    · simp [d, hT', Function.update_of_ne hk]
  have group_convolution_form := (h_witness_70 dual_algebraic_closure_Q F g T').1 1 valuation_subring_integral (Matrix.diagonal d) hrel
  have kernel_nonzero : eval_2 dual_algebraic_closure_Q 1 valuation_subring_integral ≠ 0 := (h_witness_70 dual_algebraic_closure_Q F g valuation_subring_integral).2.1.1 alg_indep_dual
  have hne' : eval_2 dual_algebraic_closure_Q 1 T' ≠ 0 := by
    intro h0
    apply kernel_nonzero
    rw [group_convolution_form]
    simp only [eval_2, one_smul] at h0 ⊢
    rw [h0, smul_zero]
  have h_alg_indep_2 : AlgebraicIndependent dual_algebraic_closure_Q T' := (h_witness_70 dual_algebraic_closure_Q F g T').2.1.2 hne'
  refine ⟨((h_witness_70 dual_algebraic_closure_Q F g valuation_subring_integral).2.2 h_schmidt_toolkit).2.1 T' h_alg_indep_2, hmem, fun f hf => ?_⟩
  obtain ⟨a, rfl, ha⟩ := hrep f hf
  have cone_satisfaction_2 : good_function_structure_probabilistic_independence_bounds v N (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) :=
    integral_differential_condition_finset_sum _ _ fun j _ => (h_good_bounds (a j) (ha j)).mul (probabilistic_independence.pow j)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun v.integer).1 cone_satisfaction_2.2
  exact ⟨fun k => (c k : F), fun k => (c k).2, hc.symm⟩

end bounded_height_framework.gaussian_theta_transformations.Dual.pth_power_valuation

module
public import Proofs.rational_function_eval

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem tensor_valuation_membership {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ regular_span_submodule s S := Submodule.subset_span ⟨r, x, mem_relation_subalgebra.1 hr, hx, rfl⟩

theorem linear_map_preserves_module {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V) {s : OnePoint K}
    {S : Submodule K W} (h : ∀ r ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ regular_span_submodule s S) : f w ∈ N :=
  Submodule.span_induction (fun w hw => by obtain ⟨r, x, hr, hx, rfl⟩ := hw; exact h r (mem_relation_subalgebra.2 hr) x hx)
    (by simp) (fun _ _ _ _ h₁ h₂ => by simpa using N.add_mem h₁ h₂)
    (fun a _ _ h₁ => by rw [LinearMap.map_smul_of_tower]; exact N.smul_mem a h₁) hw

theorem scalar_mul_module_closure {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 s) {w}
    (hw : w ∈ regular_span_submodule s S) : r • w ∈ regular_span_submodule s S :=
  linear_map_preserves_module (r • LinearMap.id) (regular_span_submodule s S) (fun r' hr' x hx => by
    simpa [TensorProduct.smul_tmul'] using tensor_valuation_membership (mul_mem hr hr') hx) hw

theorem endomorphism_base_change_module {s : OnePoint K} {S S' : Submodule K W} (f : Module.End K W) (hf : ∀ x ∈ S, f x ∈ S')
    {w} (hw : w ∈ regular_span_submodule s S) : f.baseChange (RatFunc K) w ∈ regular_span_submodule s S' :=
  linear_map_preserves_module _ _ (fun r hr x hx => by
    simpa [LinearMap.baseChange_tmul] using tensor_valuation_membership hr (hf x hx)) hw

def co (φ : Module.Dual K W) : RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
theorem dual_tensor_evaluation (φ : Module.Dual K W) (r : RatFunc K) (x : W) : co φ (r ⊗ₜ x) = φ x • r := by
  simp [co, LinearMap.liftBaseChange_tmul, Algebra.smul_def, mul_comm]
theorem co_output_in_cone {s : OnePoint K} {S : Submodule K W} (φ : Module.Dual K W) {w} (hw : w ∈ regular_span_submodule s S) :
    co φ w ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 s :=
  linear_map_preserves_module (co φ) (Subalgebra.toSubmodule (main_hypotheses_bundle_automorphic_transfer_framework_2 s)) (fun r hr x _ => by
    rw [dual_tensor_evaluation]; exact Subalgebra.smul_mem _ hr _) hw
theorem co_linear_combination {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    co φ (∑ j, to_mvpolynomial (f j) ⊗ₜ x j) = to_mvpolynomial (∑ j, φ (x j) • f j) := by
  simp only [map_sum, dual_tensor_evaluation]
  exact Finset.sum_congr rfl fun j _ => by simp [Algebra.smul_def, RatFunc.algebraMap_C]

section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem relation_zero_base (c : K) : approximation_at_point_probabilistic_independence_bounds c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
theorem eval_add_add (h : approximation_at_point_probabilistic_independence_bounds c w x) (h' : approximation_at_point_probabilistic_independence_bounds c w' x') : approximation_at_point_probabilistic_independence_bounds c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [TensorProduct.tmul_add, smul_add]; abel⟩
theorem eval_finset_sum_filtration_weighted_representation {J : Type} (s : Finset J) {w : J → RatFunc K ⊗[K] W} {x : J → W}
    (h : ∀ j ∈ s, approximation_at_point_probabilistic_independence_bounds c (w j) (x j)) : approximation_at_point_probabilistic_independence_bounds c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using relation_zero_base c
  | insert j s hj ih =>
    simpa only [Finset.sum_insert hj] using eval_add_add (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem eval_implies_membership (h : approximation_at_point_probabilistic_independence_bounds c w x) : w ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (tensor_valuation_membership (one_mem _) Submodule.mem_top) (scalar_mul_module_closure (mem_subalgebra_at_point c c) hu)
theorem eval_poly_tensor (c : K) (p : K[X]) (x : W) : approximation_at_point_probabilistic_independence_bounds c (to_mvpolynomial p ⊗ₜ[K] x) (p.eval c • x) := by
  refine ⟨to_mvpolynomial (p /ₘ (X - C c)) ⊗ₜ x, tensor_valuation_membership (poly_in_local_ring c _) Submodule.mem_top, ?_⟩
  conv_lhs => rw [← modByMonic_add_div p (X - C c), modByMonic_X_sub_C_eq_C_eval]
  rw [map_add, map_mul, algebraic_map_linear_poly, add_tmul, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  simp [RatFunc.algebraMap_C]
theorem eval_scalar_mul_zero (hw : w ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K W)) : approximation_at_point_probabilistic_independence_bounds c (teichm_ller_lift c • w) 0 :=
    ⟨w, hw, by simp⟩
theorem eval_poly_smul_filtration_weighted_representation (p : K[X]) (h : approximation_at_point_probabilistic_independence_bounds c w x) : approximation_at_point_probabilistic_independence_bounds c (to_mvpolynomial p • w) (p.eval c • x) := by
  obtain ⟨u, hu, rfl⟩ := h
  have h₁ := eval_add_add (eval_poly_tensor c p x) (eval_scalar_mul_zero (scalar_mul_module_closure (poly_in_local_ring c p) hu))
  rw [add_zero] at h₁
  rwa [smul_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_comm]
theorem eval_base_change_end (f : Module.End K W) (h : approximation_at_point_probabilistic_independence_bounds c w x) : approximation_at_point_probabilistic_independence_bounds c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨f.baseChange (RatFunc K) u, endomorphism_base_change_module f (fun _ _ => Submodule.mem_top) hu,
    by simp [LinearMap.baseChange_tmul]⟩
end Val

def transfer_structure_linear_algebra_transfer (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 (c : OnePoint K), ∃ x ∈ z a, w = teichm_ller_lift c ^ (-a) • r ⊗ₜ x}

section transfer_structure_linear_algebra_transfer
variable {c : K} {z z' : ℤ → Submodule K W}
theorem generator_in_filtration (a : ℤ) {r : RatFunc K} (hr : r ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    teichm_ller_lift c ^ (-a) • r ⊗ₜ x ∈ transfer_structure_linear_algebra_transfer c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
theorem neg_power_smul_mem (a : ℤ) {u} (hu : u ∈ regular_span_submodule (c : OnePoint K) (z a)) : teichm_ller_lift c ^ (-a) • u ∈ transfer_structure_linear_algebra_transfer c z :=
  linear_map_preserves_module (teichm_ller_lift c ^ (-a) • LinearMap.id) (transfer_structure_linear_algebra_transfer c z) (fun r hr x hx => by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply] using generator_in_filtration a hr hx) hu
theorem linear_map_mem_of_filtration {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 (c : OnePoint K), ∀ x ∈ z a, teichm_ller_lift c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ transfer_structure_linear_algebra_transfer c z) :
    f w ∈ N :=
  Submodule.span_induction (fun w hw => by obtain ⟨a, r, hr, x, hx, rfl⟩ := hw; rw [map_smul]; exact h a r hr x hx)
    (by simp) (fun _ _ _ _ h₁ h₂ => by simpa using N.add_mem h₁ h₂)
    (fun a _ _ h₁ => by rw [LinearMap.map_smul_of_tower]; exact N.smul_mem a h₁) hw
theorem end_preserves_filtration (f : Module.End K W) (hf : ∀ a, ∀ x ∈ z a, f x ∈ z' a) {w} (hw : w ∈ transfer_structure_linear_algebra_transfer c z) :
    f.baseChange (RatFunc K) w ∈ transfer_structure_linear_algebra_transfer c z' :=
  linear_map_mem_of_filtration _ _ (fun a r hr x hx => by
    simpa [LinearMap.baseChange_tmul] using generator_in_filtration a hr (hf a x hx)) hw
theorem power_smul_mem_top {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ transfer_structure_linear_algebra_transfer c z) :
    teichm_ller_lift c ^ R • w ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K W) :=
  linear_map_mem_of_filtration (teichm_ller_lift c ^ R • LinearMap.id) (regular_span_submodule (c : OnePoint K) ⊤) (fun a r hr x hx => by
    rcases le_or_gt a R with ha | ha
    · rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (ne_zero_filtration_weighted_representation c)]
      exact scalar_mul_module_closure (pow_mem_subalgebra_at_point c (by omega)) (tensor_valuation_membership hr Submodule.mem_top)
    · rw [hz a ha, Submodule.mem_bot] at hx
      simp [hx]) hw
theorem dual_filtration_vanishing (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ transfer_structure_linear_algebra_transfer c z) : teichm_ller_lift c ^ (a - 1) * co φ w ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 (c : OnePoint K) :=
  linear_map_mem_of_filtration (teichm_ller_lift c ^ (a - 1) • co φ) (Subalgebra.toSubmodule (main_hypotheses_bundle_automorphic_transfer_framework_2 (c : OnePoint K))) (fun b r hr x hx => by
    rw [LinearMap.smul_apply, dual_tensor_evaluation, smul_smul, Subalgebra.mem_toSubmodule, smul_eq_mul]
    rcases le_or_gt a b with hb | hb
    · simp [hφ x (anti hb hx)]
    · rw [← zpow_add₀ (ne_zero_filtration_weighted_representation c)]
      exact mul_mem (pow_mem_subalgebra_at_point c (by omega)) (Subalgebra.smul_mem _ hr _)) hw
end transfer_structure_linear_algebra_transfer

structure poly_degree_bound_structure {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) (w : RatFunc K ⊗[K] W) : Prop where
  node : ∀ v, w ∈ transfer_structure_linear_algebra_transfer (b v) (z v)
  off : ∀ s : K, (∀ v, s ≠ b v) → w ∈ regular_span_submodule (s : OnePoint K) (⊤ : Submodule K W)
  infty : (RatFunc.X : RatFunc K) ^ c • w ∈ regular_span_submodule OnePoint.infty (⊤ : Submodule K W)

namespace poly_degree_bound_structure
variable {k : ℕ} {b : Fin k → K} {z : Fin k → ℤ → Submodule K W} {c c' : ℤ} {w : RatFunc K ⊗[K] W}
theorem mono_order (h : poly_degree_bound_structure b z c w) (hc : c' ≤ c) : poly_degree_bound_structure b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have h₁ := scalar_mul_module_closure (x_pow_neg_at_infinity (K := K) (a := c' - c) (by omega)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at h₁
theorem base_change_end (h : poly_degree_bound_structure b z c w) (f : Module.End K W) (hf : ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    poly_degree_bound_structure b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v => end_preserves_filtration f (hf v) (h.node v),
    fun s hs => endomorphism_base_change_module f (fun _ _ => Submodule.mem_top) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact endomorphism_base_change_module f (fun _ _ => Submodule.mem_top) h.infty
end poly_degree_bound_structure
def gen {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | poly_degree_bound_structure b z c w}

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation

module

public import Proofs.rational_function_evaluation

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem tensor_element_in_span {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ computable_with_exp_bound s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ regular_span_submodule s S := Submodule.subset_span ⟨r, x, hr, hx, rfl⟩

theorem linear_map_span_membership_filtration_weighted_representation {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V) {s : OnePoint K}
    {S : Submodule K W} (h : ∀ r ∈ computable_with_exp_bound s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ regular_span_submodule s S) : f w ∈ N := by
  have : regular_span_submodule s S ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨r, x, hr, hx, rfl⟩
    exact h r hr x hx
  exact this hw

theorem scalar_mul_preserves_span_filtration_weighted_representation {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ computable_with_exp_bound s) {w}
    (hw : w ∈ regular_span_submodule s S) : r • w ∈ regular_span_submodule s S :=
  linear_map_span_membership_filtration_weighted_representation (r • LinearMap.id) _ (fun _ hr' _ hx => tensor_element_in_span (mul_mem hr hr') hx) hw

theorem endomorphism_preserves_span {s : OnePoint K} {S S' : Submodule K W} (f : Module.End K W) (hf : ∀ x ∈ S, f x ∈ S')
    {w} (hw : w ∈ regular_span_submodule s S) : f.baseChange (RatFunc K) w ∈ regular_span_submodule s S' :=
  linear_map_span_membership_filtration_weighted_representation _ _ (fun _ hr x hx => tensor_element_in_span hr (hf x hx)) hw

def co (φ : Module.Dual K W) : RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
theorem dual_lift_on_pure_tensor (φ : Module.Dual K W) (r : RatFunc K) (x : W) : co φ (r ⊗ₜ x) = φ x • r := by
  simp [co, RatFunc.smul_eq_C_mul, mul_comm]
theorem co_in_cone {s : OnePoint K} {S : Submodule K W} (φ : Module.Dual K W) {w} (hw : w ∈ regular_span_submodule s S) :
    co φ w ∈ computable_with_exp_bound s :=
  linear_map_span_membership_filtration_weighted_representation (co φ) (Subalgebra.toSubmodule (computable_with_exp_bound s))
    (fun r hr x _ => dual_lift_on_pure_tensor φ r x ▸ Submodule.smul_mem _ _ hr) hw
theorem dual_lift_on_sum {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    co φ (∑ j, binomial_poly_def (f j) ⊗ₜ x j) = binomial_poly_def (∑ j, φ (x j) • f j) := by
  simp only [map_sum, dual_lift_on_pure_tensor, Algebra.smul_def, map_mul]
  rfl

section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem relation_zero_base (c : K) : approximation_at_point_probabilistic_independence_bounds c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
theorem relation_additive_filtration_weighted_representation (h : approximation_at_point_probabilistic_independence_bounds c w x) (h' : approximation_at_point_probabilistic_independence_bounds c w' x') : approximation_at_point_probabilistic_independence_bounds c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
theorem relation_finite_sum {J : Type} (s : Finset J) {w : J → RatFunc K ⊗[K] W} {x : J → W}
    (h : ∀ j ∈ s, approximation_at_point_probabilistic_independence_bounds c (w j) (x j)) : approximation_at_point_probabilistic_independence_bounds c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using relation_zero_base c
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact relation_additive_filtration_weighted_representation (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem has_eigenvalue_implies_in_eigenspace (h : approximation_at_point_probabilistic_independence_bounds c w x) : w ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (tensor_element_in_span (one_mem _) trivial) (scalar_mul_preserves_span_filtration_weighted_representation (mem_subalgebra_at_point c c) hu)
theorem polynomial_smul_preserves_eigenrelation (p : K[X]) (h : approximation_at_point_probabilistic_independence_bounds c w x) : approximation_at_point_probabilistic_independence_bounds c (binomial_poly_def p • w) (p.eval c • x) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := p)
  have hp : binomial_poly_def p = RatFunc.C (p.eval c) + teichm_ller_lift c * binomial_poly_def q := by
    rw [← eval_X_sub_C, ← map_mul, ← hq, map_sub, RatFunc.algebraMap_C]; ring
  have hw := has_eigenvalue_implies_in_eigenspace h
  obtain ⟨u, hu, e⟩ := h
  refine ⟨p.eval c • u + binomial_poly_def q • w, add_mem (Submodule.smul_mem _ _ hu) (scalar_mul_preserves_span_filtration_weighted_representation (eval_C_mem_subalgebra_at_point c q) hw), ?_⟩
  have hC : RatFunc.C (p.eval c) • w = p.eval c • w := algebraMap_smul (RatFunc K) (p.eval c) w
  rw [hp, add_smul, mul_smul, hC, smul_add, tmul_smul, ← add_assoc, smul_comm (teichm_ller_lift c) (p.eval c), ← smul_add, ← e]
theorem tensor_eval_eigenrelation (c : K) (p : K[X]) (x : W) : approximation_at_point_probabilistic_independence_bounds c (binomial_poly_def p ⊗ₜ[K] x) (p.eval c • x) := by
  have := polynomial_smul_preserves_eigenrelation p (⟨0, zero_mem _, by simp⟩ : approximation_at_point_probabilistic_independence_bounds c ((1 : RatFunc K) ⊗ₜ[K] x) x)
  rwa [smul_tmul', smul_eq_mul, mul_one] at this
theorem nilpotent_action_gives_zero (hw : w ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K W)) : approximation_at_point_probabilistic_independence_bounds c (teichm_ller_lift c • w) 0 :=
  ⟨w, hw, by simp⟩
theorem base_change_preserves_eigenrelation (f : Module.End K W) (h : approximation_at_point_probabilistic_independence_bounds c w x) : approximation_at_point_probabilistic_independence_bounds c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨_, endomorphism_preserves_span (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) hu,
    by rw [map_add, map_smul, LinearMap.baseChange_tmul]⟩
end Val

def fiber_weighted_sum (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ computable_with_exp_bound (c : OnePoint K), ∃ x ∈ z a, w = teichm_ller_lift c ^ (-a) • r ⊗ₜ x}

section fiber_weighted_sum
variable {c : K} {z z' : ℤ → Submodule K W}
theorem generator_in_filtration (a : ℤ) {r : RatFunc K} (hr : r ∈ computable_with_exp_bound (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    teichm_ller_lift c ^ (-a) • r ⊗ₜ x ∈ fiber_weighted_sum c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
theorem eigenspace_element_in_filtration (a : ℤ) {u} (hu : u ∈ regular_span_submodule (c : OnePoint K) (z a)) : teichm_ller_lift c ^ (-a) • u ∈ fiber_weighted_sum c z :=
  linear_map_span_membership_filtration_weighted_representation (teichm_ller_lift c ^ (-a) • LinearMap.id) _ (fun _ hr _ hx => generator_in_filtration a hr hx) hu
theorem filtration_induction {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ computable_with_exp_bound (c : OnePoint K), ∀ x ∈ z a, teichm_ller_lift c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ fiber_weighted_sum c z) :
    f w ∈ N := by
  have : fiber_weighted_sum c z ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨a, r, hr, x, hx, rfl⟩
    simpa using h a r hr x hx
  exact this hw
theorem endomorphism_preserves_filtration_filtration_weighted_representation (f : Module.End K W) (hf : ∀ a, ∀ x ∈ z a, f x ∈ z' a) {w} (hw : w ∈ fiber_weighted_sum c z) :
    f.baseChange (RatFunc K) w ∈ fiber_weighted_sum c z' :=
  filtration_induction _ _ (fun a _ hr x hx => generator_in_filtration a hr (hf a x hx)) hw
theorem bounded_filtration_in_eigenspace {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ fiber_weighted_sum c z) :
    teichm_ller_lift c ^ R • w ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K W) := by
  refine filtration_induction (teichm_ller_lift c ^ R • LinearMap.id) _ (fun a r hr x hx => ?_) hw
  rcases lt_or_ge (R : ℤ) a with ha | ha
  · obtain rfl : x = 0 := by simpa [hz a ha] using hx
    simp
  · rw [LinearMap.smul_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (ne_zero_filtration_weighted_representation c)]
    exact scalar_mul_preserves_span_filtration_weighted_representation (pow_mem_subalgebra_at_point c (by omega)) (tensor_element_in_span hr trivial)
theorem dual_filtration_annihilation (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ fiber_weighted_sum c z) : teichm_ller_lift c ^ (a - 1) * co φ w ∈ computable_with_exp_bound (c : OnePoint K) := by
  refine filtration_induction (teichm_ller_lift c ^ (a - 1) • co φ) (Subalgebra.toSubmodule (computable_with_exp_bound c)) (fun a' r hr x hx => ?_) hw
  rw [LinearMap.smul_apply, smul_smul, ← zpow_add₀ (ne_zero_filtration_weighted_representation c), dual_lift_on_pure_tensor]
  rcases le_or_gt a a' with ha | ha
  · simp [hφ x (anti ha hx)]
  · exact (computable_with_exp_bound _).mul_mem (pow_mem_subalgebra_at_point c (by omega)) ((computable_with_exp_bound _).smul_mem hr _)
end fiber_weighted_sum

structure poly_degree_bound_structure {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) (w : RatFunc K ⊗[K] W) : Prop where
  node : ∀ v, w ∈ fiber_weighted_sum (b v) (z v)
  off : ∀ s : K, (∀ v, s ≠ b v) → w ∈ regular_span_submodule (s : OnePoint K) (⊤ : Submodule K W)
  infty : (RatFunc.X : RatFunc K) ^ c • w ∈ regular_span_submodule OnePoint.infty (⊤ : Submodule K W)

namespace poly_degree_bound_structure
variable {k : ℕ} {b : Fin k → K} {z : Fin k → ℤ → Submodule K W} {c c' : ℤ} {w : RatFunc K ⊗[K] W}
theorem complement_antitone (h : poly_degree_bound_structure b z c w) (hc : c' ≤ c) : poly_degree_bound_structure b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have := scalar_mul_preserves_span_filtration_weighted_representation (X_pow_nonpos_vanishes_at_infty (sub_nonpos.2 hc)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at this
theorem endomorphism_preserves_multi_point_filtration (h : poly_degree_bound_structure b z c w) (f : Module.End K W) (hf : ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    poly_degree_bound_structure b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v => endomorphism_preserves_filtration_filtration_weighted_representation f (hf v) (h.node v),
    fun s hs => endomorphism_preserves_span (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact endomorphism_preserves_span (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) h.infty
end poly_degree_bound_structure
def gen {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | poly_degree_bound_structure b z c w}

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation

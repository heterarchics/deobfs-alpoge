module

public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.jacobian_chain_structure

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

section Extend
variable (inc : W →ₗ[K] V) (pr : V →ₗ[K] W)

def lift_linear_map_onepoint_representations_gl2_action_2 (f : W →ₗ[K] W) : V →ₗ[K] V := LinearMap.id + inc ∘ₗ (f - LinearMap.id) ∘ₗ pr

theorem lift_linear_map_eval_onepoint_representations_gl2_action_2 (f : W →ₗ[K] W) (v : V) : lift_linear_map_onepoint_representations_gl2_action_2 inc pr f v = v + inc (f (pr v) - pr v) := rfl

variable {inc pr}

theorem lift_linear_map_pr_compat (h : ∀ w, pr (inc w) = w) (f : W →ₗ[K] W) (v : V) :
    pr (lift_linear_map_onepoint_representations_gl2_action_2 inc pr f v) = f (pr v) := by
  rw [lift_linear_map_eval_onepoint_representations_gl2_action_2, map_add, h]
  abel

theorem lift_linear_map_composition (h : ∀ w, pr (inc w) = w) (f g : W →ₗ[K] W) (v : V) :
    lift_linear_map_onepoint_representations_gl2_action_2 inc pr f (lift_linear_map_onepoint_representations_gl2_action_2 inc pr g v) = lift_linear_map_onepoint_representations_gl2_action_2 inc pr (f ∘ₗ g) v := by
  rw [lift_linear_map_eval_onepoint_representations_gl2_action_2 inc pr f, lift_linear_map_pr_compat h, lift_linear_map_eval_onepoint_representations_gl2_action_2, lift_linear_map_eval_onepoint_representations_gl2_action_2, LinearMap.comp_apply,
    map_sub, map_sub, map_sub]
  abel

theorem existence_of_section_map (h : ∀ w, pr (inc w) = w) :
    ∃ ρ : (W ≃ₗ[K] W) →* (V ≃ₗ[K] V), ∀ g v, ρ g v = v + inc (g (pr v) - pr v) := by
  have hinv : ∀ g : W ≃ₗ[K] W, ∀ v,
      lift_linear_map_onepoint_representations_gl2_action_2 inc pr g.toLinearMap (lift_linear_map_onepoint_representations_gl2_action_2 inc pr g.symm.toLinearMap v) = v := fun g v => by
    rw [lift_linear_map_composition h, lift_linear_map_eval_onepoint_representations_gl2_action_2]
    simp
  let E : (W ≃ₗ[K] W) → (V ≃ₗ[K] V) := fun g =>
    LinearEquiv.ofLinearMap (lift_linear_map_onepoint_representations_gl2_action_2 inc pr g.toLinearMap) (lift_linear_map_onepoint_representations_gl2_action_2 inc pr g.symm.toLinearMap)
      (LinearMap.ext (hinv g)) (LinearMap.ext (hinv g.symm))
  refine ⟨MonoidHom.mk' E fun f g => LinearEquiv.ext fun v => ?_, fun g v => rfl⟩
  exact (lift_linear_map_composition h f.toLinearMap g.toLinearMap v).symm

end Extend

section Frames
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gl_exists_extending_dual_pair (v w : ι → V) (φ ψ : ι → Module.Dual K V)
    (h_phi_eq_sum : ∀ i j, φ i (v j) = if i = j then 1 else 0) (h_psi_orthogonality : ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (h_psi_eq : ∀ i j, ψ i (v j) = 0) :
    ∃ g : V ≃ₗ[K] V, (∀ i, g (v i) = w i) ∧ (∀ i x, φ i (g.symm x) = ψ i x) ∧
      ∀ x, (∀ i, φ i x = 0) → (∀ i, ψ i x = 0) → g x = x := by
  let f : V →ₗ[K] V := LinearMap.id - ∑ i, (φ i - ψ i).smulRight (v i - w i)
  have hf : ∀ x, f x = x - ∑ i, (φ i x - ψ i x) • (v i - w i) := fun x => by
    simp [f, LinearMap.sum_apply]
  have hφ : ∀ i x, φ i (f x) = ψ i x := fun i x => by
    simp [hf, h_phi_eq_sum, hφw]
  have hψ : ∀ i x, ψ i (f x) = φ i x := fun i x => by
    simp [hf, h_psi_eq, h_psi_orthogonality]
  have hinv : Function.Involutive f := fun x => by
    rw [hf (f x)]
    simp only [hφ, hψ]
    rw [hf x, sub_sub, ← Finset.sum_add_distrib]
    simp [← add_smul]
  refine ⟨LinearEquiv.ofInvolutive f hinv, fun i => ?_, fun i x => hφ i x, fun x h₁ h₂ => ?_⟩
  · change f (v i) = w i
    simp [hf, h_phi_eq_sum, h_psi_eq]
  · change f x = x
    simp [hf, h₁, h₂]

omit [Fintype ι] in
theorem dual_basis_of_independent (v : ι → V) (boolean_component_weight : LinearIndependent K v) :
    ∃ φ : ι → Module.Dual K V, ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨L, hL⟩ := (Finsupp.linearCombination K v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 boolean_component_weight)
  refine ⟨fun i => Finsupp.lapply i ∘ₗ L, fun i j => ?_⟩
  have := LinearMap.congr_fun hL (Finsupp.single j 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at this
  simp [this, Finsupp.single_apply, eq_comm]

theorem primal_basis_of_independent_dual (φ : ι → Module.Dual K V) (hφ : LinearIndependent K φ) :
    ∃ v : ι → V, ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  have hsurj : LinearMap.range (LinearMap.pi φ) = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨f, rational_in_zmultiples_implies_zero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 kernel_nonzero)
    have hsum : ∑ i, f (Pi.single i 1) • φ i = 0 := by
      ext x
      have hx : f (LinearMap.pi φ x) = 0 := hf ⟨x, rfl⟩
      rw [← Finset.univ_sum_single (LinearMap.pi φ x), map_sum] at hx
      rw [LinearMap.sum_apply, LinearMap.zero_apply, ← hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul]
      simp
    refine rational_in_zmultiples_implies_zero (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    simpa using Fintype.linearIndependent_iff.1 hφ _ hsum i
  choose v boolean_component_weight using fun j => LinearMap.range_eq_top.1 hsurj (Pi.single j 1)
  exact ⟨v, fun i j => by simpa [Pi.single_apply] using congrFun (boolean_component_weight j) i⟩

end Frames

end entropy_decomposition_determinant.probabilistic_independence_bounds.jacobian_chain_structure

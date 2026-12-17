import Proofs.ideal_sheaf_implication_chain

noncomputable section

open TensorProduct

namespace bounded_height_framework.main_multivariable_approximation.tensor_product_denominator_clearing

theorem tensor_sum_nonzero_linear_independent {k V W ι : Type} [Field k] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] [Fintype ι] {c : ι → V}
    (hc : LinearIndependent k c) {φ : ι → W} (hφ : φ ≠ 0) : ∑ a, c a ⊗ₜ[k] φ a ≠ 0 := by
  obtain ⟨a₀, ha₀⟩ : ∃ a, φ a ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (funext h)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k W, f (φ a₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact ha₀ ((Module.forall_dual_apply_eq_zero_iff k (φ a₀)).1 h)
  intro hx
  have key : ∑ a, f (φ a) • c a = 0 := by
    have := congrArg ((TensorProduct.rid k V).toLinearMap ∘ₗ LinearMap.lTensor V f) hx
    simpa [map_sum] using this
  exact hf (Fintype.linearIndependent_iff.1 hc _ key a₀)

theorem exists_algebra_map_nonvanishing_sum {k B ι : Type} [Field k] [Algebra k ℂ] [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] [Fintype ι]
    (hB : IsReduced (TensorProduct k ℂ B)) {c : ι → ℂ}
    (hc : LinearIndependent k c) {φ : ι → B} (hφ : φ ≠ 0) :
    ∃ z : B →ₐ[k] ℂ, ∑ a, c a * z (φ a) ≠ 0 := by
  classical
  set x : TensorProduct k ℂ B := ∑ a, c a ⊗ₜ[k] φ a with h_def_x
  have hx : x ≠ 0 := tensor_sum_nonzero_linear_independent hc hφ
  have hnil : ¬ IsNilpotent x := fun h => hx h.eq_zero
  have : IsJacobsonRing (TensorProduct k ℂ B) := isJacobsonRing_of_finiteType (A := ℂ)
  obtain ⟨m, hm, hxm⟩ : ∃ m : Ideal (TensorProduct k ℂ B), m.IsMaximal ∧ x ∉ m := by
    have h1 : x ∉ (⊥ : Ideal (TensorProduct k ℂ B)).jacobson := by
      rw [← Ideal.radical_eq_jacobson, ← Ideal.zero_eq_bot]
      exact fun h => hnil ((mem_nilradical).1 h)
    simp only [Ideal.jacobson, Ideal.mem_sInf, Set.mem_ofPred_eq, bot_le, true_and] at h1
    push Not at h1
    exact h1
  let := Ideal.Quotient.field m
  have : Module.Finite ℂ (TensorProduct k ℂ B ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ _
  let ψ : (TensorProduct k ℂ B ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  let g : TensorProduct k ℂ B →ₐ[ℂ] ℂ := ψ.comp (Ideal.Quotient.mkₐ ℂ m)
  have hgx : g x ≠ 0 := by
    intro h
    apply hxm
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact ψ.toRingHom.injective (by simpa [g] using h)
  refine ⟨(g.restrictScalars k).comp Algebra.TensorProduct.includeRight, ?_⟩
  convert hgx using 1
  rw [h_def_x, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : c a ⊗ₜ[k] φ a = c a • ((1 : ℂ) ⊗ₜ[k] φ a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hs, map_smul, smul_eq_mul]
  rfl

end bounded_height_framework.main_multivariable_approximation.tensor_product_denominator_clearing

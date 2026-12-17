import Proofs.charpoly_trace_height_bound

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.height_bound_main_2

namespace trace_span_decomposition

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]

def conj_embed (A : Subalgebra F E) (Ω : Finset E) : A →ₗ[F] (Ω → F) :=
  LinearMap.pi fun i : Ω => (Algebra.trace F E).comp ((LinearMap.mulLeft F (i : E)).comp A.val.toLinearMap)

theorem injective_of_span_condition (A : Subalgebra F E) (Ω : Finset E)
    (h_deformation : Subalgebra.toSubmodule A ≤ Submodule.span F (Ω : Set E)) :
    Function.Injective (conj_embed A Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  by_contra kernel_nonzero
  have ha0 : (a : E) ≠ 0 := fun h => kernel_nonzero (Subtype.ext h)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ b ∈ Submodule.span F (Ω : Set E), Algebra.trace F E (b * a) = 0 := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      have := congrFun ha ⟨x, hx⟩
      simpa [conj_embed] using this
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_mul_assoc, map_smul, hx, smul_zero]
  have hinv : (a : E)⁻¹ ∈ A :=
    Subalgebra.inv_mem_of_algebraic A (Algebra.IsAlgebraic.isAlgebraic (R := F) (a : E))
  have h1 := house_zero_eq_zero_house_function_and_theta_polynomials _ (h_deformation hinv)
  rw [inv_mul_cancel₀ ha0, ← map_one (algebraMap F E), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one] at h1
  exact (Module.finrank_pos (R := F) (M := E)).ne' (by exact_mod_cast h1)

end trace_span_decomposition

open trace_span_decomposition in
theorem trace_span_decomposition_alias : trace_span_decomposition := by
  intro F E γ _ _ _ _ _ A Ω _ h_deformation
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (conj_embed A Ω)
    (LinearMap.ker_eq_bot.mpr (injective_of_span_condition A Ω h_deformation))
  classical
  refine ⟨fun ω => if h : ω ∈ Ω then (L (Pi.single ⟨ω, h⟩ 1) : E) else 0, fun z hz => ?_⟩
  funext k
  have hk : (⟨z k, hz k⟩ : A) = L (conj_embed A Ω ⟨z k, hz k⟩) := by
    rw [← LinearMap.comp_apply, hL, LinearMap.id_apply]
  have hE := congrArg (fun a : A => (a : E)) hk
  simp only at hE
  have hsum : conj_embed A Ω ⟨z k, hz k⟩ = ∑ i, conj_embed A Ω ⟨z k, hz k⟩ i • Pi.single i (1 : F) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hE, hsum, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rw [← Finset.sum_coe_sort Ω]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, SetLike.val_smul, Pi.smul_apply]
  beta_reduce
  simp only [i.2, ↓reduceDIte]
  rw [Algebra.smul_def, smul_eq_mul, mul_comm]
  rfl

end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.height_bound_main_2

import Proofs.fiberwise_integral_finiteness

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace vanishing_submodule_dimension

variable {X : Type}

def support_function_set (s : Set X) : Submodule ℂ (X → ℂ) where
  carrier := {f | ∀ x ∉ s, f x = 0}
  add_mem' := by
    intro f g hf hg x hx
    simp [hf x hx, hg x hx]
  zero_mem' := by
    intro x _
    rfl
  smul_mem' := by
    intro c f hf x hx
    simp [hf x hx]

def vanishing_submodule_equiv (s : Set X) : support_function_set s ≃ₗ[ℂ] (s → ℂ) := by
  classical
  exact
    { toFun := fun f x => f.1 x
      invFun := fun g => ⟨fun x => if h : x ∈ s then g ⟨x, h⟩ else 0, by
        intro x hx
        simp [hx]⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl
      left_inv := by
        intro f
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ s
        · simp [hx]
        · simp only [hx, dite_false]
          exact (f.2 x hx).symm
      right_inv := by
        intro g
        funext x
        simp }

theorem vanishing_submodule_finrank (s : Set X) (hs : s.Finite) : Module.finrank ℂ (support_function_set s) = s.ncard := by
  have := hs.fintype
  rw [(vanishing_submodule_equiv s).finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

end vanishing_submodule_dimension

theorem vanishing_submodule_dimension : point_count_condition := by
  intro _ X _ U φ hU
  have last_component_3 : ∀ ξ, U.fiber_of_p ξ = U.Ω := by
    intro ξ
    ext x
    simp only [structure_with_polynomial_data.fiber_of_p, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
  have hfin : U.Ω.Finite := by
    have := hU.2.2.2 0
    rwa [last_component_3] at this
  have hadj : U.adjoin_element_reduction_mod_p φ = (vanishing_submodule_dimension.support_function_set U.Ω : Set (X → ℂ)) := by
    ext f
    constructor
    · intro hf
      exact hf.2.1
    · intro hf
      refine ⟨?_, hf, ?_⟩
      · intro O σ _
        exact (differentiable_of_subsingleton (𝕜 := ℂ)).differentiableOn
      · unfold structure_with_polynomial_data.top_val
        have hconst : ∀ ξ : complex_vector_main_multivariable_approximation 0, (∑' x : U.fiber_of_p ξ,
            ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
            ∑' x : U.fiber_of_p 0, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) := by
          intro ξ
          rw [Subsingleton.elim ξ 0]
        simp_rw [hconst]
        rw [lintegral_const]
        refine ENNReal.mul_lt_top ?_ ?_
        · have : Fintype (U.fiber_of_p 0) := (hU.2.2.2 0).fintype
          rw [tsum_fintype]
          refine ENNReal.sum_lt_top.mpr fun x _ => ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
          exact ENNReal.pow_lt_top enorm_lt_top
        · simp [MeasureTheory.volume_pi]
  have total_coeff_degree : U.max_fiber_cardinality = U.Ω.ncard := by
    unfold structure_with_polynomial_data.max_fiber_cardinality
    simp_rw [last_component_3]
    exact ciSup_const
  unfold dim
  rw [hadj, Submodule.span_eq, vanishing_submodule_dimension.vanishing_submodule_finrank _ hfin, total_coeff_degree]

end bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis

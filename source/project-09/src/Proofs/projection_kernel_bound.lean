import Proofs.cross_product_height

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_theorems_and_valuation_conditions

open MvPolynomial Module

namespace linear_combination_kernel_rank

variable {F : Type} [Field F]

def linear_combination_of_projections (g : Fin 3 → F) : (Fin 3 → F) →ₗ[F] F :=
  ∑ l, g l • LinearMap.proj l

theorem dot_product_three_eq_sum (g v : Fin 3 → F) : linear_combination_of_projections g v = ∑ l, g l * v l := by
  simp [linear_combination_of_projections, LinearMap.sum_apply]

theorem kernel_rank_bound_nonzero {g : Fin 3 → F} (hg : g ≠ 0) : finrank F (LinearMap.ker (linear_combination_of_projections g)) ≤ 2 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (linear_combination_of_projections g)
  rw [Module.finrank_fin_fun] at hsum
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hg
  have kernel_nonzero : LinearMap.range (linear_combination_of_projections g) ≠ ⊥ := by
    intro h
    have hmem : linear_combination_of_projections g (Pi.single c 1) ∈ LinearMap.range (linear_combination_of_projections g) := LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot, dot_product_three_eq_sum] at hmem
    simp [Pi.single_apply] at hmem
    exact hc hmem
  have hpos : 0 < finrank F (LinearMap.range (linear_combination_of_projections g)) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact kernel_nonzero (Submodule.finrank_eq_zero.mp h0)
  omega

theorem nonvanishing_partial_derivatives {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : non_degeneracy_on_finset Λ G) (hz : z ≠ 0) (h0 : eval z G = 0) : (fun i => eval z (pderiv i G)) ≠ 0 := by
  have key : ∀ p : MvPolynomial (Fin 3) F,
      aeval (algebraMap F (AlgebraicClosure F) ∘ z) p = algebraMap F (AlgebraicClosure F) (eval z p) := by
    intro p
    rw [aeval_def, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  have hP : algebraMap F (AlgebraicClosure F) ∘ z ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congrFun h i
    simpa using this
  obtain ⟨c, hc, -⟩ := hG _ hP (by rw [key, h0, map_zero])
  intro h
  apply hc
  rw [key, congrFun h c, Pi.zero_apply, map_zero]

end linear_combination_kernel_rank

open linear_combination_kernel_rank in
theorem homogeneous_zero_dim_bound_cross_product_height_bound_3 : linear_combination_kernel_rank := by
  intro N F _ Λ G z q y hhom hG h0 htan hli
  have hz : z ≠ 0 := by
    have := hli.ne_zero 0
    simpa using this
  set g : Fin 3 → F := fun i => eval z (pderiv i G) with hg
  have hgne : g ≠ 0 := nonvanishing_partial_derivatives hG hz h0
  have hmem : ∀ i, (Fin.cons z y : Fin (q + 1) → Fin 3 → F) i ∈ LinearMap.ker (linear_combination_of_projections g) := by
    intro i
    rw [LinearMap.mem_ker, dot_product_three_eq_sum]
    refine Fin.cases ?_ (fun j => ?_) i
    · have h_congruence := congrArg (eval z) hhom.sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, map_nsmul, h0, smul_zero] at h_congruence
      simpa [hg, mul_comm] using h_congruence
    · have := htan j ()
      simpa [hg, mul_comm, coe_aeval_eq_eval] using this
  let v : Fin (q + 1) → LinearMap.ker (linear_combination_of_projections g) := fun i => ⟨_, hmem i⟩
  have boolean_component_weight : LinearIndependent F v := by
    apply LinearIndependent.of_comp (LinearMap.ker (linear_combination_of_projections g)).subtype
    exact hli
  have hcard := boolean_component_weight.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have := kernel_rank_bound_nonzero hgne
  omega

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_theorems_and_valuation_conditions

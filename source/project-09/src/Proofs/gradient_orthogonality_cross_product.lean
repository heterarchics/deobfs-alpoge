import Proofs.cross_product_height

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_theorems_and_valuation_conditions

open MvPolynomial

namespace gradient_orthogonality_properties

theorem cross_product_proportional_to_normal {F : Type} [Field F] {z y g : Fin 3 → F} (hg : g ≠ 0) (h_cond : g ⬝ᵥ z = 0)
    (hgy : g ⬝ᵥ y = 0) (hzy : LinearIndependent F ![z, y]) :
    ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • g := by
  have hw : crossProduct z y ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hzy
  have h_shift_degree_eq : crossProduct g (crossProduct z y) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', hgy, dotProduct_comm z g, h_cond, zero_smul, zero_smul, sub_zero]
  have not_indep_x : ¬ LinearIndependent F ![g, crossProduct z y] := by
    rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
    exact h_shift_degree_eq
  rw [LinearIndependent.pair_iff' hg] at not_indep_x
  push Not at not_indep_x
  obtain ⟨c, hc⟩ := not_indep_x
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact hw (by rw [← hc, zero_smul])

theorem nonvanishing_partial_derivatives {F : Type} [Field F] {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : non_degeneracy_on_finset Λ G) (hz : z ≠ 0) (witness_exists_4 : eval z G = 0) : (fun i => eval z (pderiv i G)) ≠ 0 := by
  have hP : (algebraMap F (AlgebraicClosure F) ∘ z) ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congr_fun h i
    simpa using this
  have hPG : aeval (algebraMap F (AlgebraicClosure F) ∘ z) G = 0 := by
    rw [aeval_algebraMap_apply]
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr witness_exists_4
  obtain ⟨c, hc, -⟩ := hG _ hP hPG
  intro h
  apply hc
  rw [aeval_algebraMap_apply]
  exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr (congr_fun h c)

theorem euler_homogeneous_gradient_orthogonal {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : G.IsHomogeneous N) (witness_exists_4 : eval z G = 0) : (fun i => eval z (pderiv i G)) ⬝ᵥ z = 0 := by
  have h := congr_arg (eval z) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul, witness_exists_4, smul_zero] at h
  rw [dotProduct, ← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem gradient_orthogonal_to_tangent_direction {F : Type} [Field F] {G : MvPolynomial (Fin 3) F} {z y : Fin 3 → F}
    (hy : busemann_retraction_structure (fun _ : Unit => G) z y) : (fun i => eval z (pderiv i G)) ⬝ᵥ y = 0 := by
  rw [dotProduct, ← hy ()]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end gradient_orthogonality_properties

theorem cross_product_proportional_to_gradient : gradient_orthogonality_properties := by
  intro N F _ Λ G z y hG hsmooth witness_exists_4 hy hzy
  have hz : z ≠ 0 := by simpa using hzy.ne_zero 0
  exact gradient_orthogonality_properties.cross_product_proportional_to_normal (gradient_orthogonality_properties.nonvanishing_partial_derivatives hsmooth hz witness_exists_4)
    (gradient_orthogonality_properties.euler_homogeneous_gradient_orthogonal hG witness_exists_4) (gradient_orthogonality_properties.gradient_orthogonal_to_tangent_direction hy) hzy

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_theorems_and_valuation_conditions

module
public import Proofs.evaluation_linear_map
public import Proofs.frobenius_lifting_instances

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open descent_data_frobenius_lifting Matrix

public theorem public_admissible_structure_main_existence : transfer_identity_admissible_structure_main_existence := by
  intro p _ k E T T' _ _ _ _ _ _ _ 𝒮 M M' φ η η' u v s P₀ P δ' h_param_14 hcol hc hη h_delta_prime_bound h_aux l f e
  obtain ⟨δ, chosen_elem, ϖ, hδ, hϖ, hP⟩ := hcol
  have : Nontrivial T := φ.map_coeff_addHom.domain_nontrivial
  have : CharP T p := charP_of_injective_algebraMap' k p
  have : CharP T' p := charP_of_injective_algebraMap' k p
  have : CharP M'.Total p := charP_of_injective_algebraMap M'.polynomial_dual_number_geometry.injective p
  set W := algebraMap 𝒮.Base M.poly_system_type (𝒮.jacobian f) with hW
  set x : 𝒮.Coord → M.poly_system_type := fun i => algebraMap 𝒮.Base M.poly_system_type (𝒮.frame f i) with hx
  set w := φ.map_coeff_addHom (M.polynomial_dual_number_geometry.base W) ^ p with hw
  have h_frobenius_defect_eq : ∀ b, w * δ' b = φ.map_coeff_addHom ((M.comm_ring_polynomial_derivative_structure f).frobenius_defect p M.polynomial_dual_number_geometry.base δ b) +
      ∑ i, δ' (x i) * φ.map_coeff_addHom ((M.comm_ring_polynomial_derivative_structure f).frobenius_part_power p M.polynomial_dual_number_geometry.base i b) := fun b => by
    simpa using (frobenius_splitting_identities_instance p M.poly_system_type T 𝒮.Coord x W (M.comm_ring_polynomial_derivative_structure f) M.polynomial_dual_number_geometry.base δ hδ).2.2.2.2 T'
      φ.map_coeff_addHom 1 δ' h_delta_prime_bound b
  have hT := almost_everywhere_diophantine_approximation p 𝒮.dim 𝒮.order 𝒮.aux_threshold 𝒮.reduction_problem_data M.poly_system_type M.Lift T M.Total M'.poly_system_type M'.Lift T'
    M'.Total (Option 𝒮.Coord) M.polynomial_dual_number_geometry M'.polynomial_dual_number_geometry φ (fun i => i.elim (M.polynomial_dual_number_geometry.base W ^ p) fun _ => 0)
    (fun i => i.elim ((M.comm_ring_polynomial_derivative_structure f).frobenius_defect p M.polynomial_dual_number_geometry.base δ) ((M.comm_ring_polynomial_derivative_structure f).frobenius_part_power p M.polynomial_dual_number_geometry.base))
    (fun i => i.elim (chosen_elem f) (ϖ f)) 1 δ' h_param_14 (fun i => i.elim 1 fun j => δ' (x j)) w
    (fun i => by cases i; exacts [(hϖ f).1, (hϖ f).2 _]) h_aux (by simp [Fintype.sum_option, hw])
    (fun b => by simp [Fintype.sum_option, h_frobenius_defect_eq b])
  choose z hz using hT
  have key : ∀ a, build_triple M' l (φ.push (chosen_elem f a)) + ∑ i, δ' (x i) * build_triple M' l (φ.push (ϖ f i a)) =
      w * ∑ c, φ.matrix c a ^ p * build_triple M' l (h_param_14 c) := by
    intro a
    have h := congrArg (evaluation_linear_map_admissible_structure_main_existence M' l) (hz a)
    simp only [map_add, map_sum, map_smul, evaluation_linear_map_coeq, vanishes_on_special_element, smul_eq_mul,
      Fintype.sum_option, Option.elim, one_mul, add_zero] at h
    exact h.symm
  have hypothesis_name : M.polynomial_dual_number_geometry.base W = M.coord (𝒮.red (𝒮.jacobian f)) := M.base_eq_coord _
  have height_bound_bilinear : ∀ c, ∑ a, φ.matrix c a * φ.map_coeff_addHom (M.polynomial_dual_number_geometry.base (η e a)) = s * M'.polynomial_dual_number_geometry.base (η' e c) :=
    fun c => congrFun (hη e) c
  set C := u ^ 𝒮.rank * v ^ (𝒮.rank + 1)
  calc φ.map_coeff_addHom (P₀ l f e) + ∑ i, φ.map_coeff_addHom (P l f e i) * δ' (x i)
      = ∑ a, C * φ.map_coeff_addHom (M.polynomial_dual_number_geometry.base (η e a)) ^ p *
          (build_triple M' l (φ.push (chosen_elem f a)) + ∑ i, δ' (x i) * build_triple M' l (φ.push (ϖ f i a))) := by
        simp only [(hP l f e).1, (hP l f e).2, weighted_determinant_sum, map_sum, map_mul, map_pow, algebra_map_evaluation_scaling M hc,
          Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := Finset.univ (α := 𝒮.Coord))]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = C * w * ∑ c, (∑ a, φ.matrix c a * φ.map_coeff_addHom (M.polynomial_dual_number_geometry.base (η e a))) ^ p * build_triple M' l (h_param_14 c) := by
        simp only [key, sum_pow_char, mul_pow, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [height_bound_bilinear, mul_pow, weighted_determinant_sum, Finset.mul_sum, hw, hypothesis_name]
        exact Finset.sum_congr rfl fun _ _ => by ring

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data

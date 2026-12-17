import Proofs.height_bound_statements
import Proofs.transcendence_basis_derivations_4

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework_2.V

theorem property_implies_bound_result : property_implies_bound := by
  intro hD hE G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hbt, hb⟩ := bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain.main_auxiliary_statement.dual_basis_derivations_exist_transcendence_basis_derivations_5 hD hE
    (bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain.main_auxiliary_statement.pair_gives_transcendence_basis P T hP)
  have hδ := bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain.main_auxiliary_statement.complement_det_nonzero P.shift_deriv b hbt
  set δ := (Matrix.of fun l j => P.shift_deriv j ((P.x ∘ T) l)).det
  let P' : Pair := { P with shift_deriv := b }
  have det_ratio_eq : ∀ u, P.determinant_ratio u = P'.determinant_ratio u * δ := fun u =>
    bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain.main_auxiliary_statement.determinant_change_of_basis_formula P.shift_deriv b hb u
  let 𝒞' : affine_cover_data_matrix_quadratic_forms.abelian_variety_data P' m k fun i => f i / δ ^ m :=
    { finsupp_from_box := 𝒞.finsupp_from_box, pseudo_rank_sum := 𝒞.pseudo_rank_sum, fin2_decompose := 𝒞.fin2_decompose, s := 𝒞.s, r := 𝒞.r, den := 𝒞.den,
      den_pos := 𝒞.den_pos, partition := 𝒞.partition, c := 𝒞.c, u := 𝒞.u, unit := 𝒞.unit,
      expand := fun t i => by
        have h := 𝒞.expand t i
        simp only [det_ratio_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        change affine_cover_data_matrix_quadratic_forms.eval_ratio_polynomial P (𝒞.fin2_decompose t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.fin2_decompose t) ^ k) = _
        rw [show affine_cover_data_matrix_quadratic_forms.eval_ratio_polynomial P (𝒞.fin2_decompose t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.fin2_decompose t) ^ k) =
          affine_cover_data_matrix_quadratic_forms.eval_ratio_polynomial P (𝒞.fin2_decompose t) (𝒞.s t) * (f i / P.x (𝒞.fin2_decompose t) ^ k) / δ ^ m by ring, h, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hδ), mul_one]
        rfl }
  refine hV g P' T m k N _ 𝒞' p (q * δ ^ m) (fun i j => ?_) hP h𝒞 hp (fun i => ?_) F y hy
  · change b j (P.x (T i)) = _
    rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
    exact if_congr eq_comm rfl rfl
  · change q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i)
    rw [← hq i]
    field_simp

end bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure

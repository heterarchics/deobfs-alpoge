import Proofs.theta_series_lattice

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
open ring_automorphism_lifting.K matrix_quadratic_forms_2 Matrix Complex MvPolynomial bounded_height_framework_2.gaussian_theta_transformations theta_series_transformations

theorem transfer_existence_result : theta_series_transformations := by
  intro g M hM h₄ T
  obtain ⟨s, l, hs, heven⟩ := doubling_map_existence T hM.ne' h₄
  have h₂ : 2 ∣ M := dvd_trans (by norm_num) h₄
  let f : even_indexed_pair_type g M → even_indexed_pair_type g M := fun e =>
    ⟨s.map e.1, (even_components_characterization hM h₂ _).2 (heven _ ((even_components_characterization hM h₂ _).1 e.2))⟩
  have hinj : Function.Injective s.map := Finite.injective_iff_surjective.2 s.surjective
  have hf : Function.Bijective f :=
    Finite.injective_iff_bijective.1 fun e e' k => Subtype.ext (hinj (congrArg Subtype.val k))
  refine ⟨s, Equiv.ofBijective f hf, fun e => rfl, fun Ω W κ sym_implies hW h => ?_⟩
  obtain ⟨A, det_bound_divisibility, hA⟩ := h.2.1
  exact ⟨A, det_bound_divisibility, funext fun b => by rw [Pi.smul_apply, smul_eq_mul]; exact transform_null_scaling hs h sym_implies hW b,
    fun e j => transform_single_index_phase_sum hs h sym_implies hW hA e j,
    fun c P => linear_change_of_variables_theta_series_transformations sym_implies hW c (s.map c.1, s.map c.2) A _ (transform_pair_product_scaling hs h sym_implies hW hA c) P⟩

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data

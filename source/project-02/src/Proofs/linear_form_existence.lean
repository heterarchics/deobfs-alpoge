import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem injective_mapping_existence.exists_linear_form_evaluating (cl : conjecture_bundle_reduced_basis_valuation) {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    (P : valuation_subring_data_reduced_basis_valuation k F) (N : ℤ) : ∃ J : F →ₗ[k] k, ∀ f, J f = P.basis_enum P.frame_K_of_other_place N f := by
  obtain ⟨φ, hφ, -⟩ := cl.uniformizer_embedding_laurent_2 k F P P.frame_K_of_other_place (P.valuation_uniformizer_val cl.h_val_surjective)
  have e : ∀ f, (φ f).coeff N = P.basis_enum P.frame_K_of_other_place N f := fun f => by
    have h : (Function.support fun i => P.basis_enum P.frame_K_of_other_place i f).IsPWO := by
      refine (BddBelow.isWF ⟨P.to_fin_conversion f, fun i hi => ?_⟩).isPWO
      by_contra h
      exact hi (if_pos (not_le.1 h))
    rw [hφ, valuation_subring_data_reduced_basis_valuation.transition_sum_vanishes, dif_pos h]
  refine ⟨⟨⟨fun f => (φ f).coeff N, fun f g => by simp⟩, fun c f => ?_⟩, e⟩
  simp only [RingHom.id_apply]
  rw [Algebra.smul_def, map_mul, φ.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul]

theorem loc_main_result : loc_prop_9 := by
  intro cl hm hH hR left_kernel_of_one_minus_eps L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n m r e hn he on hd
  obtain ⟨res, red⟩ := hR L Ω F t ht hg X b S M hM
  choose J hJ' using fun (β : S.dependent_pair_type) (N : ℤ) => injective_mapping_existence.exists_linear_form_evaluating cl β.2 N
  have : Finite {p : S.dependent_pair_type × ℕ // p.1 ∈ S.two_element_finset ∧ p.2 ∈ Finset.Icc 1 (m p.1)} := by
    refine Set.Finite.subset (S.two_element_finset ×ˢ Finset.range (S.two_element_finset.sup m + 1)).finite_toSet fun p hp => ?_
    have h1 := Finset.le_sup (f := m) hp.1
    have h2 := (Finset.mem_Icc.1 hp.2).2
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hp.1, Finset.mem_range.2 (by omega)⟩)
  obtain ⟨φ, hφ, kernel_nonzero⟩ := hH L (∀ i, S.K i) {p : S.dependent_pair_type × ℕ // p.1 ∈ S.two_element_finset ∧ p.2 ∈ Finset.Icc 1 (m p.1)} r
    (fun l => M.scaled_reduction X n (e l))
    (fun p => J p.1.1 p.1.2 ∘ₗ LinearMap.mulRight L (S.gen p.1.1 ^ n) ∘ₗ LinearMap.proj p.1.1.1) fun τ => by
      obtain ⟨y, hy, hc⟩ := left_kernel_of_one_minus_eps L S n m (fun β N => if h : _ then τ ⟨(β, N), h⟩ else 0) hd
      refine ⟨y, ?_, fun p => ?_⟩
      · obtain ⟨q, hq, h1, rfl⟩ := hm.surjective_cover L Ω F t ht hg X b S M hM hB n hn y hy
        obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he ▸ hq)
        choose x' hx' using fun l => res _ ((orthonormal_basis_norm_bound on x l).trans h1)
        refine (Submodule.mem_span_range_iff_exists_fun L).2 ⟨x', funext fun v => ?_⟩
        rw [((red n v).2.2.2.2 r e).2 x x' (fun l => ?_) hx', Finset.sum_apply]
        · rfl
        · exact (((red n v).2.2.2.1 (by omega)).2 _ (he ▸ Submodule.subset_span ⟨l, rfl⟩)).trans (valuation_basis_eq_one on l).le
      · have := hc _ p.2.1 _ p.2.2
        rw [dif_pos p.2] at this
        exact (hJ' _ _ _).trans this
  refine ⟨φ, hφ, fun p => ⟨fun h0 => kernel_nonzero p ?_, ?_⟩⟩
  · simp [h0]
  · by_contra h
    exact kernel_nonzero p ((hJ' _ _ _).trans (if_pos (not_le.1 h)))

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

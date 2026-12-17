import Proofs.multiplicity_chart_invariance

noncomputable section

open Set Topology

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

section section_start_12
variable {X E E' S I I' : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace S] [TopologicalSpace I] [TopologicalSpace I']

private theorem pullback_evenly_covered_valuation_dimension_and_covering_bounds {q : E → S} {y : X → S} (hy : Continuous y) {x : X}
    (h : IsEvenlyCovered q (y x) I) :
    IsEvenlyCovered (fun z : {z : X × E // y z.1 = q z.2} => z.1.1) x I := by
  obtain ⟨hI, U, hxU, hU, tail_in_u, H, hH⟩ := h
  have hmem : ∀ z : (fun z : {z : X × E // y z.1 = q z.2} => z.1.1) ⁻¹' (y ⁻¹' U), z.1.1.2 ∈ q ⁻¹' U :=
    fun z => by
      have h1 : y z.1.1.1 ∈ U := z.2
      rw [mem_preimage, ← z.1.2]
      exact h1
  have h_rk_apply : ∀ w : (y ⁻¹' U) × I, y w.1.1 = q (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1 := fun w => by
    rw [← hH, H.apply_symm_apply]
  refine ⟨hI, y ⁻¹' U, hxU, hU.preimage hy,
    hU.preimage (hy.comp (continuous_fst.comp continuous_subtype_val)), ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { toFun z := (⟨z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2)
        invFun w := ⟨⟨(w.1.1, (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1), h_rk_apply w⟩, w.1.2⟩
        left_inv z := by
          have he : ((⟨y z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2) : U × I) = H ⟨z.1.1.2, hmem z⟩ :=
            Prod.ext (Subtype.ext ((hH _).trans z.1.2.symm).symm) rfl
          apply Subtype.ext; apply Subtype.ext
          simp only [he, Homeomorph.symm_apply_apply]
        right_inv w := by
          have he : (⟨(H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1, hmem ⟨⟨(w.1.1, (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1), h_rk_apply w⟩,
              w.1.2⟩⟩ : q ⁻¹' U) = H.symm (⟨y w.1.1, w.1.2⟩, w.2) := rfl
          simp only [he, Homeomorph.apply_symm_apply]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  · intro; rfl

private theorem fiber_product_evenly_covered {q : E → S} {q' : E' → S} {s : S}
    (h : IsEvenlyCovered q s I) (h' : IsEvenlyCovered q' s I') :
    IsEvenlyCovered (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) s (I × I') := by
  obtain ⟨hI, U, hsU, hU, tail_in_u, H, hH⟩ := h
  obtain ⟨hI', U', h_comap_val, hU', term_wwuymf, H', h_apply_27⟩ := h'
  have hopen : IsOpen ((fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U')) := by
    have : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =
        (fun p : {p : E × E' // q p.1 = q' p.2} => p.1.1) ⁻¹' (q ⁻¹' U) ∩
          (fun p : {p : E × E' // q p.1 = q' p.2} => p.1.2) ⁻¹' (q' ⁻¹' U') := by
      ext p
      simp only [mem_preimage, mem_inter_iff, p.2]
    rw [this]
    exact (tail_in_u.preimage (by fun_prop)).inter (term_wwuymf.preimage (by fun_prop))
  have tau_maps_into_o : ∀ p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U'), p.1.1.2 ∈ q' ⁻¹' U' :=
    fun p => by
      have h1 : q p.1.1.1 ∈ U ∩ U' := p.2
      rw [mem_preimage, ← p.1.2]
      exact h1.2
  have hq : ∀ w : (U ∩ U' : Set S) × (I × I'), q (H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1 = w.1.1 := fun w => by
    rw [← hH, H.apply_symm_apply]
  have hq' : ∀ w : (U ∩ U' : Set S) × (I × I'), q' (H'.symm (⟨w.1.1, w.1.2.2⟩, w.2.2)).1 = w.1.1 := fun w => by
    rw [← h_apply_27, H'.apply_symm_apply]
  have hc : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =>
      (⟨p.1.1.1, p.2.1⟩ : q ⁻¹' U) := by fun_prop
  have hc' : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =>
      (⟨p.1.1.2, tau_maps_into_o p⟩ : q' ⁻¹' U') := by fun_prop
  have cq_ne_zero : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') => q p.1.1.1 := by
    exact (continuous_subtype_val.comp (H.continuous.comp hc).fst).congr fun p => hH _
  refine ⟨inferInstance, U ∩ U', ⟨hsU, h_comap_val⟩, hU.inter hU', hopen, ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { toFun p := (⟨q p.1.1.1, p.2⟩, ((H ⟨p.1.1.1, p.2.1⟩).2, (H' ⟨p.1.1.2, tau_maps_into_o p⟩).2))
        invFun w := ⟨⟨((H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1, (H'.symm (⟨w.1.1, w.1.2.2⟩, w.2.2)).1),
          (hq w).trans (hq' w).symm⟩, by
            show q (H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1 ∈ U ∩ U'
            rw [hq w]; exact w.1.2⟩
        left_inv p := by
          have he : ((⟨q p.1.1.1, p.2.1⟩, (H ⟨p.1.1.1, p.2.1⟩).2) : U × I) = H ⟨p.1.1.1, p.2.1⟩ :=
            Prod.ext (Subtype.ext (hH ⟨p.1.1.1, p.2.1⟩).symm) rfl
          have coroot_commutes_with_other_e : ((⟨q p.1.1.1, p.2.2⟩, (H' ⟨p.1.1.2, tau_maps_into_o p⟩).2) : U' × I') = H' ⟨p.1.1.2, tau_maps_into_o p⟩ :=
            Prod.ext (Subtype.ext ((h_apply_27 _).trans p.1.2.symm).symm) rfl
          apply Subtype.ext; apply Subtype.ext
          simp only [he, coroot_commutes_with_other_e, Homeomorph.symm_apply_apply]
        right_inv w := by
          refine Prod.ext (Subtype.ext (hq w)) ?_
          have h1 := congrArg Prod.snd (H.apply_symm_apply (⟨w.1.1, w.1.2.1⟩, w.2.1))
          have h2 := congrArg Prod.snd (H'.apply_symm_apply (⟨w.1.1, w.1.2.2⟩, w.2.2))
          exact Prod.ext h1 h2
        continuous_toFun :=
          (cq_ne_zero.subtype_mk _).prodMk ((H.continuous.comp hc).snd.prodMk (H'.continuous.comp hc').snd)
        continuous_invFun := by fun_prop }
  · intro; rfl

end section_start_12

section gaussian_theta_section
variable {X : Type} [TopologicalSpace X] {n d : ℕ}

private def fiber_product_covering_map (E E' : covering_space_data d) : covering_space_data d where
  E := {p : E.E × E'.E // E.q p.1 = E'.q p.2}
  q p := E.q p.1.1
  deg := E.deg * E'.deg
  deg_pos := Nat.mul_pos E.deg_pos E'.deg_pos
  covering y hy := (fiber_product_evenly_covered (E.covering y hy) (E'.covering y hy)).to_isEvenlyCovered_preimage
  card y hy := by
    have himage : Subtype.val '' ((fun p : {p : E.E × E'.E // E.q p.1 = E'.q p.2} => E.q p.1.1) ⁻¹' {y}) =
        (E.q ⁻¹' {y}) ×ˢ (E'.q ⁻¹' {y}) := by
      ext p
      constructor
      · rintro ⟨p, hp, rfl⟩
        simp only [mem_preimage, mem_singleton_iff] at hp
        exact ⟨hp, show E'.q p.1.2 = y from p.2.symm.trans hp⟩
      · rintro ⟨hp, hp'⟩
        simp only [mem_preimage, mem_singleton_iff] at hp hp'
        exact ⟨⟨p, hp.trans hp'.symm⟩, hp, rfl⟩
    rw [← Subtype.val_injective.encard_image, himage, encard_prod, E.card y hy, E'.card y hy]
    push_cast
    rfl

private theorem proj_preserves_covering_degree (U : structure_with_polynomial_data X n) {y : X → lifting_data_valuation_ring_axioms (d + 2)} (hy : U.is_admissible_tuple y) (E : covering_space_data (d + 2)) :
    U.degree_d_covering (E.proj y) E.deg := by
  refine ⟨fun x _ => (pullback_evenly_covered_valuation_dimension_and_covering_bounds hy.1 (E.covering (y x) (hy.2.1 x).1)).to_isEvenlyCovered_preimage,
    fun x _ => ?_⟩
  have hinj : InjOn (fun z : E.Over y => z.1.2) (E.proj y ⁻¹' {x}) := by
    intro z hz w hw h
    simp only [mem_preimage, mem_singleton_iff, covering_space_data.proj] at hz hw
    exact Subtype.ext (Prod.ext (hz.trans hw.symm) h)
  have himage : (fun z : E.Over y => z.1.2) '' (E.proj y ⁻¹' {x}) = E.q ⁻¹' {y x} := by
    ext e
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [mem_preimage, mem_singleton_iff, covering_space_data.proj] at hz ⊢
      rw [← z.2, hz]
    · intro he
      exact ⟨⟨(x, e), (mem_singleton_iff.1 he).symm⟩, rfl, rfl⟩
  rw [← hinj.encard_image, himage, E.card _ (hy.2.1 x).1]

private theorem psh_sum_of_finite_family (infimum_related_value : covering_algebraic_closure_properties) (U : structure_with_polynomial_data X n) (hU : U.valid_branch_chart) {ι : Type*} (s : Finset ι)
    (B : ι → X → ℝ) (h : ∀ i ∈ s, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (B i)) : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, house_zero_eq_zero_house_function_and_theta_polynomials, -, bound_add_diophantine_approximation_bounds_7, -⟩ := infimum_related_value n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using house_zero_eq_zero_house_function_and_theta_polynomials
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact bound_add_diophantine_approximation_bounds_7 _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem regular_sub (infimum_related_value : covering_algebraic_closure_properties) (U : structure_with_polynomial_data X n) (hU : U.valid_branch_chart) {f g : X → ℂ}
    (hf : U.polynomial_growth_holomorphic f) (hg : U.polynomial_growth_holomorphic g) : U.polynomial_growth_holomorphic fun x => f x - g x := by
  obtain ⟨coefficients_realizable_as_mvpolynomials, mv_poly_bounded, heq, -⟩ := infimum_related_value n X U hU
  have hc : U.polynomial_growth_holomorphic fun _ => (-1 : ℂ) := heq _ _ (coefficients_realizable_as_mvpolynomials (MvPolynomial.C (-1))) fun x _ => by simp
  exact heq _ _ (mv_poly_bounded _ _ hf (mv_poly_bounded _ _ hc hg).2).1 fun x _ => by simp [sub_eq_add_neg]

private theorem valuation_of_unit_vector_positive {U : structure_with_polynomial_data X n} {y : X → lifting_data_valuation_ring_axioms (d + 2)} (hy : U.is_admissible_tuple y) (x : X) : 0 < squared_norm_sum_main_multivariable_approximation (y x) := by
  have h1 : ‖y x 1‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (y x) :=
    Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)
  rw [(hy.2.1 x).2.2, norm_one, one_pow] at h1
  linarith

private theorem coloring_extension {U : structure_with_polynomial_data X n} {y : X → lifting_data_valuation_ring_axioms (d + 2)} (hy : U.is_admissible_tuple y) : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (eval_at_gen_hom y) :=
  ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ => ⟨valuation_of_unit_vector_positive hy x, rfl⟩⟩

private theorem log_distance_squared_integrable (infimum_related_value : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {y : X → lifting_data_valuation_ring_axioms (d + 2)}
    (hy : U.is_admissible_tuple y) {i j : Fin (d + 2)} (hij : i ≠ j) :
    U.admissible_data_condition_linear_recurrence_and_polynomial_bounds fun x => Real.log (‖y x i - y x j‖ ^ 2) := by
  refine ⟨1, fun _ x => y x i - y x j, fun _ => regular_sub infimum_related_value U hU (hy.2.2 i) (hy.2.2 j), fun x _ => ?_⟩
  have hsq : height_bound_conjectures_2.max_abs_value (fun (_ : Fin 1) x => y x i - y x j) x = ‖y x i - y x j‖ ^ 2 := by
    simp [height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ((hy.2.1 x).1.ne hij))) 2, rfl⟩

private theorem log_distance_lower_bound_valuation_dimension_and_covering_bounds {U : structure_with_polynomial_data X n} {y : X → lifting_data_valuation_ring_axioms (d + 2)} (hy : U.is_admissible_tuple y) (x : X)
    {i j : Fin (d + 2)} (hij : i ≠ j) : 0 ≤ eval_at_gen_hom y x - Real.log (‖y x i - y x j‖ ^ 2) + Real.log 2 := by
  have hN := valuation_of_unit_vector_positive hy x
  have ha : 0 < ‖y x i - y x j‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ((hy.2.1 x).1.ne hij))) 2
  have h_lift_preserves_pair : ‖y x i‖ ^ 2 + ‖y x j‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (y x) := by
    rw [← Finset.sum_pair (f := fun k => ‖y x k‖ ^ 2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => by positivity
  have distance_triangle_ineq : ‖y x i - y x j‖ ≤ ‖y x i‖ + ‖y x j‖ := norm_sub_le _ _
  have hle : ‖y x i - y x j‖ ^ 2 ≤ 2 * squared_norm_sum_main_multivariable_approximation (y x) := by
    nlinarith [norm_nonneg (y x i - y x j), sq_nonneg (‖y x i‖ - ‖y x j‖)]
  have nonvanishing_log_representation := Real.log_le_log ha hle
  rw [Real.log_mul two_ne_zero hN.ne'] at nonvanishing_log_representation
  simp only [eval_at_gen_hom]
  linarith

private theorem configuration_satisfies_integrability (infimum_related_value : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {y : X → lifting_data_valuation_ring_axioms (d + 2)}
    (hy : U.is_admissible_tuple y) : U.is_difference_of_basis_elements (root_element y) := by
  refine ⟨∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, eval_at_gen_hom y, ∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i,
    fun x => Real.log (‖y x i - y x j‖ ^ 2),
    psh_sum_of_finite_family infimum_related_value U hU _ _ fun i _ => psh_sum_of_finite_family infimum_related_value U hU _ _ fun j _ => coloring_extension hy,
    psh_sum_of_finite_family infimum_related_value U hU _ _ fun i _ => psh_sum_of_finite_family infimum_related_value U hU _ _ fun j hj =>
      log_distance_squared_integrable infimum_related_value hU hy (Finset.ne_of_mem_erase hj).symm, ?_⟩
  funext x
  simp only [root_element, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]

private theorem log_inequality_for_polynomial {U : structure_with_polynomial_data X n} {y : X → lifting_data_valuation_ring_axioms (d + 2)} (hy : U.is_admissible_tuple y) : U.Le 0 (root_element y) := by
  refine ⟨∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, Real.log 2, fun x _ => ?_⟩
  simp only [Pi.zero_apply, root_element, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
    log_distance_lower_bound_valuation_dimension_and_covering_bounds hy x (Finset.ne_of_mem_erase hj).symm

end gaussian_theta_section

theorem main_result_valuation_dimension_and_covering_bounds : prop_base_setup_properties_chain := by
  intro l n d X _ U y hU hy
  have infimum_related_value := l.weakly_differentiable_of_norm_bounded
  refine ⟨coloring_extension hy, configuration_satisfies_integrability infimum_related_value hU hy, log_inequality_for_polynomial hy,
    fun V J h_mul_le_mul_5 => ⟨hy.1, hy.2.1, fun i => h_mul_le_mul_5.2.2.2.1 _ (hy.2.2 i)⟩,
    fun E => ⟨continuous_fst.comp continuous_subtype_val, proj_preserves_covering_degree U hy E⟩, ?_⟩
  intro X' _ π e hπ h_quotient_eq_4
  refine ⟨⟨hy.1.comp h_quotient_eq_4, fun x => hy.2.1 (π x), fun i => (l.cover n X X' U π e hU hπ).2.2.2.1 _ (hy.2.2 i)⟩, ?_⟩
  rintro E ⟨E₀, ι, h_extra_82, h_embedding_3, hinj⟩
  refine ⟨fiber_product_covering_map E₀ E, fun z => ⟨(ι z.1.1, z.1.2), (h_embedding_3 z.1.1).trans z.2⟩, ?_, fun z => h_embedding_3 z.1.1, ?_⟩
  · exact (((h_extra_82.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  · intro z w h
    have section_ctx_5 : π z.1.1 = π w.1.1 := congrArg Prod.fst h
    have hzw := congrArg Prod.snd h
    have hι : ι z.1.1 = ι w.1.1 := congrArg (fun p : (fiber_product_covering_map E₀ E).E => p.1.1) hzw
    have hE : z.1.2 = w.1.2 := congrArg (fun p : (fiber_product_covering_map E₀ E).E => p.1.2) hzw
    exact Subtype.ext (Prod.ext (hinj (Prod.ext section_ctx_5 hι)) hE)

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds

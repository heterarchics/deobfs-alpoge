module
public import Proofs.valuation_polynomial_eliminability

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.integral_over_ideal
open MvPolynomial
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)

theorem finite_set_closed_under_inverse {K : Type} [Field K] [DecidableEq K] (E : Finset K) (hE : ∀ y ∈ E, y ≠ 0) :
    ∃ F : Finset K, E ⊆ F ∧ (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
  refine ⟨E ∪ E.image (·⁻¹), Finset.subset_union_left, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact hE y h
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact inv_ne_zero (hE z hz)
  · intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      rw [inv_inv]
      exact Finset.mem_union_left _ hz

theorem field_inverse_identity {K : Type} [Field K] {L L' a b n m : K} (hL : L ≠ 0) (hL' : L' ≠ 0) (hn : n ≠ 0)
    (hm : m ≠ 0) (h : L' * a * n = -(L * b * m)) : L⁻¹ * a * m⁻¹ = -(L'⁻¹ * b * n⁻¹) := by
  have complexification_tensor_lift : L * L⁻¹ = 1 := mul_inv_cancel₀ hL
  have mul_inv_cancel_2 : L' * L'⁻¹ = 1 := mul_inv_cancel₀ hL'
  have hn1 : n * n⁻¹ = 1 := mul_inv_cancel₀ hn
  have hm1 : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
  linear_combination (L⁻¹ * L'⁻¹ * n⁻¹ * m⁻¹) * h - (L⁻¹ * a * m⁻¹) * mul_inv_cancel_2 - (L⁻¹ * a * m⁻¹ * L' * L'⁻¹) * hn1 -
    (L'⁻¹ * b * n⁻¹) * complexification_tensor_lift - (L'⁻¹ * b * n⁻¹ * L * L⁻¹) * hm1

theorem evaluation_via_sum_elim_equals_aeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (p : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem trivial_eventually_dominated : transcendental_ratio_existence := by
  intro finite generator free cover identities exchange tree X hs γ c hκ B _ ξ hξ
  classical
  obtain ⟨B', _, η, root, par, rk, pos, bounded_integral_power_and_root, hT, hη, hrk, reduce_polynomial_identity_to_S, tree_last_prop⟩ := tree X hs B ξ hξ
  obtain ⟨ϑ, W, h_int_structure, hW, hW', exists_orthogonal_nilpotent_element, hgen⟩ := generator X.K γ (Fin X.s) c X.T (finite X γ c hκ)
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), n ≠ 0 ∧ m ≠ 0 ∧ (β ≠ root →
      ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η (par β)) * η (par β) (pos β) * n = -(wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, one_ne_zero, one_ne_zero, fun h' => absurd h h'⟩
    · obtain ⟨P, h0, h1, h2, h3⟩ :=
        exchange X γ c hκ (η β) (η (par β)) (pos β) (hη β).1 (hη (par β)).1 (reduce_polynomial_identity_to_S β h).2
      exact ⟨P, _, _, h1, h2, fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du dual_deriv_bound h_du_ne_zero h_choose_fifth hP using hex
  obtain ⟨a₀, h_cond_p0_prime, ha₀, ha₀', hsub⟩ : ∃ a₀ h_cond_p0_prime : X.K, a₀ ≠ 0 ∧ h_cond_p0_prime ≠ 0 ∧ a₀ - h_cond_p0_prime = ϑ := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self]⟩
    · exact ⟨2 * ϑ, ϑ, mul_ne_zero two_ne_zero h, h, by ring⟩
  obtain ⟨F₀, hEF, h_inverse_closed, finite_set_inverse_result⟩ := finite_set_closed_under_inverse
    ((Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪ Finset.univ.image (fun β => wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β)) ∪
      Finset.univ.image du ∪ Finset.univ.image dual_deriv_bound ∪ {poly_eval_via_split_hom c X.T ϑ (Polynomial.derivative W), a₀, h_cond_p0_prime}) (by
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy
        · rcases Finset.mem_union.1 hy with hy | hy
          · rcases Finset.mem_union.1 hy with hy | hy
            · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
              exact (hη p.1).2.1 p.2
            · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
              exact (hη β).1
          · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
            exact h_du_ne_zero β
        · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
          exact h_choose_fifth β
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hW'
        · exact ha₀
        · exact ha₀')
  have eta_in_f0 : ∀ β i, η β i ∈ F₀ := fun β i => hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have h_inv_wronskian : ∀ β, (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β))⁻¹ ∈ F₀ := fun β => finite_set_inverse_result _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have h_inv_in_f_2 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => finite_set_inverse_result _ (hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))
  have h_inv_in_f0 : ∀ β, (dual_deriv_bound β)⁻¹ ∈ F₀ := fun β => finite_set_inverse_result _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))
  have poly_eval_inv_in_f0 : (poly_eval_via_split_hom c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    finite_set_inverse_result _ (hEF (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have h_mem_f0_2 : a₀ ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have h_mem_f0 : h_cond_p0_prime ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  choose q num hq hnum using hgen
  have poly_eval_mul_c : ∀ p r, poly_eval_via_split_hom c X.T ϑ (p * Polynomial.C r) = poly_eval_via_split_hom c X.T ϑ p * ring_hom_from_pq c X.T r := fun p r => by
    simp only [poly_eval_via_split_hom, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  obtain ⟨dl, h_is_unit_2, eval_nonzero⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, ring_hom_from_pq c X.T dl ≠ 0 ∧
      ∀ f : {y // y ∈ F₀}, ∃ p, ring_hom_from_pq c X.T dl * f.1 = poly_eval_via_split_hom c X.T ϑ p := by
    refine ⟨∏ g : {y // y ∈ F₀}, q g.1, ?_, fun f => ⟨num f.1 * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g.1), ?_⟩⟩
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun g _ => hq g.1
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), poly_eval_mul_c, ← hnum, map_prod]
      ring
  have hcases : ∀ y ∈ F₀ ∪ {ring_hom_from_pq c X.T dl, (ring_hom_from_pq c X.T dl)⁻¹},
      y ∈ F₀ ∨ y = ring_hom_from_pq c X.T dl ∨ y = (ring_hom_from_pq c X.T dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, f_contains_f0, h_finset, h_finset_cover, hF0, h_cont_inv⟩ : ∃ F : Finset X.K, (∀ y ∈ F₀, y ∈ F) ∧
      (ring_hom_from_pq c X.T dl)⁻¹ ∈ F ∧ (∀ y ∈ F, y ∈ F₀ ∨ y = ring_hom_from_pq c X.T dl ∨ y = (ring_hom_from_pq c X.T dl)⁻¹) ∧
      (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
    refine ⟨F₀ ∪ {ring_hom_from_pq c X.T dl, (ring_hom_from_pq c X.T dl)⁻¹}, fun y hy => Finset.mem_union_left _ hy,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_⟩
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact h_inverse_closed y h
      · exact h_is_unit_2
      · exact inv_ne_zero h_is_unit_2
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact Finset.mem_union_left _ (finite_set_inverse_result y h)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have slope_eq_lambda : ∀ f : {y // y ∈ F}, ∃ p, ring_hom_from_pq c X.T dl * f.1 = poly_eval_via_split_hom c X.T ϑ p := by
    intro f
    rcases h_finset_cover f.1 f.2 with h | h | h
    · obtain ⟨p, hp⟩ := eval_nonzero ⟨f.1, h⟩
      exact ⟨p, hp⟩
    · refine ⟨Polynomial.C (dl * dl), ?_⟩
      rw [h]
      show _ = Polynomial.eval₂ (ring_hom_from_pq c X.T) ϑ (Polynomial.C (dl * dl))
      rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ?_⟩
      rw [h, mul_inv_cancel₀ h_is_unit_2]
      simp only [poly_eval_via_split_hom, Polynomial.eval₂_one]
  choose el slope_eq_lambda using slope_eq_lambda
  let 𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ X.s {y // y ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, h_cont_inv f.1 f.2⟩
      fr := fun β i => ⟨η β i, f_contains_f0 _ (eta_in_f0 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, f_contains_f0 _ (h_inv_in_f_2 β)⟩
      u' := fun β => ⟨(dual_deriv_bound β)⁻¹, f_contains_f0 _ (h_inv_in_f0 β)⟩
      lattice_elem_from_scalars := fun β => ⟨(wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β))⁻¹, f_contains_f0 _ (h_inv_wronskian β)⟩
      monic := ⟨h_int_structure, fun _ => Polynomial.monic_X⟩
      relfinrank_le_poly_degree := fun β => (hη β).2.2
      adjoin_single_finite_dim_le_degree := hrk
      step := fun β h => ⟨(reduce_polynomial_identity_to_S β h).1, fun i hi => Subtype.ext ((reduce_polynomial_identity_to_S β h).2 i hi)⟩ }
  let e : {y // y ∈ F} := ⟨_, f_contains_f0 _ poly_eval_inv_in_f0⟩
  have fiber_product_construction : valuation_extension_condition_polynomial_eliminability 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun bounded_integral_power_and_root i, ?_, ?_⟩
    · show (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [bounded_integral_power_and_root]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, field_inverse_identity (hη β).1 (hη (par β)).1 (h_du_ne_zero β) (h_choose_fifth β) h3⟩
      · show (du β)⁻¹ * ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (h_du_ne_zero β)
      · show (dual_deriv_bound β)⁻¹ * ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (h_choose_fifth β)
  have h_card_bound_13 : ∀ g, c g ∈ X.κ := fun g => by
    rw [hκ]
    exact IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {y // y ∈ F} → S),
      ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (bounded_coeff_set c) c' → IsUnit (ring_hom_from_pq c' T' 𝓜.dl) → poly_eval_via_split_hom c' T' Θ 𝓜.W = 0 →
      (∀ f, ring_hom_from_pq c' T' 𝓜.dl * v' f = poly_eval_via_split_hom c' T' Θ (𝓜.el f)) →
      ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (bounded_coeff_set (combine_evaluation_data c X.T ϑ Subtype.val)) (combine_evaluation_data c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {y // y ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' h_int_structure exists_orthogonal_nilpotent_element hW slope_eq_lambda (free X.K X.κ γ (Fin X.s) c X.T h_card_bound_13 X.basis.1 S c' T' hc') hunit hΘ hv'
  let property_B_monotone_in_R : {y // y ∈ F} := ⟨a₀, f_contains_f0 _ h_mem_f0_2⟩
  let sa' : {y // y ∈ F} := ⟨h_cond_p0_prime, f_contains_f0 _ h_mem_f0⟩
  let eval_sum_poly : {y // y ∈ F} := ⟨(ring_hom_from_pq c X.T dl)⁻¹, h_finset⟩
  refine ⟨{y // y ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, ?_, ?_, h_is_unit_2, hW, slope_eq_lambda, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') fiber_product_construction
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨property_B_monotone_in_R, sa', eval_sum_poly, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have h_t_mem_invariant := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := h_t_mem_invariant (MvPolynomial.X (Sum.inr (some property_B_monotone_in_R)) - MvPolynomial.X (Sum.inr (some sa')) - MvPolynomial.X (Sum.inr none)) (by
      simp only [bounded_coeff_set, RingHom.mem_ker, map_sub, aeval_X, combine_evaluation_data, Sum.elim_inr, Option.elim_some,
        Option.elim_none]
      exact sub_eq_zero.2 hsub)
    have h2 := h_t_mem_invariant (MvPolynomial.X (Sum.inr (some eval_sum_poly)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {y // y ∈ F}) 𝓜.dl - 1) (by
      simp only [bounded_coeff_set, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, combine_evaluation_data,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← evaluation_via_sum_elim_equals_aeval]
      exact sub_eq_zero.2 (inv_mul_cancel₀ h_is_unit_2))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, combine_evaluation_data, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← evaluation_via_sum_elim_equals_aeval] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' h_t_mem_invariant fiber_product_construction).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := tree_last_prop β
    exact ⟨β', π, h⟩

end bounded_height_framework.V.integral_over_ideal


import Proofs.martingale_pair_orthogonality

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open scoped Classical

open special_set_pair_structure in
theorem opaque_unconditional_implication_chain_result : prop_implication_chain_12_lattice_reduction_main := by
  intro _ _ h_divisor_2 h_last_hyp_4 hDL L Ω F _ _ _ _ _ _ t hB X b S M hM T hT
  obtain ⟨D, hcov, homogeneous_submodule_as_span⟩ := h_last_hyp_4 L Ω F S T hT
  obtain ⟨sp, over_field⟩ := homogeneous_submodule_as_span M
  obtain ⟨p, hp⟩ := h_divisor_2 L Ω F t hB X b S M hM T hT
  obtain ⟨eventually_near_zero_3, h_norm_bound_19⟩ := hDL L Ω F t hB X b S M hM T D sp p hT hcov (over_field p)
  have norm_bound_4 := hM.tocompatible_valuation_axioms
  have par_eq_p : ∀ β : D.extend_system.dependent_pair_type, (S.H_dominates_image (S.subtype_to_base T β)).1 ∈ T → (M.minimal_poly_product D sp p).par β = p (S.subtype_to_base T β) :=
    fun β h => if_pos h
  have par_beta_eq : ∀ β : D.extend_system.dependent_pair_type, (S.H_dominates_image (S.subtype_to_base T β)).1 ∉ T → (M.minimal_poly_product D sp p).par β = M.par (S.subtype_to_base T β) :=
    fun β h => if_neg h
  have hfv : ∀ η : S.dependent_pair_type, η ∈ S.count_in_N → (S.H_dominates_image η).1 ∈ T → S.tail_span η ≠ η → ∃ c : Ω, M.v (S.tail_span η).1 (p η) = b.1 c ∧
      c ≠ 0 ∧ b.1 c < 1 ∧ neg_log (b.1 c) = M.chain_property η ∧ p η * p (S.tail_span η) = algebraMap Ω F c := by
    intro η hη hj kernel_nonzero
    obtain ⟨c, hc0, hc1, hlg, hpc⟩ := (hp η hη hj).2 kernel_nonzero
    have bilinear_form_neg_left : S.tail_span η ∈ S.count_in_N := (fixed_or_in_special_set S η).resolve_left kernel_nonzero
    have h_filter_cond : (S.H_dominates_image (S.tail_span η)).1 ∈ T := by rw [double_projection_first_component]; exact hj
    have h1 : M.v (S.tail_span η).1 (p (S.tail_span η)) = 1 := ((hp _ bilinear_form_neg_left h_filter_cond).1).2.1
    refine ⟨c, ?_, hc0, hc1, hlg, hpc⟩
    have := congrArg (M.v (S.tail_span η).1) hpc
    rw [Valuation.map_mul, h1, mul_one, norm_bound_4.ext] at this
    exact this
  have special_point_in_image : ∀ β : D.extend_system.dependent_pair_type, (S.H_dominates_image (S.subtype_to_base T β)).1 ∈ T →
      (β ∈ D.extend_system.count_in_N ↔ S.tail_span (S.subtype_to_base T β) ≠ S.subtype_to_base T β) := by
    intro β hj
    have hf : S.subtype_to_base T (D.H_dominates_image β) = S.tail_span (S.subtype_to_base T β) := (D.spec β).trans (next_equals_when_projected_in_T hj)
    rw [D.extend_system.mem_onepoint_image_iff]
    constructor
    · intro h e; apply h; apply next_map_injective; exact hf.trans e
    · intro h e; apply h; rw [← hf]; exact congrArg (S.subtype_to_base T) e
  have h_beta_iff : ∀ β : D.extend_system.dependent_pair_type, (S.H_dominates_image (S.subtype_to_base T β)).1 ∉ T → (β ∈ D.extend_system.count_in_N ↔ S.subtype_to_base T β ∈ S.count_in_N) := by
    intro β hj
    have hf : S.subtype_to_base T (D.H_dominates_image β) = S.H_dominates_image (S.subtype_to_base T β) := (D.spec β).trans (next_equals_when_projected_outside_T hj)
    rw [D.extend_system.mem_onepoint_image_iff, S.mem_onepoint_image_iff]
    constructor
    · intro h e; apply h; apply next_map_injective; exact hf.trans e
    · intro h e; apply h; rw [← hf]; exact congrArg (S.subtype_to_base T) e
  let e : (M.minimal_poly_product D sp p).model_morphism_structure M :=
    { ι := ⟨Subtype.val, Subtype.val_injective⟩
      up := ⟨S.subtype_to_base T, next_map_injective⟩
      fst := fun _ => rfl
      surjective_cover := by
        intro β' i h
        obtain ⟨j, P⟩ := β'
        obtain ⟨i, hi⟩ := i
        change j = i at h
        subst h
        exact ⟨⟨⟨_, hi⟩, P⟩, rfl⟩
      genus_2 := fun _ => rfl
      v := fun _ => rfl
      ord := fun _ _ => rfl }
  have h_compat_val : compatible_valuation_axioms b.1 (M.minimal_poly_product D sp p).tovaluation_reduction_data_reduced_basis_valuation :=
    { ext := fun i c => norm_bound_4.ext i.1 c
      inj := fun i j h => Subtype.ext (norm_bound_4.inj (h : M.v i.1 = M.v j.1))
      cast_zmod_add := fun i => norm_bound_4.cast_zmod_add i.1
      cast_zmod_mul := fun i => norm_bound_4.cast_zmod_mul i.1
      extend_valuation_algebra_map := fun i => norm_bound_4.extend_valuation_algebra_map i.1
      extend_valuation_zero := fun i => norm_bound_4.extend_valuation_zero i.1
      reduced_surjective := fun i => norm_bound_4.reduced_surjective i.1
      frame := fun i => norm_bound_4.frame i.1 }
  have embed_extended_into_augmented : ∀ β : D.extend_system.dependent_pair_type, (M.minimal_poly_product D sp p).par β ∈ (M.minimal_poly_product D sp p).computable_with_exp_bound β ∧
      β.2.to_fin_conversion ((M.minimal_poly_product D sp p).red β.1 ((M.minimal_poly_product D sp p).par β)) = 1 ∧
      (β ∈ D.extend_system.count_in_N → ∃ c, c ≠ 0 ∧ b.1 c < 1 ∧
        (M.minimal_poly_product D sp p).par β * (M.minimal_poly_product D sp p).par (D.extend_system.H_dominates_image β) = algebraMap Ω F c) := by
    intro β
    by_cases hj : (S.H_dominates_image (S.subtype_to_base T β)).1 ∈ T
    · have hf : S.subtype_to_base T (D.H_dominates_image β) = S.tail_span (S.subtype_to_base T β) := (D.spec β).trans (next_equals_when_projected_in_T hj)
      have hη := projected_in_T_implies_special (η := S.subtype_to_base T β) β.1.2 hj
      obtain ⟨⟨hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation_2⟩, -⟩ := hp _ hη hj
      have h_projection_2 : M.v (S.tail_span (S.subtype_to_base T β)).1 (p (S.subtype_to_base T β)) ≤ 1 := by
        by_cases kernel_nonzero : S.tail_span (S.subtype_to_base T β) = S.subtype_to_base T β
        · rw [kernel_nonzero, pfaffian_as_determinant_of_submatrix]
        · obtain ⟨c, hc, -, hc1, -⟩ := hfv _ hη hj kernel_nonzero
          rw [hc]; exact hc1.le
      rw [par_eq_p β hj]
      refine ⟨⟨fun x hx => hs1 x (((over_field p β x).trans (iff_of_eq (if_pos hj))).mp hx), pfaffian_as_determinant_of_submatrix.le, ?_⟩, h_unit_valuation_2, ?_⟩
      · change M.v (S.subtype_to_base T (D.H_dominates_image β)).1 (p (S.subtype_to_base T β)) ≤ 1
        rw [hf]; exact h_projection_2
      · intro hb
        obtain ⟨c, -, hc0, hc1, -, hpc⟩ := hfv _ hη hj ((special_point_in_image β hj).mp hb)
        have hj2 : (S.H_dominates_image (S.subtype_to_base T (D.H_dominates_image β))).1 ∈ T := by rw [hf, double_projection_first_component]; exact hj
        refine ⟨c, hc0, hc1, ?_⟩
        change p (S.subtype_to_base T β) * (M.minimal_poly_product D sp p).par (D.H_dominates_image β) = _
        rw [par_eq_p _ hj2, hf]
        exact hpc
    · have hf : S.subtype_to_base T (D.H_dominates_image β) = S.H_dominates_image (S.subtype_to_base T β) := (D.spec β).trans (next_equals_when_projected_outside_T hj)
      obtain ⟨⟨hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation_2⟩, h_matroid_closure, h_degree_triple_prop⟩ := hM.par (S.subtype_to_base T β)
      rw [par_beta_eq β hj]
      refine ⟨⟨fun x hx => hs1 x (((over_field p β x).trans (iff_of_eq (if_neg hj))).mp hx), pfaffian_as_determinant_of_submatrix, ?_⟩, h_matroid_closure, ?_⟩
      · change M.v (S.subtype_to_base T (D.H_dominates_image β)).1 (M.par (S.subtype_to_base T β)) ≤ 1
        rw [hf]; exact h_unit_valuation_2
      · intro hb
        obtain ⟨c, hc0, hc1, hpc⟩ := h_degree_triple_prop ((h_beta_iff β hj).mp hb)
        have hj2 : (S.H_dominates_image (S.subtype_to_base T (D.H_dominates_image β))).1 ∉ T := by rw [hf, S.involution_is_identity]; exact β.1.2
        refine ⟨c, hc0, hc1, ?_⟩
        change M.par (S.subtype_to_base T β) * (M.minimal_poly_product D sp p).par (D.H_dominates_image β) = _
        rw [par_beta_eq _ hj2, hf]
        exact hpc
  refine ⟨D.extend_system, M.minimal_poly_product D sp p, e, ⟨h_compat_val, eventually_near_zero_3, embed_extended_into_augmented, h_norm_bound_19⟩, ?_, ?_, fun β => D.spec β, ?_⟩
  · intro i
    constructor
    · intro h; exact ⟨⟨i, h⟩, rfl⟩
    · rintro ⟨i', rfl⟩; exact i'.2
  · show Fintype.card {i // i ∉ T} + T.ncard = Fintype.card S.ι
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Set.ncard_add_ncard_compl T, add_comm]
    congr 1
  · intro β hb
    change neg_log (M.v (S.subtype_to_base T (D.H_dominates_image β)).1 ((M.minimal_poly_product D sp p).par β)) =
      if (S.H_dominates_image (S.subtype_to_base T β)).1 ∈ T then M.chain_property (S.subtype_to_base T β) else M.edge_length (S.subtype_to_base T β)
    by_cases hj : (S.H_dominates_image (S.subtype_to_base T β)).1 ∈ T
    · have hf : S.subtype_to_base T (D.H_dominates_image β) = S.tail_span (S.subtype_to_base T β) := (D.spec β).trans (next_equals_when_projected_in_T hj)
      have hη := projected_in_T_implies_special (η := S.subtype_to_base T β) β.1.2 hj
      obtain ⟨c, hc, -, -, hlg, -⟩ := hfv _ hη hj ((special_point_in_image β hj).mp hb)
      rw [if_pos hj, hf, par_eq_p β hj, hc, hlg]
    · have hf : S.subtype_to_base T (D.H_dominates_image β) = S.H_dominates_image (S.subtype_to_base T β) := (D.spec β).trans (next_equals_when_projected_outside_T hj)
      rw [if_neg hj, hf, par_beta_eq β hj]
      rfl

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

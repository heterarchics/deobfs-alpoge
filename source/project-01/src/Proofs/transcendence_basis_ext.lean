module
public import Proofs.height_bound_extension_compat
public import Proofs.kahler_differential_integrality
public import Proofs.valuation_integrality_transfer
public import Proofs.integrality_valuation_correspondence

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open IsDedekindDomain NumberField Polynomial integrality_valuation_correspondence

theorem transcendence_basis_extension_main_gaussian_theta_transformations : transcendence_basis_extension_property_gaussian_theta_transformations := by
  intro L' K' _ _ _ _ n ι _ r c₀ x w' hgen hc₀ hx
  let Ω := AlgebraicClosure K'
  let M : IntermediateField L' Ω := algebraicClosure L' Ω
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed L'
  obtain ⟨V, hV⟩ := height_one_extends_to_valuation_subring (M := M) w'
  have := residue_field_infinite_over_alg_closed V
  obtain ⟨k, a, vars_subset_v, hind, hint⟩ := valuation_algebraic_independence_fintype (K := Ω) V
    (fun c => algebraMap K' Ω (r c))
  set R₀ : Set Ω := algebraMap M Ω '' (V : Set M) with hR₀
  have h_zero_locus_prop : (fun e : M => C (algebraMap M Ω e)) '' (V : Set M) = C '' R₀ := by
    rw [hR₀, Set.image_image]
  rw [h_zero_locus_prop] at hint
  obtain _ | m := k
  · exfalso
    apply indeterminate_not_integral_over_adjoin R₀
    have h := hint c₀
    simp only [hc₀, map_one, one_mul] at h
    rwa [Set.range_eq_empty, Set.union_empty] at h
  set set_elem : Fin (m + 1) → Ω := fun j => ∑ c, algebraMap M Ω (a j c) * algebraMap K' Ω (r c)
    with h_sub_eq
  obtain ⟨hx0, hu⟩ := homogeneous_vanishing_implies_algebraic_independence (L := M) set_elem hind
  have hz : ∀ c, IsIntegral (Algebra.adjoin ℤ (R₀ ∪ Set.range (fun j : Fin m => set_elem j.succ / set_elem 0)))
      (algebraMap K' Ω (r c) / set_elem 0) := fun c =>
    integral_ratio_transfer R₀ set_elem hx0 _ (hint c)
  have hmn : m = n := by
    have h1 := trdeg_eq_m_under_integral_closure (M := M) (fun c => algebraMap K' Ω (r c) / set_elem 0) _ hu R₀
      (by rw [hR₀]; exact Set.image_subset_range _ _) hz
      (intermediate_field_algebraic_over_omega (L' := L') r hgen _ fun c => by
        have hc : algebraMap K' Ω (r c) = (algebraMap K' Ω (r c) / set_elem 0) /
            (algebraMap K' Ω (r c₀) / set_elem 0) := by
          rw [hc₀, map_one, div_div_div_cancel_right₀ hx0, div_one]
        rw [hc]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨c₀, rfl⟩))
    have h2 := transcendence_basis_trdeg_algebraic_closure (Ω := Ω) hx
    rw [h1] at h2
    exact_mod_cast h2
  subst hmn
  classical
  choose T hTR hT using fun c => integral_finite_subset_extraction (hz c)
  let S : Finset Ω := Finset.univ.biUnion T ∪
    Finset.univ.image (fun p : Fin (m + 1) × ι => algebraMap M Ω (a p.1 p.2))
  have h_surj_9 : ∀ s ∈ S, ∃ e ∈ V, algebraMap M Ω e = s := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 hs
      obtain ⟨e, he, rfl⟩ := hTR c hc
      exact ⟨e, he, rfl⟩
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨a p.1 p.2, vars_subset_v _ _, rfl⟩
  let E : IntermediateField L' Ω := IntermediateField.adjoin L' (S : Set Ω)
  have h_e_le_m : E ≤ M := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    obtain ⟨e, -, rfl⟩ := h_surj_9 s hs
    exact e.2
  have : FiniteDimensional L' E := by
    refine IntermediateField.finiteDimensional_adjoin fun s hs => ?_
    obtain ⟨e, -, rfl⟩ := h_surj_9 s hs
    exact (mem_algebraicClosure_iff.1 e.2).isIntegral
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L' E).injective
  have : FiniteDimensional ℚ E := Module.Finite.trans L' E
  have : NumberField E := {}
  let f : E →+* M := (IntermediateField.inclusion h_e_le_m).toRingHom
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w'.ne_bot
  set q : L' := algebraMap (𝓞 L') L' p with hq
  have zero_character_bounded_denominator : q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L') L')).2 hp0
  have integral_valued_implies_bounded_denominator : w'.valuation L' q < 1 := (w'.valuation_lt_one_iff_mem p).2 hp
  have hqV : algebraMap L' M q⁻¹ ∉ V := by
    rw [hV]
    exact (valuation_lt_one_iff_inverse_gt_one_integrality_valuation_correspondence _ zero_character_bounded_denominator).1 integral_valued_implies_bounded_denominator
  obtain ⟨w'', hw''⟩ := valuation_subring_height_one_correspondence_integrality_valuation_correspondence f V ⟨algebraMap L' E q⁻¹, by
    rw [show f (algebraMap L' E q⁻¹) = algebraMap L' M q⁻¹ from
      (IntermediateField.inclusion h_e_le_m).commutes _]
    exact hqV⟩
  let a'' : Fin (m + 1) → ι → E := fun j c => ⟨algebraMap M Ω (a j c),
    IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(j, c), Finset.mem_univ _, rfl⟩)))⟩
  let K'' : IntermediateField E Ω := IntermediateField.adjoin E (Set.range (algebraMap K' Ω))
  let g : K' →+* K'' := (algebraMap K' Ω).codRestrict K''
    (fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩)
  let _ : Algebra K' K'' := g.toAlgebra
  have key : ∀ j, K''.val (∑ c, algebraMap E K'' (a'' j c) * algebraMap K' K'' (r c)) = set_elem j :=
    fun j => by rw [map_sum]; rfl
  refine ⟨E, inferInstance, inferInstance, inferInstance, K'', inferInstance, inferInstance,
    inferInstance, g.toAlgebra, inferInstance, ?_, w'', a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact IsScalarTower.of_algebraMap_eq fun c => Subtype.ext
      (IsScalarTower.algebraMap_apply L' K' Ω c)
  · intro c
    by_cases hc : c = 0
    · simp [hc]
    have hc' : algebraMap L' E c ≠ 0 := (map_ne_zero_iff _ (algebraMap L' E).injective).2 hc
    rw [valuation_lt_one_iff_inverse_gt_one_integrality_valuation_correspondence _ hc', valuation_lt_one_iff_inverse_gt_one_integrality_valuation_correspondence _ hc, ← map_inv₀, hw'',
      show f (algebraMap L' E c⁻¹) = algebraMap L' M c⁻¹ from
        (IntermediateField.inclusion h_e_le_m).commutes _, hV]
  · rw [eq_top_iff]
    rintro y -
    have hy : (y : Ω) ∈ (IntermediateField.adjoin E (Set.range (algebraMap K' K''))).map K''.val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      exact y.2
    obtain ⟨y', hy', h_eval_pair⟩ := (IntermediateField.mem_map _).1 hy
    rwa [show y = y' from Subtype.ext h_eval_pair.symm]
  · intro j c
    rw [hw'', show f (a'' j c) = a j c from Subtype.ext rfl]
    exact vars_subset_v j c
  · intro h
    apply hx0
    rw [← key 0, h, map_zero]
  · have hE : AlgebraicIndependent E (fun j : Fin m => set_elem j.succ / set_elem 0) := by
      let _ : Algebra E M := f.toAlgebra
      have : IsScalarTower E M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact hu.restrictScalars (K := M) f.injective
    refine AlgebraicIndependent.of_comp K''.val ?_
    convert hE using 1
    funext j
    simp only [Function.comp_apply]
    rw [map_div₀, key, key]
  · intro c
    refine integrality_descends_through_injective_ring_map K''.val.toRingHom Subtype.val_injective _
      ((T c : Set Ω) ∪ Set.range fun j : Fin m => set_elem j.succ / set_elem 0) ?_ _ ?_
    · rintro t (ht | ⟨j, rfl⟩)
      · have htS : t ∈ S :=
          Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, ht⟩)
        obtain ⟨e, he, rfl⟩ := h_surj_9 _ htS
        refine ⟨algebraMap E K'' ⟨algebraMap M Ω e, IntermediateField.subset_adjoin _ _ htS⟩,
          Or.inl ⟨_, ?_, rfl⟩, rfl⟩
        rw [hw'', show f ⟨algebraMap M Ω e, IntermediateField.subset_adjoin _ _ htS⟩ = e from
          Subtype.ext rfl]
        exact he
      · refine ⟨_, Or.inr ⟨j, rfl⟩, ?_⟩
        change K''.val (_ / _) = _
        rw [map_div₀, key, key]
    · change IsIntegral _ (K''.val (_ / _))
      rw [map_div₀, key]
      exact hT c

end bounded_height_framework_2.gaussian_theta_transformations

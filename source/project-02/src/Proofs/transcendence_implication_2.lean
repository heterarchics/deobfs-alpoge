import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

theorem prop_implication_f_theorem : prop_implication_f_field_extension_valuation_3 := by
  intro b theorem_aux implies_hecke_eigenvec_and_sl2_triple_3 hkf hfr pred_trace F K _ _ _ _ g w O j hO hg ht 𝒜 P₀ T h𝒜 hP₀ hT hoff pos_log_bound h_cong_lift
  have : PerfectField F := PerfectField.ofCharZero
  obtain ⟨⟨h_discrete_val_ring, hfin⟩, -⟩ := b.reduction_bounds F K w O 𝒜 g hO
  have h_sum_elim_eq_2 : purely_transcendental F K := (((b.field_valuation_2 F K).1 g).1 hg).1
  let M : auxiliary_polynomial_system_height_bound_transcendence := { O := O, F := F, K := K, function := h_sum_elim_eq_2, torsor_construction := 𝒜, atlas := h𝒜 }
  obtain ⟨Γ⟩ := b.fiber_extension_valuation M
  let _ := Γ.field
  let _ : Algebra M.residue_field_of_lift Γ.L := Γ.algebra
  obtain ⟨g_in_closure, φ₀, h_sqrt_nonneg_2, total_degree_nonneg⟩ := b.is_orthogonal_2 M Γ g hg
  obtain ⟨-, house_one_le_one_house_function_and_theta_polynomials, -, hconst, -⟩ := b.h_good_hypothesis_2 M Γ
  have h_zero_locus_prop : Γ.ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap M.residue_field_of_lift Γ.L).range := by
    ext y
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hmem : algebraMap M.F M.K a ∈ Γ.V := ha ▸ f.2
      obtain ⟨c, rfl⟩ := (hconst a).1 hmem
      have hf : f = ⟨_, Γ.base c⟩ :=
        Subtype.ext (by rw [← ha]; exact (IsScalarTower.algebraMap_apply M.O M.F M.K c).symm)
      exact ⟨IsLocalRing.residue M.O c, by rw [hf, Γ.const]⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
      exact ⟨⟨_, Γ.base c⟩,
        ⟨algebraMap M.O M.F c, (IsScalarTower.algebraMap_apply M.O M.F M.K c).symm⟩, Γ.const c⟩
  have transition_matrix_existence : pairwise_condition_abbreviation g w.1 φ₀ := by
    refine ⟨M.residue_field_of_lift, Γ.L, inferInstance, inferInstance, inferInstance, Γ.ρ, fun a => ?_, Γ.surjective_cover, h_zero_locus_prop,
      g_in_closure, fun h => h_sqrt_nonneg_2 ?_, total_degree_nonneg⟩
    · refine (hconst a).trans ⟨fun ⟨c, hc⟩ => hc ▸ (hO _).1 c.2, fun h => ⟨⟨a, (hO a).2 h⟩, rfl⟩⟩
    · obtain ⟨r, hr⟩ := h
      exact hr ▸ isAlgebraic_algebraMap r
  obtain ⟨μ, Φ, -, -, hn⟩ := implies_hecke_eigenvec_and_sl2_triple_3 F K g w O j hO hg ht Γ.V φ₀ transition_matrix_existence
  obtain ⟨φ, -, -, -, hφ⟩ := hn (2 * g + 1) (by omega)
  have hfoc : specialization_with_negative_order g w.1 j φ := hφ (by omega)
  obtain ⟨hB, hadj, -, -⟩ := hfr F K g w O j hO hg ht Γ.V φ hfoc
  have h_transcendental : Transcendental F φ.1 := by
    have hneg := hfoc.2.2
    exact (theorem_aux F K g j hg ht φ.1 (-(j φ.1).order).toNat hfoc.2.1 (by omega) (by omega)).1
  obtain ⟨h_cover_result, last_component_3⟩ := hkf F K g w O j hO hg ht Γ.V φ M.residue_field_of_lift Γ.L Γ.ρ hfoc.1 Γ.surjective_cover h_zero_locus_prop
  have field_membership_iff : ∀ f, Field.field_membership_via_valuation_subring j f ↔ ∀ P ≠ P₀, Over F P → f ∈ P := by
    intro f
    constructor
    · intro hf P kernel_nonzero hP
      refine hf P hP ?_
      by_contra hno
      push Not at hno
      exact kernel_nonzero (ValuationSubring.ext _ _ fun y => ⟨fun hy => (hP₀ y).1 (hno y hy),
        fun hy => (b.main_hypotheses_bundle F K g j hg ht).2 P hP hno y ((hP₀ y).2 hy)⟩)
    · rintro hf P hP ⟨y, hy, hyo⟩
      refine hf P ?_ hP
      rintro rfl
      exact absurd ((hP₀ y).2 hy) (not_le.2 hyo)
  have over_f_p0 : Over F P₀ := fun c => (hP₀ _).1 (by
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C])
  have p0_ne_top : P₀ ≠ ⊤ := by
    obtain ⟨t, h_norm_sq_nonneg⟩ := ht
    intro h
    have height_of_finite_family_nonneg : j t ≠ 0 := by
      intro h0
      rw [h0, HahnSeries.order_zero] at h_norm_sq_nonneg
      exact one_ne_zero h_norm_sq_nonneg.symm
    have hle : 0 ≤ (j t⁻¹).order := (hP₀ _).2 (by rw [h]; exact ValuationSubring.mem_top _)
    have htne : t ≠ 0 := fun h0 => height_of_finite_family_nonneg (by rw [h0, map_zero])
    have hinv : j t⁻¹ * j t = 1 := by rw [← map_mul, inv_mul_cancel₀ htne, map_one]
    have kernel_nonzero : j t⁻¹ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
    have add_order_eq_n := congrArg HahnSeries.order hinv
    rw [HahnSeries.order_mul kernel_nonzero height_of_finite_family_nonneg, HahnSeries.order_one, h_norm_sq_nonneg] at add_order_eq_n
    omega
  have hout : valuation_subring_data_structure Γ P₀ T (convex_closure O φ.1) :=
    { finite := hT
      off := hoff
      place := by
        intro P hP
        rcases Set.mem_insert_iff.1 hP with rfl | hP
        · exact ⟨over_f_p0, p0_ne_top⟩
        · exact pos_log_bound P hP
      chain_from_atTop_convergence := h_cong_lift
      mem := fun f => (hB f).trans (and_comm.trans (and_congr_right' (field_membership_iff f)))
      lifted_polynomial := by
        rw [hadj]
        exact (b.transcendental_valuation F K h_sum_elim_eq_2.1 φ.1 h_transcendental).1.1
      fibre := ⟨convex_closure M.residue_field_of_lift (Γ.ρ φ), last_component_3.symm, (b.transcendental_valuation M.residue_field_of_lift Γ.L house_one_le_one_house_function_and_theta_polynomials (Γ.ρ φ) h_cover_result).1.1⟩ }
  exact ⟨Γ.V, φ, hfoc, pred_trace M Γ P₀ T _ hout⟩

end bounded_height_framework.smooth_proper_integral_curve

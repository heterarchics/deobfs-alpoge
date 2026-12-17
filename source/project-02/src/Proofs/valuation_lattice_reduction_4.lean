import Proofs.eigenvalue_decomposition
import Proofs.frame_derivative_root
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset IntermediateField
open scoped NNReal Classical

namespace negative_order_valuation

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]

theorem sup_det_log_bound (hC : conjecture_bundle_reduced_basis_valuation) (hA : combined_axioms_bundle) (t : Ω) (hb : transcendental_extension_setup L t) :
    finite_dg_structure (fun b : ring_hom_data L t => min 0 (neg_log (b.1 t))) ∧ step_mean (fun b : ring_hom_data L t => min 0 (neg_log (b.1 t))) = -1 := by
  have hM := hA.mean L Ω t hb
  obtain ⟨B, hB⟩ : ∃ B : finite_intermediate_fields L t, B.1 = ⊥ := ⟨finite_intermediate_fields.app_bot, rfl⟩
  obtain ⟨h_nonvanishing_14, π, -, -, h_card_option_le, h_card_option_bound, -⟩ := hM.nonempty_extension_existence_valuation_ideal_multiplicative_properties B
  have height_of_finite_family_nonneg : t ∈ B.1 := by
    rw [hB]; exact (⊥ : IntermediateField L⟮t⟯ Ω).algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  let t₀ : B.1 := ⟨t, height_of_finite_family_nonneg⟩
  have hnc : ∀ c : L, t₀ ≠ algebraMap L B.1 c := fun c h => hb.trans (by
    rw [show t = algebraMap L Ω c from congrArg Subtype.val h]; exact isAlgebraic_algebraMap c)
  have t_ne_zero : t₀ ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  have hfin := hC.valuation_finite_support_3 L B.1 t₀ t_ne_zero
  let S := hfin.toFinset
  have hsupp : (Function.support fun P : valuation_subring_data_reduced_basis_valuation L B.1 => ((min 0 (P.to_fin_conversion t₀) : ℤ) : ℝ)).Finite :=
    hfin.subset fun P hP h => hP (by simp [h])
  let ψ : valuation_subring_data_reduced_basis_valuation L B.1 →₀ ℝ := Finsupp.ofSupportFinite _ hsupp
  have hψ : ∀ P, ψ P = ((min 0 (P.to_fin_conversion t₀) : ℤ) : ℝ) := fun P => rfl
  have h_sum_elim_eq_2 : (fun b : ring_hom_data L t => min 0 (neg_log (b.1 t))) = fun b => ψ (π b) * b.stdBasis_x B := by
    funext b
    have hu := ((hM.pair_AD_satisfies B b).1)
    rw [hψ, show neg_log (b.1 t) = _ from h_card_option_le b t₀, Int.cast_min, Int.cast_zero, min_mul_of_nonneg _ _ hu.le,
      zero_mul]
  rw [h_sum_elim_eq_2]
  refine ⟨(h_card_option_bound ψ).1, ?_⟩
  have hfr : finrank L⟮t⟯ B.1 = 1 := by rw [hB]; exact IntermediateField.finrank_bot
  rw [(h_card_option_bound ψ).2, hfr, Nat.cast_one, div_one]
  obtain ⟨-, hpd⟩ := hC.derivation_negativity_degree L B.1 t₀ hnc
  have hadj : IntermediateField.adjoin L {t₀} = ⊤ := by
    let f : B.1 →ₐ[L] Ω := { (B.1.val : B.1 →ₐ[L⟮t⟯] Ω).toRingHom with commutes' := fun c => rfl }
    have is_unit_preserved_under_ring_map : (IntermediateField.adjoin L {t₀}).map f = L⟮t⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1
      (show (x : Ω) ∈ (⊥ : IntermediateField L⟮t⟯ Ω) by rw [← hB]; exact x.2)
    have hy2 : (y : Ω) ∈ (IntermediateField.adjoin L {t₀}).map f := by rw [is_unit_preserved_under_ring_map]; exact y.2
    obtain ⟨z, hz, hzx⟩ := (IntermediateField.mem_map _).1 hy2
    have : z = x := Subtype.ext (hzx.trans hy)
    exact this ▸ hz
  have h_torsion_2 : finrank (IntermediateField.adjoin L {t₀}) B.1 = 1 := IntermediateField.finrank_eq_one_iff_eq_top.2 hadj
  have h_deriv_degree_2 : (property_closed_under_division L t₀).derivation_negativity_degree = 1 := by rw [hpd]; exact_mod_cast h_torsion_2
  have hS1 : ψ.support ⊆ S := fun P hP => by
    rw [Set.Finite.mem_toFinset]
    intro h
    rw [Finsupp.mem_support_iff, hψ] at hP
    exact hP (by simp [h])
  have hS2 : (property_closed_under_division L t₀).support ⊆ S := fun P hP => by
    rw [Set.Finite.mem_toFinset]
    rw [Finsupp.mem_support_iff, valuation_agrees_with hC.valuation_finite_support_3 t_ne_zero] at hP
    exact hP
  rw [Finsupp.sum_of_support_subset ψ hS1 _ fun _ _ => rfl]
  unfold divisor_data.derivation_negativity_degree at h_deriv_degree_2
  rw [Finsupp.sum_of_support_subset _ hS2 _ fun _ _ => by simp] at h_deriv_degree_2
  have h3 : ∀ P ∈ S, ψ P = -(((max 0 (-(property_closed_under_division L t₀ P)) : ℤ) : ℝ)) := fun P _ => by
    rw [hψ, valuation_agrees_with hC.valuation_finite_support_3 t_ne_zero]
    push_cast
    rcases le_total 0 (P.to_fin_conversion t₀ : ℝ) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; simp
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have key : ∑ P ∈ S, max 0 (-(property_closed_under_division L t₀ P)) = 1 := h_deriv_degree_2
  rw [Finset.sum_congr rfl h3, Finset.sum_neg_distrib, ← Int.cast_sum, key, Int.cast_one]

end negative_order_valuation

theorem lattice_axioms_imply_opaque_properties : prop_implication_c_lattice_reduction_main := by
  intro hC hA L Ω _ _ _ t hb N
  have hM := hA.mean L Ω t hb
  obtain ⟨pow_le_house_pow, π, -, -, -, h_card_option_bound, h_level⟩ := hM.nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  have applied_result : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hnc : ∀ c : L, (⟨t, applied_result⟩ : N.1) ≠ algebraMap L N.1 c := fun c h => hb.trans (by
    rw [show t = algebraMap L Ω c from congrArg Subtype.val h]; exact isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hC.exists_derivation_unit L N.1 ⟨t, applied_result⟩ hnc
  let X : Frame L N.1 := ⟨⟨t, applied_result⟩, D, hD⟩
  let ψ : valuation_subring_data_reduced_basis_valuation L N.1 →₀ ℝ := Finsupp.mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero X.K
  have h_implies_valuation_2 : defect_bound_expression N = fun b => ψ (π b) * b.stdBasis_x N := by
    funext b
    show defect_bound_expression N b = ((X.K (π b) : ℤ) : ℝ) * b.stdBasis_x N
    rw [h_level X rfl b]; rfl
  have hs : finite_dg_structure (defect_bound_expression N) := by rw [h_implies_valuation_2]; exact (h_card_option_bound ψ).1
  obtain ⟨hps, pm_intertwining⟩ := negative_order_valuation.sup_det_log_bound hC hA t hb
  refine ⟨hs, ?_⟩
  have h1 : (fun b : ring_hom_data L t => 1 - b.stdBasis_x N) =
      defect_bound_expression N - (2 : ℝ) • fun b : ring_hom_data L t => min 0 (neg_log (b.1 t)) := by
    funext b; simp only [defect_bound_expression, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2s : finite_dg_structure ((2 : ℝ) • fun b : ring_hom_data L t => min 0 (neg_log (b.1 t))) :=
    finite_dg_structure.map₂ hM.both (fun x _ => 2 * x) (by simp) hps hps
  unfold finite_intermediate_fields.defect_value
  rw [h1, hM.integral_axioms_2.sub_2 hM.both hs h2s, hM.integral_axioms_2.smul 2 _ hps, pm_intertwining]
  ring

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

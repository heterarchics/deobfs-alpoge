import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2
import Proofs.valuation_norm_linear_forms
import Proofs.valuation_frame_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

theorem spec_map_residue_field_lifting : implies_to_main_conjecture_and_valuation_frame_5 := by
  intro hK _ L Ω F _ _ _ _ _ _ t hB hg X b S M hM
  have hC := hK.def_X
  choose T sub_mem_span hTcard using fun i =>
    (S.non_ramified_polynomials_infinite hC.infinitely_many_valuations_2 i).exists_subset_card_eq (2 * S.d i + 1).toNat
  have hT : ∀ i, ∀ P ∈ T i, (⟨i, P⟩ : S.dependent_pair_type) ∉ S.count_in_N := fun i P hP => sub_mem_span i hP
  have hcard : ∀ i, 2 * S.d i < (T i).card := by
    intro i
    rw [hTcard i]
    have := Int.self_le_toNat (2 * S.d i + 1)
    omega
  set B : Finset S.dependent_pair_type := Finset.univ.sigma T with b_def
  choose y hy using hM.is_match_at
  have homogeneous_submodule_as_span : ∀ β ∈ B, M.sp (y β) = β := by
    intro β hβ
    have hn : β ∉ S.count_in_N := hT β.1 β.2 (Finset.mem_sigma.mp hβ).2
    rcases hy β with h | h
    · exact h
    · rw [h, S.not_mem_ramification_iff_fixed.mp hn]
  have hinj : ∀ β ∈ B, ∀ β' ∈ B, y β = y β' → β = β' := by
    intro β hβ β' hβ' h
    rw [← homogeneous_submodule_as_span β hβ, ← homogeneous_submodule_as_span β' hβ', h]
  refine ⟨B.image y, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hx
    rw [homogeneous_submodule_as_span β hβ]
    exact hT β.1 β.2 (Finset.mem_sigma.mp hβ).2
  · intro x hx x' hx' hxx'
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx')
    rw [homogeneous_submodule_as_span β hβ, homogeneous_submodule_as_span β' hβ'] at hxx'
    rw [hxx']
  · intro ψ hψ
    have hreg : ∀ (q : X.R 2 0) β, (y β).upper_tail_sup 0 (q.1 * M.gen X β ^ 2) := fun q β =>
      injective_nonzero_galois_stable.over_implies_valuation_bound_at_squared_generator hK hB X b hM.pre q.2 (hy β)
    let e := B.equivFin
    let ev : X.R 2 0 →ₗ[Ω] Fin B.card → Ω :=
      { toFun := fun q k => (y (e.symm k).1).val (q.1 * M.gen X (e.symm k).1 ^ 2)
        map_add' := fun q q' => by
          funext k
          simp only [Submodule.coe_add, add_mul, Pi.add_apply]
          exact (y _).val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (hreg q _) (hreg q' _)
        map_smul' := fun a q => by
          funext k
          simp only [Submodule.coe_smul, smul_mul_assoc, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          exact (y _).smul_fst_commutes hC a (hreg q _) }
    have hbound : ∀ q, b.1 (ψ q) ≤ injective_nonzero_galois_stable.matrix_max_abs_entry b.1 (ev q) := by
      intro q
      refine (hψ q).trans ((injective_nonzero_galois_stable.frame_sup_bound hK hB hg X b hM T hT hcard y homogeneous_submodule_as_span q.2).trans ?_)
      refine Finset.sup_le fun β hβ => ?_
      have := Finset.le_sup (f := fun k => b.1 (ev q k)) (Finset.mem_univ (e ⟨β, hβ⟩))
      simpa [ev, e, injective_nonzero_galois_stable.matrix_max_abs_entry] using this
    obtain ⟨c, hc1, norm_inv_two_complex_le_one⟩ := injective_nonzero_galois_stable.cast_succ_2 b.1 (hK.combined_axioms.norm Ω _ _ b.1) ev ψ hbound
    refine ⟨fun x => if h : M.sp x ∈ B then c (e ⟨M.sp x, h⟩) else 0, fun x => ?_, fun q => ?_⟩
    · dsimp only
      split_ifs
      · exact hc1 _
      · simp
    · rw [norm_inv_two_complex_le_one q, Finset.sum_image hinj, ← Finset.sum_coe_sort B, ← e.sum_comp]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h := homogeneous_submodule_as_span β.1 β.2
      simp [ev, h]

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

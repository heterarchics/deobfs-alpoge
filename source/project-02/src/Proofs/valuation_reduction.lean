import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

theorem valuation_reduction_main_implication : prop_l_lattice_reduction_core := by
  intro cl convolution_shift_identity_witt_vector_measure co lo nat_literal_bound rc reindex_multiset_element L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf
  have le := fun i => hM.shift_deriv i a (fun c => by rw [hI.lift c, hM.ext]; exact hI.log c) (hI.size i)
  have shift_deriv := fun i => (reindex_multiset_element L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).1
  have reg : ∀ y ∉ D, ∀ h, y.upper_tail_sup 0 h → y.upper_tail_sup 0 (a h) := fun y hy h =>
    (((lo Ω F X d a hI.lift).2 y _ (y.valuation_uniformizer_val cl.h_val_surjective)).2.1 (hI.norm_bound_term.2 y hy) h).1
  have tuple_x := fun β : S.dependent_pair_type => co L _ (S.X _) β.2 (reduction_map_lattice_reduction_core M β) (hM.par β).2.1
  have log_val_sum_bound : ∀ x ∈ D, ∀ j, witt_congruence_pair b.1 (x.basis_enum (reduced_coordinate M x) j (a (reduced_coordinate M x))) ((M.sp x).2.basis_enum (reduction_map_lattice_reduction_core M (M.sp x)) j
      (lifted_derivation_action_lattice_reduction_core_3 M a (M.sp x).1 * (S.X _).D (reduction_map_lattice_reduction_core M (M.sp x)))) := fun x hx j => by
    obtain ⟨-, -, h1, h2, h3, -⟩ := rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)
    have := h3 _ ((le _ _).trans h1.le) (fun y hy e => reg y (fun h_approx_growth => hy (hI.marks.1 h_approx_growth hx e)) _
      (y.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation ((hM.par _).1.1 y (Or.inl e)) (y.zero_algebraMap cl.trivial_on_base _))) j
    rwa [shift_deriv _ _ h1.le, h2] at this
  have node : ∀ β ∈ S.count_in_N, a (M.par β) / M.par β ∈ M.computable_with_exp_bound β ∧
      M.red β.1 (a (M.par β) / M.par β) = reduction_map_lattice_reduction_core M β ^ (-1 : ℤ) * (lifted_derivation_action_lattice_reduction_core_3 M a β.1 * (S.X _).D (reduction_map_lattice_reduction_core M β)) := by
    intro β hβ
    obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
    obtain ⟨p0, h_nonvanishing_19⟩ := mul_ne_zero_iff.1 (hc ▸ (map_ne_zero (algebraMap Ω F)).2 c0)
    have v1 : ∀ i, M.v i (a (M.par β) / M.par β) ≤ 1 := fun i => by
      rw [map_div₀]
      exact div_le_one_of_le₀ (le i _) (by simp)
    refine ⟨⟨fun y hy => ?_, v1 _, v1 _⟩, ?_⟩
    · have h_approx_growth : y ∉ D := fun h => hI.marks.2.1 y h (hy.elim (· ▸ hβ) (· ▸ S.action_membership_equiv.2 hβ))
      have h1 := (hM.par β).1.1 y hy
      have h2 := (y.iff_le_valuation h_nonvanishing_19).1 ((hM.par (S.H_dominates_image β)).1.1 y (M.over_iff_conjugation_over.2 hy))
      have h3 := cl.valuation_log_index_multiplicative_height_valuation_decompositio Ω F y _ _ p0 h_nonvanishing_19
      rw [hc, cl.trivial_on_base Ω F y c c0] at h3
      have h4 := (y.iff_le_valuation p0).1 h1
      simpa [div_eq_mul_inv] using y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (reg y h_approx_growth _ h1) (y.integral_inv_of_unit_residue cl p0 (by omega))
    · rw [hM.tocompatible_valuation_axioms.red_div ((le _ _).trans (hM.par β).1.2.1) (convolution_shift_identity_witt_vector_measure.coord L Ω F t ht X b S M hM.pre β).2.2.1,
        shift_deriv _ _ (hM.par β).1.2.1, zpow_neg_one, div_eq_inv_mul, reduction_map_lattice_reduction_core]
  have val : ∀ β ∈ S.count_in_N, ∀ y, M.Over y β →
      witt_congruence_pair b.1 (y.val (a (M.par β) / M.par β)) (degree_limsup_at_epsilon S (lifted_derivation_action_lattice_reduction_core_3 M a) (reduction_map_lattice_reduction_core M) β) := fun β hβ y hy => by
    obtain ⟨h1, h2⟩ := hM.value β _ (node β hβ).1
    have := h2 y hy
    rwa [(tuple_x β).2.2.2.2.2.2.1 _ h1, (node β hβ).2, (tuple_x β).2.2.1] at this
  refine ⟨fun β => ⟨(hM.par β).2.1, ?_⟩, fun x hx => log_val_sum_bound x hx 1, fun β hβ c hc => ?_⟩
  · split_ifs with c1 c2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 c1
      refine ((tuple_x _).2.2.2.2.1 _ _).2 fun l hl => (log_val_sum_bound x hx l).unique_2 ?_
      rw [((co Ω F X x _ (hI.norm_bound_term.1 x hx).1).2.2.2.2.1 _ _).1 (hI.norm_bound_term.1 x hx).2 l hl]
      simp [witt_congruence_pair]
    · refine ((tuple_x _).2.2.2.2.1 _ _).2 fun l hl => ?_
      have := ((tuple_x _).2.2.2.2.1 _ _).1 (hM.value β _ (node β c2).1).1 (l - 1) (by omega)
      rw [(node β c2).2, (tuple_x β).2.2.1] at this
      simpa using this
    · rw [reduction_map_lattice_reduction_core, ← shift_deriv _ _ (hM.par β).1.2.1]
      refine (hM.value β _ ⟨fun y hy => reg y (fun h => c1 (Finset.mem_image.2 ⟨y, h, ?_⟩)) _ ((hM.par β).1.1 y hy),
        (le _ _).trans (hM.par β).1.2.1, (le _ _).trans (hM.par β).1.2.2⟩).1
      exact hy.elim id fun h => h.trans (S.not_mem_ramification_iff_fixed.1 c2)
  · obtain ⟨y, hy⟩ := hM.is_match_at β
    have hβ' := S.action_membership_equiv.2 hβ
    have := (val β hβ y hy).add (val _ hβ' y (M.over_iff_conjugation_over.2 hy))
    obtain ⟨c', c0, -, hc'⟩ := (hM.par β).2.2 hβ
    obtain ⟨p0, h_nonvanishing_19⟩ := mul_ne_zero_iff.1 (hc' ▸ (map_ne_zero (algebraMap Ω F)).2 c0)
    have e : a (M.par β) / M.par β + a (M.par (S.H_dominates_image β)) / M.par (S.H_dominates_image β) = algebraMap Ω F (d c / c) := by
      rw [map_div₀, ← hI.lift c, ← show _ = algebraMap Ω F c from hc, a.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rwa [← y.val_add_height_bound_valuation_framework cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx ((node β hβ).1.1 y hy)
      ((node _ hβ').1.1 y (M.over_iff_conjugation_over.2 hy)), e, y.val_algebraMap_eq_id cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx] at this

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

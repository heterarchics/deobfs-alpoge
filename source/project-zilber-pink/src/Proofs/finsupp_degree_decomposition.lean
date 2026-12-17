module
public import Proofs.zmod_digit_extraction
@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
open Finsupp Submodule
section Ring
variable {R : Type} [CommRing R] {g g' : eventually_identity_linear_equiv_subgroup R} {d : ℕ}
abbrev closure_transfer_across_spans (R : Type) [CommRing R] (s : Finset ℕ) : Submodule R (ℕ →₀ R) :=
  supported R R (s : Set ℕ)
theorem generator_in_span_modular_pair_constructions {s : Finset ℕ} {a : ℕ →₀ R} : a ∈ closure_transfer_across_spans R s ↔ a.support ⊆ s :=
  mem_supported R a
theorem single_mem_finitely_supported_submodule {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : single l (1 : R) ∈ closure_transfer_across_spans R s :=
  single_mem_supported R 1 h
theorem span_eq_finsupp_support_subset (s : Finset ℕ) : closure_transfer_across_spans R s = span R ((fun l => single l (1 : R)) '' s) :=
  supported_eq_span_single R (s : Set ℕ)
theorem ring_hom_image_preserves (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {a : ℕ →₀ R} (ha : a ∈ closure_transfer_across_spans R (Finset.range d)) :
    g.1 a ∈ closure_transfer_across_spans R (Finset.range d) := by
  rw [span_eq_finsupp_support_subset] at ha ⊢
  refine span_le.2 ?_ ((map_span g.val.toLinearMap _).le ⟨a, ha, rfl⟩)
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  exact (span_eq_finsupp_support_subset _).le (generator_in_span_modular_pair_constructions.2 (hg.2 l (by simpa using hl)))
theorem identity_on_high_degree (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {a : ℕ →₀ R} (ha : a ∈ supported R R {l | ¬l < d}) :
    g.1 a = a := by
  rw [supported_eq_span_single] at ha
  exact LinearMap.eqOn_span' (f := g.val.toLinearMap) (g := LinearMap.id)
    (by rintro _ ⟨l, hl, rfl⟩; exact hg.1 l (not_lt.1 hl)) ha
theorem splitting_lemma_surjective_hom (d : ℕ) (a : ℕ →₀ R) :
    ∃ b ∈ closure_transfer_across_spans R (Finset.range d), ∃ c ∈ supported R R {l | ¬l < d}, a = b + c :=
  ⟨a.filter (· < d), (mem_supported R _).2 fun l hl => by simp_all, a.filter (fun l => ¬l < d),
    (mem_supported R _).2 fun l hl => by simp_all, (filter_add_filter_not a (· < d)).symm⟩
theorem low_high_intersection_trivial_independent_family_triangular_decomposition_3 {c : ℕ →₀ R} (h : c ∈ closure_transfer_across_spans R (Finset.range d))
    (h' : c ∈ supported R R {l | ¬l < d}) : c = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2 fun l hl => ?_)
  exact (mem_supported R c).1 h' hl (by simpa using (mem_supported R c).1 h hl)
theorem is_rational_identity (d : ℕ) : eventually_identity_linear_equiv_subgroup.monotone_predicate_le (1 : eventually_identity_linear_equiv_subgroup R) d :=
  ⟨fun _ _ => rfl, fun _ hl => support_single_subset.trans (by simpa using hl)⟩
theorem divisibility_monotone_in_degree_evaluation_maps_and_complement_decomposition (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {d' : ℕ} (h : d ≤ d') : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d' := by
  refine ⟨fun l hl => hg.1 l (h.trans hl), fun l hl => ?_⟩
  by_cases h0 : l < d
  · exact (hg.2 l h0).trans (Finset.range_subset_range.2 h)
  · rw [hg.1 l (not_lt.1 h0)]; exact support_single_subset.trans (by simpa using hl)
theorem degree_preservation_mul (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (hg' : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g' d) : eventually_identity_linear_equiv_subgroup.monotone_predicate_le (g * g') d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩ <;> rw [Subgroup.coe_mul, LinearEquiv.mul_apply]
  · rw [hg'.1 l hl, hg.1 l hl]
  · exact generator_in_span_modular_pair_constructions.1 (ring_hom_image_preserves hg (ring_hom_image_preserves hg' (single_mem_finitely_supported_submodule (Finset.mem_range.2 hl))))
theorem degree_preservation_reflects (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {a : ℕ →₀ R} (ha : g.1 a ∈ closure_transfer_across_spans R (Finset.range d)) :
    a ∈ closure_transfer_across_spans R (Finset.range d) := by
  obtain ⟨b, hb, c, hc, rfl⟩ := splitting_lemma_surjective_hom d a
  rw [map_add, identity_on_high_degree hg hc] at ha
  rwa [low_high_intersection_trivial_independent_family_triangular_decomposition_3 (by simpa using (closure_transfer_across_spans R _).sub_mem ha (ring_hom_image_preserves hg hb)) hc, add_zero]
theorem degree_preservation_inv (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g⁻¹ d :=
  ⟨fun l hl => g.val.injective ((g.val.apply_symm_apply _).trans (hg.1 l hl).symm),
    fun l hl => generator_in_span_modular_pair_constructions.1 (degree_preservation_reflects hg (a := g.val.symm _)
      (by rw [g.val.apply_symm_apply]; exact single_mem_finitely_supported_submodule (Finset.mem_range.2 hl)))⟩
theorem degree_preservation_map_submodule (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) :
    (closure_transfer_across_spans R (Finset.range d)).map g.1.toLinearMap = closure_transfer_across_spans R (Finset.range d) :=
  le_antisymm (fun _ ⟨_, ha, h⟩ => h ▸ ring_hom_image_preserves hg ha) fun a ha => ⟨g.val.symm a,
    degree_preservation_reflects hg (by rwa [g.val.apply_symm_apply]), g.val.apply_symm_apply a⟩
def dilatransvection_to_triangular (ψ : Module.Dual R (ℕ →₀ R)) (w : ℕ →₀ R) (h : IsUnit (1 + ψ w))
    (hψ : ∀ᶠ n in atTop, ψ (single n 1) = 0) : eventually_identity_linear_equiv_subgroup R :=
  ⟨LinearEquiv.dilatransvection h, hψ.mono fun n hn => by
    rw [LinearEquiv.dilatransvection.apply, hn, zero_smul, add_zero]⟩
theorem shear_map_formula {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ)
    (x : ℕ →₀ R) :
    (dilatransvection_to_triangular ψ w h hψ).1 x = x + ψ x • w := LinearEquiv.dilatransvection.apply
theorem shear_preserves_degree {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ)
    (h₁ : ∀ l, d ≤ l → ψ (single l 1) = 0) (h₂ : w ∈ closure_transfer_across_spans R (Finset.range d)) :
    eventually_identity_linear_equiv_subgroup.monotone_predicate_le (dilatransvection_to_triangular ψ w h hψ) d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩ <;> rw [shear_map_formula]
  · rw [h₁ l hl, zero_smul, add_zero]
  · exact generator_in_span_modular_pair_constructions.1 (add_mem (single_mem_finitely_supported_submodule (Finset.mem_range.2 hl)) (smul_mem _ _ h₂))
theorem finsupp_range_decomposition_independent_family_triangular_decomposition_3 {a : ℕ →₀ R} (ha : a ∈ closure_transfer_across_spans R (Finset.range d)) :
    a = ∑ β : Fin d, a β • single (β : ℕ) (1 : R) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => a l • single l (1 : R)) d]
  conv_lhs => rw [← sum_single a]
  rw [sum_of_support_subset a (generator_in_span_modular_pair_constructions.1 ha) (fun l c => single l c) (by simp)]
  simp
theorem permuted_matrix_is_unit_independent_family_triangular_decomposition_3 (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (π : Equiv.Perm (Fin d)) :
    IsUnit (Matrix.of fun α β : Fin d => g.1 (single (π α) 1) β) := by
  let N : Matrix (Fin d) (Fin d) R := .of fun β γ => g⁻¹.val (single (β : ℕ) 1) (π γ)
  refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (B := N) ?_)
  ext α γ
  have key : g⁻¹.val (g.val (single (π α : ℕ) 1)) = single (π α : ℕ) 1 := by
    simp [← LinearEquiv.mul_apply, ← Subgroup.coe_mul]
  rw [finsupp_range_decomposition_independent_family_triangular_decomposition_3 ((mem_supported _ _).2 (Finset.coe_subset.2 (hg.2 _ (π α).2))), map_sum] at key
  have key := congrArg (fun x : ℕ →₀ R => x (π γ : ℕ)) key
  simp only [map_smul, finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at key
  simp only [Matrix.mul_apply, N, Matrix.of_apply, key, Matrix.one_apply, single_apply,
    Fin.val_inj, Equiv.apply_eq_iff_eq]
end Ring
section Field
variable {F : Type} [Field F] {d : ℕ}
theorem finrank_low_degree_submodule (s : Finset ℕ) : Module.finrank F (closure_transfer_across_spans F s) = s.card := by
  rw [(supportedEquivFinsupp (M := F) (R := F) (s : Set ℕ)).finrank_eq,
    Module.finrank_finsupp_self]; simp
theorem exists_linear_map_extending_indep_family {b : ℕ → ℕ →₀ F}
    (hb : LinearIndepOn F b (Finset.range d : Set ℕ))
    (hs : span F (b '' (Finset.range d : Set ℕ)) = closure_transfer_across_spans F (Finset.range d)) :
    ∃ g : eventually_identity_linear_equiv_subgroup F, eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d ∧ ∀ l < d, g.1 (single l 1) = b l := by
  classical
  let w : ℕ → ℕ →₀ F := fun l => if l < d then b l else single l 1
  have hlo : ∀ l ∈ (Finset.range d : Set ℕ), w l = b l := fun l hl => by
    simp [w, by simpa using hl]
  have hhi : ∀ l ∈ {l | ¬l < d}, w l = single l 1 := fun l hl => by simp [w, hl.out]
  have h_product_bound_7 : (Finset.range d : Set ℕ) ∪ {l | ¬l < d} = Set.univ := by ext; simp [lt_or_ge]
  have diag_conjugator_low_eigenvalue : span F (w '' (Finset.range d)) = closure_transfer_across_spans F (Finset.range d) := by
    rw [← hs, Set.image_congr hlo]
  have h_pow_bound_14 : span F (w '' {l | ¬l < d}) = supported F F {l | ¬l < d} := by
    rw [supported_eq_span_single, Set.image_congr hhi]
  have hli : LinearIndependent F w := by
    rw [← linearIndepOn_univ_iff, ← h_product_bound_7]
    refine (hb.congr fun l hl => (hlo l hl).symm).union (((linearIndependent_single_one
      F ℕ).linearIndepOn _).congr fun l hl => (hhi l hl).symm) ?_
    rw [diag_conjugator_low_eigenvalue, h_pow_bound_14]
    exact disjoint_supported_supported (Set.disjoint_left.2 fun l hl h => h (by simpa using hl))
  have exists_integer_valued_element_sharing_kernel : ⊤ ≤ span F (Set.range w) := by
    rw [← supported_univ (M := F) (R := F), ← h_product_bound_7, supported_union, ← closure_transfer_across_spans, ← diag_conjugator_low_eigenvalue, ← h_pow_bound_14]
    exact sup_le (span_mono (Set.image_subset_range _ _)) (span_mono (Set.image_subset_range _ _))
  let E := Finsupp.basisSingleOne.equiv (Module.Basis.mk hli exists_integer_valued_element_sharing_kernel) (Equiv.refl ℕ)
  have hE : ∀ l, E (single l 1) = w l := fun l =>
    (Finsupp.basisSingleOne.equiv_apply l _ _).trans (Module.Basis.mk_apply hli exists_integer_valued_element_sharing_kernel l)
  refine ⟨⟨E, eventually_atTop.2 ⟨d, fun n hn => (hE n).trans (hhi n (not_lt.2 hn))⟩⟩,
    ⟨fun l hl => (hE l).trans (hhi l (not_lt.2 hl)), fun l hl => ?_⟩,
    fun l hl => (hE l).trans (hlo l (by simpa using hl))⟩
  change (E _).support ⊆ Finset.range d
  rw [hE, hlo l (by simpa using hl)]
  exact Finset.coe_subset.1 ((mem_supported _ _).1
    (hs ▸ subset_span (Set.mem_image_of_mem b (Finset.mem_range.2 hl))))
open Classical in
private theorem span_image_under_extending_map {b : ℕ → ℕ →₀ F} {g : eventually_identity_linear_equiv_subgroup F}
    (hgb : ∀ l < d, g.1 (single l 1) = b l)
    {t : Set (ℕ →₀ F)} (ht : t ⊆ b '' (Finset.range d : Set ℕ)) :
    (closure_transfer_across_spans F ((Finset.range d).filter (fun l => b l ∈ t))).map g.1.toLinearMap = span F t := by
  rw [span_eq_finsupp_support_subset, map_span, ← Set.image_comp]
  congr 1; ext x; constructor
  · rintro ⟨l, hl, rfl⟩
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hl
    simpa [hgb l hl.1] using hl.2
  · intro hx
    obtain ⟨l, hl, rfl⟩ := ht hx
    rw [Finset.mem_coe, Finset.mem_range] at hl
    exact ⟨l, by simp [hl, hx], by simp [hgb l hl]⟩
theorem submodules_as_images_under_common_map {S S' : Submodule F (ℕ →₀ F)} (h : S ≤ closure_transfer_across_spans F (Finset.range d))
    (h' : S' ≤ closure_transfer_across_spans F (Finset.range d)) : ∃ (g : eventually_identity_linear_equiv_subgroup F) (s s' : Finset ℕ), eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d ∧
      s ⊆ Finset.range d ∧ s' ⊆ Finset.range d ∧ S = (closure_transfer_across_spans F s).map g.1.toLinearMap ∧
      S' = (closure_transfer_across_spans F s').map g.1.toLinearMap := by
  classical
  obtain ⟨t0, height_of_finite_family_nonneg, span_quotient_mk_eq_bot, h_linear_independent_2⟩ :=
    exists_linearIndependent F ((S ⊓ S' : Submodule F _) : Set (ℕ →₀ F))
  rw [span_eq] at span_quotient_mk_eq_bot
  have h_linear_independent_2 : LinearIndepOn F id t0 := h_linear_independent_2
  have ring_hom_ext_via_adic_hausdorff : ∀ U : Submodule F (ℕ →₀ F), S ⊓ S' ≤ U →
      ∃ t, t0 ⊆ t ∧ LinearIndepOn F id t ∧ span F t = U := fun U hU => by
    obtain ⟨t, htU, h0t, hUt, hli⟩ := exists_linearIndepOn_extension h_linear_independent_2
      fun x hx => hU (height_of_finite_family_nonneg hx)
    exact ⟨t, h0t, hli, le_antisymm (span_le.2 htU) (by simpa using hUt)⟩
  obtain ⟨t1, height_zero_one_bound_2, h_lin_indep_2, rfl⟩ := ring_hom_ext_via_adic_hausdorff S inf_le_left
  obtain ⟨t2, h_height_bound_25, h_lin_indep_11, rfl⟩ := ring_hom_ext_via_adic_hausdorff S' inf_le_right
  have h_lin_indep_union : LinearIndepOn F id (t1 ∪ t2 \ t0) := h_lin_indep_2.union (h_lin_indep_11.mono Set.sdiff_subset) <|
    disjoint_def.2 fun x hx1 hx2 => by
      have := ((linearIndepOn_union_iff Set.disjoint_sdiff_right).1
        (Set.union_sdiff_cancel h_height_bound_25 ▸ h_lin_indep_11)).2.2
      simp only [Set.image_id] at *
      exact disjoint_def.1 this x (span_quotient_mk_eq_bot ▸ ⟨hx1, span_mono Set.sdiff_subset hx2⟩) hx2
  obtain ⟨w, hwV, huw, place_val_bound, h_extension_prop_2⟩ := exists_linearIndepOn_extension h_lin_indep_union (Set.union_subset
    (fun x hx => h (subset_span hx)) fun x hx => h' (subset_span hx.1))
  have h_span_eq_subspace : span F w = closure_transfer_across_spans F (Finset.range d) :=
    le_antisymm (span_le.2 hwV) (by simpa using place_val_bound)
  have : Fintype w := @Fintype.ofFinite _ <| LinearIndependent.finite_of_le_span_finite _
    h_extension_prop_2.linearIndependent ((fun l => single l 1) '' (Finset.range d : Set ℕ))
    (by rintro _ ⟨x, rfl⟩; rw [← supported_eq_span_single]; exact hwV x.2)
  obtain ⟨b, hb⟩ := (Finset.range d).finite_toSet.exists_bijOn_of_encard_eq (t := w) (by
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_eq_coe_toFinset_card,
      ← finrank_span_set_eq_card h_extension_prop_2, h_span_eq_subspace, finrank_low_degree_submodule])
  obtain ⟨g, hg, hgb⟩ := exists_linear_map_extending_indep_family
    ((linearIndepOn_iff_image hb.injOn).2 (hb.image_eq ▸ h_extension_prop_2)) (hb.image_eq ▸ h_span_eq_subspace)
  have h2 : t2 ⊆ t1 ∪ t2 \ t0 := fun x hx =>
    (em (x ∈ t0)).elim (.inl ∘ (height_zero_one_bound_2 ·)) (.inr ⟨hx, ·⟩)
  exact ⟨g, _, _, hg, Finset.filter_subset _ _, Finset.filter_subset _ _,
    (span_image_under_extending_map hgb (hb.image_eq ▸ Set.subset_union_left.trans huw)).symm,
    (span_image_under_extending_map hgb (hb.image_eq ▸ h2.trans huw)).symm⟩
end Field
end entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence

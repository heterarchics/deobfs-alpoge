import Proofs.algebraic_transcendental_eval

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable

open Module IntermediateField Polynomial bounded_height_framework.reduced_basis_valuation algebraic_transcendental_extension_lemmas

theorem wittrig_evaluation_implies_transcendental_conjecture : wittrig_weight_implies_intermediate_field_transcendental := by
  intro extended_scheme_structure_instance form canon g hg Ω F _ _ _ _ hG n K _ _ hP
  obtain ⟨i, p, hip, hgen, trans_degree_exact⟩ := hP
  obtain ⟨hMU, -, hind⟩ := form g hg Ω F hG
  obtain ⟨t₀, ht₀, pred_trace, total_coeff_degree⟩ := canon g hg Ω F hG
  have := hG.def_X
  have : FiniteDimensional Ω⟮t₀⟯ F :=
    (extended_scheme_structure_instance.def_X.derivation_negativity_degree Ω F t₀ fun c hc => pred_trace (hc ▸ isAlgebraic_algebraMap c)).1
  have hU : ∀ μ : finite_set_of_pullbacks Ω F, algebraMap Ω F μ ∈ galois_invariant_subfield Ω F := fun μ => (hMU μ).2 μ.2
  have hpi : ∀ l, (p l).comp (integral_closure_to_integral_domain_hom hU) = i.toRingHom := fun l => RingHom.ext fun μ => hip l μ _ rfl
  let L : IntermediateField ℂ K := adjoin ℂ (Set.range i ∪ ⋃ l : Fin n, Set.range (p l.castSucc))
  have ik_le_jk_plus_lk : ∀ μ, i μ ∈ L := fun μ => subset_adjoin _ _ (Or.inl ⟨μ, rfl⟩)
  have h_ratio_well_def : adjoin ℂ ((L : Set K) ∪ Set.range (p (Fin.last n))) = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro x (⟨μ, rfl⟩ | hx)
    · exact subset_adjoin _ _ (Or.inl (ik_le_jk_plus_lk μ))
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
      induction l using Fin.lastCases with
      | last => exact subset_adjoin _ _ (Or.inr hl)
      | cast l =>
        exact subset_adjoin _ _ (Or.inl (subset_adjoin _ _ (Or.inr (Set.mem_iUnion.mpr ⟨l, hl⟩))))
  obtain ⟨hfd, hle⟩ := finrank_bound_by_natDegree hU hind ht₀ pred_trace L (p (Fin.last n)) i.toRingHom (hpi _) ik_le_jk_plus_lk h_ratio_well_def
  refine ⟨L, p (Fin.last n) ⟨t₀, ht₀⟩, ?_, Module.finrank_pos, hle.trans total_coeff_degree⟩
  intro halg
  let : Algebra (finite_set_of_pullbacks Ω F) K := i.toRingHom.toAlgebra
  have : IsScalarTower ℂ (finite_set_of_pullbacks Ω F) K := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  let s : Set K := Set.range fun l : Fin n => p l.castSucc ⟨t₀, ht₀⟩
  let R := Algebra.adjoin (finite_set_of_pullbacks Ω F) s
  have hR : ∀ x ∈ R, IsAlgebraic R x := fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : R)
  have h_ev_eq_2 : ∀ μ, i μ ∈ R := fun μ => R.algebraMap_mem μ
  let galois_orbit_finiteness_2 := algebraic_elements_intermediate_field ℂ R K fun c => by rw [← i.commutes]; exact hR _ (h_ev_eq_2 _)
  have upper_bound_complexity_degree_bounds : ∀ μ, i μ ∈ galois_orbit_finiteness_2 := fun μ => hR _ (h_ev_eq_2 μ)
  have h_cone_admissibility : ∀ l, p l ⟨t₀, ht₀⟩ ∈ galois_orbit_finiteness_2 → ∀ u, p l u ∈ galois_orbit_finiteness_2 := fun l ht u =>
    algebraic_image_under_ring_hom hU hind ht₀ pred_trace galois_orbit_finiteness_2.toSubfield (fun _ hx => hx) (p l) i.toRingHom (hpi l) upper_bound_complexity_degree_bounds ht u
  have hcast : ∀ (l : Fin n) u, p l.castSucc u ∈ galois_orbit_finiteness_2 := fun l =>
    h_cone_admissibility _ (hR _ (Algebra.subset_adjoin ⟨l, rfl⟩))
  have h_local_bound_4 : L ≤ galois_orbit_finiteness_2 := by
    rw [adjoin_le_iff]
    rintro _ (⟨μ, rfl⟩ | hx)
    · exact upper_bound_complexity_degree_bounds μ
    · obtain ⟨l, u, rfl⟩ := Set.mem_iUnion.mp hx
      exact hcast l u
  have ht : p (Fin.last n) ⟨t₀, ht₀⟩ ∈ galois_orbit_finiteness_2 := by
    obtain ⟨Q, h_log_height_nonneg_2, hQ⟩ := halg
    refine root_of_poly_with_algebraic_coeffs_is_algebraic (Q.map (algebraMap L K))
      ((Polynomial.map_ne_zero_iff (algebraMap L K).injective).mpr h_log_height_nonneg_2) (fun m => ?_)
      (by rw [eval_map, ← aeval_def, hQ])
    rw [coeff_map]
    exact h_local_bound_4 (Q.coeff m).2
  have h_c_ne_top : galois_orbit_finiteness_2 = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro _ (⟨μ, rfl⟩ | hx)
    · exact upper_bound_complexity_degree_bounds μ
    · obtain ⟨l, u, rfl⟩ := Set.mem_iUnion.mp hx
      induction l using Fin.lastCases with
      | last => exact h_cone_admissibility _ ht u
      | cast l => exact hcast l u
  have : Algebra.IsAlgebraic R K := ⟨fun x => (h_c_ne_top ▸ IntermediateField.mem_top : x ∈ galois_orbit_finiteness_2)⟩
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk (finite_set_of_pullbacks Ω F) s
  have h2 : Cardinal.mk s ≤ n := Cardinal.mk_range_le.trans (by simp)
  have h3 : Algebra.trdeg ℂ (finite_set_of_pullbacks Ω F) ≤ Algebra.trdeg ℂ Ω :=
    trdeg_le_of_injective (finite_set_of_pullbacks Ω F).val Subtype.val_injective
  have : FaithfulSMul ℂ (finite_set_of_pullbacks Ω F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℂ (finite_set_of_pullbacks Ω F)).injective
  have : FaithfulSMul (finite_set_of_pullbacks Ω F) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (finite_set_of_pullbacks Ω F) K).injective
  have h4 := trdeg_add_eq ℂ (finite_set_of_pullbacks Ω F) (A := K)
  rw [trans_degree_exact] at h4
  rw [hG.dim] at h3
  have h5 : ((3 * g - 3 + (n + 1) : ℕ) : Cardinal) ≤ ((3 * g - 3 + n : ℕ) : Cardinal) := by
    rw [← h4, Nat.cast_add]
    exact add_le_add h3 (h1.trans h2)
  norm_cast at h5
  omega

end bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable

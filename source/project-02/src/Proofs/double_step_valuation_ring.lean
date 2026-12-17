module
public import Proofs.geometric_height_statements
public import Proofs.derivation_integrality_descent
public import Proofs.valuation_comap_transcendence
public import Proofs.transcendence_valuation_construction

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements
open MvPolynomial bounded_height_framework.derivation_valuation_main.cross_term_type double_step_derivation_height_main_2

theorem double_step_valuation_ring_nonvanishing : double_step_derivation_height_main_2 := by
  intro pole place comap K M ι _ _ _ _ _ _ n τ R D H ρ hτ h_hypothesis_3 hKM h_integral h_witness_107 coproduct_pair_prop h_sigma_15 h_alg_indep_apply h_divisor_exists_2 h_integral_product hρ
  classical
  have := Fintype.ofFinite ι
  obtain ⟨t, ht⟩ := h_hypothesis_3
  obtain ⟨g, hg⟩ := h_witness_107
  set u : Finset M := t.image (algebraMap K M) ∪ g ∪ Finset.univ.biUnion (fun j => g.image (D j)) ∪ {ρ}
  set K₁ := IntermediateField.adjoin ℚ (u : Set M)
  have hu : ∀ y ∈ u, y ∈ K₁ := fun y hy => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hy)
  have hsK : ∀ j, ∀ x ∈ (g : Set M), x ∈ K₁ ∧ D j x ∈ K₁ := by
    intro j x hx
    refine ⟨hu x (by simp [u, Finset.mem_coe.mp hx]), hu _ ?_⟩
    simp only [u, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    exact Or.inl (Or.inr ⟨j, Finset.mem_univ _, x, hx, rfl⟩)
  have h_g_le_n_2 : ∀ x ∈ (g : Set M), x ∈ R := fun x hx => hg ▸ Algebra.subset_adjoin hx
  have subalgebra_le : R ≤ K₁.toSubalgebra := by
    rw [← hg]
    exact Algebra.adjoin_le fun x hx => hu x (by simp [u, Finset.mem_coe.mp hx])
  have h_mem_11 : ρ ∈ K₁ := hu ρ (by simp [u])
  have h_k_bound_5 : ∀ x : K, algebraMap K M x ∈ K₁ := by
    intro x
    have hx : x ∈ IntermediateField.adjoin ℚ (t : Set K) := ht ▸ IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hu _ (by simp [u, Finset.mem_coe.mp hx])
    | algebraMap q => rw [← IsScalarTower.algebraMap_apply]; exact K₁.algebraMap_mem q
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  set F := IntermediateField.adjoin ℚ (g : Set M)
  have h_intro_121 : R ≤ F.toSubalgebra := by
    rw [← hg]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ _)
  have hstab : ∀ j, ∀ y ∈ K₁, D j y ∈ K₁ := fun j y hy =>
    derivation_of_integral_element_in_subfield (D j) F K₁ (derivation_preserves_adjoin_derivation_integrality_descent (D j) K₁ g (hsK j)) hy
      (IsAlgebraic.tower_top_of_subalgebra_le h_intro_121 (h_integral y)).isIntegral
  set R₁ : Subalgebra ℚ K₁ := R.comap K₁.val with hR₁
  let d := fun j => derivation_restrict_to_subfield (D j) K₁ (hstab j)
  let φ₀ : R₁ →+* R :=
    { toFun := fun r => ⟨((r : K₁) : M), r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Bijective φ₀ :=
    ⟨fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun r : R => (r : M)) hab)),
      fun r => ⟨⟨⟨r, subalgebra_le r.2⟩, r.2⟩, rfl⟩⟩
  let φ := RingEquiv.ofBijective φ₀ hφ
  have hcomp : (algebraMap R M).comp (φ : R₁ →+* R) = (K₁.val : K₁ →+* M).comp (algebraMap R₁ K₁) :=
    RingHom.ext fun _ => rfl
  have hinj : Function.Injective (K₁.val : K₁ →+* M) := Subtype.val_injective
  have hint : ∀ y : K₁, IsIntegral R (y : M) → IsIntegral R₁ y := fun y hy =>
    is_integral_descends_along_injective_map φ (K₁.val : K₁ →+* M) hinj hcomp hy
  have top_field_fg : (⊤ : IntermediateField ℚ K₁).FG := by
    refine IntermediateField.fg_def.mpr ⟨Subtype.val ⁻¹' (u : Set M),
      u.finite_toSet.preimage Subtype.val_injective.injOn, ?_⟩
    apply IntermediateField.map_injective K₁.val
    rw [IntermediateField.adjoin_map, IntermediateField.coe_val,
      Set.image_preimage_eq_of_subset (fun y hy => ⟨⟨y, hu y hy⟩, rfl⟩), ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
  have h_fg_3 : R₁.FG := by
    refine Subalgebra.fg_of_fg_map R₁ K₁.val Subtype.val_injective ?_
    rw [hR₁, Subalgebra.map_comap_eq, inf_eq_left.mpr fun r hr => ⟨⟨r, subalgebra_le hr⟩, rfl⟩]
    exact ⟨g, hg⟩
  have h_all_alg : ∀ y : K₁, IsAlgebraic R₁ y := fun y =>
    (isAlgebraic_ringHom_iff_of_comp_eq φ (K₁.val : K₁ →+* M) hinj hcomp).mp (h_integral y)
  have h_in_k1 : H ∈ K₁ := subalgebra_le h_sigma_15
  have h_psi_prop_5 : ¬ IsIntegral R₁ (⟨ρ, h_mem_11⟩ : K₁) := fun h =>
    hρ (by simpa using IsIntegral.map_of_comp_eq (φ : R₁ →+* R) (K₁.val : K₁ →+* M) hcomp h)
  obtain ⟨s, T, v, hT, eval_eq_value, h_weight_cond, nonvanishing_log_representation, z, hz, element_in_b⟩ := exists_valuation_strict_on_ideal pole place R₁ d ⟨H, h_in_k1⟩ ⟨ρ, h_mem_11⟩ top_field_fg
    h_all_alg h_fg_3 (fun j r hr => hint _ (by simpa [d] using coproduct_pair_prop j _ hr)) h_sigma_15 (fun e => h_alg_indep_apply (congrArg Subtype.val e))
    (fun j => hint _ (by simpa [d] using h_divisor_exists_2 j)) (hint _ (by simpa using h_integral_product)) h_psi_prop_5
  have : Algebra.IsAlgebraic K M := hKM
  have : Algebra.IsAlgebraic K₁ M := ⟨fun y => IsAlgebraic.tower_top_of_subalgebra_le subalgebra_le (h_integral y)⟩
  obtain rfl := transcendence_degree_well_defined (M := M) hτ hT
  obtain ⟨O, hO⟩ := valuation_subring_comap_exists_cone_fundamental_theory (K₁.val : K₁ →+* M) v.valuationSubring
  have hmem : ∀ y : K₁, (y : M) ∈ O ↔ v y ≤ 1 := fun y => by
    rw [← Valuation.mem_valuationSubring_iff, ← hO, ValuationSubring.mem_comap]
    rfl
  have h_valuation_8 : ρ ∉ O := fun h => absurd ((hmem ⟨ρ, h_mem_11⟩).mp h) (not_le.mpr h_weight_cond)
  have gauss_valuation_on_polynomials : V.extended_scheme_height_properties.n_residue_valuation_subring ℚ (s + 1) O := by
    refine ⟨fun a => (hmem (algebraMap ℚ K₁ a)).mpr (eval_eq_value _ (R₁.algebraMap_mem a)),
      fun h => h_valuation_8 (h ▸ ValuationSubring.mem_top _), fun i => (z i : M), fun i => (hmem (z i)).mpr (hz i),
      fun P hP => ?_⟩
    have hP1 := element_in_b P hP
    have hy0 : aeval z P ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
    have complex_sign_to_zmod2 : aeval (fun i => (z i : M)) P = ((aeval z P : K₁) : M) := (comp_aeval_apply (f := z) K₁.val P).symm
    erw [complex_sign_to_zmod2]
    refine valuation_unit_from_inverse_bound_valuation_transcendence_constructions O.valuation (fun h => hy0 (Subtype.val_injective h))
      ((O.valuation_le_one_iff _).mpr ((hmem _).mpr hP1.le)) ((O.valuation_le_one_iff _).mpr ?_)
    rw [← IntermediateField.coe_inv, hmem, map_inv₀, hP1, inv_one]
  refine ⟨O, comap K M (s + 1) O hKM gauss_valuation_on_polynomials, fun r hr => (hmem ⟨r, subalgebra_le hr⟩).mpr (eval_eq_value _ hr), h_valuation_8, fun j x => ?_⟩
  exact (hmem (d j ⟨_, h_k_bound_5 x⟩ / ⟨_, h_k_bound_5 x⟩)).mpr (nonvanishing_log_representation j _)

end bounded_height_framework.distance_completeness.geometric_height_bound_statements

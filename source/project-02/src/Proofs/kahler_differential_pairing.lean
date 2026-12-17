import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.no_universal_valuation_witness

open reduced_basis_valuation IntermediateField

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [Algebra L K]
  [IsScalarTower L Ω K]

def derivation_restrict_to_subalgebra_derivation_restrict_kahler_differential (D : Derivation ℤ K K) (h : ∀ c : L, D (algebraMap L K c) = 0) : Derivation L K K where
  toFun := D
  map_add' := D.map_add
  map_smul' c f := by simp [Algebra.smul_def, D.leibniz, h]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem derivation_restrict_agrees (D : Derivation ℤ K K) (h : ∀ c : L, D (algebraMap L K c) = 0) (f : K) :
    derivation_restrict_to_subalgebra_derivation_restrict_kahler_differential D h f = D f := rfl

theorem adjoin_is_algebraic_derivation_restrict_kahler_differential {t : Ω} {x : K} (hL : transcendental_extension_setup L t) (sym_implies : transcendental_extension_setup Ω x) :
    Algebra.IsAlgebraic L⟮algebraMap Ω K t, x⟯ K := by
  set E := L⟮algebraMap Ω K t, x⟯
  have hx : x ∈ E := subset_adjoin L _ (by simp)
  have is_unit_preserved_under_ring_map : ∀ a : L⟮t⟯, algebraMap Ω K a ∈ E := by
    intro a
    have hle : (L⟮t⟯).map (IsScalarTower.toAlgHom L Ω K) ≤ E := by
      rw [adjoin_map, Set.image_singleton]
      exact adjoin.mono _ _ _ (by simp)
    exact hle ⟨a, a.2, rfl⟩
  let f : L⟮t⟯ →+* E := ((algebraMap Ω K).comp (L⟮t⟯).val.toRingHom).codRestrict E is_unit_preserved_under_ring_map
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext ((algebraMap Ω K).injective (congrArg Subtype.val hab))
  have h_algebraic_over_e : ∀ w : Ω, IsAlgebraic E (algebraMap Ω K w) := fun w =>
    (hL.alg.isAlgebraic w).ringHom_of_comp_eq f (algebraMap Ω K) hf (by ext; rfl)
  set E₂ := adjoin E (Set.range (algebraMap Ω K))
  have : Algebra.IsAlgebraic E E₂ := isAlgebraic_adjoin fun y ⟨w, hw⟩ => hw ▸ (h_algebraic_over_e w).isIntegral
  have hrange : ∀ w : Ω, algebraMap Ω K w ∈ E₂.toSubfield := fun w => subset_adjoin E _ ⟨w, rfl⟩
  have hle : Ω⟮x⟯ ≤ E₂.toSubfield.toIntermediateField hrange :=
    adjoin_le_iff.2 (by simpa using E₂.algebraMap_mem ⟨x, hx⟩)
  let f₂ : Ω⟮x⟯ →+* E₂ := (Ω⟮x⟯).val.toRingHom.codRestrict E₂ fun a => hle a.2
  have hf₂ : Function.Injective f₂ := fun a b hab => by
    have h := congrArg Subtype.val hab
    exact Subtype.ext h
  have : Algebra.IsAlgebraic E₂ K := ⟨fun z =>
    (sym_implies.alg.isAlgebraic z).ringHom_of_comp_eq f₂ (RingHom.id K) hf₂ (by ext; rfl)⟩
  exact Algebra.IsAlgebraic.trans E E₂ K

theorem algebraic_independent_cons {t : Ω} {x : K} (hL : transcendental_extension_setup L t) (sym_implies : transcendental_extension_setup Ω x) :
    AlgebraicIndependent L fun o : Option Unit => o.elim x fun _ => algebraMap Ω K t := by
  rw [AlgebraicIndependent.option_iff, algebraicIndependent_unique_type_iff]
  refine ⟨hL.trans.ringHom_of_comp_eq (RingHom.id L) (algebraMap Ω K) Function.surjective_id
    (algebraMap Ω K).injective (by ext; simp [IsScalarTower.algebraMap_apply L Ω K]), ?_⟩
  let B := (IsScalarTower.toAlgHom L Ω K).range
  have hB : Transcendental B x :=
    sym_implies.trans.ringHom_of_comp_eq (IsScalarTower.toAlgHom L Ω K).rangeRestrict (RingHom.id K)
      (IsScalarTower.toAlgHom L Ω K).rangeRestrict_surjective Function.injective_id (by ext; rfl)
  refine hB.of_tower_top_of_subalgebra_le (Algebra.adjoin_le ?_)
  rintro _ ⟨_, rfl⟩
  exact ⟨t, rfl⟩

theorem adjoin_algebraic_in_intermediate_field (K₀ : IntermediateField L K) (a b : K₀) (h : Algebra.IsAlgebraic L⟮(a : K), (b : K)⟯ K) :
    Algebra.IsAlgebraic L⟮a, b⟯ K₀ := by
  have e : (L⟮a, b⟯).map K₀.val = L⟮(a : K), (b : K)⟯ := by
    rw [adjoin_map, Set.image_pair]; rfl
  let f := ((L⟮a, b⟯).equivMap K₀.val).trans (equivOfEq e)
  exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq f K₀.val.toRingHom f.surjective Subtype.val_injective
    (by ext; rfl)

section differential_operator_structure

variable {k K₀ : Type} [Field k] [Field K₀] [Algebra k K₀]

def dual_basis_from_derivations (t₀ x₀ a : K₀) : K₀ × K₀ →ₗ[K₀] Ω[K₀⁄k] :=
  (LinearMap.fst K₀ K₀ K₀).smulRight (KaehlerDifferential.D k K₀ t₀) +
    (LinearMap.snd K₀ K₀ K₀).smulRight (KaehlerDifferential.D k K₀ x₀ - a • KaehlerDifferential.D k K₀ t₀)

theorem kaehler_differential_pairing_apply (t₀ x₀ a : K₀) (v : K₀ × K₀) : dual_basis_from_derivations (k := k) t₀ x₀ a v =
    v.1 • KaehlerDifferential.D k K₀ t₀ + v.2 • (KaehlerDifferential.D k K₀ x₀ - a • KaehlerDifferential.D k K₀ t₀) :=
  rfl

end differential_operator_structure

theorem h_vanishes_on_U (integrality_under_hasse_derivative_property : valuation_algebraic_dependence_2.algebraic_dependence_criterion_valuation_algebraic_dependence_2) (htf : kaehler_differential_generators) (theorem_aux : tensor_span_reflection) {t : Ω} {x : K} (hL : transcendental_extension_setup L t)
    (sym_implies : transcendental_extension_setup Ω x) {A A' : Derivation ℤ K K} (hA : derivation_pair_structure L t x A A') (Ψ : Finset K) {ω : K × K} {m : ℕ}
    {s : K} (hω : ω ≠ 0) (hm : 0 < m) (hs : s ≠ 0)
    (h : ∀ V : ValuationSubring K, Over L Ω V → ∃ c : K, c ≠ 0 ∧ c⁻¹ • ω ∈ Submodule.span V (ratio_pair A A' '' Ψ) ∧
      s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V) : False := by
  classical
  have := hL.char
  have hermitian_matrix_eq : ∀ c : L, A (algebraMap L K c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply L Ω K]; exact hA.const c
  have decode_ne_c : ∀ c : L, A' (algebraMap L K c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply L Ω K]; exact hA.vert _
  let S : Finset K := Ψ ∪ Ψ.image A ∪ Ψ.image A' ∪ {algebraMap Ω K t, x, s, ω.1, ω.2, A x}
  let K₀ : IntermediateField L K := adjoin L (S : Set K)
  have mem : ∀ z ∈ S, z ∈ K₀ := fun z hz => subset_adjoin L _ hz
  let pt : K → K₀ := fun z => if hz : z ∈ K₀ then ⟨z, hz⟩ else 0
  have existence_special_eigenvector : ∀ z ∈ S, (pt z : K) = z := fun z hz => by simp [pt, mem z hz]
  have hΨ : ∀ f ∈ Ψ, f ∈ S ∧ A f ∈ S ∧ A' f ∈ S := fun f hf =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hf)),
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))),
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))⟩
  have hS : ∀ z ∈ ({algebraMap Ω K t, x, s, ω.1, ω.2, A x} : Finset K), (pt z : K) = z :=
    fun z hz => existence_special_eigenvector z (Finset.mem_union_right _ hz)
  have ht₀ : (pt (algebraMap Ω K t) : K) = algebraMap Ω K t := hS _ (by simp)
  have hx₀ : (pt x : K) = x := hS _ (by simp)
  have hs₀ : (pt s : K) = s := hS _ (by simp)
  have ha₀ : (pt (A x) : K) = A x := hS _ (by simp)
  have hω₁ : (pt ω.1 : K) = ω.1 := hS _ (by simp)
  have hω₂ : (pt ω.2 : K) = ω.2 := hS _ (by simp)
  set t₀ := pt (algebraMap Ω K t)
  set x₀ := pt x
  set a₀ := pt (A x)
  let dA : Derivation L K₀ K := (derivation_restrict_to_subalgebra_derivation_restrict_kahler_differential A hermitian_matrix_eq).compAlgebraMap K₀
  let da_exists : Derivation L K₀ K := (derivation_restrict_to_subalgebra_derivation_restrict_kahler_differential A' decode_ne_c).compAlgebraMap K₀
  have h_val_nonneg : ∀ y : K₀, dA.liftKaehlerDifferential (KaehlerDifferential.D L K₀ y) = A y := fun y => by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have h_lift_kahler_eq : ∀ y : K₀, da_exists.liftKaehlerDifferential (KaehlerDifferential.D L K₀ y) = A' y := fun y => by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have left_kernel_of_one_minus_eps : ∀ v : K₀ × K₀, dA.liftKaehlerDifferential (dual_basis_from_derivations t₀ x₀ a₀ v) = v.1 ∧
      da_exists.liftKaehlerDifferential (dual_basis_from_derivations t₀ x₀ a₀ v) = v.2 := by
    intro v
    simp only [kaehler_differential_pairing_apply, map_add, map_sub, map_smul, h_val_nonneg, h_lift_kahler_eq, ht₀, hx₀, ha₀, hA.edge_point, hA.one, hA.vert,
      Algebra.smul_def, IntermediateField.algebraMap_apply]
    constructor <;> ring
  have h_deformation := htf L K₀ t₀ x₀ (adjoin_algebraic_in_intermediate_field K₀ t₀ x₀ (by rw [ht₀, hx₀]; exact adjoin_is_algebraic_derivation_restrict_kahler_differential hL sym_implies))
  have hD : ∀ f ∈ Ψ, KaehlerDifferential.D L K₀ (pt f) = dual_basis_from_derivations t₀ x₀ a₀ (pt (A f), pt (A' f)) := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := hΨ f hf
    have hmem : KaehlerDifferential.D L K₀ (pt f) ∈
        Submodule.span K₀ {KaehlerDifferential.D L K₀ t₀, KaehlerDifferential.D L K₀ x₀} := by
      rw [h_deformation]; exact Submodule.mem_top
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.1 hmem
    have e1 := congrArg dA.liftKaehlerDifferential hpq
    have e2 := congrArg da_exists.liftKaehlerDifferential hpq
    simp only [map_add, map_smul, h_val_nonneg, h_lift_kahler_eq, ht₀, hx₀, existence_special_eigenvector f h1, hA.edge_point, hA.one, hA.vert,
      Algebra.smul_def, IntermediateField.algebraMap_apply] at e1 e2
    have hq : q = pt (A' f) := Subtype.ext (by rw [existence_special_eigenvector _ h3]; linear_combination e2)
    have hp : p = pt (A f) - pt (A' f) * a₀ := Subtype.ext (by
      push_cast
      rw [existence_special_eigenvector _ h2, ha₀, ← hq]
      linear_combination e1)
    rw [← hpq, hp, hq, kaehler_differential_pairing_apply]
    simp only [smul_sub, sub_smul, mul_smul]
    abel
  let g : K → K₀ × K₀ := fun f => (pt (A f) / pt f, pt (A' f) / pt f)
  let h_val_order : Finset (K₀ × K₀) := Ψ.image g
  have h_j_le_span : ∀ f ∈ Ψ, dual_basis_from_derivations t₀ x₀ a₀ (g f) = (pt f)⁻¹ • KaehlerDifferential.D L K₀ (pt f) := by
    intro f hf
    rw [hD f hf, kaehler_differential_pairing_apply, kaehler_differential_pairing_apply]
    simp only [g, div_eq_inv_mul, mul_smul, smul_add]
  have h_indicator_sum : ∀ V₀ : ValuationSubring K₀, ∀ v ∈ Submodule.span V₀ (h_val_order : Set (K₀ × K₀)),
      dual_basis_from_derivations t₀ x₀ a₀ v ∈ valuation_algebraic_dependence_2.option_bool_fin_pair_type L V₀ := by
    intro V₀ v frame_derivative_formula
    induction frame_derivative_formula using Submodule.span_induction with
    | mem v frame_derivative_formula =>
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 frame_derivative_formula
      rw [h_j_le_span f hf]
      exact Submodule.subset_span ⟨pt f, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add v w _ _ frame_derivative_formula hw => rw [map_add]; exact add_mem frame_derivative_formula hw
    | smul a v _ frame_derivative_formula =>
      have e1 : a • v = (a : K₀) • v := rfl
      have e2 : a • dual_basis_from_derivations (k := L) t₀ x₀ a₀ v = (a : K₀) • dual_basis_from_derivations (k := L) t₀ x₀ a₀ v := (algebraMap_smul (A := K₀) a _).symm
      rw [e1, LinearMap.map_smul, ← e2]
      exact Submodule.smul_mem _ a frame_derivative_formula
  let omega_singleton : K₀ × K₀ := (pt ω.1, pt ω.2)
  have prod_map_eq_omega : Prod.map (algebraMap K₀ K) (algebraMap K₀ K) omega_singleton = ω := by
    ext <;> simp [omega_singleton, hω₁, hω₂]
  have h_image_eq_2 : Prod.map (algebraMap K₀ K) (algebraMap K₀ K) '' (h_val_order : Set (K₀ × K₀)) = ratio_pair A A' '' (Ψ : Set K) := by
    rw [Finset.coe_image, Set.image_image]
    refine Set.image_congr fun f hf => ?_
    obtain ⟨h1, h2, h3⟩ := hΨ f hf
    simp [g, ratio_pair, existence_special_eigenvector _ h1, existence_special_eigenvector _ h2, existence_special_eigenvector _ h3]
  have h_extra_80 : omega_singleton ≠ 0 := fun h0 => hω (by rw [← prod_map_eq_omega, h0]; ext <;> simp)
  have hspec_applied : pt s ≠ 0 := fun h0 => hs (by rw [← hs₀, h0]; simp)
  let y : Option Unit → K₀ := fun o => o.elim x₀ fun _ => t₀
  have v_le_bound_expr : ∀ V₀ : ValuationSubring K₀, (∀ a, algebraMap L K₀ a ∈ V₀) → ∃ c : Unit → K₀,
      (∀ i, c i ≠ 0 ∧ (c i)⁻¹ • (fun _ : Unit => dual_basis_from_derivations t₀ x₀ a₀ omega_singleton) i ∈ valuation_algebraic_dependence_2.option_bool_fin_pair_type L V₀) ∧
      pt s * ∏ i, c i ^ m ∈ V₀ ∧ ∀ j, (pt s * ∏ i, c i ^ m) * y j ∈ V₀ := by
    intro V₀ v_bound
    obtain ⟨V, hV, hV'⟩ := theorem_aux K₀ K V₀
    have h_span_membership_3 : ∀ z : K₀, z ∈ V₀ ↔ (z : K) ∈ V := fun z => by rw [← hV, ValuationSubring.mem_comap]; rfl
    have over_field : Over L Ω V := fun c => by
      have hc := (h_span_membership_3 _).1 (v_bound c)
      show algebraMap Ω K (algebraMap L Ω c) ∈ V
      rw [← IsScalarTower.algebraMap_apply]
      exact hc
    obtain ⟨c, hc, h_c_is_root, h1, h2, h3⟩ := h V over_field
    obtain ⟨c₀, hc₀, homog_submodule_span, homogeneous_submodule_as_span⟩ := hV' h_val_order omega_singleton c h_extra_80 hc (by rw [prod_map_eq_omega, h_image_eq_2]; exact h_c_is_root)
    have hu : (c₀ : K) / c ∈ V := by simpa using homog_submodule_span
    have e : s * (c₀ : K) ^ m = s * c ^ m * ((c₀ : K) / c) ^ m := by
      rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero m hc)]
    refine ⟨fun _ => c₀, fun _ => ⟨hc₀, ?_⟩, ?_, ?_⟩
    · show c₀⁻¹ • dual_basis_from_derivations t₀ x₀ a₀ omega_singleton ∈ _
      rw [← map_smul]
      exact h_indicator_sum V₀ _ homogeneous_submodule_as_span
    · rw [h_span_membership_3]
      simp only [Finset.univ_unique, Finset.prod_singleton]
      push_cast
      rw [hs₀, e]
      exact mul_mem h1 (pow_mem hu m)
    · intro j
      rw [h_span_membership_3]
      simp only [Finset.univ_unique, Finset.prod_singleton]
      push_cast
      rw [hs₀, e]
      cases j with
      | none =>
        simp only [y, Option.elim, hx₀]
        rw [mul_right_comm]
        exact mul_mem h3 (pow_mem hu m)
      | some _ =>
        simp only [y, Option.elim, ht₀]
        rw [mul_right_comm]
        exact mul_mem h2 (pow_mem hu m)
  have hind : AlgebraicIndependent L y := by
    refine AlgebraicIndependent.of_comp K₀.val ?_
    convert algebraic_independent_cons hL sym_implies using 1
    funext o
    cases o <;> simp [y, hx₀, ht₀]
  have hfg : (⊤ : IntermediateField L K₀).FG := fg_top_iff.2 (essFiniteType_iff.2 (fg_adjoin_finset S))
  have h_linear_map_2 : LinearIndependent K₀ fun _ : Unit => dual_basis_from_derivations (k := L) t₀ x₀ a₀ omega_singleton := by
    rw [linearIndependent_unique_iff]
    intro h0
    apply h_extra_80
    have e1 := (left_kernel_of_one_minus_eps omega_singleton).1
    have e2 := (left_kernel_of_one_minus_eps omega_singleton).2
    rw [h0, map_zero] at e1 e2
    exact Prod.ext (Subtype.ext (by simpa using e1.symm)) (Subtype.ext (by simpa using e2.symm))
  exact integrality_under_hasse_derivative_property L K₀ Unit (fun _ => dual_basis_from_derivations t₀ x₀ a₀ omega_singleton) m (pt s) y hfg h_linear_map_2 hm hspec_applied v_le_bound_expr hind

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.no_universal_valuation_witness

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

theorem implication_q_p_r_to_s : implication_q_p_r_to_no_universal_valuation := by
  intro integrality_under_hasse_derivative_property htf theorem_aux L Ω K _ _ _ _ _ t x hL sym_implies A A' hA Ψ ω m s hω hm hs h
  let : Algebra L K := ((algebraMap Ω K).comp (algebraMap L Ω)).toAlgebra
  have : IsScalarTower L Ω K := IsScalarTower.of_algebraMap_eq' rfl
  exact no_universal_valuation_witness.h_vanishes_on_U integrality_under_hasse_derivative_property htf theorem_aux hL sym_implies hA Ψ hω hm hs h

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

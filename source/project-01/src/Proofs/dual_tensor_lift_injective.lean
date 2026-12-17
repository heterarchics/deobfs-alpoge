module
public import Proofs.dual_valuation_props
public import Proofs.abelian_height_morphism

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_field_transfer

open scoped TensorProduct
open Algebra.TensorProduct MvPolynomial

section Model

variable {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E]
  [Field E'] [Algebra L E'] [Algebra K E'] [IsScalarTower K L E']
  (R : Subalgebra K E) (φ : E →ₐ[K] E')

def dual_tensor_lift : L ⊗[K] R →ₐ[L] E' :=
  lift (Algebra.ofId L E') (φ.comp R.val) fun _ _ => Commute.all _ _

theorem dual_tensor_lift_tmul (l : L) (r : R) :
    dual_tensor_lift R φ (l ⊗ₜ r) = algebraMap L E' l * φ r := by
  simp [dual_tensor_lift]

theorem dual_tensor_lift_injective
    (h_linear_map : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x)) :
    Function.Injective (dual_tensor_lift (L := L) R φ) := by
  let b := Module.Free.chooseBasis K R
  let b' := Algebra.TensorProduct.basis L b
  have hK : LinearIndependent K (fun i => (b i : E)) :=
    b.linearIndependent.map' R.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hL : LinearIndependent L (dual_tensor_lift R φ ∘ b') := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have h := h_linear_map _ _ (hK.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    have h2 := h.comp _ s.equivFin.injective
    convert h2 using 1
    funext i
    simp [b', dual_tensor_lift_tmul]
  have key : ∀ t, dual_tensor_lift R φ t =
      Finsupp.linearCombination L (dual_tensor_lift R φ ∘ b') (b'.repr t) := fun t => by
    conv_lhs => rw [← b'.linearCombination_repr t]
    exact Finsupp.apply_linearCombination L (dual_tensor_lift R φ).toLinearMap _ _
  intro t₁ t₂ h
  exact b'.repr.injective ((show Function.Injective _ from hL) (by rw [← key, ← key, h]))

def ring_hom_to_range : R →+* (dual_tensor_lift (L := L) R φ).range :=
  (dual_tensor_lift R φ).rangeRestrict.toRingHom.comp (includeRight : R →ₐ[K] L ⊗[K] R).toRingHom

theorem dual_ring_hom_to_range_coeq (r : R) : (ring_hom_to_range (L := L) R φ r : E') = φ r := by
  simp [ring_hom_to_range, dual_tensor_lift_tmul]

theorem ring_hom_compat_with_K (k : K) :
    ring_hom_to_range (L := L) R φ (algebraMap K R k) =
      algebraMap L (dual_tensor_lift (L := L) R φ).range (algebraMap K L k) := by
  apply Subtype.ext
  rw [dual_ring_hom_to_range_coeq]
  change φ (algebraMap K E k) = algebraMap L E' (algebraMap K L k)
  rw [φ.commutes, IsScalarTower.algebraMap_apply K L E']

theorem dual_range_restrict_tmul (l : L) (r : R) :
    (dual_tensor_lift R φ).rangeRestrict (l ⊗ₜ r) =
      algebraMap L (dual_tensor_lift (L := L) R φ).range l * ring_hom_to_range R φ r := by
  apply Subtype.ext
  simp [dual_ring_hom_to_range_coeq, dual_tensor_lift_tmul]

theorem dual_alg_equiv_symm_tmul (hinj : Function.Injective (dual_tensor_lift (L := L) R φ))
    (r : R) : (AlgEquiv.ofInjective _ hinj).symm (ring_hom_to_range R φ r) = (1 : L) ⊗ₜ r := by
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [dual_ring_hom_to_range_coeq, AlgEquiv.ofInjective_apply, dual_tensor_lift_tmul, map_one, one_mul]

theorem dual_range_fg (hR : R.FG) : (dual_tensor_lift (L := L) R φ).range.FG := by
  have : Algebra.FiniteType K R := ⟨(Subalgebra.fg_top R).2 hR⟩
  rw [← Algebra.map_top]
  exact (Algebra.FiniteType.out : (⊤ : Subalgebra L (L ⊗[K] R)).FG).map _

theorem is_fraction_ring_of_range (hR : IsFractionRing R E)
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    IsFractionRing (dual_tensor_lift (L := L) R φ).range E' := by
  set A := (dual_tensor_lift (L := L) R φ).range
  have hφ : ∀ r : R, φ r ∈ A := fun r =>
    dual_ring_hom_to_range_coeq (L := L) R φ r ▸ (ring_hom_to_range (L := L) R φ r).2
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Subfield.closure (A : Set E') = ⊤ := by
    rw [_root_.eq_top_iff, ← hgen, Subfield.closure_le]
    rintro _ (⟨l, rfl⟩ | ⟨a, rfl⟩)
    · exact Subfield.subset_closure (A.algebraMap_mem l)
    · obtain ⟨r, t, -, rfl⟩ := IsFractionRing.div_surjective (A := R) a
      rw [map_div₀]
      exact div_mem (Subfield.subset_closure (hφ r)) (Subfield.subset_closure (hφ t))
  refine IsFractionRing.of_field A E' fun z => ?_
  have hz : z ∈ Subfield.closure (A : Set E') := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ▸ Subfield.mem_top z
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have hA : Subring.closure (A : Set E') = A.toSubring := Subring.closure_eq A.toSubring
  rw [hA] at hy hw
  exact ⟨⟨y, hy⟩, ⟨w, hw⟩, rfl⟩

theorem dual_algebraic_independent {ι : Type} (x : ι → R)
    (hx : AlgebraicIndependent K fun i => (x i : E))
    (hinj : Function.Injective (dual_tensor_lift (L := L) R φ)) :
    AlgebraicIndependent L fun i => φ (x i) := by
  rw [algebraicIndependent_iff_injective_aeval] at hx ⊢
  let k_le_pred_submodule : MvPolynomial ι K →ₐ[K] R := aeval x
  have haK : Function.Injective k_le_pred_submodule := by
    intro p q h
    apply hx
    have h2 := congrArg R.val h
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval] at h2
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Function.Injective (Algebra.TensorProduct.map (AlgHom.id L L) k_le_pred_submodule) :=
    Module.Flat.lTensor_preserves_injective_linearMap k_le_pred_submodule.toLinearMap haK
  have heq : (aeval fun i => φ (x i) : MvPolynomial ι L →ₐ[L] E') =
      ((dual_tensor_lift R φ).comp (Algebra.TensorProduct.map (AlgHom.id L L) k_le_pred_submodule)).comp
        (algebraTensorAlgEquiv (σ := ι) K L).symm.toAlgHom := by
    ext i
    simp [algebraTensorAlgEquiv_symm_X, dual_tensor_lift_tmul, k_le_pred_submodule]
  rw [heq]
  exact (hinj.comp map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).comp (algebraTensorAlgEquiv (σ := ι) K L).symm.injective

theorem dual_transcendence_basis_dual_field_transfer {ι : Type} (x : ι → R)
    (hx : IsTranscendenceBasis K fun i => (x i : E))
    (hinj : Function.Injective (dual_tensor_lift (L := L) R φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    IsTranscendenceBasis L fun i => φ (x i) := by
  have hind := dual_algebraic_independent R φ x hx.1 hinj
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hind, ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top, ← algebraicClosure.eq_top_iff,
    _root_.eq_top_iff]
  intro y _
  have hy : y ∈ Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) := hgen ▸ trivial
  refine (Subfield.closure_le (t := (algebraicClosure
    (IntermediateField.adjoin L (Set.range fun i => φ (x i))) E').toSubfield)).2 ?_ hy
  rintro _ (⟨l, rfl⟩ | ⟨a, rfl⟩)
  · refine mem_algebraicClosure_iff.2 ?_
    rw [IsScalarTower.algebraMap_apply L (IntermediateField.adjoin L (Set.range fun i => φ (x i)))
      E']
    exact isAlgebraic_algebraMap _
  · refine mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 ?_)
    have ha := (hx.isAlgebraic).isAlgebraic a
    set S := Algebra.adjoin K (Set.range fun i => (x i : E))
    set A := Algebra.adjoin L (Set.range fun i => φ (x i))
    have hle : S ≤ (A.restrictScalars K).comap φ := Algebra.adjoin_le (by
      rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin ⟨i, rfl⟩)
    let ρ : S →+* A := (φ.toRingHom.comp S.val.toRingHom).codRestrict A fun y => hle y.2
    have hρ : Function.Injective ρ := fun y z h =>
      Subtype.val_injective (φ.toRingHom.injective (congrArg Subtype.val h))
    exact ha.ringHom_of_comp_eq ρ φ hρ (RingHom.ext fun _ => rfl)

end Model

section Norm

variable {g : ℕ} {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E]
  [Field E'] [Algebra L E'] [Algebra K E'] [IsScalarTower K L E'] (φ : E →ₐ[K] E')

abbrev map_graded_complex (m : transcendence_basis_data_gaussian_theta_transformations K E g)
    (hinj : Function.Injective (dual_tensor_lift (L := L) m.ring φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    transcendence_basis_data_gaussian_theta_transformations L E' g where
  ring := (dual_tensor_lift m.ring φ).range
  fg_property := dual_range_fg m.ring φ m.fg_property
  isFractionRing := is_fraction_ring_of_range m.ring φ m.isFractionRing hgen
  coord j := ring_hom_to_range m.ring φ (m.coord j)
  isTranscendenceBasis := by
    convert dual_transcendence_basis_dual_field_transfer m.ring φ m.coord m.isTranscendenceBasis hinj hgen using 1
    funext j
    exact dual_ring_hom_to_range_coeq m.ring φ (m.coord j)
  coeff := ring_hom_to_range m.ring φ m.coeff
  coeff_ne_zero := by
    intro h
    have h2 : φ (m.coeff : E) = 0 := by rw [← dual_ring_hom_to_range_coeq (L := L) m.ring φ, h]; rfl
    exact m.coeff_ne_zero (by simpa using h2)

theorem dual_transfer_eval_compat (m : transcendence_basis_data_gaussian_theta_transformations K E g)
    (hinj : Function.Injective (dual_tensor_lift (L := L) m.ring φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) (s : L →+* ℂ) :
    (map_graded_complex φ m hinj hgen).embedding_weight_integral s = m.embedding_weight_integral (s.comp (algebraMap K L)) := by
  unfold transcendence_basis_data_gaussian_theta_transformations.embedding_weight_integral
  congr 1
  funext z
  let F : {ψ : (map_graded_complex φ m hinj hgen).ring →+* ℂ //
      ψ.comp (algebraMap L (map_graded_complex φ m hinj hgen).ring) = s ∧
        ∀ j, ψ ((map_graded_complex φ m hinj hgen).coord j) = z j} →
      {χ : m.ring →+* ℂ // χ.comp (algebraMap K m.ring) = s.comp (algebraMap K L) ∧
        ∀ j, χ (m.coord j) = z j} := fun ψ =>
    ⟨ψ.1.comp (ring_hom_to_range m.ring φ), RingHom.ext fun k => by
      simp only [RingHom.comp_apply]
      rw [ring_hom_compat_with_K]
      exact RingHom.congr_fun ψ.2.1 _, fun j => ψ.2.2 j⟩
  have hF : Function.Bijective F := by
    constructor
    · intro ψ₁ ψ₂ h
      have h' : ∀ r, ψ₁.1 (ring_hom_to_range m.ring φ r) = ψ₂.1 (ring_hom_to_range m.ring φ r) := fun r =>
        RingHom.congr_fun (congrArg Subtype.val h) r
      apply Subtype.ext
      apply RingHom.ext
      intro y
      obtain ⟨t, rfl⟩ := (dual_tensor_lift m.ring φ).rangeRestrict_surjective y
      induction t using TensorProduct.inductionOn with
      | tmul l r =>
        rw [dual_range_restrict_tmul, map_mul, map_mul, h' r]
        congr 1
        exact (RingHom.congr_fun ψ₁.2.1 l).trans (RingHom.congr_fun ψ₂.2.1 l).symm
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    · intro χ
      let _ : Algebra L ℂ := s.toAlgebra
      let _ : Algebra K ℂ := (s.comp (algebraMap K L)).toAlgebra
      have _ : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
      let alg_hom_extend : m.ring →ₐ[K] ℂ := { χ.1 with commutes' := fun k => RingHom.congr_fun χ.2.1 k }
      let Λ : L ⊗[K] m.ring →ₐ[L] ℂ := lift (Algebra.ofId L ℂ) alg_hom_extend fun _ _ => Commute.all _ _
      let ψ : (map_graded_complex φ m hinj hgen).ring →+* ℂ :=
        Λ.toRingHom.comp (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.toRingHom
      have hψ : ∀ r, ψ (ring_hom_to_range m.ring φ r) = χ.1 r := fun r => by
        simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgEquiv.coe_toAlgHom]
        rw [dual_alg_equiv_symm_tmul]
        simp [Λ, alg_hom_extend]
      refine ⟨⟨ψ, RingHom.ext fun l => ?_, fun j => (hψ _).trans (χ.2.2 j)⟩,
        Subtype.ext (RingHom.ext hψ)⟩
      simp [ψ, Λ, RingHom.algebraMap_toAlgebra]
  exact Equiv.tsum_eq (Equiv.ofBijective F hF) (fun χ => (‖χ.1 m.coeff‖₊ : ENNReal) ^ 2)

end Norm

variable {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E']

theorem dual_comm_square_inst {φ : E →+* E'}
    (hc : commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) :
    letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
    ∃ φK : E →ₐ[K] E', (φK : E →+* E') = φ ∧
      (∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φK ∘ x)) ∧
      Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φK) = ⊤ := by
  obtain ⟨hsq, h_linear_map, hgen⟩ := hc
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  refine ⟨{ φ with commutes' := fun k => RingHom.congr_fun hsq k }, rfl, ?_, hgen⟩
  have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have h₂ : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [h₁, h₂] at h_linear_map
  exact h_linear_map

theorem dual_transfer_exists {g : ℕ} {φ : E →+* E'}
    (hc : commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) (m : transcendence_basis_data_gaussian_theta_transformations K E g) :
    ∃ m' : transcendence_basis_data_gaussian_theta_transformations L E' g, (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.embedding_weight_integral s = m.embedding_weight_integral (s.comp (algebraMap K L)) := by
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨φK, rfl, h_sum_bound, h_ratio_well_def⟩ := dual_comm_square_inst hc
  have hinj := dual_tensor_lift_injective m.ring φK h_sum_bound
  exact ⟨map_graded_complex φK m hinj h_ratio_well_def, fun j => dual_ring_hom_to_range_coeq m.ring φK (m.coord j),
    dual_ring_hom_to_range_coeq m.ring φK m.coeff, fun s => dual_transfer_eval_compat φK m hinj h_ratio_well_def s⟩

theorem alg_indep_map_of_compat {ι : Type} {φ : E →+* E'}
    (hc : commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) {x : ι → E}
    (hx : AlgebraicIndependent K x) : AlgebraicIndependent L (φ ∘ x) := by
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨φK, rfl, h_sum_bound, -⟩ := dual_comm_square_inst hc
  have hinj := dual_tensor_lift_injective (⊤ : Subalgebra K E) φK h_sum_bound
  exact dual_algebraic_independent (⊤ : Subalgebra K E) φK (fun i => ⟨x i, trivial⟩) hx hinj

end bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_field_transfer

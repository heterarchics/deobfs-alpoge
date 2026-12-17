import Mathlib
import Proofs.weight_decomposition_proximity_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix almost_complex_lattice_automorphic.L LieModule LieAlgebra

section extended_scheme_height_properties
variable {n : ℕ} (L : structure_alt_jac n)

def complex_vector_space_weight_decomposition_proximity (_L : structure_alt_jac n) : Type := Fin n → ℂ
instance complex_vector_space_weight_decomposition_proximity.lie_module_add_comm_group : AddCommGroup (complex_vector_space_weight_decomposition_proximity L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance complex_vector_space_weight_decomposition_proximity.ring_hom_agreement_mod_J : Module ℂ (complex_vector_space_weight_decomposition_proximity L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance complex_vector_space_weight_decomposition_proximity.finite_dimensional_join : FiniteDimensional ℂ (complex_vector_space_weight_decomposition_proximity L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))
def complex_vector_space_weight_decomposition_proximity.v : complex_vector_space_weight_decomposition_proximity L ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
instance complex_vector_space_weight_decomposition_proximity.left_right_mul : LieRing (complex_vector_space_weight_decomposition_proximity L) :=
  { complex_vector_space_weight_decomposition_proximity.lie_module_add_comm_group L with
    bracket := fun x y => (complex_vector_space_weight_decomposition_proximity.v L).symm (ad L ℂ (complex_vector_space_weight_decomposition_proximity.v L x) *ᵥ complex_vector_space_weight_decomposition_proximity.v L y)
    add_lie := fun x y z => by
      apply (complex_vector_space_weight_decomposition_proximity.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, ad_additive_adjoint_structure_constants, add_mulVec]
    lie_add := fun x y z => by
      apply (complex_vector_space_weight_decomposition_proximity.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, mulVec_add]
    lie_self := fun x => by
      apply (complex_vector_space_weight_decomposition_proximity.v L).injective
      simp only [map_zero, ad_self_zero]
    leibniz_lie := fun x y z => by
      apply (complex_vector_space_weight_decomposition_proximity.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact twisted_discriminant (L := L) _ _ _ }
instance complex_vector_space_weight_decomposition_proximity.la : LieAlgebra ℂ (complex_vector_space_weight_decomposition_proximity L) :=
  { complex_vector_space_weight_decomposition_proximity.ring_hom_agreement_mod_J L with
    lie_smul := fun c x y => by
      apply (complex_vector_space_weight_decomposition_proximity.v L).injective
      show complex_vector_space_weight_decomposition_proximity.v L ((complex_vector_space_weight_decomposition_proximity.v L).symm (ad L ℂ (complex_vector_space_weight_decomposition_proximity.v L x) *ᵥ complex_vector_space_weight_decomposition_proximity.v L (c • y))) =
        complex_vector_space_weight_decomposition_proximity.v L (c • (complex_vector_space_weight_decomposition_proximity.v L).symm (ad L ℂ (complex_vector_space_weight_decomposition_proximity.v L x) *ᵥ complex_vector_space_weight_decomposition_proximity.v L y))
      simp only [map_smul, LinearEquiv.apply_symm_apply, mulVec_smul] }

theorem complex_vector_space_weight_decomposition_proximity.commutator_x (x y : complex_vector_space_weight_decomposition_proximity L) : complex_vector_space_weight_decomposition_proximity.v L ⁅x, y⁆ = ad L ℂ (complex_vector_space_weight_decomposition_proximity.v L x) *ᵥ complex_vector_space_weight_decomposition_proximity.v L y :=
  LinearEquiv.apply_symm_apply _ _

theorem complex_vector_space_weight_decomposition_proximity.fixed_subfield_def (x y : complex_vector_space_weight_decomposition_proximity L) : killingForm ℂ (complex_vector_space_weight_decomposition_proximity L) x y = complex_vector_space_weight_decomposition_proximity.v L x ⬝ᵥ transpose_relation L ℂ *ᵥ complex_vector_space_weight_decomposition_proximity.v L y := by
  rw [killingForm_apply_apply, ad_trace_bilinear_form]
  have h : (LieAlgebra.ad ℂ (complex_vector_space_weight_decomposition_proximity L) x ∘ₗ LieAlgebra.ad ℂ (complex_vector_space_weight_decomposition_proximity L) y) =
      (complex_vector_space_weight_decomposition_proximity.v L).symm.conj (Matrix.toLin' (ad L ℂ (complex_vector_space_weight_decomposition_proximity.v L x) * ad L ℂ (complex_vector_space_weight_decomposition_proximity.v L y))) := by
    apply LinearMap.ext; intro w
    apply (complex_vector_space_weight_decomposition_proximity.v L).injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm, Matrix.toLin'_apply, complex_vector_space_weight_decomposition_proximity.commutator_x, mulVec_mulVec]
  rw [h, LinearMap.trace_conj', Matrix.trace_toLin'_eq]

theorem complex_vector_space_weight_decomposition_proximity.is_killing_of_det_ne_zero (hk : (transpose_relation L ℂ).det ≠ 0) : LieAlgebra.IsKilling ℂ (complex_vector_space_weight_decomposition_proximity L) := by
  refine ⟨?_⟩
  ext x
  rw [LieIdeal.mem_killingCompl]
  constructor
  · intro h
    have h1 : transpose_relation L ℂ *ᵥ complex_vector_space_weight_decomposition_proximity.v L x = 0 := by
      funext i
      have := h ((complex_vector_space_weight_decomposition_proximity.v L).symm (Pi.single i 1)) (LieSubmodule.mem_top _)
      rw [complex_vector_space_weight_decomposition_proximity.fixed_subfield_def, LinearEquiv.apply_symm_apply] at this
      simpa [dotProduct, Pi.single_apply] using this
    have hu : IsUnit (transpose_relation L ℂ).det := isUnit_iff_ne_zero.2 hk
    have : complex_vector_space_weight_decomposition_proximity.v L x = 0 := by
      have e : (transpose_relation L ℂ)⁻¹ *ᵥ (transpose_relation L ℂ *ᵥ complex_vector_space_weight_decomposition_proximity.v L x) = complex_vector_space_weight_decomposition_proximity.v L x := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
      rw [← e, h1, mulVec_zero]
    refine (LieSubmodule.mem_bot x).2 ?_
    exact (complex_vector_space_weight_decomposition_proximity.v L).injective (this.trans (map_zero _).symm)
  · intro h y _
    rw [(LieSubmodule.mem_bot x).1 h, map_zero]

end extended_scheme_height_properties

section Decomp
variable {n : ℕ} (L : structure_alt_jac n)

structure torus_eigenvector_data (T : Submodule ℂ (Fin n → ℂ)) (m : ℕ) (z : Fin m → Fin n → ℂ) (α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ) : Prop where
  ad_orthogonality : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0
  exists_commute : ∀ y, (∀ s ∈ T, ad L ℂ s *ᵥ y = 0) → y ∈ T
  span_covers_top : ∀ s ∈ T, ∀ i, ad L ℂ s *ᵥ z i = α i s • z i
  scaled_sum_in_span : ∀ y, ∃ c : Fin m → ℂ, y - ∑ i, c i • z i ∈ T
  ind : ∀ c : Fin m → ℂ, ∑ i, c i • z i ∈ T → c = 0

variable {L} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ} {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}

theorem finite_generation_bound.finsum_single_element (i : Fin m) (a : ℂ) (w : Fin m → Fin n → ℂ) :
    ∑ k, (Pi.single i a : Fin m → ℂ) k • w k = a • w i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem torus_eigenvector_data.coefficients_small_mod_p (hd : torus_eigenvector_data L T m z α) (i : Fin m) (a : ℂ) (h : a • z i ∈ T) : a = 0 := by
  have := congrFun (hd.ind (Pi.single i a) (by rwa [finite_generation_bound.finsum_single_element])) i
  simpa using this

theorem torus_eigenvector_data.pair_is_configuration (hd : torus_eigenvector_data L T m z α) {i j : Fin m} (hij : i ≠ j) (a b : ℂ) (h : a • z i + b • z j ∈ T) :
    a = 0 ∧ b = 0 := by
  have e := hd.ind (Pi.single i a + Pi.single j b) (by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, finite_generation_bound.finsum_single_element]; exact h)
  have e1 := congrFun e i
  have e2 := congrFun e j
  simp [hij, Ne.symm hij] at e1 e2
  exact ⟨e1, e2⟩

theorem torus_eigenvector_data.zeta_one_nonzero (hd : torus_eigenvector_data L T m z α) (i : Fin m) : z i ≠ 0 := by
  intro h0
  have := hd.coefficients_small_mod_p i 1 (by rw [one_smul, h0]; exact T.zero_mem)
  exact one_ne_zero this

theorem torus_eigenvector_data.nz (hd : torus_eigenvector_data L T m z α) (i : Fin m) : ∃ s ∈ T, α i s ≠ 0 := by
  by_contra hc
  push Not at hc
  have hz : z i ∈ T := hd.exists_commute _ fun s hs => by rw [hd.span_covers_top s hs i, hc s hs, zero_smul]
  exact one_ne_zero (hd.coefficients_small_mod_p i 1 (by rwa [one_smul]))

def abelian_subalgebra_from_torus (ad_orthogonality : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) : LieSubalgebra ℂ (complex_vector_space_weight_decomposition_proximity L) :=
  { T.comap (complex_vector_space_weight_decomposition_proximity.v L).toLinearMap with
    lie_mem' := fun {a b} ha hb => by
      show complex_vector_space_weight_decomposition_proximity.v L ⁅a, b⁆ ∈ T
      rw [complex_vector_space_weight_decomposition_proximity.commutator_x, ad_orthogonality (complex_vector_space_weight_decomposition_proximity.v L a) ha (complex_vector_space_weight_decomposition_proximity.v L b) hb]; exact T.zero_mem }

theorem abelian_subalgebra_from_torus.lift_zero_mem (ad_orthogonality : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) (a : complex_vector_space_weight_decomposition_proximity L) :
    a ∈ abelian_subalgebra_from_torus (L := L) ad_orthogonality ↔ complex_vector_space_weight_decomposition_proximity.v L a ∈ T := Iff.rfl

instance abelian_subalgebra_from_torus.abelian_subalgebra_is_lie_abelian_weight_decomposition_proximity (ad_orthogonality : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) : IsLieAbelian (abelian_subalgebra_from_torus (L := L) ad_orthogonality) :=
  ⟨fun a b => by
    apply Subtype.ext
    apply (complex_vector_space_weight_decomposition_proximity.v L).injective
    rw [LieSubalgebra.coe_bracket, complex_vector_space_weight_decomposition_proximity.commutator_x, ad_orthogonality (complex_vector_space_weight_decomposition_proximity.v L a) a.2 (complex_vector_space_weight_decomposition_proximity.v L b) b.2]
    simp⟩

theorem torus_eigenvector_data.torus_is_cartan_subalgebra (hd : torus_eigenvector_data L T m z α) : (abelian_subalgebra_from_torus hd.ad_orthogonality).IsCartanSubalgebra := by
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  obtain ⟨c, hc⟩ := hd.scaled_sum_in_span (complex_vector_space_weight_decomposition_proximity.v L x)
  have key : ∀ i, ∀ s ∈ T, c i * α i s = 0 := by
    intro i s hs
    have h1 := hx ((complex_vector_space_weight_decomposition_proximity.v L).symm s) (by rw [abelian_subalgebra_from_torus.lift_zero_mem, LinearEquiv.apply_symm_apply]; exact hs)
    rw [abelian_subalgebra_from_torus.lift_zero_mem, complex_vector_space_weight_decomposition_proximity.commutator_x, LinearEquiv.apply_symm_apply, ad_antisymmetric_simultaneous_diagonalization_lie] at h1
    have h2 : ad L ℂ s *ᵥ complex_vector_space_weight_decomposition_proximity.v L x ∈ T := by simpa using T.neg_mem h1
    have h3 : ad L ℂ s *ᵥ complex_vector_space_weight_decomposition_proximity.v L x = ∑ i, (c i * α i s) • z i := by
      have : complex_vector_space_weight_decomposition_proximity.v L x = (complex_vector_space_weight_decomposition_proximity.v L x - ∑ i, c i • z i) + ∑ i, c i • z i := by abel
      rw [this, mulVec_add, hd.ad_orthogonality _ hs _ hc, zero_add, mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_smul, hd.span_covers_top s hs i, smul_smul]
    rw [h3] at h2
    exact congrFun (hd.ind _ h2) i
  have c0 : c = 0 := by
    funext i
    obtain ⟨s, hs, kernel_nonzero⟩ := hd.nz i
    exact (mul_eq_zero.1 (key i s hs)).resolve_right kernel_nonzero
  rw [abelian_subalgebra_from_torus.lift_zero_mem]
  simpa [c0] using hc

theorem torus_eigenvector_data.lift_zero_mem (hd : torus_eigenvector_data L T m z α) (χ : abelian_subalgebra_from_torus hd.ad_orthogonality → ℂ) (i : Fin m) (hχ : ∀ h, χ h = α i (complex_vector_space_weight_decomposition_proximity.v L h)) :
    (complex_vector_space_weight_decomposition_proximity.v L).symm (z i) ∈ genWeightSpace (complex_vector_space_weight_decomposition_proximity L) χ := by
  rw [mem_genWeightSpace]
  intro h
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply, hχ]
  apply (complex_vector_space_weight_decomposition_proximity.v L).injective
  rw [map_sub, map_smul, LieSubalgebra.coe_bracket_of_module, complex_vector_space_weight_decomposition_proximity.commutator_x, LinearEquiv.apply_symm_apply, map_zero,
    hd.span_covers_top (complex_vector_space_weight_decomposition_proximity.v L h) h.2 i, sub_self]

def torus_eigenvector_data.p_in_weight_set (hd : torus_eigenvector_data L T m z α) (i : Fin m) : Weight ℂ (abelian_subalgebra_from_torus hd.ad_orthogonality) (complex_vector_space_weight_decomposition_proximity L) where
  toFun h := α i (complex_vector_space_weight_decomposition_proximity.v L h)
  genWeightSpace_ne_bot' := by
    intro h0
    have h1 := hd.lift_zero_mem _ i fun _ => rfl
    rw [h0, LieSubmodule.mem_bot] at h1
    apply hd.zeta_one_nonzero i
    simpa using congrArg (complex_vector_space_weight_decomposition_proximity.v L) h1

theorem torus_eigenvector_data.weight_from_alpha_apply (hd : torus_eigenvector_data L T m z α) (i : Fin m) (h : abelian_subalgebra_from_torus hd.ad_orthogonality) : hd.p_in_weight_set i h = α i (complex_vector_space_weight_decomposition_proximity.v L h) := rfl

theorem torus_eigenvector_data.weight_from_alpha_nonzero (hd : torus_eigenvector_data L T m z α) (i : Fin m) : (hd.p_in_weight_set i).IsNonZero := by
  intro h0
  obtain ⟨s, hs, kernel_nonzero⟩ := hd.nz i
  have := congrFun h0 ⟨(complex_vector_space_weight_decomposition_proximity.v L).symm s, by rw [abelian_subalgebra_from_torus.lift_zero_mem, LinearEquiv.apply_symm_apply]; exact hs⟩
  apply kernel_nonzero
  simpa [torus_eigenvector_data.weight_from_alpha_apply] using this

end Decomp

section Roots
open LieAlgebra.IsKilling

theorem finite_generation_bound.consecutive_doubles_bound {K auxiliary_structure_hypotheses_transcendence_flatness_framework : Type} [Field K] [CharZero K] [LieRing auxiliary_structure_hypotheses_transcendence_flatness_framework] [LieAlgebra K auxiliary_structure_hypotheses_transcendence_flatness_framework] [LieAlgebra.IsKilling K auxiliary_structure_hypotheses_transcendence_flatness_framework]
    [FiniteDimensional K auxiliary_structure_hypotheses_transcendence_flatness_framework] {H : LieSubalgebra K auxiliary_structure_hypotheses_transcendence_flatness_framework} [H.IsCartanSubalgebra] [IsTriangularizable K H auxiliary_structure_hypotheses_transcendence_flatness_framework]
    (α β : Weight K H auxiliary_structure_hypotheses_transcendence_flatness_framework) (hα : α.IsNonZero) : chainLength α β + 1 ≤ Module.finrank K auxiliary_structure_hypotheses_transcendence_flatness_framework := by
  classical
  let f : Finset.Icc (-(chainBotCoeff α β : ℤ)) (chainTopCoeff α β) → (H → K) := fun k => (k : ℤ) • (α : H → K) + β
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨h, hh⟩ : ∃ h, α h ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hα (funext hc)
    have := congrFun hab h
    simp only [f, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, add_left_inj] at this
    have e : ((a : ℤ) : K) = (b : ℤ) := mul_right_cancel₀ hh this
    exact Subtype.ext (by exact_mod_cast e)
  have hind : iSupIndep fun k => ((genWeightSpace auxiliary_structure_hypotheses_transcendence_flatness_framework (f k) : LieSubmodule K H auxiliary_structure_hypotheses_transcendence_flatness_framework) : Submodule K auxiliary_structure_hypotheses_transcendence_flatness_framework) :=
    (LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace (R := K) (L := H) (M := auxiliary_structure_hypotheses_transcendence_flatness_framework))).comp hf
  have kernel_nonzero : ∀ k, ((genWeightSpace auxiliary_structure_hypotheses_transcendence_flatness_framework (f k) : LieSubmodule K H auxiliary_structure_hypotheses_transcendence_flatness_framework) : Submodule K auxiliary_structure_hypotheses_transcendence_flatness_framework) ≠ ⊥ := by
    intro k
    have hk := Finset.mem_Icc.1 k.2
    have := (rootSpace_zsmul_add_ne_bot_iff α β hα k).2 ⟨hk.2, by omega⟩
    rwa [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at this
  have h1 := hind.subtype_ne_bot_le_finrank
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv kernel_nonzero), Fintype.card_coe, Int.card_Icc] at h1
  rw [← chainTopCoeff_add_chainBotCoeff]
  omega

variable {n : ℕ} {L : structure_alt_jac n} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ}
  {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}

theorem torus_eigenvector_data.inj (hd : torus_eigenvector_data L T m z α) (hk : (transpose_relation L ℂ).det ≠ 0) (i j : Fin m) (h : ∀ s ∈ T, α i s = α j s) :
    i = j := by
  haveI := complex_vector_space_weight_decomposition_proximity.is_killing_of_det_ne_zero L hk
  haveI := hd.torus_is_cartan_subalgebra
  by_contra hij
  have h1 := finrank_rootSpace_eq_one (hd.p_in_weight_set i) (hd.weight_from_alpha_nonzero i)
  have hi : (complex_vector_space_weight_decomposition_proximity.v L).symm (z i) ∈ rootSpace (abelian_subalgebra_from_torus hd.ad_orthogonality) (hd.p_in_weight_set i) := hd.lift_zero_mem _ i fun _ => rfl
  have hj : (complex_vector_space_weight_decomposition_proximity.v L).symm (z j) ∈ rootSpace (abelian_subalgebra_from_torus hd.ad_orthogonality) (hd.p_in_weight_set i) :=
    hd.lift_zero_mem _ j fun x => by rw [torus_eigenvector_data.weight_from_alpha_apply]; exact h _ x.2
  have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : (⟨_, hi⟩ : rootSpace (abelian_subalgebra_from_torus hd.ad_orthogonality) (hd.p_in_weight_set i)) ≠ 0 := by
    intro h0
    apply hd.zeta_one_nonzero i
    have := congrArg (fun x : rootSpace (abelian_subalgebra_from_torus hd.ad_orthogonality) (hd.p_in_weight_set i) => complex_vector_space_weight_decomposition_proximity.v L (x : complex_vector_space_weight_decomposition_proximity L)) h0
    simpa using this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ kernel_preservation_bounded_height_polynomials_and_eigenform_existence).1 h1 ⟨_, hj⟩
  have e := congrArg (fun x : rootSpace (abelian_subalgebra_from_torus hd.ad_orthogonality) (hd.p_in_weight_set i) => complex_vector_space_weight_decomposition_proximity.v L (x : complex_vector_space_weight_decomposition_proximity L)) hc
  simp only [LieSubmodule.coe_smul, map_smul, LinearEquiv.apply_symm_apply] at e
  have := hd.pair_is_configuration hij c (-1) (by rw [e, neg_one_smul, add_neg_cancel]; exact T.zero_mem)
  exact one_ne_zero (neg_eq_zero.1 this.2)

theorem torus_eigenvector_data.root_string_ratio_bound (hd : torus_eigenvector_data L T m z α) (hk : (transpose_relation L ℂ).det ≠ 0) (i j : Fin m)
    (hneg : ∀ s ∈ T, α j s = -α i s) (hkf : z i ⬝ᵥ transpose_relation L ℂ *ᵥ z j ≠ 0) :
    α i (ad L ℂ (z i) *ᵥ z j) ≠ 0 ∧ ∀ k, ∃ a : ℤ, 2 * α k (ad L ℂ (z i) *ᵥ z j) = a * α i (ad L ℂ (z i) *ᵥ z j) ∧
      |a| ≤ n := by
  haveI := complex_vector_space_weight_decomposition_proximity.is_killing_of_det_ne_zero L hk
  haveI := hd.torus_is_cartan_subalgebra
  set H := abelian_subalgebra_from_torus hd.ad_orthogonality
  have he : (complex_vector_space_weight_decomposition_proximity.v L).symm (z i) ∈ rootSpace H (hd.p_in_weight_set i) := hd.lift_zero_mem _ i fun _ => rfl
  have hf : (complex_vector_space_weight_decomposition_proximity.v L).symm (z j) ∈ rootSpace H (-(hd.p_in_weight_set i)) :=
    hd.lift_zero_mem _ j fun x => by rw [Pi.neg_apply, torus_eigenvector_data.weight_from_alpha_apply]; exact (hneg _ x.2).symm
  have hl := lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf
  obtain ⟨t, ht⟩ : ∃ t : H, t = (cartanEquivDual H).symm (hd.p_in_weight_set i) := ⟨_, rfl⟩
  rw [← ht] at hl
  have hc : ad L ℂ (z i) *ᵥ z j = (z i ⬝ᵥ transpose_relation L ℂ *ᵥ z j) • complex_vector_space_weight_decomposition_proximity.v L (t : complex_vector_space_weight_decomposition_proximity L) := by
    have := congrArg (complex_vector_space_weight_decomposition_proximity.v L) hl
    rwa [complex_vector_space_weight_decomposition_proximity.commutator_x, map_smul, complex_vector_space_weight_decomposition_proximity.fixed_subfield_def, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
  have hti : hd.p_in_weight_set i t ≠ 0 := by rw [ht]; exact root_apply_cartanEquivDual_symm_ne_zero (hd.weight_from_alpha_nonzero i)
  have complex_sign_to_zmod2 : ∀ k, α k (ad L ℂ (z i) *ᵥ z j) = (z i ⬝ᵥ transpose_relation L ℂ *ᵥ z j) * hd.p_in_weight_set k t := by
    intro k; rw [hc, map_smul, smul_eq_mul, torus_eigenvector_data.weight_from_alpha_apply]
  refine ⟨by rw [complex_sign_to_zmod2]; exact mul_ne_zero hkf hti, fun k => ?_⟩
  refine ⟨(chainLength (hd.p_in_weight_set i) (hd.p_in_weight_set k) : ℤ) - 2 * chainTopCoeff (hd.p_in_weight_set i) (hd.p_in_weight_set k), ?_, ?_⟩
  · have co_intertwining := apply_coroot_eq_cast' (hd.p_in_weight_set i) (hd.p_in_weight_set k)
    have h_bound_106 : (hd.p_in_weight_set k) (coroot (hd.p_in_weight_set i)) = 2 * (hd.p_in_weight_set i t)⁻¹ * hd.p_in_weight_set k t := by
      have hcd : coroot (hd.p_in_weight_set i) = 2 • ((hd.p_in_weight_set i) t)⁻¹ • t := by rw [ht]; rfl
      have e1 : (hd.p_in_weight_set k) (coroot (hd.p_in_weight_set i)) = Weight.toLinear ℂ H (complex_vector_space_weight_decomposition_proximity L) (hd.p_in_weight_set k) (coroot (hd.p_in_weight_set i)) := rfl
      have e2 : (hd.p_in_weight_set k) t = Weight.toLinear ℂ H (complex_vector_space_weight_decomposition_proximity L) (hd.p_in_weight_set k) t := rfl
      rw [e1, e2, hcd, map_nsmul, map_smul, smul_eq_mul, nsmul_eq_mul]
      push_cast; ring
    rw [complex_sign_to_zmod2, complex_sign_to_zmod2, ← co_intertwining, h_bound_106]
    field_simp
  · have h1 := finite_generation_bound.consecutive_doubles_bound (hd.p_in_weight_set i) (hd.p_in_weight_set k) (hd.weight_from_alpha_nonzero i)
    have h2 := chainTopCoeff_le_chainLength (hd.p_in_weight_set i) (hd.p_in_weight_set k)
    have h3 : Module.finrank ℂ (complex_vector_space_weight_decomposition_proximity L) = n := by
      show Module.finrank ℂ (Fin n → ℂ) = n
      simp
    rw [h3] at h1
    rw [abs_le]; constructor <;> omega

end Roots

section eigenvalue_decomposition_main_claim
open Polynomial
variable {n : ℕ}

theorem finite_generation_bound.matrix_power_eigenvalue_weight_decomposition_proximity (Δ : sq_matrix n ℂ) {μ : ℂ} {v : Fin n → ℂ} (h : Δ *ᵥ v = μ • v) (k : ℕ) : (Δ ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem finite_generation_bound.matrix_polynomial_eigenvalue (Δ : sq_matrix n ℂ) (p : ℂ[X]) {μ : ℂ} {v : Fin n → ℂ} (h : Δ *ᵥ v = μ • v) :
    aeval Δ p *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec,
      finite_generation_bound.matrix_power_eigenvalue_weight_decomposition_proximity Δ h, smul_smul]

def finite_generation_bound.linear_map_lift (Δ : sq_matrix n ℂ) (S : Finset ℂ) (l : ℂ) : sq_matrix n ℂ := aeval Δ (Lagrange.basis S id l)

theorem finite_generation_bound.lagrange_matrix_sum_identity (Δ : sq_matrix n ℂ) {S : Finset ℂ} (hS : S.Nonempty) : ∑ l ∈ S, finite_generation_bound.linear_map_lift Δ S l = 1 := by
  simp only [finite_generation_bound.linear_map_lift, ← map_sum]
  rw [Lagrange.sum_basis (Set.injOn_id _) hS, map_one]

theorem finite_generation_bound.lagrange_matrix_annihilated (Δ : sq_matrix n ℂ) {S : Finset ℂ} (hn : aeval Δ (Lagrange.nodal S id) = 0) {l : ℂ} (hl : l ∈ S) :
    (Δ - l • 1) * finite_generation_bound.linear_map_lift Δ S l = 0 := by
  have e1 : Δ - l • 1 = aeval Δ (X - C l) := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have e2 : (X - C l) * Lagrange.basis S id l = C (Lagrange.nodalWeight S id l) * Lagrange.nodal S id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hl, Lagrange.nodal_eq_mul_nodal_erase hl]
    have hx : (X - C l : ℂ[X]) ≠ 0 := X_sub_C_ne_zero l
    simp only [id_eq]
    rw [mul_div_cancel_left₀ _ hx]
    ring
  rw [e1, finite_generation_bound.linear_map_lift, ← map_mul, e2, map_mul, hn, mul_zero]

theorem finite_generation_bound.eigenvector_action_on_W (Δ : sq_matrix n ℂ) {S : Finset ℂ} {l μ : ℂ} (hl : l ∈ S) (hμ : μ ∈ S) {v : Fin n → ℂ}
    (h : Δ *ᵥ v = μ • v) : finite_generation_bound.linear_map_lift Δ S l *ᵥ v = if μ = l then v else 0 := by
  rw [finite_generation_bound.linear_map_lift, finite_generation_bound.matrix_polynomial_eigenvalue Δ _ h]
  split_ifs with hm
  · subst hm
    have := Lagrange.eval_basis_self (s := S) (v := (id : ℂ → ℂ)) (Set.injOn_id _) hl
    simp only [id_eq] at this
    rw [this, one_smul]
  · have := Lagrange.eval_basis_of_ne (s := S) (v := id) (Ne.symm hm) hμ
    simp only [id] at this
    rw [this, zero_smul]

end eigenvalue_decomposition_main_claim

section Delta
open Polynomial
variable {n : ℕ} (δ : sq_matrix n ℚ)

def finite_generation_bound.col_dot_symm : sq_matrix n ℂ := δ.map (Rat.cast : ℚ → ℂ)
def finite_generation_bound.closure_transfer_across_spans : Finset ℂ := ((minpoly ℚ δ).aroots ℂ).toFinset
def finite_generation_bound.E (l : ℂ) : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (finite_generation_bound.col_dot_symm δ - l • 1).mulVecLin

theorem finite_generation_bound.mem_E_iff_fixed_point {l : ℂ} {v : Fin n → ℂ} : v ∈ finite_generation_bound.E δ l ↔ finite_generation_bound.col_dot_symm δ *ᵥ v = l • v := by
  rw [finite_generation_bound.E, LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

theorem finite_generation_bound.aeval_companion_eq_map_aeval (p : ℚ[X]) : aeval (finite_generation_bound.col_dot_symm δ) p = (aeval δ p).map (Rat.cast : ℚ → ℂ) := by
  have h := Polynomial.aeval_algHom_apply ((Algebra.ofId ℚ ℂ).mapMatrix (m := Fin n)) δ p
  have e : ∀ M : sq_matrix n ℚ, (Algebra.ofId ℚ ℂ).mapMatrix M = M.map (Rat.cast : ℚ → ℂ) := fun M => by
    ext i j; simp
  rw [e, e] at h
  exact h

theorem finite_generation_bound.int : IsIntegral ℚ δ := IsIntegral.of_finite ℚ δ

theorem finite_generation_bound.minpoly_splits_in_complex : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _

theorem finite_generation_bound.lagrange_nodal_eq_minpoly_map (hsep : (minpoly ℚ δ).Separable) :
    Lagrange.nodal (finite_generation_bound.closure_transfer_across_spans δ) id = (minpoly ℚ δ).map (algebraMap ℚ ℂ) := by
  classical
  have h_nat_degree_bound_3 := (minpoly.monic (finite_generation_bound.int δ)).map (algebraMap ℚ ℂ)
  have hcard := splits_iff_card_roots.1 (finite_generation_bound.minpoly_splits_in_complex δ)
  have H_product_rule := prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_nat_degree_bound_3 hcard
  have hnd : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots hsep.map
  rw [Lagrange.nodal_eq, finite_generation_bound.closure_transfer_across_spans, aroots_def, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
  simpa using H_product_rule

theorem finite_generation_bound.aeval_companion_nodal_eq_zero (hsep : (minpoly ℚ δ).Separable) : aeval (finite_generation_bound.col_dot_symm δ) (Lagrange.nodal (finite_generation_bound.closure_transfer_across_spans δ) id) = 0 := by
  rw [finite_generation_bound.lagrange_nodal_eq_minpoly_map δ hsep, aeval_map_algebraMap, finite_generation_bound.aeval_companion_eq_map_aeval, minpoly.aeval]
  ext i j; simp

theorem finite_generation_bound.generator_in_span_modular_pair_constructions {l : ℂ} : l ∈ finite_generation_bound.closure_transfer_across_spans δ ↔ aeval l (minpoly ℚ δ) = 0 := by
  rw [finite_generation_bound.closure_transfer_across_spans, Multiset.mem_toFinset, mem_aroots]
  exact ⟨fun h => h.2, fun h => ⟨(minpoly.ne_zero (finite_generation_bound.int δ)), h⟩⟩

theorem finite_generation_bound.roots_card_eq_minpoly_degree (hsep : (minpoly ℚ δ).Separable) : (finite_generation_bound.closure_transfer_across_spans δ).card = (minpoly ℚ δ).natDegree := by
  classical
  rw [finite_generation_bound.closure_transfer_across_spans, aroots_def, Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
    splits_iff_card_roots.1 (finite_generation_bound.minpoly_splits_in_complex δ), natDegree_map]

theorem finite_generation_bound.roots_nonempty (hsep : (minpoly ℚ δ).Separable) (hn : 0 < n) : (finite_generation_bound.closure_transfer_across_spans δ).Nonempty := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← Finset.card_pos, finite_generation_bound.roots_card_eq_minpoly_degree δ hsep]
  exact minpoly.natDegree_pos (finite_generation_bound.int δ)

theorem finite_generation_bound.left_eigenvector_exists {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) : ∃ v ≠ 0, finite_generation_bound.col_dot_symm δ *ᵥ v = l • v := by
  have h1 : aeval l δ.charpoly = 0 := by
    obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly δ
    rw [hq, map_mul, (finite_generation_bound.generator_in_span_modular_pair_constructions δ).1 hl, zero_mul]
  have h2 : (finite_generation_bound.col_dot_symm δ).charpoly.eval l = 0 := by
    have e : finite_generation_bound.col_dot_symm δ = δ.map (Rat.castHom ℂ) := rfl
    have e2 : (Rat.castHom ℂ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [e, Matrix.charpoly_map, eval_map, e2, ← aeval_def]
    exact h1
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h2
  obtain ⟨v, boolean_component_weight, h⟩ := h2
  refine ⟨v, boolean_component_weight, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at h
  rw [← h]
  simp [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]

theorem finite_generation_bound.projection_maps_into_V (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) (y : Fin n → ℂ) :
    finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l *ᵥ y ∈ finite_generation_bound.E δ l := by
  have h := congrArg (· *ᵥ y) (finite_generation_bound.lagrange_matrix_annihilated (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.aeval_companion_nodal_eq_zero δ hsep) hl)
  simp only [← mulVec_mulVec, zero_mulVec] at h
  rw [finite_generation_bound.E, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact h

theorem finite_generation_bound.spectral_proj_idempotent_on_eigenspace {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) {v : Fin n → ℂ} (boolean_component_weight : v ∈ finite_generation_bound.E δ l) :
    finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l *ᵥ v = v := by
  rw [finite_generation_bound.eigenvector_action_on_W _ hl hl ((finite_generation_bound.mem_E_iff_fixed_point δ).1 boolean_component_weight), if_pos rfl]

theorem finite_generation_bound.spectral_proj_orthogonal {l μ : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) (hμ : μ ∈ finite_generation_bound.closure_transfer_across_spans δ) (kernel_nonzero : μ ≠ l) {v : Fin n → ℂ}
    (boolean_component_weight : v ∈ finite_generation_bound.E δ μ) : finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l *ᵥ v = 0 := by
  rw [finite_generation_bound.eigenvector_action_on_W _ hl hμ ((finite_generation_bound.mem_E_iff_fixed_point δ).1 boolean_component_weight), if_neg kernel_nonzero]

theorem finite_generation_bound.spectral_proj_trace_eq_finrank (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) :
    (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l).trace = (Module.finrank ℂ (finite_generation_bound.E δ l) : ℂ) := by
  have hp : LinearMap.IsProj (finite_generation_bound.E δ l) (Matrix.toLin' (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l)) :=
    ⟨fun y => by rw [Matrix.toLin'_apply]; exact finite_generation_bound.projection_maps_into_V δ hsep hl y,
     fun v boolean_component_weight => by rw [Matrix.toLin'_apply]; exact finite_generation_bound.spectral_proj_idempotent_on_eigenspace δ hl boolean_component_weight⟩
  rw [← Matrix.trace_toLin'_eq, hp.trace]

theorem finite_generation_bound.sum_eigenspace_dims_eq_n (hsep : (minpoly ℚ δ).Separable) (hn : 0 < n) :
    ∑ l ∈ finite_generation_bound.closure_transfer_across_spans δ, Module.finrank ℂ (finite_generation_bound.E δ l) = n := by
  have h := congrArg Matrix.trace (finite_generation_bound.lagrange_matrix_sum_identity (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.roots_nonempty δ hsep hn))
  rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at h
  rw [Finset.sum_congr rfl fun l hl => finite_generation_bound.spectral_proj_trace_eq_finrank δ hsep hl] at h
  exact_mod_cast h

end Delta

section bound_predicate
variable {n : ℕ}

def finite_generation_bound.le_pow_base_bound (x : Fin n → ℚ) : Fin n → ℂ := fun i => ((x i : ℝ) : ℂ)

theorem finite_generation_bound.rat_vec_cast_apply (x : Fin n → ℚ) (i : Fin n) : finite_generation_bound.le_pow_base_bound x i = (x i : ℂ) := by
  simp [finite_generation_bound.le_pow_base_bound]

theorem finite_generation_bound.rat_cast_mul_eq_smul (q : ℚ) (z : ℂ) : (q : ℂ) * z = q • z := by
  rw [Rat.smul_def]

theorem finite_generation_bound.kernel_span_over_complex {ι : Type} [Fintype ι] (M : Matrix ι (Fin n) ℚ) (v : Fin n → ℂ) (h : M.map (Rat.cast : ℚ → ℂ) *ᵥ v = 0) :
    v ∈ Submodule.span ℂ (finite_generation_bound.le_pow_base_bound '' {a | M *ᵥ a = 0}) := by
  classical
  let b := Module.Free.chooseBasis ℚ ℂ
  let F := Finset.univ.biUnion fun i => (b.repr (v i)).support
  let w : _ → Fin n → ℚ := fun k i => b.repr (v i) k
  have hw : ∀ k, M *ᵥ w k = 0 := by
    intro k; funext q
    have := congrArg (fun u => b.repr (u q) k) h
    simp only [Pi.zero_apply, map_zero, Finsupp.coe_zero, Matrix.mulVec, dotProduct, Matrix.map_apply,
      finite_generation_bound.rat_cast_mul_eq_smul, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at this
    exact this
  have boolean_component_weight : v = ∑ k ∈ F, b k • finite_generation_bound.le_pow_base_bound (w k) := by
    funext i
    have e := b.linearCombination_repr (v i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (v i)) (s := F)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩) _ (fun k _ => zero_smul ℚ (b k))] at e
    rw [Finset.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, finite_generation_bound.rat_vec_cast_apply, mul_comm, finite_generation_bound.rat_cast_mul_eq_smul]
  rw [boolean_component_weight]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w k, hw k, rfl⟩)

theorem finite_generation_bound.linear_indep_preserved_under_complexification_weight_decomposition_proximity {r : ℕ} (u : Fin r → Fin n → ℚ) (hu : LinearIndependent ℚ u) :
    LinearIndependent ℂ fun k => finite_generation_bound.le_pow_base_bound (u k) := by
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg k
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ (g k)]
  intro φ
  refine hu (fun k => φ (g k)) ?_ k
  funext i
  have := congrArg (fun u => φ (u i)) hg
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finite_generation_bound.rat_vec_cast_apply, Pi.zero_apply, map_zero, map_sum] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (g k), finite_generation_bound.rat_cast_mul_eq_smul, map_smul, smul_eq_mul, mul_comm]

theorem finite_generation_bound.finrank_le_complexification_span (W : Submodule ℚ (Fin n → ℚ)) :
    Module.finrank ℚ W ≤ Module.finrank ℂ (Submodule.span ℂ (finite_generation_bound.le_pow_base_bound '' (W : Set (Fin n → ℚ)))) := by
  let coefficient_sum_norm := Module.finBasis ℚ W
  have hli := finite_generation_bound.linear_indep_preserved_under_complexification_weight_decomposition_proximity (fun k => (coefficient_sum_norm k : Fin n → ℚ)) (coefficient_sum_norm.linearIndependent.map' W.subtype W.ker_subtype)
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h1
  rw [← h1]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  exact ⟨_, (coefficient_sum_norm k).2, rfl⟩

end bound_predicate

section Setup
open Polynomial
variable {n : ℕ} (L : structure_alt_jac n) (δ : sq_matrix n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ))

structure finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers : Prop where
  hk : (transpose_relation L ℚ).det ≠ 0
  hδ : ∀ x, δ * ad L ℚ x = ad L ℚ (δ *ᵥ x) * δ
  differentiability_of_matrix_determinant : δ.det ≠ 0
  ht : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a
  hc : (⨅ x ∈ 𝔱, LinearMap.ker (ad L ℚ x).mulVecLin) = 𝔱
  hsep : (minpoly ℚ δ).Separable
  hreg : n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱
  hn : 0 < n

variable {L δ 𝔱}

def finite_generation_bound.T (𝔱 : Submodule ℚ (Fin n → ℚ)) : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (finite_generation_bound.le_pow_base_bound '' (𝔱 : Set (Fin n → ℚ)))

theorem finite_generation_bound.map_ofReal_eq_coe (x : Fin n → ℚ) : finite_generation_bound.le_pow_base_bound x = fun i => (x i : ℂ) := funext fun i => finite_generation_bound.rat_vec_cast_apply x i

theorem finite_generation_bound.ad_L_commutes_with_complexification (x : Fin n → ℚ) : ad L ℂ (finite_generation_bound.le_pow_base_bound x) = (ad L ℚ x).map (Rat.cast : ℚ → ℂ) := by
  ext i j
  simp [ad, finite_generation_bound.rat_vec_cast_apply, Matrix.sum_apply]

theorem finite_generation_bound.delta_mulVec_commutes_with_complexification (x : Fin n → ℚ) : finite_generation_bound.col_dot_symm δ *ᵥ finite_generation_bound.le_pow_base_bound x = finite_generation_bound.le_pow_base_bound (δ *ᵥ x) := by
  rw [finite_generation_bound.map_ofReal_eq_coe, finite_generation_bound.map_ofReal_eq_coe]
  funext i
  have h := (Rat.castHom ℂ).map_mulVec δ x i
  simpa [finite_generation_bound.col_dot_symm, Function.comp_def] using h.symm

theorem finite_generation_bound.delta_intertwines_ad_complex (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) (v : Fin n → ℂ) : finite_generation_bound.col_dot_symm δ * ad L ℂ v = ad L ℂ (finite_generation_bound.col_dot_symm δ *ᵥ v) * finite_generation_bound.col_dot_symm δ := by
  let f : (Fin n → ℂ) →ₗ[ℂ] sq_matrix n ℂ := (LinearMap.mulLeft ℂ (finite_generation_bound.col_dot_symm δ)).comp (ad_linear_map_simultaneous_diagonalization_lie L ℂ)
  let g : (Fin n → ℂ) →ₗ[ℂ] sq_matrix n ℂ := (LinearMap.mulRight ℂ (finite_generation_bound.col_dot_symm δ)).comp ((ad_linear_map_simultaneous_diagonalization_lie L ℂ).comp (Matrix.toLin' (finite_generation_bound.col_dot_symm δ)))
  have hfg : f = g := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    have e : (Pi.basisFun ℂ (Fin n)) i = finite_generation_bound.le_pow_base_bound (Pi.single i 1) := by
      funext j; simp only [Pi.basisFun_apply, finite_generation_bound.rat_vec_cast_apply, Pi.single_apply]; split_ifs <;> simp
    simp only [f, g, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.toLin'_apply,
      e, ← ad_eq_linear_map, finite_generation_bound.delta_mulVec_commutes_with_complexification, finite_generation_bound.ad_L_commutes_with_complexification]
    have h := congrArg (fun M : sq_matrix n ℚ => M.map (Rat.castHom ℂ)) (hs.hδ (Pi.single i 1))
    rw [Matrix.map_mul, Matrix.map_mul] at h
    simp only [Rat.coe_castHom] at h
    exact h
  have := LinearMap.congr_fun hfg v
  simpa [f, g, ← ad_eq_linear_map] using this

theorem finite_generation_bound.eigenspace_product_closed (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ finite_generation_bound.E δ a) (hw : w ∈ finite_generation_bound.E δ b) :
    ad L ℂ u *ᵥ w ∈ finite_generation_bound.E δ (a * b) := by
  rw [finite_generation_bound.mem_E_iff_fixed_point] at *
  rw [mulVec_mulVec, finite_generation_bound.delta_intertwines_ad_complex hs, ← mulVec_mulVec, hw, hu, ad_smul_linear_bilinear_symplectic_bounds, mulVec_smul, smul_mulVec, smul_smul, mul_comm]

theorem finite_generation_bound.t_upper_bound (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) : finite_generation_bound.T 𝔱 ≤ finite_generation_bound.E δ 1 := by
  rw [finite_generation_bound.T, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, finite_generation_bound.mem_E_iff_fixed_point, finite_generation_bound.delta_mulVec_commutes_with_complexification, (hs.ht a).1 ha, one_smul]

theorem finite_generation_bound.E_le_ack6 (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) : finite_generation_bound.E δ 1 ≤ finite_generation_bound.T 𝔱 := by
  intro v boolean_component_weight
  rw [finite_generation_bound.mem_E_iff_fixed_point, one_smul] at boolean_component_weight
  have h : (δ - 1).map (Rat.cast : ℚ → ℂ) *ᵥ v = 0 := by
    have e : (δ - 1).map (Rat.cast : ℚ → ℂ) = finite_generation_bound.col_dot_symm δ - 1 := by
      ext i j; simp [finite_generation_bound.col_dot_symm, Matrix.one_apply]; split_ifs <;> simp
    rw [e, sub_mulVec, boolean_component_weight, one_mulVec, sub_self]
  have := finite_generation_bound.kernel_span_over_complex (δ - 1) v h
  have e2 : {a | (δ - 1) *ᵥ a = 0} = (𝔱 : Set (Fin n → ℚ)) := by
    ext a; simp [sub_mulVec, sub_eq_zero, hs.ht a]
  rwa [e2] at this

theorem finite_generation_bound.eigenspace_one_eq_T (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) : finite_generation_bound.E δ 1 = finite_generation_bound.T 𝔱 := le_antisymm (finite_generation_bound.E_le_ack6 hs) (finite_generation_bound.t_upper_bound hs)

theorem finite_generation_bound.eigenvalue_in_spectrum_weight_decomposition_proximity (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) {μ : ℂ} {v : Fin n → ℂ} (boolean_component_weight : v ≠ 0) (h : finite_generation_bound.col_dot_symm δ *ᵥ v = μ • v) :
    μ ∈ finite_generation_bound.closure_transfer_across_spans δ := by
  have e := finite_generation_bound.matrix_polynomial_eigenvalue (finite_generation_bound.col_dot_symm δ) (Lagrange.nodal (finite_generation_bound.closure_transfer_across_spans δ) id) h
  rw [finite_generation_bound.aeval_companion_nodal_eq_zero δ hs.hsep, zero_mulVec, eq_comm, smul_eq_zero] at e
  rcases e with e | e
  · rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at e
    obtain ⟨l, hl, e⟩ := e
    rw [id, sub_eq_zero] at e
    rwa [e]
  · exact absurd e boolean_component_weight

theorem finite_generation_bound.torus_nontrivial (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) : 𝔱 ≠ ⊥ := by
  intro h0
  have h1 := hs.hc
  rw [h0] at h1
  have : (⨅ x ∈ (⊥ : Submodule ℚ (Fin n → ℚ)), LinearMap.ker (ad L ℚ x).mulVecLin) = ⊤ := by
    apply eq_top_iff.2
    intro y _
    simp only [Submodule.mem_iInf, Submodule.mem_bot, LinearMap.mem_ker]
    rintro x rfl
    simp [ad_zero_simultaneous_diagonalization_lie]
  have e := h1.symm.trans this
  have hn := hs.hn
  have : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℚ) ∈ (⊥ : Submodule ℚ (Fin n → ℚ)) := by rw [e]; trivial
  rw [Submodule.mem_bot] at this
  have := congrFun this ⟨0, hn⟩
  simp at this

theorem finite_generation_bound.one_mem_V (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) : (1 : ℂ) ∈ finite_generation_bound.closure_transfer_across_spans δ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (finite_generation_bound.torus_nontrivial hs)
  refine finite_generation_bound.eigenvalue_in_spectrum_weight_decomposition_proximity hs (v := finite_generation_bound.le_pow_base_bound a) ?_ ?_
  · intro h0; apply ha0; funext i
    have := congrFun h0 i
    rw [finite_generation_bound.rat_vec_cast_apply] at this
    simpa using this
  · rw [finite_generation_bound.delta_mulVec_commutes_with_complexification, (hs.ht a).1 ha, one_smul]

theorem finite_generation_bound.finrank_at_least_one (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) : 1 ≤ Module.finrank ℂ (finite_generation_bound.E δ l) := by
  obtain ⟨v, boolean_component_weight, h⟩ := finite_generation_bound.left_eigenvector_exists δ hl
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro h0
  apply boolean_component_weight
  have : v ∈ finite_generation_bound.E δ l := (finite_generation_bound.mem_E_iff_fixed_point δ).2 h
  rwa [h0, Submodule.mem_bot] at this

theorem finite_generation_bound.eigenspace_rank_one_for_nonunit (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) (h1 : l ≠ 1) :
    Module.finrank ℂ (finite_generation_bound.E δ l) = 1 := by
  classical
  have hsum := finite_generation_bound.sum_eigenspace_dims_eq_n δ hs.hsep hs.hn
  rw [← Finset.add_sum_erase _ _ (finite_generation_bound.one_mem_V hs)] at hsum
  have hr : Module.finrank ℚ 𝔱 ≤ Module.finrank ℂ (finite_generation_bound.E δ 1) := by rw [finite_generation_bound.eigenspace_one_eq_T hs]; exact finite_generation_bound.finrank_le_complexification_span 𝔱
  have hcard := finite_generation_bound.roots_card_eq_minpoly_degree δ hs.hsep
  have hce : ((finite_generation_bound.closure_transfer_across_spans δ).erase 1).card = (finite_generation_bound.closure_transfer_across_spans δ).card - 1 := Finset.card_erase_of_mem (finite_generation_bound.one_mem_V hs)
  have hreg := hs.hreg
  have hle : ∑ μ ∈ (finite_generation_bound.closure_transfer_across_spans δ).erase 1, Module.finrank ℂ (finite_generation_bound.E δ μ) ≤ ((finite_generation_bound.closure_transfer_across_spans δ).erase 1).card := by omega
  by_contra kernel_nonzero
  have hlt : ((finite_generation_bound.closure_transfer_across_spans δ).erase 1).card < ∑ μ ∈ (finite_generation_bound.closure_transfer_across_spans δ).erase 1, Module.finrank ℂ (finite_generation_bound.E δ μ) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_lt_sum (fun μ hμ => finite_generation_bound.finrank_at_least_one hs (Finset.mem_of_mem_erase hμ)) ⟨l, Finset.mem_erase.2 ⟨h1, hl⟩, ?_⟩
    have := finite_generation_bound.finrank_at_least_one hs hl
    omega
  omega

end Setup

section good_family_preservation
open Polynomial
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem finite_generation_bound.eigenvector_nondegenerate {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) : finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l ≠ 0 := by
  obtain ⟨v, boolean_component_weight, h⟩ := finite_generation_bound.left_eigenvector_exists δ hl
  intro h0; apply boolean_component_weight
  rw [← finite_generation_bound.spectral_proj_idempotent_on_eigenspace δ hl ((finite_generation_bound.mem_E_iff_fixed_point δ).2 h), h0, zero_mulVec]

def finite_generation_bound.twist_unit (δ : sq_matrix n ℚ) (l : ℂ) : Fin n → ℂ :=
  if h : ∃ j, finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l *ᵥ Pi.single j 1 ≠ 0 then finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l *ᵥ Pi.single h.choose 1
  else 0

theorem finite_generation_bound.eigenvector_witness_nonzero {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) : finite_generation_bound.twist_unit δ l ≠ 0 := by
  have h : ∃ j, finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply finite_generation_bound.eigenvector_nondegenerate hl
    ext i j
    have := congrFun (hc j) i
    simpa [Matrix.mulVec_single_one] using this
  rw [finite_generation_bound.twist_unit, dif_pos h]
  exact h.choose_spec

theorem finite_generation_bound.eigenvector_witness_in_eigenspace (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) : finite_generation_bound.twist_unit δ l ∈ finite_generation_bound.E δ l := by
  rw [finite_generation_bound.twist_unit]
  split_ifs with h
  · exact finite_generation_bound.projection_maps_into_V δ hsep hl _
  · exact (finite_generation_bound.E δ l).zero_mem

theorem finite_generation_bound.eigenspace_spanned_by_witness (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) (h1 : l ≠ 1) {w : Fin n → ℂ} (hw : w ∈ finite_generation_bound.E δ l) :
    ∃ c : ℂ, w = c • finite_generation_bound.twist_unit δ l := by
  have hz : (⟨_, finite_generation_bound.eigenvector_witness_in_eigenspace hs.hsep hl⟩ : finite_generation_bound.E δ l) ≠ 0 := fun h0 => finite_generation_bound.eigenvector_witness_nonzero hl (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hz).1 (finite_generation_bound.eigenspace_rank_one_for_nonunit hs hl h1) ⟨w, hw⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

def finite_generation_bound.property_z_monotone_in_R (L : structure_alt_jac n) (δ : sq_matrix n ℚ) (l : ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  if h : ∃ k, finite_generation_bound.twist_unit δ l k ≠ 0 then
    { toFun := fun y => (ad L ℂ y *ᵥ finite_generation_bound.twist_unit δ l) h.choose / finite_generation_bound.twist_unit δ l h.choose
      map_add' := fun y y' => by simp only [ad_additive_adjoint_structure_constants, add_mulVec, Pi.add_apply, add_div]
      map_smul' := fun c y => by simp only [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
  else 0

theorem finite_generation_bound.algebraMap_id {l c : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) {y : Fin n → ℂ} (h : ad L ℂ y *ᵥ finite_generation_bound.twist_unit δ l = c • finite_generation_bound.twist_unit δ l) :
    finite_generation_bound.property_z_monotone_in_R L δ l y = c := by
  have h0 : ∃ k, finite_generation_bound.twist_unit δ l k ≠ 0 := by
    by_contra hc; push Not at hc; exact finite_generation_bound.eigenvector_witness_nonzero hl (funext hc)
  rw [finite_generation_bound.property_z_monotone_in_R, dif_pos h0]
  show (ad L ℂ y *ᵥ finite_generation_bound.twist_unit δ l) h0.choose / finite_generation_bound.twist_unit δ l h0.choose = c
  rw [h, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self h0.choose_spec, mul_one]

theorem finite_generation_bound.adjoint_on_torus_eigenvector (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) (h1 : l ≠ 1) {s : Fin n → ℂ} (hs' : s ∈ finite_generation_bound.T 𝔱) :
    ad L ℂ s *ᵥ finite_generation_bound.twist_unit δ l = finite_generation_bound.property_z_monotone_in_R L δ l s • finite_generation_bound.twist_unit δ l := by
  have hm : ad L ℂ s *ᵥ finite_generation_bound.twist_unit δ l ∈ finite_generation_bound.E δ l := by
    have := finite_generation_bound.eigenspace_product_closed hs (a := 1) (b := l) (by rw [finite_generation_bound.eigenspace_one_eq_T hs]; exact hs') (finite_generation_bound.eigenvector_witness_in_eigenspace hs.hsep hl)
    rwa [one_mul] at this
  obtain ⟨c, hc⟩ := finite_generation_bound.eigenspace_spanned_by_witness hs hl h1 hm
  rw [finite_generation_bound.algebraMap_id hl hc, hc]

theorem finite_generation_bound.ad_orthogonality (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) {s s' : Fin n → ℂ} (h : s ∈ finite_generation_bound.T 𝔱) (h' : s' ∈ finite_generation_bound.T 𝔱) : ad L ℂ s *ᵥ s' = 0 := by
  have base : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0 := by
    intro a ha b hb
    have : b ∈ (⨅ x ∈ 𝔱, LinearMap.ker (ad L ℚ x).mulVecLin) := by rw [hs.hc]; exact hb
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    exact this a ha
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction h' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      rw [finite_generation_bound.ad_L_commutes_with_complexification, finite_generation_bound.map_ofReal_eq_coe]
      funext i
      have := (Rat.castHom ℂ).map_mulVec (ad L ℚ a) b i
      rw [base a ha b hb] at this
      simpa [Function.comp_def] using this.symm
    | zero => exact mulVec_zero _
    | add y y' _ _ hy hy' => rw [mulVec_add, hy, hy', add_zero]
    | smul c y _ hy => rw [mulVec_smul, hy, smul_zero]
  | zero => rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
  | add x x' _ _ hx hx' => rw [ad_additive_adjoint_structure_constants, add_mulVec, hx, hx', add_zero]
  | smul c x _ hx => rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, hx, smul_zero]

end good_family_preservation

section structure_block_decomposition
open Polynomial
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem finite_generation_bound.exists_commute (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) (y : Fin n → ℂ) (hy : ∀ s ∈ finite_generation_bound.T 𝔱, ad L ℂ s *ᵥ y = 0) : y ∈ finite_generation_bound.T 𝔱 := by
  classical
  let monomial_eval_polynomial_representation_degree := Module.finBasis ℚ 𝔱
  let M : Matrix (Fin (Module.finrank ℚ 𝔱) × Fin n) (Fin n) ℚ := Matrix.of fun p j => ad L ℚ (monomial_eval_polynomial_representation_degree p.1 : Fin n → ℚ) p.2 j
  have h1 : M.map (Rat.cast : ℚ → ℂ) *ᵥ y = 0 := by
    funext p
    have := congrFun (hy (finite_generation_bound.le_pow_base_bound (monomial_eval_polynomial_representation_degree p.1)) (Submodule.subset_span ⟨_, (monomial_eval_polynomial_representation_degree p.1).2, rfl⟩)) p.2
    rw [finite_generation_bound.ad_L_commutes_with_complexification] at this
    simpa [M, Matrix.mulVec, dotProduct, Matrix.map_apply] using this
  have h2 := finite_generation_bound.kernel_span_over_complex M y h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨a, ?_, rfl⟩
  have hk : ∀ k, ad L ℚ (monomial_eval_polynomial_representation_degree k : Fin n → ℚ) *ᵥ a = 0 := by
    intro k; funext i
    have := congrFun (show M *ᵥ a = 0 from ha) (k, i)
    simpa [M, Matrix.mulVec, dotProduct] using this
  show a ∈ 𝔱
  rw [← hs.hc]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  intro x hx
  have e : x = ∑ k, (monomial_eval_polynomial_representation_degree.repr ⟨x, hx⟩ k) • (monomial_eval_polynomial_representation_degree k : Fin n → ℚ) := by
    have := congrArg Subtype.val (monomial_eval_polynomial_representation_degree.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  rw [e, ad_finset_sum, sum_mulVec]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, hk, smul_zero]

def finite_generation_bound.zero_block_matrix (δ : sq_matrix n ℚ) : Finset ℂ := (finite_generation_bound.closure_transfer_across_spans δ).erase 1
def finite_generation_bound.lam (δ : sq_matrix n ℚ) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : ℂ := ((finite_generation_bound.zero_block_matrix δ).equivFin.symm i : ℂ)

theorem finite_generation_bound.lam_mem_roots (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : finite_generation_bound.lam δ i ∈ finite_generation_bound.zero_block_matrix δ := ((finite_generation_bound.zero_block_matrix δ).equivFin.symm i).2
theorem finite_generation_bound.lam_mem_conj_roots (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : finite_generation_bound.lam δ i ∈ finite_generation_bound.closure_transfer_across_spans δ := Finset.mem_of_mem_erase (finite_generation_bound.lam_mem_roots i)
theorem finite_generation_bound.lam_ne_one (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : finite_generation_bound.lam δ i ≠ 1 := Finset.ne_of_mem_erase (finite_generation_bound.lam_mem_roots i)
theorem finite_generation_bound.lam_injective_ring_hom_extension_gluing : Function.Injective (finite_generation_bound.lam δ) := fun i j h =>
  (finite_generation_bound.zero_block_matrix δ).equivFin.symm.injective (Subtype.ext h)
theorem finite_generation_bound.lam_surjective {l : ℂ} (hl : l ∈ finite_generation_bound.zero_block_matrix δ) : ∃ i, finite_generation_bound.lam δ i = l :=
  ⟨(finite_generation_bound.zero_block_matrix δ).equivFin ⟨l, hl⟩, by simp [finite_generation_bound.lam]⟩
theorem finite_generation_bound.sum_over_lam_eq_sum_over_roots {V : Type} [AddCommMonoid V] (f : ℂ → V) : ∑ i, f (finite_generation_bound.lam δ i) = ∑ l ∈ finite_generation_bound.zero_block_matrix δ, f l := by
  rw [← Finset.sum_coe_sort (finite_generation_bound.zero_block_matrix δ)]
  exact Fintype.sum_equiv (finite_generation_bound.zero_block_matrix δ).equivFin.symm _ _ (fun i => rfl)

theorem finite_generation_bound.matrix_mul_eigenvalue_eq_smul (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) :
    finite_generation_bound.col_dot_symm δ *ᵥ finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i) = finite_generation_bound.lam δ i • finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i) :=
  (finite_generation_bound.mem_E_iff_fixed_point δ).1 (finite_generation_bound.eigenvector_witness_in_eigenspace hs.hsep (finite_generation_bound.lam_mem_conj_roots i))

theorem finite_generation_bound.c_vertex_element (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) : torus_eigenvector_data L (finite_generation_bound.T 𝔱) (finite_generation_bound.zero_block_matrix δ).card (fun i => finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i))
    (fun i => finite_generation_bound.property_z_monotone_in_R L δ (finite_generation_bound.lam δ i)) where
  ad_orthogonality s h1 s' h2 := finite_generation_bound.ad_orthogonality hs h1 h2
  exists_commute y hy := finite_generation_bound.exists_commute hs y hy
  span_covers_top s h i := finite_generation_bound.adjoint_on_torus_eigenvector hs (finite_generation_bound.lam_mem_conj_roots i) (finite_generation_bound.lam_ne_one i) h
  scaled_sum_in_span y := by
    have hc : ∀ i, ∃ c : ℂ, finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i) *ᵥ y = c • finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i) := fun i =>
      finite_generation_bound.eigenspace_spanned_by_witness hs (finite_generation_bound.lam_mem_conj_roots i) (finite_generation_bound.lam_ne_one i) (finite_generation_bound.projection_maps_into_V δ hs.hsep (finite_generation_bound.lam_mem_conj_roots i) y)
    choose c hc using hc
    refine ⟨c, ?_⟩
    have h1 : y = finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) 1 *ᵥ y + ∑ l ∈ finite_generation_bound.zero_block_matrix δ, finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l *ᵥ y := by
      have := congrArg (· *ᵥ y) (finite_generation_bound.lagrange_matrix_sum_identity (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.roots_nonempty δ hs.hsep hs.hn))
      simp only [one_mulVec, sum_mulVec] at this
      rw [← Finset.add_sum_erase _ _ (finite_generation_bound.one_mem_V hs)] at this
      exact this.symm
    have h2 : ∑ i, c i • finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i) = ∑ l ∈ finite_generation_bound.zero_block_matrix δ, finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l *ᵥ y := by
      rw [← finite_generation_bound.sum_over_lam_eq_sum_over_roots]
      exact Finset.sum_congr rfl fun i _ => (hc i).symm
    rw [h2, sub_eq_iff_eq_add.2 h1, ← finite_generation_bound.eigenspace_one_eq_T hs]
    exact finite_generation_bound.projection_maps_into_V δ hs.hsep (finite_generation_bound.one_mem_V hs) y
  ind c hc := by
    funext j
    have e1 : finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ j) *ᵥ ∑ i, c i • finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i) = c j • finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ j) := by
      rw [mulVec_sum, Finset.sum_eq_single j]
      · rw [mulVec_smul, finite_generation_bound.eigenvector_action_on_W _ (finite_generation_bound.lam_mem_conj_roots j) (finite_generation_bound.lam_mem_conj_roots j) (finite_generation_bound.matrix_mul_eigenvalue_eq_smul hs j), if_pos rfl]
      · intro i _ hij
        rw [mulVec_smul, finite_generation_bound.eigenvector_action_on_W _ (finite_generation_bound.lam_mem_conj_roots j) (finite_generation_bound.lam_mem_conj_roots i) (finite_generation_bound.matrix_mul_eigenvalue_eq_smul hs i),
          if_neg (finite_generation_bound.lam_injective_ring_hom_extension_gluing.ne hij), smul_zero]
      · simp
    have e2 := finite_generation_bound.spectral_proj_orthogonal δ (finite_generation_bound.lam_mem_conj_roots j) (finite_generation_bound.one_mem_V hs) (Ne.symm (finite_generation_bound.lam_ne_one j))
      (by rw [finite_generation_bound.eigenspace_one_eq_T hs]; exact hc)
    rw [e1, smul_eq_zero] at e2
    exact e2.resolve_right (finite_generation_bound.eigenvector_witness_nonzero (finite_generation_bound.lam_mem_conj_roots j))

end structure_block_decomposition

section Pos
open Complex
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem finite_generation_bound.real_part_quadratic_form_decomposition_weight_decomposition_proximity (B : sq_matrix n ℝ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ B.map ofReal *ᵥ z).re = (fun i => (z i).re) ⬝ᵥ B *ᵥ (fun i => (z i).re) +
      (fun i => (z i).im) ⬝ᵥ B *ᵥ (fun i => (z i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib, Matrix.map_apply,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

theorem finite_generation_bound.q_positive (B : sq_matrix n ℝ) (hB : B.PosDef) {z : Fin n → ℂ} (hz : z ≠ 0) : 0 < (star z ⬝ᵥ B.map ofReal *ᵥ z).re := by
  rw [finite_generation_bound.real_part_quadratic_form_decomposition_weight_decomposition_proximity]
  have key : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ B *ᵥ u ∧ (u ≠ 0 → 0 < u ⬝ᵥ B *ᵥ u) := by
    intro u
    have hp : u ≠ 0 → 0 < u ⬝ᵥ B *ᵥ u := fun hu => by simpa using hB.dotProduct_mulVec_pos hu
    refine ⟨?_, hp⟩
    by_cases hu : u = 0
    · simp [hu]
    · exact (hp hu).le
  by_cases hu : (fun i => (z i).re) = 0
  · have boolean_component_weight : (fun i => (z i).im) ≠ 0 := by
      intro boolean_component_weight; apply hz; funext i
      have h1 := congrFun hu i; have h2 := congrFun boolean_component_weight i
      exact Complex.ext h1 h2
    linarith [(key (fun i => (z i).re)).1, (key _).2 boolean_component_weight]
  · linarith [(key _).2 hu, (key (fun i => (z i).im)).1]

theorem finite_generation_bound.dim_of_span_image (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) (x : Fin n → ℝ) (hx : x ∈ special_mu_set L) (hfix : finite_generation_bound.col_dot_symm δ *ᵥ unit_conjugate x = unit_conjugate x)
    {l : ℂ} {z : Fin n → ℂ} (hz : z ≠ 0) (h : finite_generation_bound.col_dot_symm δ *ᵥ z = l • z) : ‖l‖ = 1 := by
  set B : sq_matrix n ℝ := -(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ x ^ 2))
  set Δ := finite_generation_bound.col_dot_symm δ
  set A := ad L ℂ (unit_conjugate x)
  have hBc : B.map ofReal = -(transpose_relation L ℂ * (1 + (2 : ℂ) • A ^ 2)) := by
    have e : B.map ofReal = (Complex.ofRealHom).mapMatrix B := rfl
    rw [e, two_smul]
    simp only [B, two_smul, map_neg, map_mul, map_add, map_one, map_pow, RingHom.mapMatrix_apply]
    rw [complex_set_is_real_embedding, show A = (ad L ℝ x).map ofReal from ad_complex_lifts_real x]
    rfl
  have differentiability_of_matrix_determinant : Δ.det ≠ 0 := by
    have : Δ.det = ((δ.det : ℚ) : ℂ) := by
      rw [show Δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← RingHom.map_det]; rfl
    rw [this]; exact_mod_cast hs.differentiability_of_matrix_determinant
  have hinv : Δ * Δ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 differentiability_of_matrix_determinant)
  have hk : Δᵀ * transpose_relation L ℂ * Δ = transpose_relation L ℂ := parabolic_automorphism_structure.transpose_relation (fun v => finite_generation_bound.delta_intertwines_ad_complex hs v) hinv
  have hA : Δ * A = A * Δ := by rw [finite_generation_bound.delta_intertwines_ad_complex hs, hfix]
  have hA2 : Δ * (1 + (2 : ℂ) • A ^ 2) = (1 + (2 : ℂ) • A ^ 2) * Δ := by
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_two, ← mul_assoc, hA,
      mul_assoc, hA, ← mul_assoc]
  have inv_f_in_b : Δᵀ * B.map ofReal * Δ = B.map ofReal := by
    rw [hBc, Matrix.mul_neg, Matrix.neg_mul]
    simp only [mul_assoc]
    rw [← hA2]
    simp only [← mul_assoc]
    rw [hk]
  set Q : (Fin n → ℂ) → ℂ := fun w => star w ⬝ᵥ B.map ofReal *ᵥ w
  have h_nonzero_points_sum : ∀ w, star (Δ *ᵥ w) = Δ *ᵥ star w := by
    intro w; funext i
    simp [Δ, finite_generation_bound.col_dot_symm, mulVec, dotProduct, Matrix.map_apply]
  have hQ : Q (Δ *ᵥ z) = Q z := by
    simp only [Q]
    rw [h_nonzero_points_sum, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, inv_f_in_b]
  have hQl : Q (Δ *ᵥ z) = (starRingEnd ℂ l * l) * Q z := by
    simp only [Q]
    rw [h, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [← mul_assoc]
    rfl
  have hpos := finite_generation_bound.q_positive B hx.2 hz
  have h_log_height_nonneg_2 : Q z ≠ 0 := fun h0 => by simp only [Q] at h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl _ hpos
  have e : starRingEnd ℂ l * l = 1 := by
    have := hQ.symm.trans hQl
    have := mul_right_cancel₀ h_log_height_nonneg_2 (this.symm.trans (one_mul (Q z)).symm)
    exact this
  have e2 : Complex.normSq l = 1 := by
    have := congrArg Complex.re e
    rw [mul_comm, Complex.mul_conj] at this
    exact_mod_cast this
  rw [← Real.sqrt_one, ← e2, Complex.norm_def]

end Pos



section Pair
open almost_complex_lattice_automorphic
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem finite_generation_bound.ring_hom_preserves_conj_roots (σ : ℂ →+* ℂ) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) : σ l ∈ finite_generation_bound.closure_transfer_across_spans δ := by
  rw [finite_generation_bound.generator_in_span_modular_pair_constructions] at hl ⊢
  have := Polynomial.aeval_algHom_apply σ.toRatAlgHom l (minpoly ℚ δ)
  rw [hl, map_zero] at this
  exact this

theorem finite_generation_bound.theta_nonzero_on_X {l : ℂ} (h : ‖l‖ = 1) : l ≠ 0 := by rintro rfl; simp at h

theorem finite_generation_bound.unit_norm_conj_eq_inv {l : ℂ} (h : ‖l‖ = 1) : star l = l⁻¹ := by
  refine (inv_eq_of_mul_eq_one_left ?_).symm
  rw [show star l = (starRingEnd ℂ) l from rfl, Complex.conj_mul', h]; norm_num

structure finite_generation_bound.good_element_structure_graded_factorization_step (L : structure_alt_jac n) (δ : sq_matrix n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ)) : Prop where
  hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱
  h_det_ne_zero_6 : (transpose_relation L ℂ).det ≠ 0
  hu : ∀ l ∈ finite_generation_bound.closure_transfer_across_spans δ, ‖l‖ = 1

theorem finite_generation_bound.conj_eigenvalue_in_roots (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : star (finite_generation_bound.lam δ i) ∈ finite_generation_bound.zero_block_matrix δ := by
  refine Finset.mem_erase.2 ⟨fun h => finite_generation_bound.lam_ne_one i ?_, finite_generation_bound.ring_hom_preserves_conj_roots (starRingEnd ℂ) (finite_generation_bound.lam_mem_conj_roots i)⟩
  have := congrArg star h; rwa [star_star, star_one] at this

def finite_generation_bound.star_pair_index (δ : sq_matrix n ℚ) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : Fin (finite_generation_bound.zero_block_matrix δ).card :=
  if h : star (finite_generation_bound.lam δ i) ∈ finite_generation_bound.zero_block_matrix δ then (finite_generation_bound.lam_surjective h).choose else i

theorem finite_generation_bound.lam_star_pair_eq_star (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : finite_generation_bound.lam δ (finite_generation_bound.star_pair_index δ i) = star (finite_generation_bound.lam δ i) := by
  rw [finite_generation_bound.star_pair_index, dif_pos (finite_generation_bound.conj_eigenvalue_in_roots hy i)]; exact (finite_generation_bound.lam_surjective (finite_generation_bound.conj_eigenvalue_in_roots hy i)).choose_spec

theorem finite_generation_bound.star_pair_involution (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : finite_generation_bound.star_pair_index δ (finite_generation_bound.star_pair_index δ i) = i :=
  finite_generation_bound.lam_injective_ring_hom_extension_gluing (by rw [finite_generation_bound.lam_star_pair_eq_star hy, finite_generation_bound.lam_star_pair_eq_star hy, star_star])

theorem finite_generation_bound.lam_mul_star_pair_eq_one (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : finite_generation_bound.lam δ i * finite_generation_bound.lam δ (finite_generation_bound.star_pair_index δ i) = 1 := by
  have h := hy.hu _ (finite_generation_bound.lam_mem_conj_roots i)
  rw [finite_generation_bound.lam_star_pair_eq_star hy, finite_generation_bound.unit_norm_conj_eq_inv h, mul_inv_cancel₀ (finite_generation_bound.theta_nonzero_on_X h)]

theorem finite_generation_bound.star_pair_unique_inverse (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) {i j : Fin (finite_generation_bound.zero_block_matrix δ).card} (h : finite_generation_bound.lam δ i * finite_generation_bound.lam δ j = 1) : j = finite_generation_bound.star_pair_index δ i :=
  finite_generation_bound.lam_injective_ring_hom_extension_gluing (by rw [finite_generation_bound.lam_star_pair_eq_star hy, finite_generation_bound.unit_norm_conj_eq_inv (hy.hu _ (finite_generation_bound.lam_mem_conj_roots i))]; exact eq_inv_of_mul_eq_one_right h)

theorem finite_generation_bound.eigenspace_bilinear_product_eq (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ finite_generation_bound.E δ a) (hw : w ∈ finite_generation_bound.E δ b) :
    (a * b) * (u ⬝ᵥ transpose_relation L ℂ *ᵥ w) = u ⬝ᵥ transpose_relation L ℂ *ᵥ w := by
  set Δ := finite_generation_bound.col_dot_symm δ
  have differentiability_of_matrix_determinant : Δ.det ≠ 0 := by
    have : Δ.det = ((δ.det : ℚ) : ℂ) := by
      rw [show Δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← RingHom.map_det]; rfl
    rw [this]; exact_mod_cast hs.differentiability_of_matrix_determinant
  have hinv : Δ * Δ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 differentiability_of_matrix_determinant)
  have hk : Δᵀ * transpose_relation L ℂ * Δ = transpose_relation L ℂ := parabolic_automorphism_structure.transpose_relation (fun v => finite_generation_bound.delta_intertwines_ad_complex hs v) hinv
  rw [finite_generation_bound.mem_E_iff_fixed_point] at hu hw
  calc (a * b) * (u ⬝ᵥ transpose_relation L ℂ *ᵥ w) = (Δ *ᵥ u) ⬝ᵥ transpose_relation L ℂ *ᵥ (Δ *ᵥ w) := by
        rw [hu, hw]; simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    _ = u ⬝ᵥ (Δᵀ * transpose_relation L ℂ * Δ) *ᵥ w := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
    _ = _ := by rw [hk]

theorem finite_generation_bound.eigenspace_bilinear_orthogonal (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ finite_generation_bound.E δ a) (hw : w ∈ finite_generation_bound.E δ b)
    (h : a * b ≠ 1) : u ⬝ᵥ transpose_relation L ℂ *ᵥ w = 0 := by
  have := finite_generation_bound.eigenspace_bilinear_product_eq hs hu hw
  by_contra h0
  exact h (mul_right_cancel₀ h0 (this.trans (one_mul _).symm))

theorem finite_generation_bound.fixed_subfield_def (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) :
    finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i) ⬝ᵥ transpose_relation L ℂ *ᵥ finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ (finite_generation_bound.star_pair_index δ i)) ≠ 0 := by
  intro h0
  have hd := finite_generation_bound.c_vertex_element hy.hs
  have cubic_diophantine_bound_for_helper_fn : ∀ y, finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i) ⬝ᵥ transpose_relation L ℂ *ᵥ y = 0 := by
    intro y
    obtain ⟨c, hc⟩ := hd.scaled_sum_in_span y
    have ht : finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i) ⬝ᵥ transpose_relation L ℂ *ᵥ (y - ∑ j, c j • finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ j)) = 0 := by
      apply finite_generation_bound.eigenspace_bilinear_orthogonal hy.hs (a := finite_generation_bound.lam δ i) (b := 1) (finite_generation_bound.eigenvector_witness_in_eigenspace hy.hs.hsep (finite_generation_bound.lam_mem_conj_roots i))
      · rw [finite_generation_bound.eigenspace_one_eq_T hy.hs]; exact hc
      · rw [mul_one]; exact finite_generation_bound.lam_ne_one i
    have hz : ∀ j, finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i) ⬝ᵥ transpose_relation L ℂ *ᵥ finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ j) = 0 := by
      intro j
      by_cases hj : j = finite_generation_bound.star_pair_index δ i
      · subst hj; exact h0
      · exact finite_generation_bound.eigenspace_bilinear_orthogonal hy.hs (finite_generation_bound.eigenvector_witness_in_eigenspace hy.hs.hsep (finite_generation_bound.lam_mem_conj_roots i)) (finite_generation_bound.eigenvector_witness_in_eigenspace hy.hs.hsep (finite_generation_bound.lam_mem_conj_roots j))
          (fun e => hj (finite_generation_bound.star_pair_unique_inverse hy e))
    have e : y = (y - ∑ j, c j • finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ j)) + ∑ j, c j • finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ j) := by abel
    rw [e, mulVec_add, dotProduct_add, ht, zero_add, Matrix.mulVec_sum, dotProduct_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [mulVec_smul, dotProduct_smul, hz, smul_zero]
  have boolean_component_weight : finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i) ᵥ* transpose_relation L ℂ = 0 := by
    funext k; have := cubic_diophantine_bound_for_helper_fn (Pi.single k 1); rw [dotProduct_mulVec, dotProduct_single, mul_one] at this; exact this
  exact finite_generation_bound.eigenvector_witness_nonzero (finite_generation_bound.lam_mem_conj_roots i) (Matrix.eq_zero_of_vecMul_eq_zero hy.h_det_ne_zero_6 boolean_component_weight)

theorem finite_generation_bound.neg_2 (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) :
    ∀ s ∈ finite_generation_bound.T 𝔱, finite_generation_bound.property_z_monotone_in_R L δ (finite_generation_bound.lam δ (finite_generation_bound.star_pair_index δ i)) s = -finite_generation_bound.property_z_monotone_in_R L δ (finite_generation_bound.lam δ i) s := by
  intro s hs'
  have e := ad_skew_orthogonality (L := L) s (finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i)) (finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ (finite_generation_bound.star_pair_index δ i)))
  rw [finite_generation_bound.adjoint_on_torus_eigenvector hy.hs (finite_generation_bound.lam_mem_conj_roots i) (finite_generation_bound.lam_ne_one i) hs', finite_generation_bound.adjoint_on_torus_eigenvector hy.hs (finite_generation_bound.lam_mem_conj_roots _) (finite_generation_bound.lam_ne_one _) hs',
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at e
  have kappa_injective := finite_generation_bound.fixed_subfield_def hy i
  have : (finite_generation_bound.property_z_monotone_in_R L δ (finite_generation_bound.lam δ (finite_generation_bound.star_pair_index δ i)) s + finite_generation_bound.property_z_monotone_in_R L δ (finite_generation_bound.lam δ i) s) *
      (finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i) ⬝ᵥ transpose_relation L ℂ *ᵥ finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ (finite_generation_bound.star_pair_index δ i))) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · linear_combination h
  · exact absurd h kappa_injective

end Pair

section analytic_inequality_bounds
open almost_complex_lattice_automorphic
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem finite_generation_bound.star_pair_no_fixed_point (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : finite_generation_bound.star_pair_index δ i ≠ i := by
  intro h
  obtain ⟨s, hs', kernel_nonzero⟩ := (finite_generation_bound.c_vertex_element hy.hs).nz i
  have hne' : finite_generation_bound.property_z_monotone_in_R L δ (finite_generation_bound.lam δ i) s ≠ 0 := kernel_nonzero
  have := finite_generation_bound.neg_2 hy i s hs'
  rw [h] at this
  exact hne' (by linear_combination this / 2)

def finite_generation_bound.c_i_nonzero (L : structure_alt_jac n) (δ : sq_matrix n ℚ) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : Fin n → ℂ :=
  ad L ℂ (finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i)) *ᵥ finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ (finite_generation_bound.star_pair_index δ i))
def finite_generation_bound.coefficient_zero_on_inr (L : structure_alt_jac n) (δ : sq_matrix n ℚ) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : ℂ := finite_generation_bound.property_z_monotone_in_R L δ (finite_generation_bound.lam δ i) (finite_generation_bound.c_i_nonzero L δ i)

theorem finite_generation_bound.int_to_complex_vec (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) :
    finite_generation_bound.coefficient_zero_on_inr L δ i ≠ 0 ∧ ∀ k, ∃ a : ℤ, 2 * finite_generation_bound.property_z_monotone_in_R L δ (finite_generation_bound.lam δ k) (finite_generation_bound.c_i_nonzero L δ i) = a * finite_generation_bound.coefficient_zero_on_inr L δ i ∧ |a| ≤ n :=
  (finite_generation_bound.c_vertex_element hy.hs).root_string_ratio_bound hy.h_det_ne_zero_6 i (finite_generation_bound.star_pair_index δ i) (finite_generation_bound.neg_2 hy i) (finite_generation_bound.fixed_subfield_def hy i)

theorem finite_generation_bound.star_pair_vector_in_lattice (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : finite_generation_bound.c_i_nonzero L δ i ∈ finite_generation_bound.T 𝔱 := by
  have := finite_generation_bound.eigenspace_product_closed hy.hs (finite_generation_bound.eigenvector_witness_in_eigenspace hy.hs.hsep (finite_generation_bound.lam_mem_conj_roots i)) (finite_generation_bound.eigenvector_witness_in_eigenspace hy.hs.hsep (finite_generation_bound.lam_mem_conj_roots (finite_generation_bound.star_pair_index δ i)))
  rw [finite_generation_bound.lam_mul_star_pair_eq_one hy, finite_generation_bound.eigenspace_one_eq_T hy.hs] at this; exact this

theorem finite_generation_bound.star_pair_norm_symmetric (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : finite_generation_bound.coefficient_zero_on_inr L δ (finite_generation_bound.star_pair_index δ i) = finite_generation_bound.coefficient_zero_on_inr L δ i := by
  have e : finite_generation_bound.c_i_nonzero L δ (finite_generation_bound.star_pair_index δ i) = -finite_generation_bound.c_i_nonzero L δ i := by
    simp only [finite_generation_bound.c_i_nonzero]; rw [finite_generation_bound.star_pair_involution hy, ad_antisymmetric_simultaneous_diagonalization_lie]
  simp only [finite_generation_bound.coefficient_zero_on_inr]; rw [e, map_neg, finite_generation_bound.neg_2 hy i _ (finite_generation_bound.star_pair_vector_in_lattice hy i), neg_neg]

def finite_generation_bound.scaled_matrix (L : structure_alt_jac n) (δ : sq_matrix n ℚ) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : ℂ :=
  if i < finite_generation_bound.star_pair_index δ i then 2 / finite_generation_bound.coefficient_zero_on_inr L δ i else 1

theorem finite_generation_bound.scalar_product_eq_two (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) :
    finite_generation_bound.scaled_matrix L δ i * finite_generation_bound.scaled_matrix L δ (finite_generation_bound.star_pair_index δ i) * finite_generation_bound.coefficient_zero_on_inr L δ i = 2 := by
  have h0 := (finite_generation_bound.int_to_complex_vec hy i).1
  by_cases h : i < finite_generation_bound.star_pair_index δ i
  · have h' : ¬ finite_generation_bound.star_pair_index δ i < finite_generation_bound.star_pair_index δ (finite_generation_bound.star_pair_index δ i) := by rw [finite_generation_bound.star_pair_involution hy]; exact lt_asymm h
    rw [finite_generation_bound.scaled_matrix, if_pos h, finite_generation_bound.scaled_matrix, if_neg h']; field_simp
  · have h' : finite_generation_bound.star_pair_index δ i < finite_generation_bound.star_pair_index δ (finite_generation_bound.star_pair_index δ i) := by
      rw [finite_generation_bound.star_pair_involution hy]; exact lt_of_le_of_ne (not_lt.1 h) (finite_generation_bound.star_pair_no_fixed_point hy i)
    rw [finite_generation_bound.scaled_matrix, if_neg h, finite_generation_bound.scaled_matrix, if_pos h', finite_generation_bound.star_pair_norm_symmetric hy]; field_simp

theorem finite_generation_bound.scalar_nonzero_weight_decomposition_proximity (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : finite_generation_bound.scaled_matrix L δ i ≠ 0 := by
  intro h; have := finite_generation_bound.scalar_product_eq_two hy i; rw [h] at this; simp at this

def finite_generation_bound.z (L : structure_alt_jac n) (δ : sq_matrix n ℚ) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : Fin n → ℂ := finite_generation_bound.scaled_matrix L δ i • finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i)

theorem finite_generation_bound.z_in_A_V_K (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : finite_generation_bound.z L δ i ∈ finite_generation_bound.E δ (finite_generation_bound.lam δ i) :=
  Submodule.smul_mem _ _ (finite_generation_bound.eigenvector_witness_in_eigenspace hy.hs.hsep (finite_generation_bound.lam_mem_conj_roots i))

theorem finite_generation_bound.ad_mulvec_z_pair (i : Fin (finite_generation_bound.zero_block_matrix δ).card) :
    ad L ℂ (finite_generation_bound.z L δ i) *ᵥ finite_generation_bound.z L δ (finite_generation_bound.star_pair_index δ i) = (finite_generation_bound.scaled_matrix L δ i * finite_generation_bound.scaled_matrix L δ (finite_generation_bound.star_pair_index δ i)) • finite_generation_bound.c_i_nonzero L δ i := by
  simp only [finite_generation_bound.z, finite_generation_bound.c_i_nonzero, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_smul]; rw [mul_comm]

def finite_generation_bound.A (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i j : Fin (finite_generation_bound.zero_block_matrix δ).card) : ℤ := Classical.choose ((finite_generation_bound.int_to_complex_vec hy i).2 j)

theorem finite_generation_bound.A_coefficient_property (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i j : Fin (finite_generation_bound.zero_block_matrix δ).card) :
    finite_generation_bound.property_z_monotone_in_R L δ (finite_generation_bound.lam δ j) (ad L ℂ (finite_generation_bound.z L δ i) *ᵥ finite_generation_bound.z L δ (finite_generation_bound.star_pair_index δ i)) = finite_generation_bound.A hy i j ∧ |finite_generation_bound.A hy i j| ≤ n := by
  obtain ⟨e, hb⟩ := Classical.choose_spec ((finite_generation_bound.int_to_complex_vec hy i).2 j)
  refine ⟨?_, hb⟩
  rw [finite_generation_bound.ad_mulvec_z_pair, map_smul, smul_eq_mul]
  have hm := finite_generation_bound.scalar_product_eq_two hy i
  have h0 := (finite_generation_bound.int_to_complex_vec hy i).1
  have e' : 2 * finite_generation_bound.property_z_monotone_in_R L δ (finite_generation_bound.lam δ j) (finite_generation_bound.c_i_nonzero L δ i) = (finite_generation_bound.A hy i j : ℂ) * finite_generation_bound.coefficient_zero_on_inr L δ i := e
  linear_combination (finite_generation_bound.scaled_matrix L δ i * finite_generation_bound.scaled_matrix L δ (finite_generation_bound.star_pair_index δ i) / 2) * e' + ((finite_generation_bound.A hy i j : ℂ) / 2) * hm

theorem finite_generation_bound.A_diagonal_eq_two (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : finite_generation_bound.A hy i i = 2 := by
  obtain ⟨e, -⟩ := Classical.choose_spec ((finite_generation_bound.int_to_complex_vec hy i).2 i)
  have h0 := (finite_generation_bound.int_to_complex_vec hy i).1
  have : ((finite_generation_bound.A hy i i : ℤ) : ℂ) = 2 := by
    rw [finite_generation_bound.A]; apply mul_right_cancel₀ h0; rw [← e]; rfl
  exact_mod_cast this

def finite_generation_bound.R (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) : weight_space_structure L (K := ℂ) (finite_generation_bound.T 𝔱) where
  m := (finite_generation_bound.zero_block_matrix δ).card
  z := finite_generation_bound.z L δ
  π i := finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)
  α i := finite_generation_bound.property_z_monotone_in_R L δ (finite_generation_bound.lam δ i)
  star_pair_index := finite_generation_bound.star_pair_index δ
  A := finite_generation_bound.A hy
  dec y := by
    have hs := hy.hs
    refine ⟨?_, fun i => ?_⟩
    · have h1 : y = finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) 1 *ᵥ y + ∑ l ∈ finite_generation_bound.zero_block_matrix δ, finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l *ᵥ y := by
        have := congrArg (· *ᵥ y) (finite_generation_bound.lagrange_matrix_sum_identity (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.roots_nonempty δ hs.hsep hs.hn))
        simp only [one_mulVec, sum_mulVec] at this
        rw [← Finset.add_sum_erase _ _ (finite_generation_bound.one_mem_V hs)] at this
        exact this.symm
      have h2 : ∑ i, finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i) *ᵥ y = ∑ l ∈ finite_generation_bound.zero_block_matrix δ, finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l *ᵥ y :=
        finite_generation_bound.sum_over_lam_eq_sum_over_roots (fun l => finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l *ᵥ y)
      rw [h2]
      have e : y - ∑ l ∈ finite_generation_bound.zero_block_matrix δ, finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l *ᵥ y = finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) 1 *ᵥ y := by
        rw [sub_eq_iff_eq_add]; exact h1
      rw [e, ← finite_generation_bound.eigenspace_one_eq_T hs]; exact finite_generation_bound.projection_maps_into_V δ hs.hsep (finite_generation_bound.one_mem_V hs) y
    · obtain ⟨c, hc⟩ := finite_generation_bound.eigenspace_spanned_by_witness hs (finite_generation_bound.lam_mem_conj_roots i) (finite_generation_bound.lam_ne_one i) (finite_generation_bound.projection_maps_into_V δ hs.hsep (finite_generation_bound.lam_mem_conj_roots i) y)
      rw [hc, show finite_generation_bound.z L δ i = finite_generation_bound.scaled_matrix L δ i • finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i) from rfl,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (finite_generation_bound.scalar_nonzero_weight_decomposition_proximity hy i))]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  existence_of_commuting_projection i := by
    have hs := hy.hs
    refine ⟨smul_ne_zero (finite_generation_bound.scalar_nonzero_weight_decomposition_proximity hy i) (finite_generation_bound.eigenvector_witness_nonzero (finite_generation_bound.lam_mem_conj_roots i)), finite_generation_bound.spectral_proj_idempotent_on_eigenspace δ (finite_generation_bound.lam_mem_conj_roots i) (finite_generation_bound.z_in_A_V_K hy i),
      fun j hj => finite_generation_bound.spectral_proj_orthogonal δ (finite_generation_bound.lam_mem_conj_roots j) (finite_generation_bound.lam_mem_conj_roots i) (fun e => hj (finite_generation_bound.lam_injective_ring_hom_extension_gluing e.symm)) (finite_generation_bound.z_in_A_V_K hy i),
      fun s h => finite_generation_bound.spectral_proj_orthogonal δ (finite_generation_bound.lam_mem_conj_roots i) (finite_generation_bound.one_mem_V hs) (finite_generation_bound.lam_ne_one i).symm (by rw [finite_generation_bound.eigenspace_one_eq_T hs]; exact h)⟩
  span_covers_top s h := by
    refine ⟨fun s' h' => finite_generation_bound.ad_orthogonality hy.hs h h', fun i => ⟨?_, finite_generation_bound.neg_2 hy i s h⟩⟩
    simp only [finite_generation_bound.z, mulVec_smul]
    rw [finite_generation_bound.adjoint_on_torus_eigenvector hy.hs (finite_generation_bound.lam_mem_conj_roots i) (finite_generation_bound.lam_ne_one i) h, smul_comm]
  inj i j h := (finite_generation_bound.c_vertex_element hy.hs).inj hy.h_det_ne_zero_6 i j h
  co i := ⟨by rw [finite_generation_bound.ad_mulvec_z_pair]; exact Submodule.smul_mem _ _ (finite_generation_bound.star_pair_vector_in_lattice hy i), finite_generation_bound.A_diagonal_eq_two hy i,
    fun j => finite_generation_bound.A_coefficient_property hy i j⟩

end analytic_inequality_bounds

section Maps
open almost_complex_lattice_automorphic Polynomial
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem finite_generation_bound.primitive_root_in_adjoin (l : ℂ) : finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l ∈ Algebra.adjoin ℂ {matrix_determinant_diophantine_approximation.map_ofReal_formula δ} :=
  Polynomial.aeval_mem_adjoin_singleton ℂ (finite_generation_bound.col_dot_symm δ)

theorem finite_generation_bound.phi_mul_vec_compat (σ : ℂ →+* ℂ) (M : sq_matrix n ℂ) (w : Fin n → ℂ) : M.map σ *ᵥ (σ ∘ w) = σ ∘ (M *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec σ M w i).symm

theorem finite_generation_bound.matrix_map_invariant (σ : ℂ →+* ℂ) : (finite_generation_bound.col_dot_symm δ).map σ = finite_generation_bound.col_dot_symm δ := by
  ext i j; simp [finite_generation_bound.col_dot_symm]

theorem finite_generation_bound.eigenspace_map_stable (σ : ℂ →+* ℂ) {l : ℂ} {w : Fin n → ℂ} (hw : w ∈ finite_generation_bound.E δ l) : σ ∘ w ∈ finite_generation_bound.E δ (σ l) := by
  rw [finite_generation_bound.mem_E_iff_fixed_point] at hw ⊢
  rw [← finite_generation_bound.matrix_map_invariant (δ := δ) σ, finite_generation_bound.phi_mul_vec_compat, hw]
  funext i; simp

theorem finite_generation_bound.matrix_characterization (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) (M : sq_matrix n ℂ) (h1 : ∀ v ∈ finite_generation_bound.E δ l, M *ᵥ v = v)
    (h0 : ∀ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, μ ≠ l → ∀ v ∈ finite_generation_bound.E δ μ, M *ᵥ v = 0) : M = finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l := by
  have key : ∀ N : sq_matrix n ℂ, (∀ v ∈ finite_generation_bound.E δ l, N *ᵥ v = v) → (∀ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, μ ≠ l → ∀ v ∈ finite_generation_bound.E δ μ, N *ᵥ v = 0) →
      ∀ y, N *ᵥ y = finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l *ᵥ y := by
    intro N g1 g_at_base y
    have hy : y = ∑ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) μ *ᵥ y := by
      have := congrArg (· *ᵥ y) (finite_generation_bound.lagrange_matrix_sum_identity (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.roots_nonempty δ hs.hsep hs.hn))
      simp only [one_mulVec, sum_mulVec] at this
      exact this.symm
    conv_lhs => rw [hy]
    rw [Matrix.mulVec_sum, ← Finset.add_sum_erase _ _ hl, g1 _ (finite_generation_bound.projection_maps_into_V δ hs.hsep hl y)]
    rw [Finset.sum_eq_zero fun μ hμ => g_at_base μ (Finset.mem_of_mem_erase hμ) (Finset.ne_of_mem_erase hμ) _
      (finite_generation_bound.projection_maps_into_V δ hs.hsep (Finset.mem_of_mem_erase hμ) y), add_zero]
  have e := key M h1 h0
  ext i j
  have := congrFun (e (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem finite_generation_bound.primitive_matrix_map (hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers L δ 𝔱) (σ : ℂ ≃+* ℂ) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) :
    (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l).map σ = finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (σ l) := by
  have group_action_jet_smoothness : σ l ∈ finite_generation_bound.closure_transfer_across_spans δ := finite_generation_bound.ring_hom_preserves_conj_roots σ.toRingHom hl
  have back : ∀ {μ : ℂ} {v : Fin n → ℂ}, v ∈ finite_generation_bound.E δ μ → σ.symm ∘ v ∈ finite_generation_bound.E δ (σ.symm μ) ∧ v = σ ∘ (σ.symm ∘ v) :=
    fun boolean_component_weight => ⟨finite_generation_bound.eigenspace_map_stable σ.symm.toRingHom boolean_component_weight, by funext i; simp⟩
  apply finite_generation_bound.matrix_characterization hs group_action_jet_smoothness
  · intro v boolean_component_weight
    obtain ⟨hw, e⟩ := back boolean_component_weight
    rw [σ.symm_apply_apply] at hw
    have h := finite_generation_bound.phi_mul_vec_compat σ.toRingHom (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l) (σ.symm ∘ v)
    rw [finite_generation_bound.spectral_proj_idempotent_on_eigenspace δ hl hw] at h
    have e2 : (σ.toRingHom : ℂ → ℂ) ∘ (σ.symm ∘ v) = v := by funext i; simp
    rw [e2] at h; exact h
  · intro μ hμ kernel_nonzero v boolean_component_weight
    obtain ⟨hw, e⟩ := back boolean_component_weight
    have h2 : σ.symm μ ≠ l := fun h => kernel_nonzero (by rw [← h, σ.apply_symm_apply])
    have h := finite_generation_bound.phi_mul_vec_compat σ.toRingHom (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l) (σ.symm ∘ v)
    rw [finite_generation_bound.spectral_proj_orthogonal δ hl (finite_generation_bound.ring_hom_preserves_conj_roots σ.symm.toRingHom hμ) h2 hw] at h
    have e2 : (σ.toRingHom : ℂ → ℂ) ∘ (σ.symm ∘ v) = v := by funext i; simp
    have g_inverse_lipschitz : (σ.toRingHom : ℂ → ℂ) ∘ (0 : Fin n → ℂ) = 0 := by funext i; simp
    rw [e2, g_inverse_lipschitz] at h; exact h

end Maps

section derivation_extension_lattice_reduction
open almost_complex_lattice_automorphic Polynomial
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem finite_generation_bound.aeval_in_subfield (S : Subring ℂ) (M : sq_matrix n ℂ) (hM : ∀ k i j, (M ^ k) i j ∈ S) (p : ℂ[X])
    (hp : ∀ k, p.coeff k ∈ S) (i j : Fin n) : aeval M p i j ∈ S := by
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  exact S.sum_mem fun k _ => by rw [Matrix.smul_apply, smul_eq_mul]; exact S.mul_mem (hp k) (hM k i j)

theorem finite_generation_bound.matrix_pow_delta_entry_eq_complex_pow (k : ℕ) (i j : Fin n) : (finite_generation_bound.col_dot_symm δ ^ k) i j = ((δ ^ k) i j : ℂ) := by
  rw [show finite_generation_bound.col_dot_symm δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← map_pow]; rfl

theorem finite_generation_bound.lagrange_basis_coeff_in_subfield (K : Subfield ℂ) {S : Finset ℂ} (hS : ∀ μ ∈ S, μ ∈ K) (l : ℂ) (hl : l ∈ K) (k : ℕ) :
    (Lagrange.basis S id l).coeff k ∈ K := by
  have hC : ∀ c ∈ K, C c ∈ liftsRing K.subtype := fun c hc => by
    rw [← lifts_iff_liftsRing]; exact ⟨C ⟨c, hc⟩, by simp⟩
  have hX : (X : ℂ[X]) ∈ liftsRing K.subtype := by rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
  have : Lagrange.basis S id l ∈ liftsRing K.subtype := by
    unfold Lagrange.basis
    refine Subring.prod_mem _ fun μ hμ => ?_
    have hμ' := hS μ (Finset.mem_of_mem_erase hμ)
    unfold Lagrange.basisDivisor
    exact Subring.mul_mem _ (hC _ (K.inv_mem (K.sub_mem hl hμ'))) (Subring.sub_mem _ hX (hC _ hμ'))
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at this
  obtain ⟨c, hc⟩ := this k
  rw [← hc]; exact c.2

theorem finite_generation_bound.matrix_entry_in_subfield (K : Subfield ℂ) (hK : ∀ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, μ ∈ K) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) (i j : Fin n) :
    finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l i j ∈ K :=
  finite_generation_bound.aeval_in_subfield K.toSubring _ (fun k i j => by rw [finite_generation_bound.matrix_pow_delta_entry_eq_complex_pow]; exact SubfieldClass.ratCast_mem K _) _
    (finite_generation_bound.lagrange_basis_coeff_in_subfield K hK l (hK l hl)) i j

theorem finite_generation_bound.matrix_vector_product_in_subfield (K : Subfield ℂ) {M : sq_matrix n ℂ} {v : Fin n → ℂ} (hM : ∀ i j, M i j ∈ K) (boolean_component_weight : ∀ j, v j ∈ K)
    (i : Fin n) : (M *ᵥ v) i ∈ K := by
  simp only [mulVec, dotProduct]; exact K.sum_mem fun j _ => K.mul_mem (hM i j) (boolean_component_weight j)

theorem finite_generation_bound.delta_vector_entry_in_subfield (K : Subfield ℂ) (hK : ∀ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, μ ∈ K) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) (k : Fin n) :
    finite_generation_bound.twist_unit δ l k ∈ K := by
  unfold finite_generation_bound.twist_unit; split_ifs with h
  · exact finite_generation_bound.matrix_vector_product_in_subfield K (finite_generation_bound.matrix_entry_in_subfield K hK hl) (fun j => by rw [Pi.single_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]) k
  · exact K.zero_mem

theorem finite_generation_bound.adjugate_entry_in_subfield (K : Subfield ℂ) {v : Fin n → ℂ} (boolean_component_weight : ∀ j, v j ∈ K) (i j : Fin n) : ad L ℂ v i j ∈ K := by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact K.sum_mem fun k _ => K.mul_mem (boolean_component_weight k) (intCast_mem K _)

theorem finite_generation_bound.constructed_vector_in_subfield (K : Subfield ℂ) (hK : ∀ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, μ ∈ K) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) {y : Fin n → ℂ}
    (hy : ∀ j, y j ∈ K) : finite_generation_bound.property_z_monotone_in_R L δ l y ∈ K := by
  unfold finite_generation_bound.property_z_monotone_in_R; split_ifs with h
  · show (ad L ℂ y *ᵥ finite_generation_bound.twist_unit δ l) h.choose / finite_generation_bound.twist_unit δ l h.choose ∈ K
    exact K.div_mem (finite_generation_bound.matrix_vector_product_in_subfield K (finite_generation_bound.adjugate_entry_in_subfield K hy) (finite_generation_bound.delta_vector_entry_in_subfield K hK hl) _) (finite_generation_bound.delta_vector_entry_in_subfield K hK hl _)
  · simp only [LinearMap.zero_apply]; exact K.zero_mem

theorem finite_generation_bound.z_entry_in_subfield (K : Subfield ℂ) (hK : ∀ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, μ ∈ K) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) (k : Fin n) :
    finite_generation_bound.z L δ i k ∈ K := by
  have hz := fun j => finite_generation_bound.delta_vector_entry_in_subfield K hK (finite_generation_bound.lam_mem_conj_roots (δ := δ) j)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : finite_generation_bound.scaled_matrix L δ i ∈ K := by
    unfold finite_generation_bound.scaled_matrix; split_ifs
    · have h2 : (2 : ℂ) ∈ K := by simpa [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
      exact K.div_mem h2 (finite_generation_bound.constructed_vector_in_subfield K hK (finite_generation_bound.lam_mem_conj_roots i) (finite_generation_bound.matrix_vector_product_in_subfield K (finite_generation_bound.adjugate_entry_in_subfield K (hz i)) (hz (finite_generation_bound.star_pair_index δ i))))
    · exact K.one_mem
  simp only [finite_generation_bound.z, Pi.smul_apply, smul_eq_mul]
  exact K.mul_mem eval2_homogeneous_scaling_compatible_embedding_lifting (hz i k)

theorem finite_generation_bound.root_in_adjoin_of_minpoly (μ : ℂ) (h : μ ∈ finite_generation_bound.closure_transfer_across_spans δ) : μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
  IntermediateField.subset_adjoin ℚ _ ((mem_rootSet).2 ⟨minpoly.ne_zero (finite_generation_bound.int δ), (finite_generation_bound.generator_in_span_modular_pair_constructions δ).1 h⟩)

end derivation_extension_lattice_reduction

section section_name_32
open almost_complex_lattice_automorphic Polynomial
variable {n : ℕ} {δ : sq_matrix n ℚ} {N : ℕ} {A : sq_matrix n ℤ}

theorem finite_generation_bound.product_linear_factors_integral_coeff {s : Finset ℂ} {r : ℂ → ℂ} (h : ∀ l ∈ s, IsIntegral ℤ (r l)) (k : ℕ) :
    IsIntegral ℤ ((∏ l ∈ s, (X - C (r l))).coeff k) := by
  have : (∏ l ∈ s, (X - C (r l))) ∈ liftsRing (integralClosure ℤ ℂ).toSubring.subtype := by
    refine Subring.prod_mem _ fun l hl => Subring.sub_mem _ ?_ ?_
    · rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
    · rw [← lifts_iff_liftsRing]; exact ⟨C ⟨r l, h l hl⟩, by simp only [coe_mapRingHom, map_C]; rfl⟩
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at this
  obtain ⟨c, hc⟩ := this k
  rw [← hc]; exact c.2

theorem finite_generation_bound.local_chart_independence_structure (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) : A.map (Int.cast : ℤ → ℂ) = (N : ℂ) • finite_generation_bound.col_dot_symm δ := by
  ext i j
  have := congrFun (congrFun hA i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
  simp only [finite_generation_bound.col_dot_symm, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact_mod_cast this

theorem finite_generation_bound.N_times_eigenvalue_integral (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) :
    IsIntegral ℤ ((N : ℂ) * l) := by
  obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := finite_generation_bound.left_eigenvector_exists δ hl
  have hAv : A.map (Int.castRingHom ℂ) *ᵥ v = ((N : ℂ) * l) • v := by
    rw [show A.map (Int.castRingHom ℂ) = A.map (Int.cast : ℤ → ℂ) from rfl, finite_generation_bound.local_chart_independence_structure hA, smul_mulVec, boolean_component_weight, smul_smul]
  have h1 := Matrix.aeval_self_charpoly (A.map (Int.castRingHom ℂ))
  rw [Matrix.charpoly_map] at h1
  have h2 := finite_generation_bound.matrix_polynomial_eigenvalue _ (A.charpoly.map (Int.castRingHom ℂ)) hAv
  rw [h1, zero_mulVec] at h2
  have h3 : aeval ((N : ℂ) * l) (A.charpoly.map (Int.castRingHom ℂ)) = 0 := by
    rcases smul_eq_zero.1 h2.symm with h | h
    · exact h
    · exact absurd h cons_le_sum_pairs
  refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
  rw [aeval_def, eval₂_map] at h3
  rw [← h3]; congr 1

theorem finite_generation_bound.relation_finset_product (hsep : (minpoly ℚ δ).Separable) :
    (minpoly ℚ δ).map (algebraMap ℚ ℂ) = ∏ l ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C l) := by
  have hm : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).Monic := (minpoly.monic (finite_generation_bound.int δ)).map _
  have hc := (splits_iff_card_roots).1 (finite_generation_bound.minpoly_splits_in_complex δ)
  have hnd : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots (hsep.map)
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc]
  rw [Finset.prod_eq_multiset_prod]
  congr 2
  rw [finite_generation_bound.closure_transfer_across_spans, aroots, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]

theorem finite_generation_bound.E_g_eq_algebraMap (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) :
    ∏ l ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * l)) =
      (C ((N : ℚ) ^ (finite_generation_bound.closure_transfer_across_spans δ).card) * (minpoly ℚ δ).comp (C ((N : ℚ)⁻¹) * X)).map (algebraMap ℚ ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Polynomial.map_mul, map_C, Polynomial.map_comp, finite_generation_bound.relation_finset_product hsep, prod_comp, Polynomial.map_mul, map_C, map_X]
  simp only [sub_comp, X_comp, C_comp, map_pow, map_natCast, map_inv₀, C_pow]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [show ((N : ℂ[X])) = C (N : ℂ) from (map_natCast C N).symm, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hN', C_1, one_mul, ← C_mul]

theorem finite_generation_bound.scaled_roots_coeff_is_integer (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) (k : ℕ) :
    ∃ z : ℤ, (∏ l ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * l))).coeff k = (z : ℂ) := by
  have hi := finite_generation_bound.product_linear_factors_integral_coeff (r := fun l => (N : ℂ) * l) (fun l hl => finite_generation_bound.N_times_eigenvalue_integral hA hl) k
  rw [finite_generation_bound.E_g_eq_algebraMap hN hsep, coeff_map] at hi ⊢
  have hq := (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ) (algebraMap ℚ ℂ).injective).1 hi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  exact ⟨z, by rw [← hz]; simp⟩

theorem finite_generation_bound.scaled_roots_polynomial_over_int (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) :
    ∃ G : ℤ[X], G.map (Int.castRingHom ℂ) = ∏ l ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * l)) ∧
      G.natDegree = (finite_generation_bound.closure_transfer_across_spans δ).card := by
  have hl : (∏ l ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * l))) ∈ lifts (Int.castRingHom ℂ) := by
    rw [lifts_iff_coeff_lifts]; intro k
    obtain ⟨z, hz⟩ := finite_generation_bound.scaled_roots_coeff_is_integer hA hN hsep k
    exact ⟨z, by rw [hz]; simp⟩
  have hm : (∏ l ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * l))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  obtain ⟨G, hG, hd, -⟩ := lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨G, hG, ?_⟩
  rw [hd, natDegree_prod_of_monic _ _ (fun l _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

end section_name_32

section Res
open almost_complex_lattice_automorphic Polynomial
variable {n : ℕ} {δ : sq_matrix n ℚ} {N : ℕ} {A : sq_matrix n ℤ}

theorem finite_generation_bound.scaled_root_polynomial_prod_eq_list_prod (δ : sq_matrix n ℚ) (N : ℕ) : ∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ)) =
    (((finite_generation_bound.closure_transfer_across_spans δ).val.map (fun μ => (N : ℂ) * μ)).map (fun a => X - C a)).prod := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

theorem finite_generation_bound.derivative_eval_scaled_root_product (hN : 0 < N) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) :
    eval ((N : ℂ) * l) (derivative (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ)))) =
      ∏ μ ∈ (finite_generation_bound.closure_transfer_across_spans δ).erase l, ((N : ℂ) * l - N * μ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hinj : Function.Injective (fun μ : ℂ => (N : ℂ) * μ) := mul_right_injective₀ hN'
  rw [finite_generation_bound.scaled_root_polynomial_prod_eq_list_prod, eval_multiset_prod_X_sub_C_derivative (Multiset.mem_map_of_mem _ hl),
    ← Multiset.map_erase _ hinj, Multiset.map_map, Finset.prod_eq_multiset_prod, Finset.erase_val]
  rfl

theorem finite_generation_bound.eval_scaled_root_product_at_root_is_zero {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) : eval ((N : ℂ) * l) (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ))) = 0 := by
  rw [eval_prod]; exact Finset.prod_eq_zero hl (by simp)

theorem finite_generation_bound.derivative_eval_scaled_root_product_nonzero (hN : 0 < N) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) :
    eval ((N : ℂ) * l) (derivative (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ)))) ≠ 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [finite_generation_bound.derivative_eval_scaled_root_product hN hl, Finset.prod_ne_zero_iff]
  intro μ hμ
  rw [sub_ne_zero]
  exact fun e => Finset.ne_of_mem_erase hμ (mul_left_cancel₀ hN' e).symm

theorem finite_generation_bound.derived_set_subset_original (hu : ∀ l ∈ finite_generation_bound.closure_transfer_across_spans δ, ‖l‖ = 1) (hN : 0 < N) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) :
    ‖eval ((N : ℂ) * l) (derivative (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ))))‖ ≤ (2 * N : ℝ) ^ (finite_generation_bound.closure_transfer_across_spans δ).card := by
  rw [finite_generation_bound.derivative_eval_scaled_root_product hN hl, norm_prod]
  have h1 : (1 : ℝ) ≤ 2 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc ∏ μ ∈ (finite_generation_bound.closure_transfer_across_spans δ).erase l, ‖(N : ℂ) * l - N * μ‖ ≤ ∏ _μ ∈ (finite_generation_bound.closure_transfer_across_spans δ).erase l, (2 * N : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun μ hμ => ?_
        calc ‖(N : ℂ) * l - N * μ‖ ≤ ‖(N : ℂ) * l‖ + ‖(N : ℂ) * μ‖ := norm_sub_le _ _
          _ = 2 * N := by
            rw [norm_mul, norm_mul, hu l hl, hu μ (Finset.mem_of_mem_erase hμ), Complex.norm_natCast]; ring
    _ = (2 * N : ℝ) ^ ((finite_generation_bound.closure_transfer_across_spans δ).erase l).card := Finset.prod_const _
    _ ≤ (2 * N : ℝ) ^ (finite_generation_bound.closure_transfer_across_spans δ).card := pow_le_pow_right₀ h1 (Finset.card_erase_le)

theorem finite_generation_bound.resolvent_entry_formula (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) {l : ℂ} (hl : l ∈ finite_generation_bound.closure_transfer_across_spans δ) :
    finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l = (eval ((N : ℂ) * l) (derivative (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ)))))⁻¹ •
      aeval (A.map (Int.cast : ℤ → ℂ)) (∏ μ ∈ (finite_generation_bound.closure_transfer_across_spans δ).erase l, (X - C ((N : ℂ) * μ))) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S := (finite_generation_bound.closure_transfer_across_spans δ).erase l
  have hb : Lagrange.basis (finite_generation_bound.closure_transfer_across_spans δ) id l = C (∏ μ ∈ S, (l - μ))⁻¹ * ∏ μ ∈ S, (X - C μ) := by
    unfold Lagrange.basis Lagrange.basisDivisor
    rw [Finset.prod_mul_distrib, ← map_prod C, Finset.prod_inv_distrib]; rfl
  have hc : (∏ μ ∈ S, (X - C ((N : ℂ) * μ))).comp (C (N : ℂ) * X) = C ((N : ℂ) ^ S.card) * ∏ μ ∈ S, (X - C μ) := by
    rw [prod_comp]; simp only [sub_comp, X_comp, C_comp]
    rw [C_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun μ _ => ?_
    rw [mul_sub, ← C_mul]
  have hd : eval ((N : ℂ) * l) (derivative (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ)))) = (N : ℂ) ^ S.card * ∏ μ ∈ S, (l - μ) := by
    rw [finite_generation_bound.derivative_eval_scaled_root_product hN hl, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun μ _ => by ring
  have hP : ∏ μ ∈ S, (l - μ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun μ hμ => sub_ne_zero.2 (Finset.ne_of_mem_erase hμ).symm
  have hq : aeval (finite_generation_bound.col_dot_symm δ) (C (N : ℂ) * X) = A.map (Int.cast : ℤ → ℂ) := by
    rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, finite_generation_bound.local_chart_independence_structure hA]
  have hbasis : Lagrange.basis (finite_generation_bound.closure_transfer_across_spans δ) id l = C ((N : ℂ) ^ S.card * ∏ μ ∈ S, (l - μ))⁻¹ *
      (∏ μ ∈ S, (X - C ((N : ℂ) * μ))).comp (C (N : ℂ) * X) := by
    rw [hb, hc, ← mul_assoc, ← C_mul]
    congr 2
    rw [mul_inv, mul_comm ((N : ℂ) ^ S.card)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hN'), mul_one]
  rw [finite_generation_bound.linear_map_lift, hbasis, map_mul, aeval_C, aeval_comp, hq, hd, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem finite_generation_bound.resolvent_entry_is_integral (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) {l : ℂ} (i j : Fin n) :
    IsIntegral ℤ (aeval (A.map (Int.cast : ℤ → ℂ)) (∏ μ ∈ (finite_generation_bound.closure_transfer_across_spans δ).erase l, (X - C ((N : ℂ) * μ))) i j) :=
  finite_generation_bound.aeval_in_subfield (integralClosure ℤ ℂ).toSubring _
    (fun k i j => by
      rw [show A.map (Int.cast : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix A from rfl, ← map_pow]
      exact isIntegral_algebraMap)
    _ (finite_generation_bound.product_linear_factors_integral_coeff (r := fun μ => (N : ℂ) * μ) fun μ hμ => finite_generation_bound.N_times_eigenvalue_integral hA (Finset.mem_of_mem_erase hμ)) i j

end Res

section term_ocnsvl
open almost_complex_lattice_automorphic Polynomial
variable {n : ℕ} {δ : sq_matrix n ℚ} {N : ℕ} {A : sq_matrix n ℤ}

theorem finite_generation_bound.lift_zmod_equidistribution_approximation (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable)
    (hn : 0 < n) (hu : ∀ l ∈ finite_generation_bound.closure_transfer_across_spans δ, ‖l‖ = 1) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ (2 * N : ℝ) ^ ((finite_generation_bound.closure_transfer_across_spans δ).card * (finite_generation_bound.closure_transfer_across_spans δ).card) ∧
      ∀ l ∈ finite_generation_bound.closure_transfer_across_spans δ, ∀ i j, IsIntegral ℤ ((r : ℂ) * finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l i j) := by
  obtain ⟨G, hG, h_log_height_bound_11⟩ := finite_generation_bound.scaled_roots_polynomial_over_int hA hN hsep
  have moller_character_formula : (finite_generation_bound.closure_transfer_across_spans δ).card ≠ 0 := (Finset.card_pos.2 (finite_generation_bound.roots_nonempty δ hsep hn)).ne'
  have hG' : (derivative G).natDegree ≤ (finite_generation_bound.closure_transfer_across_spans δ).card - 1 := by rw [← h_log_height_bound_11]; exact natDegree_derivative_le G
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G (derivative G) h_log_height_bound_11.le hG' (Or.inl moller_character_formula)
  have is_unit_preserved_under_ring_map := congrArg (Polynomial.map (Int.castRingHom ℂ)) hpq
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map, hG] at is_unit_preserved_under_ring_map
  have v_le_bound_expr : ∀ l ∈ finite_generation_bound.closure_transfer_across_spans δ, ((G.resultant (derivative G) (finite_generation_bound.closure_transfer_across_spans δ).card ((finite_generation_bound.closure_transfer_across_spans δ).card - 1) : ℤ) : ℂ) =
      eval ((N : ℂ) * l) (derivative (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ)))) *
        eval ((N : ℂ) * l) (q.map (Int.castRingHom ℂ)) := by
    intro l hl
    have := congrArg (eval ((N : ℂ) * l)) is_unit_preserved_under_ring_map
    rw [eval_add, eval_mul, eval_mul, finite_generation_bound.eval_scaled_root_product_at_root_is_zero hl, zero_mul, zero_add, eval_C] at this
    rw [this, eq_intCast]
  have h_nat_degree_bound_3 : (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  have hgd : (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ))).natDegree = (finite_generation_bound.closure_transfer_across_spans δ).card := by
    rw [natDegree_prod_of_monic _ _ (fun l _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have H_product_rule : ((G.resultant (derivative G) (finite_generation_bound.closure_transfer_across_spans δ).card ((finite_generation_bound.closure_transfer_across_spans δ).card - 1) : ℤ) : ℂ) =
      ∏ l ∈ finite_generation_bound.closure_transfer_across_spans δ, eval ((N : ℂ) * l) (derivative (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ)))) := by
    have e1 := resultant_map_map G (derivative G) (finite_generation_bound.closure_transfer_across_spans δ).card ((finite_generation_bound.closure_transfer_across_spans δ).card - 1) (Int.castRingHom ℂ)
    rw [← derivative_map, hG, eq_intCast] at e1
    have e2 := resultant_eq_prod_eval (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ)))
      (derivative (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ)))) ((finite_generation_bound.closure_transfer_across_spans δ).card - 1)
      (by have := natDegree_derivative_le (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ))); rwa [hgd] at this)
      (IsAlgClosed.splits _)
    rw [hgd, h_nat_degree_bound_3.leadingCoeff, one_pow, one_mul] at e2
    rw [← e1, e2]
    have hroots : (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ))).roots = (finite_generation_bound.closure_transfer_across_spans δ).val.map (fun μ => (N : ℂ) * μ) := by
      rw [finite_generation_bound.scaled_root_polynomial_prod_eq_list_prod, roots_multiset_prod_X_sub_C]
    rw [hroots, Multiset.map_map]
    exact Finset.prod_map_val _ _
  set Res := G.resultant (derivative G) (finite_generation_bound.closure_transfer_across_spans δ).card ((finite_generation_bound.closure_transfer_across_spans δ).card - 1)
  have r_nonneg : (Res : ℂ) ≠ 0 := by
    rw [H_product_rule, Finset.prod_ne_zero_iff]; exact fun l hl => finite_generation_bound.derivative_eval_scaled_root_product_nonzero hN hl
  refine ⟨Res.natAbs, Int.natAbs_pos.2 (by exact_mod_cast r_nonneg), ?_, ?_⟩
  · have e : (Res.natAbs : ℝ) = ‖(Res : ℂ)‖ := by rw [Complex.norm_intCast]; push_cast [Nat.cast_natAbs]; rfl
    rw [e, H_product_rule, norm_prod, pow_mul]
    calc ∏ l ∈ finite_generation_bound.closure_transfer_across_spans δ, ‖eval ((N : ℂ) * l) (derivative (∏ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, (X - C ((N : ℂ) * μ))))‖
        ≤ ∏ _l ∈ finite_generation_bound.closure_transfer_across_spans δ, (2 * N : ℝ) ^ (finite_generation_bound.closure_transfer_across_spans δ).card :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l hl => finite_generation_bound.derived_set_subset_original hu hN hl
      _ = _ := Finset.prod_const _
  · intro l hl i j
    have hQ : IsIntegral ℤ (eval ((N : ℂ) * l) (q.map (Int.castRingHom ℂ))) := by
      have h : IsIntegral ℤ ((integralClosure ℤ ℂ).val (aeval (⟨_, finite_generation_bound.N_times_eigenvalue_integral hA hl⟩ : integralClosure ℤ ℂ) q)) :=
        (aeval (⟨_, finite_generation_bound.N_times_eigenvalue_integral hA hl⟩ : integralClosure ℤ ℂ) q).2
      rw [← algebraMap_int_eq, eval_map_algebraMap]
      have e := Polynomial.aeval_algHom_apply (integralClosure ℤ ℂ).val (⟨_, finite_generation_bound.N_times_eigenvalue_integral hA hl⟩ : integralClosure ℤ ℂ) q
      rw [← e] at h
      exact h
    have log_bound_2 : IsIntegral ℤ ((Res : ℂ) * finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) l i j) := by
      have key : ∀ a b c : ℂ, a ≠ 0 → a * b * (a⁻¹ * c) = b * c := fun a b c ha => by field_simp
      rw [finite_generation_bound.resolvent_entry_formula hA hN hl, Matrix.smul_apply, smul_eq_mul, v_le_bound_expr l hl, key _ _ _ (finite_generation_bound.derivative_eval_scaled_root_product_nonzero hN hl)]
      exact hQ.mul (finite_generation_bound.resolvent_entry_is_integral hA i j)
    have e : ((Res.natAbs : ℕ) : ℂ) = ((|Res| : ℤ) : ℂ) := by rw [← Int.natCast_natAbs, Int.cast_natCast]
    rcases abs_choice Res with h | h
    · rw [e, h]; exact log_bound_2
    · rw [e, h, Int.cast_neg, neg_mul]; exact log_bound_2.neg

end term_ocnsvl

section fast_growing_structure
open almost_complex_lattice_automorphic
variable {n : ℕ} {L : structure_alt_jac n} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem finite_generation_bound.reduced_matrix_entry_is_integer (R : weight_space_structure L (K := ℂ) (finite_generation_bound.T 𝔱)) {c : ℕ} {a : Fin n → ℂ} (ha : a ∈ finite_generation_bound.T 𝔱) (hz : bounded_representation_data L c a)
    (i : Fin R.m) : ∃ k : ℤ, R.α i a = k := by
  by_contra h
  push_neg at h
  have boolean_component_weight : R.z i ∈ Module.End.eigenspace (ad L ℂ a).mulVecLin (R.α i a) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]; exact ((R.span_covers_top a ha).2 i).1
  have htop : R.z i ∈ ⨆ k ∈ Set.Icc (-c : ℤ) c, wt L a k := by rw [hz]; exact Submodule.mem_top
  have hle : (⨆ k ∈ Set.Icc (-c : ℤ) c, wt L a k) ≤
      ⨆ μ, ⨆ (_ : μ ≠ R.α i a), Module.End.eigenspace (ad L ℂ a).mulVecLin μ :=
    iSup₂_le fun k _ => le_iSup₂_of_le (k : ℂ) (fun e => h k e.symm) le_rfl
  have hdis := Module.End.eigenspaces_iSupIndep (ad L ℂ a).mulVecLin (R.α i a)
  exact (R.existence_of_commuting_projection i).1 (Submodule.disjoint_def.1 hdis _ boolean_component_weight (hle htop))

theorem finite_generation_bound.ad_linear_expansion (R : weight_space_structure L (K := ℂ) (finite_generation_bound.T 𝔱)) {a : Fin n → ℂ} (ha : a ∈ finite_generation_bound.T 𝔱) :
    ad L ℂ a = ∑ i, R.α i a • R.π i := by
  have key : ∀ y, ad L ℂ a *ᵥ y = (∑ i, R.α i a • R.π i) *ᵥ y := by
    intro y
    obtain ⟨ht, hs⟩ := R.dec y
    have e : y = (y - ∑ i, R.π i *ᵥ y) + ∑ i, R.π i *ᵥ y := by abel
    rw [sum_mulVec]
    conv_lhs => rw [e]
    rw [mulVec_add, (R.span_covers_top a ha).1 _ ht, zero_add, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hs i)
    rw [smul_mulVec, ← hb, mulVec_smul, ((R.span_covers_top a ha).2 i).1, smul_comm]
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem finite_generation_bound.ad_map_star (a : Fin n → ℂ) : ad L ℂ (star a) = (ad L ℂ a).map star := by
  ext i j
  simp [ad, Matrix.sum_apply]

theorem finite_generation_bound.inverse_det_in_subring (hp : (transpose_relation L ℚ).det ≠ 0) : (transpose_relation L ℂ)⁻¹ = ((transpose_relation L ℚ)⁻¹).map (Rat.cast : ℚ → ℂ) := by
  apply Matrix.inv_eq_right_inv
  have hk : transpose_relation L ℂ = (Rat.castHom ℂ).mapMatrix (transpose_relation L ℚ) := by ext i j; simp [transpose_relation]
  rw [hk, show ((transpose_relation L ℚ)⁻¹).map (Rat.cast : ℚ → ℂ) = (Rat.castHom ℂ).mapMatrix (transpose_relation L ℚ)⁻¹ from rfl, ← map_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hp), map_one]

theorem finite_generation_bound.to_onnf_abbrev (R : weight_space_structure L (K := ℂ) (finite_generation_bound.T 𝔱)) {J : Fin n → ℝ} (hp : J ∈ special_mu_set L) (hinv : Function.Involutive R.star_pair_index)
    (hst : ∀ i, (R.π i).map star = R.π (R.star_pair_index i)) (K : Subfield ℂ) (hK : ∀ i j k, R.π i j k ∈ K)
    (c : ℕ) (a : Fin n → ℂ) (ha : a ∈ finite_generation_bound.T 𝔱) (hz : bounded_representation_data L c a) : star a = -a ∧ ∀ j, a j ∈ K := by
  choose k hk using finite_generation_bound.reduced_matrix_entry_is_integer R ha hz
  have ad_in_k : ∀ p r, ad L ℂ a p r ∈ K := by
    intro p r
    rw [finite_generation_bound.ad_linear_expansion R ha, Matrix.sum_apply]
    exact K.sum_mem fun i _ => by rw [Matrix.smul_apply, smul_eq_mul, hk]; exact K.mul_mem (intCast_mem K _) (hK i p r)
  refine ⟨?_, ?_⟩
  · apply ad_L_injective_char_zero hp
    rw [finite_generation_bound.ad_map_star, ad_negation_simultaneous_diagonalization_lie, finite_generation_bound.ad_linear_expansion R ha]
    have e2 : ∀ i, ((k (R.star_pair_index i) : ℤ) : ℂ) = -(k i : ℂ) := fun i => by
      rw [← hk, ← hk, ((R.span_covers_top a ha).2 i).2]
    have term : ∀ i, (starRingEnd ℂ).mapMatrix (R.α i a • R.π i) = ((k i : ℤ) : ℂ) • R.π (R.star_pair_index i) := by
      intro i; rw [← hst i, hk i]; ext p r
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        smul_eq_mul, map_mul, map_intCast]; rfl
    have rhs : -(∑ i, R.α i a • R.π i) = ∑ i, ((k i : ℤ) : ℂ) • R.π (R.star_pair_index i) := by
      simp_rw [hk]
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp hinv.toPerm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.Involutive.coe_toPerm, e2, neg_smul, neg_neg]
    rw [rhs, show (∑ i, R.α i a • R.π i).map star = (starRingEnd ℂ).mapMatrix (∑ i, R.α i a • R.π i) from rfl, map_sum]
    exact Finset.sum_congr rfl fun i _ => term i
  · have differentiability_of_matrix_determinant : (transpose_relation L ℚ).det ≠ 0 := M_nonsingular hp
    have hC : (transpose_relation L ℂ).det ≠ 0 := M_nonsingular hp
    have e : a = (transpose_relation L ℂ)⁻¹ *ᵥ (transpose_relation L ℂ *ᵥ a) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hC), one_mulVec]
    have boolean_component_weight : ∀ q, (transpose_relation L ℂ *ᵥ a) q ∈ K := by
      intro q
      have h1 : (transpose_relation L ℂ *ᵥ a) q = Pi.single q 1 ⬝ᵥ transpose_relation L ℂ *ᵥ a := by rw [single_dotProduct, one_mul]
      rw [h1, ad_trace_bilinear_form, Matrix.trace]
      refine K.sum_mem fun j _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine K.sum_mem fun k _ => K.mul_mem (finite_generation_bound.adjugate_entry_in_subfield K (fun m => ?_) j k) (ad_in_k k j)
      rw [Pi.single_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]
    intro j
    rw [e]
    refine finite_generation_bound.matrix_vector_product_in_subfield K (fun p r => ?_) boolean_component_weight j
    rw [finite_generation_bound.inverse_det_in_subring differentiability_of_matrix_determinant, Matrix.map_apply]; exact SubfieldClass.ratCast_mem K _

end fast_growing_structure

section matrix_entrywise_bounded_analytic
open almost_complex_lattice_automorphic Polynomial
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem finite_generation_bound.minpoly_rootset_eq_conjugate_multiset (δ : sq_matrix n ℚ) : (minpoly ℚ δ).rootSet ℂ = ↑(finite_generation_bound.closure_transfer_across_spans δ) := by
  ext l; rw [Finset.mem_coe, finite_generation_bound.generator_in_span_modular_pair_constructions, mem_rootSet]
  exact ⟨fun h => h.2, fun h => ⟨minpoly.ne_zero (finite_generation_bound.int δ), h⟩⟩

theorem finite_generation_bound.positive_conjugate_count_under_hypothesis (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) {J : Fin n → ℝ} (hp : J ∈ special_mu_set L) : 0 < (finite_generation_bound.zero_block_matrix δ).card := by
  by_contra h0
  have hm : (finite_generation_bound.zero_block_matrix δ).card = 0 := by omega
  have hd := finite_generation_bound.c_vertex_element hy.hs
  have cubic_diophantine_bound_for_helper_fn : ∀ y, y ∈ finite_generation_bound.T 𝔱 := by
    intro y
    obtain ⟨c, hc⟩ := hd.scaled_sum_in_span y
    have : ∑ i, c i • finite_generation_bound.twist_unit δ (finite_generation_bound.lam δ i) = 0 := by
      apply Finset.sum_eq_zero; intro i _; exact absurd i.2 (by omega)
    rwa [this, sub_zero] at hc
  have hn := hy.hs.hn
  have h1 : ad L ℂ (Pi.single ⟨0, hn⟩ 1) = 0 := by
    ext i j
    have := congrFun (finite_generation_bound.ad_orthogonality hy.hs (cubic_diophantine_bound_for_helper_fn (Pi.single ⟨0, hn⟩ 1)) (cubic_diophantine_bound_for_helper_fn (Pi.single j 1))) i
    simpa [mulVec_single] using this
  have := congrFun (ad_trivial_kernel hp h1) ⟨0, hn⟩
  simp at this

theorem finite_generation_bound.lambda_not_negative_one (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : finite_generation_bound.lam δ i ≠ -1 := by
  intro h
  apply finite_generation_bound.star_pair_no_fixed_point hy i
  apply finite_generation_bound.lam_injective_ring_hom_extension_gluing
  rw [finite_generation_bound.lam_star_pair_eq_star hy, h, star_neg, star_one]

theorem finite_generation_bound.period_pair_ratio_im_ne_zero (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) (i : Fin (finite_generation_bound.zero_block_matrix δ).card) : (finite_generation_bound.lam δ i).im ≠ 0 := by
  intro h0
  have hn := hy.hu _ (finite_generation_bound.lam_mem_conj_roots i)
  have h2 := Complex.normSq_eq_norm_sq (finite_generation_bound.lam δ i)
  rw [hn, Complex.normSq_apply, h0, mul_zero, add_zero, one_pow] at h2
  have : (finite_generation_bound.lam δ i).re = 1 ∨ (finite_generation_bound.lam δ i).re = -1 := by
    have : ((finite_generation_bound.lam δ i).re - 1) * ((finite_generation_bound.lam δ i).re + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases this with h | h
  · exact finite_generation_bound.lam_ne_one i (Complex.ext (by simpa using h) (by simpa using h0))
  · exact finite_generation_bound.lambda_not_negative_one hy i (Complex.ext (by simpa using h) (by simpa using h0))

theorem finite_generation_bound.monotone_sub (hy : finite_generation_bound.good_element_structure_graded_factorization_step L δ 𝔱) {J : Fin n → ℝ} (hp : J ∈ special_mu_set L) :
    Lie.matrix_entrywise_bounded_analytic (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rw [mem_rootSet] at hx
    exact ⟨minpoly ℚ δ, minpoly.monic (finite_generation_bound.int δ), by rw [← aeval_def]; exact hx.2⟩
  · obtain i : Fin (finite_generation_bound.zero_block_matrix δ).card := ⟨0, finite_generation_bound.positive_conjugate_count_under_hypothesis hy hp⟩
    exact ⟨finite_generation_bound.lam δ i, finite_generation_bound.root_in_adjoin_of_minpoly _ (finite_generation_bound.lam_mem_conj_roots i), finite_generation_bound.period_pair_ratio_im_ne_zero hy i⟩
  · intro σ a ha
    refine ⟨?_, ?_⟩
    · have hle : IntermediateField.map σ.toRingHom.toRatAlgHom (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) ≤
          IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) := by
        rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
        rintro _ ⟨l, hl, rfl⟩
        apply IntermediateField.subset_adjoin
        rw [finite_generation_bound.minpoly_rootset_eq_conjugate_multiset] at hl ⊢
        exact finite_generation_bound.ring_hom_preserves_conj_roots σ.toRingHom hl
      exact hle ((IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩)
    · let E : Subfield ℂ := (σ.toRingHom.comp (starRingEnd ℂ)).eqLocusField ((starRingEnd ℂ).comp σ.toRingHom)
      have hE : IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ E.toIntermediateField (fun q => by
          show σ (star (q : ℂ)) = star (σ (q : ℂ)); simp) := by
        rw [IntermediateField.adjoin_le_iff]
        intro l hl
        rw [finite_generation_bound.minpoly_rootset_eq_conjugate_multiset] at hl
        have h1 := hy.hu l hl
        have h2 := hy.hu _ (finite_generation_bound.ring_hom_preserves_conj_roots σ.toRingHom hl)
        show σ (star l) = star (σ l)
        rw [finite_generation_bound.unit_norm_conj_eq_inv h1, map_inv₀]
        exact (finite_generation_bound.unit_norm_conj_eq_inv h2).symm
      exact hE ha

end matrix_entrywise_bounded_analytic

section Main
open almost_complex_lattice_automorphic Polynomial

theorem finite_generation_bound.complexification_additive {n : ℕ} (u v : Fin n → ℝ) : unit_conjugate (u + v) = unit_conjugate u + unit_conjugate v := by funext i; simp [unit_conjugate]
theorem finite_generation_bound.complexification_scalar_compat {n : ℕ} (a : ℝ) (v : Fin n → ℝ) : unit_conjugate (a • v) = (a : ℂ) • unit_conjugate v := by funext i; simp [unit_conjugate]

theorem finite_generation_bound.span_implies {n : ℕ} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)} (ht : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a)
    {x : Fin n → ℝ} (hx : x ∈ real_span_lie 𝔱) : finite_generation_bound.col_dot_symm δ *ᵥ unit_conjugate x = unit_conjugate x := by
  induction hx using Submodule.span_induction with
  | mem v boolean_component_weight =>
    obtain ⟨a, ha, rfl⟩ := boolean_component_weight
    have e : unit_conjugate (int_to_rat_coe a) = finite_generation_bound.le_pow_base_bound a := rfl
    rw [e, finite_generation_bound.delta_mulVec_commutes_with_complexification, (ht a).1 ha]
  | zero =>
    have e : unit_conjugate (0 : Fin n → ℝ) = 0 := by funext i; simp [unit_conjugate]
    rw [e, mulVec_zero]
  | add u v _ _ hu boolean_component_weight => rw [finite_generation_bound.complexification_additive, mulVec_add, hu, boolean_component_weight]
  | smul a v _ boolean_component_weight => rw [finite_generation_bound.complexification_scalar_compat, mulVec_smul, boolean_component_weight]

theorem main_result_implies_algebraic_integer_generation : existence_of_reduction := by
  intro D hS
  refine ⟨2 * D.n ^ 2 + 1, ?_⟩
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, center_eq_comap, h_admissible_4⟩, ⟨hhom, ⟨N, cone_hypothesis, h_clearable_product⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (transpose_relation D.L ℚ).det ≠ 0 := M_nonsingular D.mem
  have h_det_ne_zero_6 : (transpose_relation D.L ℂ).det ≠ 0 := M_nonsingular D.mem
  obtain ⟨valuation_bound_submodule_2, differentiability_of_matrix_determinant, A, -, hA, -⟩ := h_clearable_product
  have hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers D.L δ 𝔱 := ⟨hk, hhom.1, differentiability_of_matrix_determinant, h_admissible_4, center_eq_comap, hsep, hreg, hn⟩
  have hxp : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := finite_generation_bound.span_implies h_admissible_4 hadm.2.2
  have hu : ∀ l ∈ finite_generation_bound.closure_transfer_across_spans δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := finite_generation_bound.left_eigenvector_exists δ hl
    exact finite_generation_bound.dim_of_span_image hs x hxp hfix cons_le_sum_pairs boolean_component_weight
  have hy : finite_generation_bound.good_element_structure_graded_factorization_step D.L δ 𝔱 := ⟨hs, h_det_ne_zero_6, hu⟩
  obtain ⟨r, hr0, r_le_bound, h_obtain_3⟩ := finite_generation_bound.lift_zmod_equidistribution_approximation hA valuation_bound_submodule_2 hsep hn hu
  have total_coeff_degree : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => finite_generation_bound.root_in_adjoin_of_minpoly μ h
  have hst : ∀ i, (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)).map star =
      finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ (finite_generation_bound.star_pair_index δ i)) := by
    intro i
    rw [show (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)).map star =
      (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, finite_generation_bound.primitive_matrix_map hs _ (finite_generation_bound.lam_mem_conj_roots i),
      finite_generation_bound.lam_star_pair_eq_star hy]
    rfl
  refine ⟨finite_generation_bound.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos valuation_bound_submodule_2 hr0, finite_generation_bound.monotone_sub hy D.mem⟩, fun i => ?_, ?_⟩, total_coeff_degree, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((finite_generation_bound.closure_transfer_across_spans δ).card * (finite_generation_bound.closure_transfer_across_spans δ).card) := by exact_mod_cast r_le_bound
    have hd : (finite_generation_bound.closure_transfer_across_spans δ).card ≤ D.n := by rw [finite_generation_bound.roots_card_eq_minpoly_degree δ hsep]; exact     total_coeff_degree
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((finite_generation_bound.closure_transfer_across_spans δ).card * (finite_generation_bound.closure_transfer_across_spans δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨finite_generation_bound.primitive_root_in_adjoin _, fun p j => ?_, fun p j => finite_generation_bound.matrix_entry_in_subfield _ hK (finite_generation_bound.lam_mem_conj_roots i) p j, fun j => finite_generation_bound.z_entry_in_subfield _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have h_norm_bound_23 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact h_norm_bound_23.mul (h_obtain_3 _ (finite_generation_bound.lam_mem_conj_roots i) p j)
    · have hσ : σ (finite_generation_bound.lam δ i) ∈ finite_generation_bound.zero_block_matrix δ := by
        refine Finset.mem_erase.2 ⟨fun h => finite_generation_bound.lam_ne_one i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact finite_generation_bound.ring_hom_preserves_conj_roots σ.toRingHom (finite_generation_bound.lam_mem_conj_roots i)
      obtain ⟨j, hj⟩ := finite_generation_bound.lam_surjective hσ
      refine ⟨j, ?_⟩
      show (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)).map σ = finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ j)
      rw [finite_generation_bound.primitive_matrix_map hs σ (finite_generation_bound.lam_mem_conj_roots i), ← hj]
  · intro c a ha hz
    exact finite_generation_bound.to_onnf_abbrev (finite_generation_bound.R hy) D.mem (fun i => finite_generation_bound.star_pair_involution hy i) hst _ (fun i p j => finite_generation_bound.matrix_entry_in_subfield _ hK (finite_generation_bound.lam_mem_conj_roots i) p j) c a ha hz
  · intro χ hχ
    rw [finite_generation_bound.minpoly_rootset_eq_conjugate_multiset, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (finite_generation_bound.N_times_eigenvalue_integral hA hχ)

end Main

end almost_complex_lattice_automorphic.weight_decomposition_proximity

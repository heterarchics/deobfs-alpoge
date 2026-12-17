import Mathlib
import Proofs.galois_subgroup_conditions

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix LieModule LieAlgebra almost_complex_lattice_automorphic.L
open weight_decomposition_proximity (theta_function_properties_trace_identities_and_valuation_bounds weight_space_structure)
open lie_adjugation_intertwining (is_symplectic_form top_divides_y0)
open LieAlgebra.IsKilling

section section_name_28
variable {n : ℕ} (L : structure_alt_jac n)

def complex_vector_space_valuation_integrality_spectral (_L : structure_alt_jac n) : Type := Fin n → ℂ
instance complex_vector_space_valuation_integrality_spectral.lie_module_add_comm_group : AddCommGroup (complex_vector_space_valuation_integrality_spectral L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance complex_vector_space_valuation_integrality_spectral.ring_hom_agreement_mod_J : Module ℂ (complex_vector_space_valuation_integrality_spectral L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance complex_vector_space_valuation_integrality_spectral.finite_dimensional_join : FiniteDimensional ℂ (complex_vector_space_valuation_integrality_spectral L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))
def complex_vector_space_valuation_integrality_spectral.v : complex_vector_space_valuation_integrality_spectral L ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
instance complex_vector_space_valuation_integrality_spectral.left_right_mul : LieRing (complex_vector_space_valuation_integrality_spectral L) :=
  { complex_vector_space_valuation_integrality_spectral.lie_module_add_comm_group L with
    bracket := fun x y => (complex_vector_space_valuation_integrality_spectral.v L).symm (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x) *ᵥ complex_vector_space_valuation_integrality_spectral.v L y)
    add_lie := fun x y z => by
      apply (complex_vector_space_valuation_integrality_spectral.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, ad_additive_adjoint_structure_constants, add_mulVec]
    lie_add := fun x y z => by
      apply (complex_vector_space_valuation_integrality_spectral.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, mulVec_add]
    lie_self := fun x => by
      apply (complex_vector_space_valuation_integrality_spectral.v L).injective
      simp only [map_zero, ad_self_zero]
    leibniz_lie := fun x y z => by
      apply (complex_vector_space_valuation_integrality_spectral.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact twisted_discriminant (L := L) _ _ _ }
instance complex_vector_space_valuation_integrality_spectral.la : LieAlgebra ℂ (complex_vector_space_valuation_integrality_spectral L) :=
  { complex_vector_space_valuation_integrality_spectral.ring_hom_agreement_mod_J L with
    lie_smul := fun c x y => by
      apply (complex_vector_space_valuation_integrality_spectral.v L).injective
      show complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x) *ᵥ complex_vector_space_valuation_integrality_spectral.v L (c • y))) =
        complex_vector_space_valuation_integrality_spectral.v L (c • (complex_vector_space_valuation_integrality_spectral.v L).symm (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x) *ᵥ complex_vector_space_valuation_integrality_spectral.v L y))
      simp only [map_smul, LinearEquiv.apply_symm_apply, mulVec_smul] }

theorem complex_vector_space_valuation_integrality_spectral.commutator_x (x y : complex_vector_space_valuation_integrality_spectral L) : complex_vector_space_valuation_integrality_spectral.v L ⁅x, y⁆ = ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x) *ᵥ complex_vector_space_valuation_integrality_spectral.v L y :=
  LinearEquiv.apply_symm_apply _ _

variable {L}
def eigenvector_lie_subalgebra (e : sq_matrix n ℂ) (he : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a) : LieSubalgebra ℂ (complex_vector_space_valuation_integrality_spectral L) where
  carrier := {x | e *ᵥ complex_vector_space_valuation_integrality_spectral.v L x = complex_vector_space_valuation_integrality_spectral.v L x}
  add_mem' := fun {a b} ha hb => by
    show e *ᵥ complex_vector_space_valuation_integrality_spectral.v L (a + b) = complex_vector_space_valuation_integrality_spectral.v L (a + b)
    rw [map_add, mulVec_add, ha, hb]
  zero_mem' := by
    show e *ᵥ complex_vector_space_valuation_integrality_spectral.v L 0 = complex_vector_space_valuation_integrality_spectral.v L 0
    rw [map_zero, mulVec_zero]
  smul_mem' := fun c x hx => by
    show e *ᵥ complex_vector_space_valuation_integrality_spectral.v L (c • x) = complex_vector_space_valuation_integrality_spectral.v L (c • x)
    rw [map_smul, mulVec_smul, hx]
  lie_mem' := fun {a b} ha hb => by
    show e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ⁅a, b⁆ = complex_vector_space_valuation_integrality_spectral.v L ⁅a, b⁆
    rw [complex_vector_space_valuation_integrality_spectral.commutator_x, mulVec_mulVec, ← he _ ha, ← mulVec_mulVec, hb]

theorem eigenvector_lie_subalgebra.lift_zero_mem {e : sq_matrix n ℂ} (he : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a) (x : complex_vector_space_valuation_integrality_spectral L) :
    x ∈ eigenvector_lie_subalgebra e he ↔ e *ᵥ complex_vector_space_valuation_integrality_spectral.v L x = complex_vector_space_valuation_integrality_spectral.v L x := Iff.rfl

theorem problem_valid.idempotent_matrix_fixes_range_vector {e : sq_matrix n ℂ} (h2 : e * e = e) {x : Fin n → ℂ} (hx : x ∈ LinearMap.range e.mulVecLin) :
    e *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := hx
  simp only [Matrix.mulVecLin_apply, mulVec_mulVec, h2]

theorem problem_valid.fixed_vector_in_range_of_idempotent {e : sq_matrix n ℂ} {x : Fin n → ℂ} (hx : e *ᵥ x = x) : x ∈ LinearMap.range e.mulVecLin :=
  ⟨x, hx⟩

theorem eigenvector_lie_subalgebra.invariant_submodule_trivial {e : sq_matrix n ℂ} (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) : LieAlgebra.IsSimple ℂ (eigenvector_lie_subalgebra e hs.2.2.1) := by
  obtain ⟨h1, -, h3, ⟨a, ha⟩, h5⟩ := hs
  refine ⟨fun I => ?_, ?_⟩
  · let V : Submodule ℂ (Fin n → ℂ) := (I : Submodule ℂ (eigenvector_lie_subalgebra e h3)).map ((complex_vector_space_valuation_integrality_spectral.v L).toLinearMap ∘ₗ (eigenvector_lie_subalgebra e h3).toSubmodule.subtype)
    have hV : V ≤ LinearMap.range e.mulVecLin := by
      rintro _ ⟨x, -, rfl⟩
      exact problem_valid.fixed_vector_in_range_of_idempotent x.2
    have hinv : ∀ b, ∀ y ∈ V, ad L ℂ (e *ᵥ b) *ᵥ y ∈ V := by
      rintro b _ ⟨x, hx, rfl⟩
      have hb : (complex_vector_space_valuation_integrality_spectral.v L).symm (e *ᵥ b) ∈ eigenvector_lie_subalgebra e h3 := by
        show e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm (e *ᵥ b)) = complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm (e *ᵥ b))
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      refine ⟨⁅(⟨_, hb⟩ : eigenvector_lie_subalgebra e h3), x⁆, I.lie_mem hx, ?_⟩
      show complex_vector_space_valuation_integrality_spectral.v L ⁅(complex_vector_space_valuation_integrality_spectral.v L).symm (e *ᵥ b), (x : complex_vector_space_valuation_integrality_spectral L)⁆ = _
      rw [complex_vector_space_valuation_integrality_spectral.commutator_x, LinearEquiv.apply_symm_apply]
      rfl
    rcases h5 V hV hinv with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have : complex_vector_space_valuation_integrality_spectral.v L x.1 ∈ V := ⟨x, hx, rfl⟩
      rw [h, Submodule.mem_bot] at this
      rw [LieSubmodule.mem_bot]
      exact Subtype.ext ((complex_vector_space_valuation_integrality_spectral.v L).injective (by simpa using this))
    · right
      rw [eq_top_iff]
      intro x _
      have : complex_vector_space_valuation_integrality_spectral.v L x.1 ∈ V := by rw [h]; exact problem_valid.fixed_vector_in_range_of_idempotent x.2
      obtain ⟨y, hy, hxy⟩ := this
      have : y = x := Subtype.ext ((complex_vector_space_valuation_integrality_spectral.v L).injective hxy)
      exact this ▸ hy
  · intro hab
    apply ha
    have key : ∀ u : Fin n → ℂ, ad L ℂ (e *ᵥ a) *ᵥ (e *ᵥ u) = 0 := by
      intro u
      have hx : (complex_vector_space_valuation_integrality_spectral.v L).symm (e *ᵥ a) ∈ eigenvector_lie_subalgebra e h3 := by
        show e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm (e *ᵥ a)) = _
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      have hy : (complex_vector_space_valuation_integrality_spectral.v L).symm (e *ᵥ u) ∈ eigenvector_lie_subalgebra e h3 := by
        show e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm (e *ᵥ u)) = _
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      have := congrArg (fun z : eigenvector_lie_subalgebra e h3 => complex_vector_space_valuation_integrality_spectral.v L z.1) (hab.trivial ⟨_, hx⟩ ⟨_, hy⟩)
      simp only [LieSubalgebra.coe_bracket, complex_vector_space_valuation_integrality_spectral.commutator_x, LinearEquiv.apply_symm_apply] at this
      simpa using this
    refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, key u, zero_mulVec]

theorem problem_valid.at_5 {A : sq_matrix n ℂ} (hA : (minpoly ℂ A).Separable) {x : Fin n → ℂ} (h : A *ᵥ (A *ᵥ x) = 0) :
    A *ᵥ x = 0 := by
  have hf : Module.End.IsSemisimple (Matrix.toLin' A) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hA.squarefree
    have := minpoly.aeval ℂ (Matrix.toLin' A)
    rwa [Matrix.minpoly_toLin'] at this
  have hx : x ∈ Module.End.genEigenspace (Matrix.toLin' A) 0 ((2 : ℕ) : ℕ∞) := by
    rw [Module.End.mem_genEigenspace_nat]
    simpa [pow_two, Matrix.toLin'_apply] using h
  rw [hf.isFinitelySemisimple.genEigenspace_eq_eigenspace 0 (by exact_mod_cast (two_pos : 0 < 2)), Module.End.mem_eigenspace_iff] at hx
  simpa [Matrix.toLin'_apply] using hx

end section_name_28

section section_name_67
variable {n : ℕ} {L : structure_alt_jac n} {e : sq_matrix n ℂ} {𝔰 : is_symplectic_form n ℂ}

abbrev eigenspace_lie_subalgebra_valuation_integrality_spectral (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) : LieSubalgebra ℂ (complex_vector_space_valuation_integrality_spectral L) := eigenvector_lie_subalgebra e hs.2.2.1

theorem problem_valid.e_fixes_cartan_element (hc : finite_type_cartan_matrix L e 𝔰) {b : Fin n → ℂ} (hb : b ∈ 𝔰) : e *ᵥ b = b := ((hc.1 b).1 hb).1

def abelian_lie_subalgebra_from_idempotent (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) : LieSubalgebra ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) where
  carrier := {x | complex_vector_space_valuation_integrality_spectral.v L x.1 ∈ 𝔰}
  add_mem' := fun {a b} ha hb => by
    change complex_vector_space_valuation_integrality_spectral.v L (a.1 + b.1) ∈ 𝔰
    rw [map_add]; exact 𝔰.add_mem ha hb
  zero_mem' := by
    change complex_vector_space_valuation_integrality_spectral.v L (0 : complex_vector_space_valuation_integrality_spectral L) ∈ 𝔰
    rw [map_zero]; exact 𝔰.zero_mem
  smul_mem' := fun c x hx => by
    change complex_vector_space_valuation_integrality_spectral.v L (c • x.1) ∈ 𝔰
    rw [map_smul]; exact 𝔰.smul_mem c hx
  lie_mem' := fun {a b} ha hb => by
    change complex_vector_space_valuation_integrality_spectral.v L ⁅a.1, b.1⁆ ∈ 𝔰
    rw [complex_vector_space_valuation_integrality_spectral.commutator_x, ((hc.1 _).1 hb).2 _ ha]; exact 𝔰.zero_mem

theorem abelian_lie_subalgebra_from_idempotent.lift_zero_mem (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) (x : eigenspace_lie_subalgebra_valuation_integrality_spectral hs) : x ∈ abelian_lie_subalgebra_from_idempotent hs hc ↔ complex_vector_space_valuation_integrality_spectral.v L x.1 ∈ 𝔰 := Iff.rfl

instance abelian_lie_subalgebra_from_idempotent.ad_orthogonality (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) : IsLieAbelian (abelian_lie_subalgebra_from_idempotent hs hc) :=
  ⟨fun a b => by
    apply Subtype.ext; apply Subtype.ext
    change ⁅a.1.1, b.1.1⁆ = (0 : complex_vector_space_valuation_integrality_spectral L)
    apply (complex_vector_space_valuation_integrality_spectral.v L).injective
    rw [complex_vector_space_valuation_integrality_spectral.commutator_x, ((hc.1 _).1 (show complex_vector_space_valuation_integrality_spectral.v L b.1.1 ∈ 𝔰 from b.2)).2 _ (show complex_vector_space_valuation_integrality_spectral.v L a.1.1 ∈ 𝔰 from a.2), map_zero]⟩

theorem abelian_lie_subalgebra_from_idempotent.torus_is_cartan_subalgebra (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) : (abelian_lie_subalgebra_from_idempotent hs hc).IsCartanSubalgebra := by
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  change complex_vector_space_valuation_integrality_spectral.v L x.1 ∈ 𝔰
  have hxf : e *ᵥ complex_vector_space_valuation_integrality_spectral.v L x.1 = complex_vector_space_valuation_integrality_spectral.v L x.1 := x.2
  refine (hc.1 _).2 ⟨hxf, fun s hs' => ?_⟩
  have approximation_bound_transfer : e *ᵥ s = s := problem_valid.e_fixes_cartan_element hc hs'
  let y : eigenspace_lie_subalgebra_valuation_integrality_spectral hs := ⟨(complex_vector_space_valuation_integrality_spectral.v L).symm s, by
    change e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm s) = complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm s)
    rw [LinearEquiv.apply_symm_apply]; exact approximation_bound_transfer⟩
  have hy : y ∈ abelian_lie_subalgebra_from_idempotent hs hc := by
    change complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm s) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hs'
  have h1 : ad L ℂ s *ᵥ complex_vector_space_valuation_integrality_spectral.v L x.1 ∈ 𝔰 := by
    have := hx y hy
    change complex_vector_space_valuation_integrality_spectral.v L ⁅x.1, (complex_vector_space_valuation_integrality_spectral.v L).symm s⁆ ∈ 𝔰 at this
    rw [complex_vector_space_valuation_integrality_spectral.commutator_x, LinearEquiv.apply_symm_apply, ad_antisymmetric_simultaneous_diagonalization_lie] at this
    simpa using 𝔰.neg_mem this
  have hA : ∀ v, (ad L ℂ s * e) *ᵥ v = ad L ℂ s *ᵥ (e *ᵥ v) := fun v => (mulVec_mulVec _ _ _).symm
  have h2 : (ad L ℂ s * e) *ᵥ ((ad L ℂ s * e) *ᵥ complex_vector_space_valuation_integrality_spectral.v L x.1) = 0 := by
    rw [hA, hA, hxf, problem_valid.e_fixes_cartan_element hc h1, ((hc.1 _).1 h1).2 s hs']
  have h3 := problem_valid.at_5 (hc.2 s hs') h2
  rwa [hA, hxf] at h3

theorem problem_valid.span_covers_top (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) (h : abelian_lie_subalgebra_from_idempotent hs hc) (z : ℂ) (W : eigenspace_lie_subalgebra_valuation_integrality_spectral hs) (hW : W ≠ 0)
    (hz : ⁅(h : eigenspace_lie_subalgebra_valuation_integrality_spectral hs), W⁆ = z • W) : ∃ χ : Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs), χ h = z := by
  haveI := eigenvector_lie_subalgebra.invariant_submodule_trivial hs
  haveI := abelian_lie_subalgebra_from_idempotent.torus_is_cartan_subalgebra hs hc
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have hmem : W ∈ genWeightSpaceOf (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) z h := by
    rw [mem_genWeightSpaceOf]
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply,
      LieSubalgebra.coe_bracket_of_module, hz, sub_self]
  have htop : (⊤ : LieSubmodule ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) ≤
      ⨆ μ, ⨆ (_ : μ ≠ z), genWeightSpaceOf (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) μ h := by
    rw [← iSup_genWeightSpace_eq_top']
    exact iSup_le fun χ => le_trans (genWeightSpace_le_genWeightSpaceOf (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) h χ)
      (le_iSup₂_of_le (χ h) (kernel_nonzero χ) le_rfl)
  have hd := iSupIndep_genWeightSpaceOf (R := ℂ) (L := abelian_lie_subalgebra_from_idempotent hs hc) (M := eigenspace_lie_subalgebra_valuation_integrality_spectral hs) h z
  have h0 : W ∈ (⊥ : LieSubmodule ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) :=
    hd.le_bot ((LieSubmodule.mem_inf _ _ _).2 ⟨hmem, htop (LieSubmodule.mem_top W)⟩)
  exact hW ((LieSubmodule.mem_bot W).1 h0)

theorem problem_valid.coroot_maps_into_root_space (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) [LieAlgebra.IsSimple ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)] [(abelian_lie_subalgebra_from_idempotent hs hc).IsCartanSubalgebra]
    (α : Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) :
    complex_vector_space_valuation_integrality_spectral.v L ((coroot α : abelian_lie_subalgebra_from_idempotent hs hc) : eigenspace_lie_subalgebra_valuation_integrality_spectral hs).1 ∈ e_is_idempotent L e 𝔰 := by
  refine ⟨(coroot α).2, fun z hz => ?_⟩
  have hcf : e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((coroot α : abelian_lie_subalgebra_from_idempotent hs hc) : eigenspace_lie_subalgebra_valuation_integrality_spectral hs).1 = complex_vector_space_valuation_integrality_spectral.v L ((coroot α : abelian_lie_subalgebra_from_idempotent hs hc) : eigenspace_lie_subalgebra_valuation_integrality_spectral hs).1 :=
    ((coroot α : abelian_lie_subalgebra_from_idempotent hs hc) : eigenspace_lie_subalgebra_valuation_integrality_spectral hs).2
  set c := complex_vector_space_valuation_integrality_spectral.v L ((coroot α : abelian_lie_subalgebra_from_idempotent hs hc) : eigenspace_lie_subalgebra_valuation_integrality_spectral hs).1 with h_c_def_4
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have hw1 : (ad L ℂ c * e) *ᵥ w = z • w := by simpa [Matrix.toLin'_apply] using hw.apply_eq_smul
  by_cases norm_nonneg_z : z = 0
  · exact ⟨0, by simp [norm_nonneg_z]⟩
  have hwe : e *ᵥ w = w := by
    have hww : w = z⁻¹ • ((ad L ℂ c * e) *ᵥ w) := by rw [hw1, smul_smul, inv_mul_cancel₀ norm_nonneg_z, one_smul]
    rw [hww, mulVec_smul, mulVec_mulVec, ← mul_assoc, ← hs.2.2.1 c hcf, mul_assoc, hs.1]
  let W : eigenspace_lie_subalgebra_valuation_integrality_spectral hs := ⟨(complex_vector_space_valuation_integrality_spectral.v L).symm w, by
    change e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm w) = complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm w)
    rw [LinearEquiv.apply_symm_apply]; exact hwe⟩
  have hW : W ≠ 0 := by
    intro h0
    apply hw.2
    have := congrArg (fun x : eigenspace_lie_subalgebra_valuation_integrality_spectral hs => complex_vector_space_valuation_integrality_spectral.v L x.1) h0
    simpa [W] using this
  have hb : ⁅((coroot α : abelian_lie_subalgebra_from_idempotent hs hc) : eigenspace_lie_subalgebra_valuation_integrality_spectral hs), W⁆ = z • W := by
    apply Subtype.ext
    apply (complex_vector_space_valuation_integrality_spectral.v L).injective
    change complex_vector_space_valuation_integrality_spectral.v L ⁅((coroot α : abelian_lie_subalgebra_from_idempotent hs hc) : eigenspace_lie_subalgebra_valuation_integrality_spectral hs).1, (complex_vector_space_valuation_integrality_spectral.v L).symm w⁆ = complex_vector_space_valuation_integrality_spectral.v L (z • (complex_vector_space_valuation_integrality_spectral.v L).symm w)
    rw [complex_vector_space_valuation_integrality_spectral.commutator_x, map_smul, LinearEquiv.apply_symm_apply, ← h_c_def_4, ← hw1, ← mulVec_mulVec, hwe]
  obtain ⟨χ, hχ⟩ := problem_valid.span_covers_top hs hc (coroot α) z W hW hb
  refine ⟨(chainLength α χ - 2 * chainTopCoeff α χ : ℤ), ?_⟩
  rw [← hχ, apply_coroot_eq_cast']
  push_cast; rfl

theorem problem_valid.matrix_image (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) : 𝔰 ≤ Submodule.span ℂ (e_is_idempotent L e 𝔰) := by
  haveI := eigenvector_lie_subalgebra.invariant_submodule_trivial hs
  haveI := abelian_lie_subalgebra_from_idempotent.torus_is_cartan_subalgebra hs hc
  intro t ht
  have htf : e *ᵥ t = t := problem_valid.e_fixes_cartan_element hc ht
  let t' : abelian_lie_subalgebra_from_idempotent hs hc := ⟨⟨(complex_vector_space_valuation_integrality_spectral.v L).symm t, by
    change e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm t) = complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm t)
    rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
    change complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm t) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact ht⟩
  have h1 : t' ∈ Submodule.span ℂ (Set.range (rootSystem (abelian_lie_subalgebra_from_idempotent hs hc)).coroot) := by
    rw [RootPairing.IsRootSystem.span_coroot_eq_top]; exact Submodule.mem_top
  let f : abelian_lie_subalgebra_from_idempotent hs hc →ₗ[ℂ] Fin n → ℂ :=
    (complex_vector_space_valuation_integrality_spectral.v L).toLinearMap ∘ₗ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs).toSubmodule.subtype ∘ₗ (abelian_lie_subalgebra_from_idempotent hs hc).toSubmodule.subtype
  have h2 := Submodule.apply_mem_span_image_of_mem_span f h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
  exact problem_valid.coroot_maps_into_root_space hs hc α.1

end section_name_67

section section_name_35
variable {n : ℕ} {L : structure_alt_jac n} {e : sq_matrix n ℂ} {𝔰 : is_symplectic_form n ℂ}

def is_group_element_condition (L : structure_alt_jac n) (e g : sq_matrix n ℂ) : Prop := IsUnit g ∧ g * e = e * g ∧
  ∀ a b : Fin n → ℂ, e *ᵥ a = a → e *ᵥ b = b → g *ᵥ (ad L ℂ a *ᵥ b) = ad L ℂ (g *ᵥ a) *ᵥ (g *ᵥ b)

theorem is_group_element_condition.group_element_implies_is_group_element {g : sq_matrix n ℂ} (hg : good_element_condition_valuation_integrality_spectral_2 L e g) : is_group_element_condition L e g := by
  refine ⟨hg.1, hg.2.1, fun a b ha hb => ?_⟩
  have := congrArg (· *ᵥ b) (hg.2.2 a)
  simp only [← mulVec_mulVec] at this
  rwa [ha, hb] at this

theorem is_group_element_condition.one_2 : is_group_element_condition L e 1 := ⟨isUnit_one, by rw [one_mul, mul_one], fun a b _ _ => by simp only [one_mulVec]⟩

theorem is_group_element_condition.mul {g g' : sq_matrix n ℂ} (h : is_group_element_condition L e g) (h' : is_group_element_condition L e g') : is_group_element_condition L e (g * g') := by
  refine ⟨h.1.mul h'.1, by rw [mul_assoc, h'.2.1, ← mul_assoc, h.2.1, mul_assoc], fun a b ha hb => ?_⟩
  have ha' : e *ᵥ (g' *ᵥ a) = g' *ᵥ a := by rw [mulVec_mulVec, ← h'.2.1, ← mulVec_mulVec, ha]
  have hb' : e *ᵥ (g' *ᵥ b) = g' *ᵥ b := by rw [mulVec_mulVec, ← h'.2.1, ← mulVec_mulVec, hb]
  calc (g * g') *ᵥ (ad L ℂ a *ᵥ b) = g *ᵥ (g' *ᵥ (ad L ℂ a *ᵥ b)) := (mulVec_mulVec _ _ _).symm
    _ = g *ᵥ (ad L ℂ (g' *ᵥ a) *ᵥ (g' *ᵥ b)) := by rw [h'.2.2 a b ha hb]
    _ = ad L ℂ (g *ᵥ (g' *ᵥ a)) *ᵥ (g *ᵥ (g' *ᵥ b)) := h.2.2 _ _ ha' hb'
    _ = ad L ℂ ((g * g') *ᵥ a) *ᵥ ((g * g') *ᵥ b) := by
      rw [← mulVec_mulVec (M := g) (N := g') a, ← mulVec_mulVec (M := g) (N := g') b]

theorem is_group_element_condition.unitary_of_mem {g : sq_matrix n ℂ} (hg : g ∈ admissible_automorphism L e) : is_group_element_condition L e g := by
  induction hg using Submonoid.closure_induction with
  | mem x hx => exact is_group_element_condition.group_element_implies_is_group_element hx.1
  | one => exact is_group_element_condition.one_2
  | mul x y _ _ hx hy => exact hx.mul hy

theorem is_group_element_condition.action_preserves_membership {g : sq_matrix n ℂ} (h : is_group_element_condition L e g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ * e = e * g⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det g).1 h.1
  have h1 : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have h2 : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  refine ⟨h1, h2, ?_⟩
  calc g⁻¹ * e = g⁻¹ * e * (g * g⁻¹) := by rw [h1, mul_one]
    _ = g⁻¹ * (g * e) * g⁻¹ := by rw [h.2.1]; simp only [mul_assoc]
    _ = e * g⁻¹ := by rw [← mul_assoc g⁻¹ g e, h2, one_mul]

theorem problem_valid.mem_open_map_mul {g : sq_matrix n ℂ} (hp : is_group_element_condition L e g) {a b : Fin n → ℂ} (ha : e *ᵥ a = a) (hb : e *ᵥ b = b) :
    ad L ℂ a *ᵥ (g⁻¹ *ᵥ b) = g⁻¹ *ᵥ (ad L ℂ (g *ᵥ a) *ᵥ b) := by
  obtain ⟨h1, h2, h3⟩ := hp.action_preserves_membership
  have hb' : e *ᵥ (g⁻¹ *ᵥ b) = g⁻¹ *ᵥ b := by rw [mulVec_mulVec, ← h3, ← mulVec_mulVec, hb]
  have := hp.2.2 a _ ha hb'
  rw [mulVec_mulVec (M := g) (N := g⁻¹), h1, one_mulVec] at this
  rw [← this, mulVec_mulVec (M := g⁻¹) (N := g), h2, one_mulVec]

def problem_valid.ad_mul_vec_swap_right (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) (ω : sq_matrix n ℂ) (hω : ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰) (h : abelian_lie_subalgebra_from_idempotent hs hc) : abelian_lie_subalgebra_from_idempotent hs hc :=
  ⟨⟨(complex_vector_space_valuation_integrality_spectral.v L).symm (ω *ᵥ complex_vector_space_valuation_integrality_spectral.v L h.1.1), by
    change e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm (ω *ᵥ complex_vector_space_valuation_integrality_spectral.v L h.1.1)) = complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm (ω *ᵥ complex_vector_space_valuation_integrality_spectral.v L h.1.1))
    rw [LinearEquiv.apply_symm_apply]; exact problem_valid.e_fixes_cartan_element hc (hω _ h.2)⟩, by
    change complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm (ω *ᵥ complex_vector_space_valuation_integrality_spectral.v L h.1.1)) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hω _ h.2⟩

theorem problem_valid.weight_action_linear_equiv_commutes (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) (ω : sq_matrix n ℂ) (hω : ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰) (h : abelian_lie_subalgebra_from_idempotent hs hc) :
    complex_vector_space_valuation_integrality_spectral.v L (problem_valid.ad_mul_vec_swap_right hs hc ω hω h).1.1 = ω *ᵥ complex_vector_space_valuation_integrality_spectral.v L h.1.1 := LinearEquiv.apply_symm_apply _ _

def problem_valid.homogenize_with_none (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (g : sq_matrix n ℂ) (hg : g * e = e * g) : eigenspace_lie_subalgebra_valuation_integrality_spectral hs →ₗ[ℂ] eigenspace_lie_subalgebra_valuation_integrality_spectral hs where
  toFun x := ⟨(complex_vector_space_valuation_integrality_spectral.v L).symm (g *ᵥ complex_vector_space_valuation_integrality_spectral.v L x.1), by
    change e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm (g *ᵥ complex_vector_space_valuation_integrality_spectral.v L x.1)) = complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm (g *ᵥ complex_vector_space_valuation_integrality_spectral.v L x.1))
    rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, ← hg, ← mulVec_mulVec,
      (show e *ᵥ complex_vector_space_valuation_integrality_spectral.v L x.1 = complex_vector_space_valuation_integrality_spectral.v L x.1 from x.2)]⟩
  map_add' x y := by
    apply Subtype.ext
    change (complex_vector_space_valuation_integrality_spectral.v L).symm (g *ᵥ complex_vector_space_valuation_integrality_spectral.v L (x.1 + y.1)) =
      (complex_vector_space_valuation_integrality_spectral.v L).symm (g *ᵥ complex_vector_space_valuation_integrality_spectral.v L x.1) + (complex_vector_space_valuation_integrality_spectral.v L).symm (g *ᵥ complex_vector_space_valuation_integrality_spectral.v L y.1)
    rw [map_add, mulVec_add, map_add]
  map_smul' c x := by
    apply Subtype.ext
    change (complex_vector_space_valuation_integrality_spectral.v L).symm (g *ᵥ complex_vector_space_valuation_integrality_spectral.v L (c • x.1)) = c • (complex_vector_space_valuation_integrality_spectral.v L).symm (g *ᵥ complex_vector_space_valuation_integrality_spectral.v L x.1)
    rw [map_smul, mulVec_smul, map_smul]

theorem problem_valid.unitary_linear_map_coord (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (g : sq_matrix n ℂ) (hg : g * e = e * g) (x : eigenspace_lie_subalgebra_valuation_integrality_spectral hs) :
    complex_vector_space_valuation_integrality_spectral.v L (problem_valid.homogenize_with_none hs g hg x).1 = g *ᵥ complex_vector_space_valuation_integrality_spectral.v L x.1 := LinearEquiv.apply_symm_apply _ _

def problem_valid.equiv_gamma_in_lie_algebra (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) [(abelian_lie_subalgebra_from_idempotent hs hc).IsCartanSubalgebra] (g : sq_matrix n ℂ) (hp : is_group_element_condition L e g)
    (hω : ∀ t ∈ 𝔰, g *ᵥ t ∈ 𝔰) (χ : Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) : Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) where
  toFun h := χ (problem_valid.ad_mul_vec_swap_right hs hc g hω h)
  genWeightSpace_ne_bot' := by
    obtain ⟨v, boolean_component_weight, cons_le_sum_pairs⟩ := χ.exists_ne_zero
    obtain ⟨h1, h2, h3⟩ := hp.action_preserves_membership
    intro hbot
    have hmem : problem_valid.homogenize_with_none hs g⁻¹ h3 v ∈ genWeightSpace (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) (fun h => χ (problem_valid.ad_mul_vec_swap_right hs hc g hω h)) := by
      rw [mem_genWeightSpace]
      intro h
      obtain ⟨k, hk⟩ := (mem_genWeightSpace _ _ _).1 boolean_component_weight (problem_valid.ad_mul_vec_swap_right hs hc g hω h)
      refine ⟨k, ?_⟩
      have hcomm : (toEnd ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) h - χ (problem_valid.ad_mul_vec_swap_right hs hc g hω h) • 1) ∘ₗ problem_valid.homogenize_with_none hs g⁻¹ h3 =
          problem_valid.homogenize_with_none hs g⁻¹ h3 ∘ₗ (toEnd ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) (problem_valid.ad_mul_vec_swap_right hs hc g hω h) - χ (problem_valid.ad_mul_vec_swap_right hs hc g hω h) • 1) := by
        refine LinearMap.ext fun x => Subtype.ext ?_
        change ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L h.1.1) *ᵥ (g⁻¹ *ᵥ complex_vector_space_valuation_integrality_spectral.v L x.1) - χ (problem_valid.ad_mul_vec_swap_right hs hc g hω h) • (g⁻¹ *ᵥ complex_vector_space_valuation_integrality_spectral.v L x.1) =
          g⁻¹ *ᵥ (ad L ℂ (g *ᵥ complex_vector_space_valuation_integrality_spectral.v L h.1.1) *ᵥ complex_vector_space_valuation_integrality_spectral.v L x.1 - χ (problem_valid.ad_mul_vec_swap_right hs hc g hω h) • complex_vector_space_valuation_integrality_spectral.v L x.1)
        rw [mulVec_sub, mulVec_smul, problem_valid.mem_open_map_mul hp (show e *ᵥ complex_vector_space_valuation_integrality_spectral.v L h.1.1 = complex_vector_space_valuation_integrality_spectral.v L h.1.1 from h.1.2)
          (show e *ᵥ complex_vector_space_valuation_integrality_spectral.v L x.1 = complex_vector_space_valuation_integrality_spectral.v L x.1 from x.2)]
      have := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hcomm k) v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hk, map_zero] at this
      exact this
    rw [hbot, LieSubmodule.mem_bot] at hmem
    apply cons_le_sum_pairs
    have hh : g *ᵥ complex_vector_space_valuation_integrality_spectral.v L (problem_valid.homogenize_with_none hs g⁻¹ h3 v).1 = g *ᵥ complex_vector_space_valuation_integrality_spectral.v L (0 : eigenspace_lie_subalgebra_valuation_integrality_spectral hs).1 := by rw [hmem]
    rw [problem_valid.unitary_linear_map_coord, mulVec_mulVec, h1, one_mulVec] at hh
    apply Subtype.ext
    apply (complex_vector_space_valuation_integrality_spectral.v L).injective
    rw [hh]
    change g *ᵥ complex_vector_space_valuation_integrality_spectral.v L (0 : complex_vector_space_valuation_integrality_spectral L) = complex_vector_space_valuation_integrality_spectral.v L (0 : complex_vector_space_valuation_integrality_spectral L)
    rw [map_zero, mulVec_zero]

theorem problem_valid.det (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) [LieAlgebra.IsSimple ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)] [(abelian_lie_subalgebra_from_idempotent hs hc).IsCartanSubalgebra]
    (ω₁ ω₂ : sq_matrix n ℂ) (h₁ : ∀ t ∈ 𝔰, ω₁ *ᵥ t ∈ 𝔰) (h₂ : ∀ t ∈ 𝔰, ω₂ *ᵥ t ∈ 𝔰)
    (h : ∀ (χ : Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) (t : abelian_lie_subalgebra_from_idempotent hs hc), χ (problem_valid.ad_mul_vec_swap_right hs hc ω₁ h₁ t) = χ (problem_valid.ad_mul_vec_swap_right hs hc ω₂ h₂ t)) :
    ∀ b ∈ 𝔰, ω₁ *ᵥ b = ω₂ *ᵥ b := by
  intro b hb
  have hbf : e *ᵥ b = b := problem_valid.e_fixes_cartan_element hc hb
  let t : abelian_lie_subalgebra_from_idempotent hs hc := ⟨⟨(complex_vector_space_valuation_integrality_spectral.v L).symm b, by
    change e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm b) = complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm b)
    rw [LinearEquiv.apply_symm_apply]; exact hbf⟩, by
    change complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm b) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hb⟩
  have cubic_diophantine_bound_for_helper_fn : ∀ f : Module.Dual ℂ (abelian_lie_subalgebra_from_idempotent hs hc), f (problem_valid.ad_mul_vec_swap_right hs hc ω₁ h₁ t - problem_valid.ad_mul_vec_swap_right hs hc ω₂ h₂ t) = 0 := by
    intro f
    have hf : f ∈ Submodule.span ℂ (Set.range (Weight.toLinear ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs))) := by
      rw [span_weight_eq_top]; exact Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨χ, rfl⟩ := hx
      rw [map_sub, Weight.toLinear_apply, Weight.toLinear_apply, h χ t, sub_self]
    | zero => exact LinearMap.zero_apply _
    | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
  have hd := (Module.forall_dual_apply_eq_zero_iff ℂ _).1 cubic_diophantine_bound_for_helper_fn
  have := congrArg (fun x : abelian_lie_subalgebra_from_idempotent hs hc => complex_vector_space_valuation_integrality_spectral.v L x.1.1) (sub_eq_zero.1 hd)
  simp only [problem_valid.weight_action_linear_equiv_commutes] at this
  rwa [show complex_vector_space_valuation_integrality_spectral.v L t.1.1 = b from LinearEquiv.apply_symm_apply _ _] at this

theorem problem_valid.nat_pow_self_monotone {k m : ℕ} (h : k ≤ m) : k ^ k ≤ m ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.le_zero.1 h]
  · exact (Nat.pow_le_pow_left h k).trans (Nat.pow_le_pow_right hm h)

theorem problem_valid.card (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) [LieAlgebra.IsSimple ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)] [(abelian_lie_subalgebra_from_idempotent hs hc).IsCartanSubalgebra] :
    Fintype.card (Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) ≤ n := by
  classical
  have hind : iSupIndep fun χ : Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) =>
      (genWeightSpace (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) χ : Submodule ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) :=
    LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace' ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs))
  have h1 := hind.subtype_ne_bot_le_finrank
  have h2 : Fintype.card (Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) ≤
      Fintype.card {χ : Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) // (genWeightSpace (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) χ : Submodule ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) ≠ ⊥} :=
    Fintype.card_le_of_injective (fun χ => ⟨χ, by simpa using χ.genWeightSpace_ne_bot⟩)
      (fun a b hab => by simpa using congrArg Subtype.val hab)
  have h3 : Module.finrank ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) ≤ n :=
    calc Module.finrank ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) ≤ Module.finrank ℂ (complex_vector_space_valuation_integrality_spectral L) := Submodule.finrank_le (eigenspace_lie_subalgebra_valuation_integrality_spectral hs).toSubmodule
      _ = n := Module.finrank_fin_fun ℂ
  omega

theorem problem_valid.fin (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) : ∃ s : Finset (sq_matrix n ℂ), s.card ≤ n ^ n ∧ ↑s ⊆ def_root_group_frobenius L e 𝔰 ∧
    ∀ ω ∈ def_root_group_frobenius L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b := by
  classical
  haveI := eigenvector_lie_subalgebra.invariant_submodule_trivial hs
  haveI := abelian_lie_subalgebra_from_idempotent.torus_is_cartan_subalgebra hs hc
  have hmaps : ∀ ω ∈ def_root_group_frobenius L e 𝔰, ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰 := fun ω hω t ht => by
    rw [← hω.2]; exact Submodule.mem_map_of_mem ht
  let R : {ω // ω ∈ def_root_group_frobenius L e 𝔰} → (Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) → Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) := fun ω =>
    problem_valid.equiv_gamma_in_lie_algebra hs hc ω.1 (is_group_element_condition.unitary_of_mem ω.2.1) (hmaps ω.1 ω.2)
  let pick : (Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) → Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) → sq_matrix n ℂ := fun τ =>
    if hτ : ∃ ω, R ω = τ then hτ.choose.1 else 1
  have h1 : (1 : sq_matrix n ℂ) ∈ def_root_group_frobenius L e 𝔰 := ⟨(admissible_automorphism L e).one_mem, by rw [Matrix.mulVecLin_one, Submodule.map_id]⟩
  have approx_z_exists : ∀ τ, pick τ ∈ def_root_group_frobenius L e 𝔰 := fun τ => by
    simp only [pick]
    split_ifs with hτ
    exacts [hτ.choose.2, h1]
  refine ⟨Finset.univ.image pick, ?_, ?_, ?_⟩
  · calc (Finset.univ.image pick).card
        ≤ (Finset.univ : Finset (Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) → Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs))).card :=
          Finset.card_image_le
      _ = Fintype.card (Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) ^ Fintype.card (Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) := by
          rw [Finset.card_univ, Fintype.card_fun]
      _ ≤ n ^ n := problem_valid.nat_pow_self_monotone (problem_valid.card hs hc)
  · intro ω hω
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hω
    exact approx_z_exists τ
  · intro ω hω
    refine ⟨pick (R ⟨ω, hω⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hex : ∃ ω', R ω' = R ⟨ω, hω⟩ := ⟨⟨ω, hω⟩, rfl⟩
    have hp : pick (R ⟨ω, hω⟩) = hex.choose.1 := by
      simp only [pick]
      rw [dif_pos hex]
    have hR : R hex.choose = R ⟨ω, hω⟩ := hex.choose_spec
    rw [hp]
    exact problem_valid.det hs hc ω hex.choose.1 (hmaps ω hω) (hmaps _ hex.choose.2)
      (fun χ t => (congrArg (fun f => (f χ : Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) t) hR).symm)

end section_name_35

section h_section_7
variable {n : ℕ} {L : structure_alt_jac n} {e : sq_matrix n ℂ}

instance complex_vector_space_valuation_integrality_spectral.module_rat (L : structure_alt_jac n) : Module ℚ (complex_vector_space_valuation_integrality_spectral L) := inferInstanceAs (Module ℚ (Fin n → ℂ))
instance complex_vector_space_valuation_integrality_spectral.tow (L : structure_alt_jac n) : IsScalarTower ℚ ℂ (complex_vector_space_valuation_integrality_spectral L) := inferInstanceAs (IsScalarTower ℚ ℂ (Fin n → ℂ))

theorem problem_valid.nilpotent_exp_formula {N : sq_matrix n ℂ} {k j : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (boolean_component_weight : (N ^ j) *ᵥ v = 0) :
    IsNilpotent.exp N *ᵥ v = ∑ i ∈ Finset.range j, ((i.factorial : ℚ)⁻¹ • (N ^ i *ᵥ v)) := by
  have hK : N ^ (k + j) = 0 := by rw [pow_add, hN, zero_mul]
  rw [IsNilpotent.exp_eq_sum hK, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.le_add_left j k)) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [← Nat.sub_add_cancel hi, pow_add, ← mulVec_mulVec, boolean_component_weight, mulVec_zero, smul_zero]

theorem problem_valid.exp_nilpotent_order2_action {N : sq_matrix n ℂ} {k : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (boolean_component_weight : N *ᵥ (N *ᵥ v) = 0) :
    IsNilpotent.exp N *ᵥ v = v + N *ᵥ v := by
  rw [problem_valid.nilpotent_exp_formula hN (j := 2) (by rw [pow_two, ← mulVec_mulVec, boolean_component_weight])]
  simp [Finset.sum_range_succ]

theorem problem_valid.unit_factor_two (x : Fin n → ℂ) : ((2 : ℚ)⁻¹) • x = (1 / 2 : ℂ) • x := by
  rw [← Rat.cast_smul_eq_qsmul ℂ]; norm_num

theorem problem_valid.exp_truncated_series {N : sq_matrix n ℂ} {k : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (boolean_component_weight : N *ᵥ (N *ᵥ (N *ᵥ v)) = 0) :
    IsNilpotent.exp N *ᵥ v = v + N *ᵥ v + (1 / 2 : ℂ) • (N *ᵥ (N *ᵥ v)) := by
  rw [problem_valid.nilpotent_exp_formula hN (j := 3) (by rw [pow_succ, pow_two, ← mulVec_mulVec, ← mulVec_mulVec, boolean_component_weight])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mulVec, pow_two,
    ← mulVec_mulVec]
  rw [← problem_valid.unit_factor_two]
  norm_num [Nat.factorial]

theorem problem_valid.commute_exp {N : sq_matrix n ℂ} (h : N * e = e * N) : IsNilpotent.exp N * e = e * IsNilpotent.exp N := by
  unfold IsNilpotent.exp
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, (Commute.pow_left h i).eq]

theorem problem_valid.exp_nilpotent_is_unipotent_valuation_integrality_spectral {N : sq_matrix n ℂ} (hN : IsNilpotent N) : spectral_torsion_free (IsNilpotent.exp N) := by
  have exists_integer_valued_element_sharing_kernel : ∀ z ∈ spectrum ℂ (IsNilpotent.exp N), z = 1 := by
    intro z hz
    by_contra h1
    rw [spectrum.mem_iff] at hz
    apply hz
    have hn : IsNilpotent (-(IsNilpotent.exp N - 1)) := (IsNilpotent.isNilpotent_exp_sub_one hN).neg
    have heq : algebraMap ℂ (sq_matrix n ℂ) z - IsNilpotent.exp N =
        algebraMap ℂ (sq_matrix n ℂ) (z - 1) + -(IsNilpotent.exp N - 1) := by
      rw [map_sub, map_one]; abel
    rw [heq]
    exact hn.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 h1)).map _)
      (Algebra.commutes (z - 1) _).symm
  intro z hz _
  have hle : Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ (IsNilpotent.exp N)} ≤ ⊥ := by
    rw [Subgroup.closure_le]
    intro u hu
    rw [SetLike.mem_coe, Subgroup.mem_bot]
    exact Units.ext (by simpa using exists_integer_valued_element_sharing_kernel _ hu)
  exact Subgroup.mem_bot.1 (hle hz)

theorem problem_valid.idempotent_preserves_group_action {g : sq_matrix n ℂ} (he : e * e = e) (hp : is_group_element_condition L e g) : good_element_condition_valuation_integrality_spectral_2 L e g := by
  refine ⟨hp.1, hp.2.1, fun x => ?_⟩
  refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  have h1 : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have h2 : e *ᵥ (e *ᵥ u) = e *ᵥ u := by rw [mulVec_mulVec, he]
  exact hp.2.2 _ _ h1 h2

end h_section_7

section section_start_45
variable {n : ℕ} {L : structure_alt_jac n} {e : sq_matrix n ℂ}

def problem_valid.shift_deriv (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (x : eigenspace_lie_subalgebra_valuation_integrality_spectral hs) : LieDerivation ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) :=
  { toLinearMap := LieAlgebra.ad ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) x
    leibniz' := fun a b => by
      simp only [LieAlgebra.ad_apply]
      rw [leibniz_lie, ← lie_skew ⁅x, a⁆ b]
      abel }

theorem problem_valid.nat_poly_bound_growth_bound_predicates (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (x w : eigenspace_lie_subalgebra_valuation_integrality_spectral hs) (i : ℕ) :
    (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x.1) * e) ^ i *ᵥ complex_vector_space_valuation_integrality_spectral.v L w.1 = complex_vector_space_valuation_integrality_spectral.v L (((LieAlgebra.ad ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) x) ^ i) w).1 := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    have h1 : (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x.1) * e) *ᵥ complex_vector_space_valuation_integrality_spectral.v L w.1 = complex_vector_space_valuation_integrality_spectral.v L ((LieAlgebra.ad ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) x) w).1 := by
      rw [← mulVec_mulVec, (show e *ᵥ complex_vector_space_valuation_integrality_spectral.v L w.1 = complex_vector_space_valuation_integrality_spectral.v L w.1 from w.2), LieAlgebra.ad_apply]
      exact (complex_vector_space_valuation_integrality_spectral.commutator_x L x.1 w.1).symm
    rw [pow_succ, ← mulVec_mulVec, h1, ih, pow_succ, Module.End.mul_apply]

theorem problem_valid.ad_nilpotent_implies_matrix_nilpotent (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (x : eigenspace_lie_subalgebra_valuation_integrality_spectral hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) x)) :
    IsNilpotent (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x.1) * e) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k + 1, Matrix.toLin'.injective (LinearMap.ext fun u => ?_)⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, zero_mulVec, pow_succ, ← mulVec_mulVec]
  have hmem : e *ᵥ ((ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x.1) * e) *ᵥ u) = (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x.1) * e) *ᵥ u := by
    rw [mulVec_mulVec, ← mul_assoc, ← hs.2.2.1 _ x.2, mul_assoc, hs.1]
  let w : eigenspace_lie_subalgebra_valuation_integrality_spectral hs := ⟨(complex_vector_space_valuation_integrality_spectral.v L).symm ((ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x.1) * e) *ᵥ u), by
    change e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm _) = complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm _)
    rw [LinearEquiv.apply_symm_apply]; exact hmem⟩
  have := problem_valid.nat_poly_bound_growth_bound_predicates hs x w k
  rw [hk, LinearMap.zero_apply,
    show complex_vector_space_valuation_integrality_spectral.v L w.1 = (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x.1) * e) *ᵥ u from LinearEquiv.apply_symm_apply _ _] at this
  rw [this]
  change complex_vector_space_valuation_integrality_spectral.v L (0 : complex_vector_space_valuation_integrality_spectral L) = 0
  exact map_zero _

theorem problem_valid.matrix_exp_properties_hold (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (x w : eigenspace_lie_subalgebra_valuation_integrality_spectral hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) x)) :
    IsNilpotent.exp (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x.1) * e) *ᵥ complex_vector_space_valuation_integrality_spectral.v L w.1 =
      complex_vector_space_valuation_integrality_spectral.v L ((IsNilpotent.exp (LieAlgebra.ad ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) x)) w).1 := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := problem_valid.ad_nilpotent_implies_matrix_nilpotent hs x ⟨k, hk⟩
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left m k) hm),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right m k) hk), Matrix.sum_mulVec, LinearMap.sum_apply]
  let ι : eigenspace_lie_subalgebra_valuation_integrality_spectral hs →ₗ[ℂ] Fin n → ℂ := (complex_vector_space_valuation_integrality_spectral.v L).toLinearMap ∘ₗ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs).toSubmodule.subtype
  change _ = ι _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, problem_valid.nat_poly_bound_growth_bound_predicates, LinearMap.smul_apply, map_rat_smul]
  rfl

theorem problem_valid.exp_ad_satisfies_group_relation (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (x : eigenspace_lie_subalgebra_valuation_integrality_spectral hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) x)) :
    is_group_element_condition L e (IsNilpotent.exp (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x.1) * e)) := by
  have hN := problem_valid.ad_nilpotent_implies_matrix_nilpotent hs x hx
  have hc : (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x.1) * e) * e = e * (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x.1) * e) := by
    rw [mul_assoc, hs.1, ← mul_assoc, ← hs.2.2.1 _ x.2, mul_assoc, hs.1]
  refine ⟨IsNilpotent.isUnit_exp hN, problem_valid.commute_exp hc, fun a b ha hb => ?_⟩
  let a' : eigenspace_lie_subalgebra_valuation_integrality_spectral hs := ⟨(complex_vector_space_valuation_integrality_spectral.v L).symm a, by
    change e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm a) = complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm a)
    rw [LinearEquiv.apply_symm_apply]; exact ha⟩
  let b' : eigenspace_lie_subalgebra_valuation_integrality_spectral hs := ⟨(complex_vector_space_valuation_integrality_spectral.v L).symm b, by
    change e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm b) = complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm b)
    rw [LinearEquiv.apply_symm_apply]; exact hb⟩
  have idempotent_commutes_with_a : complex_vector_space_valuation_integrality_spectral.v L a'.1 = a := LinearEquiv.apply_symm_apply _ _
  have prime_bound : complex_vector_space_valuation_integrality_spectral.v L b'.1 = b := LinearEquiv.apply_symm_apply _ _
  have e1 : ad L ℂ a *ᵥ b = complex_vector_space_valuation_integrality_spectral.v L ⁅a', b'⁆.1 := by
    rw [← idempotent_commutes_with_a, ← prime_bound]; exact (complex_vector_space_valuation_integrality_spectral.commutator_x L a'.1 b'.1).symm
  have key : IsNilpotent.exp (LieAlgebra.ad ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) x) ⁅a', b'⁆ =
      ⁅IsNilpotent.exp (LieAlgebra.ad ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) x) a', IsNilpotent.exp (LieAlgebra.ad ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) x) b'⁆ := by
    have := (LieDerivation.exp (problem_valid.shift_deriv hs x) hx).map_lie a' b'
    exact this
  rw [e1, problem_valid.matrix_exp_properties_hold hs x _ hx, key]
  conv_rhs => rw [← idempotent_commutes_with_a, ← prime_bound, problem_valid.matrix_exp_properties_hold hs x _ hx, problem_valid.matrix_exp_properties_hold hs x _ hx]
  exact complex_vector_space_valuation_integrality_spectral.commutator_x L _ _

end section_start_45

section section_scope_26
variable {n : ℕ} {L : structure_alt_jac n} {e : sq_matrix n ℂ} {𝔰 : is_symplectic_form n ℂ}

theorem problem_valid.sl2_triple_exp_composition {N₁ N₂ : sq_matrix n ℂ} {k₁ k₂ : ℕ} (h₁ : N₁ ^ k₁ = 0) (h₂ : N₂ ^ k₂ = 0) {t E F h : Fin n → ℂ} (a : ℂ)
    (p₁ : N₁ *ᵥ t = -(a • E)) (p₂ : N₁ *ᵥ E = 0) (p₃ : N₁ *ᵥ h = -(2 • E))
    (q₁ : N₂ *ᵥ t = -(a • F)) (q₂ : N₂ *ᵥ F = 0) (q₃ : N₂ *ᵥ E = h) (nonvanishing_coeff : N₂ *ᵥ h = -(2 • F)) :
    (IsNilpotent.exp N₁ * IsNilpotent.exp N₂ * IsNilpotent.exp N₁) *ᵥ t = t - a • h := by
  rw [two_nsmul] at p₃ nonvanishing_coeff
  have h_exp_nilpotent_action : IsNilpotent.exp N₁ *ᵥ t = t - a • E := by
    rw [problem_valid.exp_nilpotent_order2_action h₁ (by rw [p₁, mulVec_neg, mulVec_smul, p₂, smul_zero, neg_zero]), p₁]; module
  have h_nilpotent_exp : IsNilpotent.exp N₁ *ᵥ E = E := by
    rw [problem_valid.exp_nilpotent_order2_action h₁ (by rw [p₂, mulVec_zero]), p₂, add_zero]
  have h_one_add_h : IsNilpotent.exp N₁ *ᵥ h = h - 2 • E := by
    rw [problem_valid.exp_nilpotent_order2_action h₁ (by rw [p₃, mulVec_neg, mulVec_add, p₂, add_zero, neg_zero]), p₃]; module
  have mutual_info_collapse : IsNilpotent.exp N₂ *ᵥ t = t - a • F := by
    rw [problem_valid.exp_nilpotent_order2_action h₂ (by rw [q₁, mulVec_neg, mulVec_smul, q₂, smul_zero, neg_zero]), q₁]; module
  have nilpotent_exp_eq : IsNilpotent.exp N₂ *ᵥ E = E + h - F := by
    rw [problem_valid.exp_truncated_series h₂ (by rw [q₃, nonvanishing_coeff, mulVec_neg, mulVec_add, q₂, add_zero, neg_zero]), q₃, nonvanishing_coeff]; module
  rw [← mulVec_mulVec, ← mulVec_mulVec, h_exp_nilpotent_action, mulVec_sub, mulVec_smul, mutual_info_collapse, nilpotent_exp_eq]
  have : t - a • F - a • (E + h - F) = t - a • E - a • h := by module
  rw [this, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, h_exp_nilpotent_action, h_nilpotent_exp, h_one_add_h]
  module

theorem problem_valid.identity_2 (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) [LieAlgebra.IsSimple ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)] [(abelian_lie_subalgebra_from_idempotent hs hc).IsCartanSubalgebra]
    (α : Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) (hα : α.IsNonZero) :
    ∃ g ∈ def_root_group_frobenius L e 𝔰, ∀ t' : abelian_lie_subalgebra_from_idempotent hs hc, g *ᵥ complex_vector_space_valuation_integrality_spectral.v L t'.1.1 =
      complex_vector_space_valuation_integrality_spectral.v L (t' - α t' • coroot α : abelian_lie_subalgebra_from_idempotent hs hc).1.1 := by
  obtain ⟨h, E, F, ht, hE, hF⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  have term_dirryq : h = ((coroot α : abelian_lie_subalgebra_from_idempotent hs hc) : eigenspace_lie_subalgebra_valuation_integrality_spectral hs) := ht.h_eq_coroot hα hE hF
  have hα0 : (α : abelian_lie_subalgebra_from_idempotent hs hc → ℂ) ≠ 0 := hα
  have hα1 : ((-α : Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) : abelian_lie_subalgebra_from_idempotent hs hc → ℂ) ≠ 0 := by
    intro h0; apply hα0; funext x; have := congrFun h0 x; simpa using this
  have n_le_e : IsNilpotent (LieAlgebra.ad ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) E) := isNilpotent_ad_of_mem_rootSpace (abelian_lie_subalgebra_from_idempotent hs hc) hα0 hE
  have hF' : -F ∈ rootSpace (abelian_lie_subalgebra_from_idempotent hs hc) (-α : Weight ℂ (abelian_lie_subalgebra_from_idempotent hs hc) (eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) := neg_mem hF
  have log_lead_exists : IsNilpotent (LieAlgebra.ad ℂ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs) (-F)) := isNilpotent_ad_of_mem_rootSpace (abelian_lie_subalgebra_from_idempotent hs hc) hα1 hF'
  let ι : eigenspace_lie_subalgebra_valuation_integrality_spectral hs →ₗ[ℂ] Fin n → ℂ := (complex_vector_space_valuation_integrality_spectral.v L).toLinearMap ∘ₗ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs).toSubmodule.subtype
  have hN : ∀ x y : eigenspace_lie_subalgebra_valuation_integrality_spectral hs, (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L x.1) * e) *ᵥ ι y = ι ⁅x, y⁆ := fun x y => by
    have := problem_valid.nat_poly_bound_growth_bound_predicates hs x y 1
    rw [pow_one, pow_one, LieAlgebra.ad_apply] at this
    exact this
  have hg₁ : IsNilpotent.exp (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L E.1) * e) ∈ admissible_automorphism L e :=
    Submonoid.subset_closure ⟨problem_valid.idempotent_preserves_group_action hs.1 (problem_valid.exp_ad_satisfies_group_relation hs E n_le_e), problem_valid.exp_nilpotent_is_unipotent_valuation_integrality_spectral (problem_valid.ad_nilpotent_implies_matrix_nilpotent hs E n_le_e)⟩
  have hg₂ : IsNilpotent.exp (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L (-F).1) * e) ∈ admissible_automorphism L e :=
    Submonoid.subset_closure ⟨problem_valid.idempotent_preserves_group_action hs.1 (problem_valid.exp_ad_satisfies_group_relation hs (-F) log_lead_exists), problem_valid.exp_nilpotent_is_unipotent_valuation_integrality_spectral (problem_valid.ad_nilpotent_implies_matrix_nilpotent hs (-F) log_lead_exists)⟩
  obtain ⟨k₁, hk₁⟩ := problem_valid.ad_nilpotent_implies_matrix_nilpotent hs E n_le_e
  obtain ⟨k₂, hk₂⟩ := problem_valid.ad_nilpotent_implies_matrix_nilpotent hs (-F) log_lead_exists
  have hact : ∀ t' : abelian_lie_subalgebra_from_idempotent hs hc, (IsNilpotent.exp (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L E.1) * e) *
      IsNilpotent.exp (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L (-F).1) * e) * IsNilpotent.exp (ad L ℂ (complex_vector_space_valuation_integrality_spectral.v L E.1) * e)) *ᵥ
        complex_vector_space_valuation_integrality_spectral.v L t'.1.1 = complex_vector_space_valuation_integrality_spectral.v L (t' - α t' • coroot α : abelian_lie_subalgebra_from_idempotent hs hc).1.1 := by
    intro t'
    have hres := problem_valid.sl2_triple_exp_composition hk₁ hk₂ (t := ι (t' : eigenspace_lie_subalgebra_valuation_integrality_spectral hs)) (E := ι E) (F := ι F) (h := ι h) (α t')
      (by rw [hN, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hE t',
        map_neg, map_smul])
      (by rw [hN, lie_self, map_zero])
      (by rw [hN, ← lie_skew, ht.lie_h_e_nsmul, map_neg, map_nsmul])
      (by
        rw [hN]
        have : ⁅-F, (t' : eigenspace_lie_subalgebra_valuation_integrality_spectral hs)⁆ = -(α t' • F) := by
          rw [neg_lie, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hF t']
          simp
        rw [this, map_neg, map_smul])
      (by rw [hN, neg_lie, lie_self, neg_zero, map_zero])
      (by rw [hN, neg_lie, lie_skew, ht.lie_e_f])
      (by rw [hN, neg_lie, lie_skew, ht.lie_h_f_nsmul, map_neg, map_nsmul])
    refine hres.trans ?_
    rw [term_dirryq]
    rfl
  refine ⟨_, ⟨mul_mem (mul_mem hg₁ hg₂) hg₁, ?_⟩, hact⟩
  have norm_inv_two_real_le_one : (α : abelian_lie_subalgebra_from_idempotent hs hc → ℂ) (coroot α) = 2 := root_apply_coroot hα
  have hmem : ∀ t' : abelian_lie_subalgebra_from_idempotent hs hc, complex_vector_space_valuation_integrality_spectral.v L t'.1.1 ∈ 𝔰 := fun t' => t'.2
  apply le_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have htf : e *ᵥ t = t := problem_valid.e_fixes_cartan_element hc ht
    let t' : abelian_lie_subalgebra_from_idempotent hs hc := ⟨⟨(complex_vector_space_valuation_integrality_spectral.v L).symm t, by
      change e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm t) = complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm t)
      rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
      change complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm t) ∈ 𝔰
      rw [LinearEquiv.apply_symm_apply]; exact ht⟩
    have := hact t'
    rw [show complex_vector_space_valuation_integrality_spectral.v L t'.1.1 = t from LinearEquiv.apply_symm_apply _ _] at this
    change _ *ᵥ t ∈ 𝔰
    rw [this]
    exact hmem _
  · intro t ht
    have htf : e *ᵥ t = t := problem_valid.e_fixes_cartan_element hc ht
    let t' : abelian_lie_subalgebra_from_idempotent hs hc := ⟨⟨(complex_vector_space_valuation_integrality_spectral.v L).symm t, by
      change e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm t) = complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm t)
      rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
      change complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm t) ∈ 𝔰
      rw [LinearEquiv.apply_symm_apply]; exact ht⟩
    let t₂ : abelian_lie_subalgebra_from_idempotent hs hc := t' - α t' • coroot α
    refine ⟨complex_vector_space_valuation_integrality_spectral.v L t₂.1.1, hmem t₂, ?_⟩
    change _ *ᵥ complex_vector_space_valuation_integrality_spectral.v L t₂.1.1 = t
    rw [hact t₂]
    have h2 : t₂ - α t₂ • coroot α = t' := by
      have : α t₂ = -(α t') := by
        simp only [t₂, map_sub, map_smul, norm_inv_two_real_le_one, smul_eq_mul]
        ring
      rw [this]
      simp only [t₂]
      module
    rw [h2]
    exact LinearEquiv.apply_symm_apply _ _

theorem problem_valid.divisor_x_is_variable (hs : theta_function_properties_trace_identities_and_valuation_bounds L e) (hc : finite_type_cartan_matrix L e 𝔰) : ∀ ν ∈ 𝔰, ν ≠ 0 →
    𝔰 ≤ Submodule.span ℂ ((· *ᵥ ν) '' def_root_group_frobenius L e 𝔰) := by
  haveI := eigenvector_lie_subalgebra.invariant_submodule_trivial hs
  haveI := abelian_lie_subalgebra_from_idempotent.torus_is_cartan_subalgebra hs hc
  intro ν hν h_nonneg_5
  set Q := Submodule.span ℂ ((· *ᵥ ν) '' def_root_group_frobenius L e 𝔰) with q_zero_eq
  let h_lie_subalg_map : abelian_lie_subalgebra_from_idempotent hs hc →ₗ[ℂ] Fin n → ℂ :=
    (complex_vector_space_valuation_integrality_spectral.v L).toLinearMap ∘ₗ (eigenspace_lie_subalgebra_valuation_integrality_spectral hs).toSubmodule.subtype ∘ₗ (abelian_lie_subalgebra_from_idempotent hs hc).toSubmodule.subtype
  let q : Submodule ℂ (abelian_lie_subalgebra_from_idempotent hs hc) := Q.comap h_lie_subalg_map
  have h1 : (1 : sq_matrix n ℂ) ∈ def_root_group_frobenius L e 𝔰 := ⟨(admissible_automorphism L e).one_mem, by rw [Matrix.mulVecLin_one, Submodule.map_id]⟩
  have hmul : ∀ g ∈ def_root_group_frobenius L e 𝔰, ∀ ω ∈ def_root_group_frobenius L e 𝔰, g * ω ∈ def_root_group_frobenius L e 𝔰 := fun g hg ω hω =>
    ⟨mul_mem hg.1 hω.1, by rw [Matrix.mulVecLin_mul, Submodule.map_comp, hω.2, hg.2]⟩
  have hQ : ∀ g ∈ def_root_group_frobenius L e 𝔰, ∀ y ∈ Q, g *ᵥ y ∈ Q := by
    intro g hg y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * ω, hmul g hg ω hω, (mulVec_mulVec _ _ _).symm⟩
    | zero => rw [mulVec_zero]; exact Q.zero_mem
    | add x y _ _ hx hy => rw [mulVec_add]; exact Q.add_mem hx hy
    | smul a x _ hx => rw [mulVec_smul]; exact Q.smul_mem a hx
  have hνf : e *ᵥ ν = ν := problem_valid.e_fixes_cartan_element hc hν
  let ν' : abelian_lie_subalgebra_from_idempotent hs hc := ⟨⟨(complex_vector_space_valuation_integrality_spectral.v L).symm ν, by
    change e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm ν) = complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm ν)
    rw [LinearEquiv.apply_symm_apply]; exact hνf⟩, by
    change complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm ν) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hν⟩
  have hq : q = ⊤ := by
    refine RootPairing.IsIrreducible.eq_top_of_invtSubmodule_coreflection (P := rootSystem (abelian_lie_subalgebra_from_idempotent hs hc)) q
      (fun i => ?_) ?_
    · rw [Module.End.mem_invtSubmodule]
      intro t' ht'
      obtain ⟨g, hg, hact⟩ := problem_valid.identity_2 hs hc i.1 (LieSubalgebra.isNonZero_coe_root i)
      change h_lie_subalg_map (t' - i.1 t' • coroot i.1) ∈ Q
      have := hact t'
      change g *ᵥ h_lie_subalg_map t' = h_lie_subalg_map (t' - i.1 t' • coroot i.1) at this
      rw [← this]
      exact hQ g hg _ ht'
    · intro hbot
      have h_one_le_nu : ν' ∈ q := by
        change h_lie_subalg_map ν' ∈ Q
        rw [show h_lie_subalg_map ν' = ν from LinearEquiv.apply_symm_apply (complex_vector_space_valuation_integrality_spectral.v L) ν]
        exact Submodule.subset_span ⟨1, h1, one_mulVec ν⟩
      rw [hbot, Submodule.mem_bot] at h_one_le_nu
      apply h_nonneg_5
      have := congrArg h_lie_subalg_map h_one_le_nu
      rwa [map_zero, show h_lie_subalg_map ν' = ν from LinearEquiv.apply_symm_apply (complex_vector_space_valuation_integrality_spectral.v L) ν] at this
  intro t ht
  have htf : e *ᵥ t = t := problem_valid.e_fixes_cartan_element hc ht
  let t' : abelian_lie_subalgebra_from_idempotent hs hc := ⟨⟨(complex_vector_space_valuation_integrality_spectral.v L).symm t, by
    change e *ᵥ complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm t) = complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm t)
    rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
    change complex_vector_space_valuation_integrality_spectral.v L ((complex_vector_space_valuation_integrality_spectral.v L).symm t) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact ht⟩
  have : t' ∈ q := hq ▸ Submodule.mem_top
  have h2 : h_lie_subalg_map t' ∈ Q := this
  rwa [show h_lie_subalg_map t' = t from LinearEquiv.apply_symm_apply (complex_vector_space_valuation_integrality_spectral.v L) t] at h2

end section_scope_26

theorem namespace_exists_valuation_integrality_spectral : problem_valid := by
  intro n
  exact ⟨n ^ n, fun L e 𝔰 _ hs hc => ⟨problem_valid.fin hs hc, problem_valid.divisor_x_is_variable hs hc, problem_valid.matrix_image hs hc⟩⟩

end almost_complex_lattice_automorphic.valuation_integrality_spectral

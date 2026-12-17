import Mathlib
import Proofs.semisimple_lie_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.Box_g6_eval
open Matrix LieAlgebra LieModule Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section section_name_27
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

abbrev lie_subalgebra_to_lie_hom (𝔨 : LieSubalgebra F (Matrix ι ι F)) : 𝔨 →ₗ⁅F⁆ Module.End F (ι → F) :=
  (Matrix.toLinAlgEquiv' (R := F) (n := ι)).toAlgHom.toLieHom.comp 𝔨.incl

@[reducible] def lie_ring_module_of_matrix_subalgebra (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieRingModule 𝔨 (ι → F) :=
  LieRingModule.compLieHom _ (lie_subalgebra_to_lie_hom 𝔨)
attribute [local instance] lie_ring_module_of_matrix_subalgebra
theorem lie_module_of_matrix_subalgebra (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieModule F 𝔨 (ι → F) := LieModule.compLieHom _ (lie_subalgebra_to_lie_hom 𝔨)
attribute [local instance] lie_module_of_matrix_subalgebra

theorem lie_bracket_eq_mat_vec_mul {𝔨 : LieSubalgebra F (Matrix ι ι F)} (x : 𝔨) (v : ι → F) : ⁅x, v⁆ = (x : Matrix ι ι F) *ᵥ v := rfl

variable (𝔨 : LieSubalgebra F (Matrix ι ι F))

def map_lie_submodule_by_gl (g : GL ι F) (h : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨) (W : LieSubmodule F 𝔨 (ι → F)) :
    LieSubmodule F 𝔨 (ι → F) :=
  { W.toSubmodule.map g.1.mulVecLin with
    lie_mem := fun {x v} boolean_component_weight => by
      obtain ⟨w, hw, rfl⟩ := boolean_component_weight
      refine ⟨((g⁻¹ : GL ι F).1 * x.1 * g.1) *ᵥ w, W.lie_mem (x := ⟨_, h x.1 x.2⟩) hw, ?_⟩
      show g.1 *ᵥ (((g⁻¹ : GL ι F).1 * x.1 * g.1) *ᵥ w) = x.1 *ᵥ (g.1 *ᵥ w)
      rw [mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul] }

theorem gl_mul_vec_lin_injective (g : GL ι F) : Function.Injective g.1.mulVecLin := fun a b e => by
  have := congrArg ((g⁻¹ : GL ι F).1 *ᵥ ·) e
  simpa [mulVec_mulVec] using this

theorem gl_map_preserves_order_iff (g : GL ι F) (h) {W W' : LieSubmodule F 𝔨 (ι → F)} :
    map_lie_submodule_by_gl 𝔨 g h W ≤ map_lie_submodule_by_gl 𝔨 g h W' ↔ W ≤ W' := by
  rw [← LieSubmodule.toSubmodule_le_toSubmodule, ← LieSubmodule.toSubmodule_le_toSubmodule]
  exact Submodule.map_le_map_iff_of_injective (gl_mul_vec_lin_injective g) _ _

theorem gl_map_inverse_composition (g₁ g₂ : GL ι F) (e : g₂.1 * g₁.1 = 1) (h₁ h₂) (W : LieSubmodule F 𝔨 (ι → F)) :
    map_lie_submodule_by_gl 𝔨 g₂ h₂ (map_lie_submodule_by_gl 𝔨 g₁ h₁ W) = W := by
  ext v
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hw' : g₂.1 *ᵥ (g₁.1 *ᵥ w) = w := by rw [mulVec_mulVec, e, one_mulVec]
    show g₂.1 *ᵥ (g₁.1 *ᵥ w) ∈ W
    rw [hw']
    exact hw
  · intro boolean_component_weight
    refine ⟨g₁.1 *ᵥ v, ⟨v, boolean_component_weight, rfl⟩, ?_⟩
    show g₂.1 *ᵥ (g₁.1 *ᵥ v) = v
    rw [mulVec_mulVec, e, one_mulVec]

def gl_lie_submodule_order_equiv (g : GL ι F) (h : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨) (h' : ∀ x ∈ 𝔨, g.1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨) :
    LieSubmodule F 𝔨 (ι → F) ≃o LieSubmodule F 𝔨 (ι → F) where
  toFun := map_lie_submodule_by_gl 𝔨 g h
  invFun := map_lie_submodule_by_gl 𝔨 g⁻¹ (by simpa using h')
  left_inv W := gl_map_inverse_composition 𝔨 g g⁻¹ (Units.inv_mul g) _ _ W
  right_inv W := gl_map_inverse_composition 𝔨 g⁻¹ g (Units.mul_inv g) _ _ W
  map_rel_iff' := gl_map_preserves_order_iff 𝔨 g h

def socle_of_lie_module : LieSubmodule F 𝔨 (ι → F) := sSup {W | IsAtom W}

theorem gl_map_preserves_socle (g : GL ι F) (h : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨)
    (h' : ∀ x ∈ 𝔨, g.1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨) : map_lie_submodule_by_gl 𝔨 g h (socle_of_lie_module 𝔨) ≤ socle_of_lie_module 𝔨 := by
  show gl_lie_submodule_order_equiv 𝔨 g h h' (socle_of_lie_module 𝔨) ≤ _
  rw [socle_of_lie_module, OrderIso.map_sSup]
  exact iSup₂_le fun W hW => le_sSup (((gl_lie_submodule_order_equiv 𝔨 g h h').isAtom_iff W).2 hW)

theorem socle_is_top_under_group_invariance {𝔲 : LieSubalgebra F (Matrix ι ι F)} (hk : 𝔨 ≤ 𝔲) [ComplementedLattice (LieSubmodule F 𝔲 (ι → F))]
    (Γ : Subgroup (GL ι F)) (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (hst : ∀ S : Submodule F (ι → F), (∀ g ∈ Γ, S.map g.1.mulVecLin = S) → ∀ x ∈ 𝔲, S.map x.mulVecLin ≤ S) :
    socle_of_lie_module 𝔨 = ⊤ := by
  have hS : ∀ g ∈ Γ, (socle_of_lie_module 𝔨).toSubmodule.map g.1.mulVecLin = (socle_of_lie_module 𝔨).toSubmodule := by
    intro g hg
    have h1 : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨 := by simpa using hΓ g⁻¹ (Γ.inv_mem hg)
    have h2 : ∀ x ∈ 𝔨, g.1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨 := hΓ g hg
    have h2' : ∀ x ∈ 𝔨, ((g⁻¹)⁻¹ : GL ι F).1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨 := by simpa using h2
    have h_coeff_eq_15 : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * ((g⁻¹)⁻¹ : GL ι F).1 ∈ 𝔨 := by simpa using h1
    have r_le_f_r : map_lie_submodule_by_gl 𝔨 g h1 (socle_of_lie_module 𝔨) ≤ socle_of_lie_module 𝔨 := gl_map_preserves_socle 𝔨 g h1 h2
    have phi_le_psi_of_neg_shift : map_lie_submodule_by_gl 𝔨 g⁻¹ h2' (socle_of_lie_module 𝔨) ≤ socle_of_lie_module 𝔨 := gl_map_preserves_socle 𝔨 g⁻¹ h2' h_coeff_eq_15
    have iterate_B_le_ack_iterate_3 : socle_of_lie_module 𝔨 ≤ map_lie_submodule_by_gl 𝔨 g h1 (socle_of_lie_module 𝔨) := by
      calc socle_of_lie_module 𝔨 = map_lie_submodule_by_gl 𝔨 g h1 (map_lie_submodule_by_gl 𝔨 g⁻¹ h2' (socle_of_lie_module 𝔨)) :=
            (gl_map_inverse_composition 𝔨 g⁻¹ g (Units.mul_inv g) _ _ _).symm
        _ ≤ _ := (gl_map_preserves_order_iff 𝔨 g h1).2 phi_le_psi_of_neg_shift
    exact congrArg LieSubmodule.toSubmodule (le_antisymm r_le_f_r iterate_B_le_ack_iterate_3)
  let S : LieSubmodule F 𝔲 (ι → F) :=
    { (socle_of_lie_module 𝔨).toSubmodule with
      lie_mem := fun {x v} boolean_component_weight => hst _ hS x.1 x.2 ⟨v, boolean_component_weight, rfl⟩ }
  obtain ⟨C, hC⟩ := exists_isCompl S
  let C' : LieSubmodule F 𝔨 (ι → F) :=
    { C.toSubmodule with
      lie_mem := fun {x v} boolean_component_weight => C.lie_mem (x := ⟨x.1, hk x.2⟩) boolean_component_weight }
  rw [eq_top_iff]
  intro v _
  obtain ⟨s, hs, c, hc, rfl⟩ := (LieSubmodule.mem_sup _ _ _).1 (hC.sup_eq_top.ge (LieSubmodule.mem_top v))
  have hc0 : c = 0 := by
    rcases IsAtomic.eq_bot_or_exists_atom_le C' with h | ⟨a, ha, hle⟩
    · have hc' : c ∈ C' := hc
      rw [h] at hc'
      exact (LieSubmodule.mem_bot c).1 hc'
    · exfalso
      apply ha.1
      rw [eq_bot_iff]
      intro w hw
      have w_of_EE_identity : w ∈ S := (le_sSup ha : a ≤ socle_of_lie_module 𝔨) hw
      have w_of_WEx_identity : w ∈ C := hle hw
      have W_cubed_zero : w ∈ S ⊓ C := (LieSubmodule.mem_inf _ _ _).2 ⟨w_of_EE_identity, w_of_WEx_identity⟩
      rw [hC.inf_eq_bot] at W_cubed_zero
      exact (LieSubmodule.mem_bot w).2 ((LieSubmodule.mem_bot w).1 W_cubed_zero)
  subst hc0
  have hs' : s ∈ socle_of_lie_module 𝔨 := hs
  simpa using hs'

section
variable {L M : Type} [LieRing L] [LieAlgebra F L] [AddCommGroup M] [Module F M] [FiniteDimensional F M]
  [LieRingModule L M] [LieModule F L M] [IsAlgClosed F] [CharZero F]

theorem lower_central_series_element_is_nilpotent {n : L} (h : n ∈ lowerCentralSeries F L L 1) (c : ∀ y : L, ⁅n, ⁅n, y⁆⁆ = 0) :
    IsNilpotent (toEnd F L M n) := by
  have z : ∀ χ, (toEnd F L M n).maxGenEigenspace χ ≤ (toEnd F L M n).maxGenEigenspace 0 := fun χ => by
    rcases eq_or_ne χ 0 with rfl | d
    · exact le_rfl
    let G : LieSubmodule F L M := ⟨(toEnd F L M n).maxGenEigenspace χ, fun {y m} k => by
      simpa using lie_mem_maxGenEigenspace_toEnd (χ₁ := (0 : F)) (y := y)
        ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨2, by simp [pow_two, c]⟩) k⟩
    have q : LinearMap.trace F G (toEnd F L G n - χ • 1) = 0 := (LinearMap.isNilpotent_trace_of_isNilpotent
      (Module.End.isNilpotent_iff_of_finite.2 fun m => ((Module.End.mem_maxGenEigenspace _ _ _).1 m.2).imp fun k a =>
        Subtype.ext (Eq.trans (by
          clear a
          induction k with
          | zero => rfl
          | succ k i => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← i]; rfl) a))).eq_zero
    rw [map_sub, trace_toEnd_eq_zero_of_mem_lcs F L G le_rfl h, map_smul, LinearMap.trace_one] at q
    have : finrank F G = 0 := by simpa [d] using q
    exact ((Submodule.finrank_eq_zero (S := G.toSubmodule)).1 this).le.trans bot_le
  refine Module.End.isNilpotent_iff_of_finite.2 fun m => ?_
  simpa using (Module.End.mem_maxGenEigenspace _ _ _).1
    (iSup_le z ((Module.End.iSup_maxGenEigenspace_eq_top _).ge (Submodule.mem_top (x := m))))
end

theorem nilpotent_ideal_brackets_trivially [ComplementedLattice (LieSubmodule F 𝔨 (ι → F))] (I : LieIdeal F 𝔨)
    (hI : ∀ b ∈ I, IsNilpotent (toEnd F 𝔨 (ι → F) b)) : ⁅I, (⊤ : LieSubmodule F 𝔨 (ι → F))⁆ = ⊥ := by
  set K := ⁅I, (⊤ : LieSubmodule F 𝔨 (ι → F))⁆ with hK
  obtain ⟨C, hC⟩ := exists_isCompl K
  have e : K = ⁅I, K ⊔ C⁆ := by rw [hC.sup_eq_top]
  rw [LieSubmodule.lie_sup] at e
  have destructured_hyp : ⁅I, C⁆ = ⊥ := by
    rw [eq_bot_iff, ← hC.inf_eq_bot]
    exact le_inf ((LieSubmodule.lie_le_iff _ _ _).2 fun x hx m _ => LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top m))
      ((LieSubmodule.lie_le_iff _ _ _).2 fun x _ m hm => C.lie_mem hm)
  rw [destructured_hyp, sup_bot_eq] at e
  have cubic_diophantine_bound_for_helper_fn : ∀ j, K ≤ I.lcs (ι → F) j := by
    intro j
    induction j with
    | zero => exact le_top.trans (by rw [LieIdeal.lcs_zero])
    | succ j ih =>
      rw [LieIdeal.lcs_succ, e]
      exact (LieSubmodule.lie_le_iff _ _ _).2 fun x hx m hm => LieSubmodule.lie_mem_lie hx (ih hm)
  have hnil : LieModule.IsNilpotent I (ι → F) :=
    (LieModule.isNilpotent_iff_forall' (R := F)).2 fun b => hI b.1 b.2
  obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent F I (ι → F)
  rw [eq_bot_iff]
  intro v boolean_component_weight
  have hv' := cubic_diophantine_bound_for_helper_fn k boolean_component_weight
  rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_lcs_eq, hk] at hv'
  have h0 : v = 0 := by simpa using hv'
  simp [h0]

theorem abelian_ideal_in_alg_closed_char_zero_brackets_trivially [IsAlgClosed F] [CharZero F] [ComplementedLattice (LieSubmodule F 𝔨 (ι → F))]
    (A : LieIdeal F 𝔨) (hA : IsLieAbelian A) (a : 𝔨) (ha : a ∈ A) (x : 𝔨) : ⁅x, a⁆ = 0 := by
  let I : LieIdeal F 𝔨 := ⁅(⊤ : LieIdeal F 𝔨), A⁆
  have hI : ∀ b ∈ I, IsNilpotent (toEnd F 𝔨 (ι → F) b) := by
    intro b hb
    have bound_le_t : b ∈ A := ((LieSubmodule.lie_le_iff _ _ _).2 fun y _ m hm => A.lie_mem hm) hb
    refine lower_central_series_element_is_nilpotent ?_ fun y => ?_
    · rw [lowerCentralSeries_succ, lowerCentralSeries_zero]
      exact ((LieSubmodule.lie_le_iff _ _ _).2 fun y hy m _ => LieSubmodule.lie_mem_lie hy (LieSubmodule.mem_top m)) hb
    · have h1 : ⁅b, y⁆ ∈ A := lie_mem_left F 𝔨 A b y bound_le_t
      exact congrArg Subtype.val (trivial_lie_zero A A ⟨b, bound_le_t⟩ ⟨_, h1⟩)
  have h := nilpotent_ideal_brackets_trivially 𝔨 I hI
  have hx : ⁅x, a⁆ ∈ I := LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) ha
  have hz : ∀ v : ι → F, ((⁅x, a⁆ : 𝔨) : Matrix ι ι F) *ᵥ v = 0 := fun v => by
    have := LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top v)
    rw [h] at this
    exact (LieSubmodule.mem_bot _).1 this
  apply Subtype.ext
  have : Matrix.toLin' ((⁅x, a⁆ : 𝔨) : Matrix ι ι F) = Matrix.toLin' 0 :=
    LinearMap.ext fun v => by simpa using hz v
  simpa using Matrix.toLin'.injective this

theorem killing_of_center_is_trivial [IsAlgClosed F] [CharZero F] [ComplementedLattice (LieSubmodule F 𝔨 (ι → F))]
    (hz : ∀ a : 𝔨, (∀ x : 𝔨, ⁅x, a⁆ = 0) → a = 0) : IsKilling F 𝔨 := by
  have : HasTrivialRadical F 𝔨 := (hasTrivialRadical_iff_no_abelian_ideals F 𝔨).2 fun A hA =>
    eq_bot_iff.2 fun a ha => (LieSubmodule.mem_bot a).2 (hz a fun x => abelian_ideal_in_alg_closed_char_zero_brackets_trivially 𝔨 A hA a ha x)
  infer_instance

theorem complemented_lattice_of_group_action (hw : killing_implies_complemented_lattice) [CharZero F] {𝔲 : LieSubalgebra F (Matrix ι ι F)} (hu : IsKilling F 𝔲) (hk : 𝔨 ≤ 𝔲)
    (Γ : Subgroup (GL ι F)) (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (h_stability : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) : ComplementedLattice (LieSubmodule F 𝔨 (ι → F)) := by
  haveI := hw F 𝔲 hu (ι → F)
  refine complementedLattice_of_sSup_atoms_eq_top (socle_is_top_under_group_invariance 𝔨 hk Γ hΓ fun S hS x hx => ?_)
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro v _
    rw [Subsingleton.elim v 0]
    exact S.zero_mem
  refine h_stability S ?_ x hx
  calc ((fun γ : GL ι F => S.map γ.1.mulVecLin) '' Γ).encard ≤ ({S} : Set (Submodule F (ι → F))).encard :=
        Set.encard_le_encard (by rintro _ ⟨g, hg, rfl⟩; exact hS g hg)
    _ = 1 := Set.encard_singleton S
    _ ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos

end section_name_27

theorem killing_of_nilpotent_radical (hw : killing_implies_complemented_lattice) (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
    (𝔱 𝔥 𝔫 𝔲 : LieSubalgebra F (Matrix ι ι F)) (Γ : Subgroup (GL ι F)) (hu : LieAlgebra.IsKilling F 𝔲)
    (h1 : 𝔱 ≤ 𝔥) (h2 : 𝔥 ≤ 𝔫) (h3 : 𝔫 ≤ 𝔲) (h5 : ∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0)
    (reduction_coordinate_height_dichotomy : ∀ t ∈ 𝔱, (∀ x ∈ 𝔫, ⁅t, x⁆ = 0) → t = 0)
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔫, γ.1 * x * γ⁻¹.1 ∈ 𝔫)
    (h_stability : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) : LieAlgebra.IsKilling F 𝔫 := by
  haveI := complemented_lattice_of_group_action 𝔫 hw hu h3 Γ hΓ h_stability
  refine killing_of_center_is_trivial 𝔫 fun a ha => ?_
  have hat : a.1 ∈ 𝔱 := (h5 a.1 a.2).2 fun t ht => by
    simpa using congrArg Subtype.val (ha ⟨t, h2 (h1 ht)⟩)
  exact Subtype.ext (reduction_coordinate_height_dichotomy a.1 hat fun x hx => by
    have h' : ⁅x, a.1⁆ = 0 := by simpa using congrArg Subtype.val (ha ⟨x, hx⟩)
    rw [← lie_skew, h', neg_zero])

section h_section_name
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
attribute [local instance] lie_ring_module_of_matrix_subalgebra lie_module_of_matrix_subalgebra

def double_centralizer (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieSubalgebra F (Matrix ι ι F) where
  carrier := {z | (∀ x ∈ 𝔨, z * x = x * z) ∧ ∀ c : Matrix ι ι F, (∀ x ∈ 𝔨, c * x = x * c) → z * c = c * z}
  add_mem' := fun {a b} ha hb => ⟨fun x hx => by rw [add_mul, mul_add, ha.1 x hx, hb.1 x hx],
    fun c hc => by rw [add_mul, mul_add, ha.2 c hc, hb.2 c hc]⟩
  zero_mem' := ⟨fun x _ => by simp, fun c _ => by simp⟩
  smul_mem' := fun t {a} ha => ⟨fun x hx => by rw [smul_mul_assoc, mul_smul_comm, ha.1 x hx],
    fun c hc => by rw [smul_mul_assoc, mul_smul_comm, ha.2 c hc]⟩
  lie_mem' := fun {a b} ha hb => by
    have e : ⁅a, b⁆ = 0 := by rw [Ring.lie_def, ha.2 b hb.1, sub_self]
    rw [e]
    exact ⟨fun x _ => by simp, fun c _ => by simp⟩

theorem double_centralizer_commutative {𝔨 : LieSubalgebra F (Matrix ι ι F)} {a b : Matrix ι ι F} (ha : a ∈ double_centralizer 𝔨)
    (hb : b ∈ double_centralizer 𝔨) : a * b = b * a := ha.2 b hb.1

instance double_centralizer_is_abelian (𝔨 : LieSubalgebra F (Matrix ι ι F)) : IsLieAbelian (double_centralizer 𝔨) :=
  ⟨fun a b => Subtype.ext (by
    show ⁅a.1, b.1⁆ = 0
    rw [Ring.lie_def, double_centralizer_commutative a.2 b.2, sub_self])⟩

theorem double_centralizer_is_nilpotent (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieRing.IsNilpotent (double_centralizer 𝔨) := inferInstance
attribute [local instance] double_centralizer_is_nilpotent

theorem conjugation_preserves_commuting {g g' a b : Matrix ι ι F} (h1 : g * g' = 1) (h : a * b = b * a) :
    (g' * a * g) * (g' * b * g) = (g' * b * g) * (g' * a * g) := by
  have e : ∀ p q : Matrix ι ι F, (g' * p * g) * (g' * q * g) = g' * (p * q) * g := fun p q => by
    rw [show g' * p * g * (g' * q * g) = g' * p * (g * g') * q * g by simp only [mul_assoc], h1, mul_one]
    simp only [mul_assoc]
  rw [e, e, h]

theorem conjugation_inverse_identity {g g' : Matrix ι ι F} (h2 : g' * g = 1) (p : Matrix ι ι F) : g' * (g * p * g') * g = p := by
  rw [← mul_assoc, ← mul_assoc, h2, one_mul, mul_assoc, h2, mul_one]

theorem conjugation_preserves_double_centralizer {𝔨 : LieSubalgebra F (Matrix ι ι F)} {g g' : Matrix ι ι F} (h1 : g * g' = 1) (h2 : g' * g = 1)
    (hg : ∀ x ∈ 𝔨, g * x * g' ∈ 𝔨) (hg' : ∀ x ∈ 𝔨, g' * x * g ∈ 𝔨) {z : Matrix ι ι F} (hz : z ∈ double_centralizer 𝔨) :
    g' * z * g ∈ double_centralizer 𝔨 := by
  refine ⟨fun x hx => ?_, fun c hc => ?_⟩
  · have := conjugation_preserves_commuting h1 (hz.1 _ (hg x hx))
    rwa [conjugation_inverse_identity h2] at this
  · have hc' : ∀ x ∈ 𝔨, (g * c * g') * x = x * (g * c * g') := fun x hx => by
      have := conjugation_preserves_commuting h2 (hc _ (hg' x hx))
      rwa [conjugation_inverse_identity h1] at this
    have := conjugation_preserves_commuting h1 (hz.2 _ hc')
    rwa [conjugation_inverse_identity h2] at this

section
variable (𝔷 : LieSubalgebra F (Matrix ι ι F)) [LieRing.IsNilpotent 𝔷]

theorem gen_weight_space_membership (χ : 𝔷 → F) (v : ι → F) : v ∈ genWeightSpace (ι → F) χ ↔
    ∀ z : 𝔷, ∃ k : ℕ, ((z.1 - χ z • (1 : Matrix ι ι F)) ^ k) *ᵥ v = 0 := by
  rw [mem_genWeightSpace]
  refine forall_congr' fun z => exists_congr fun k => ?_
  show ((toEnd F 𝔷 (ι → F) z - χ z • (1 : Module.End F (ι → F))) ^ k) v = 0 ↔ _
  have e : toEnd F 𝔷 (ι → F) z - χ z • (1 : Module.End F (ι → F)) =
      Matrix.toLinAlgEquiv' (R := F) (n := ι) (z.1 - χ z • 1) := by
    rw [map_sub, map_smul, map_one]
    rfl
  rw [e, ← map_pow]
  rfl

omit [LieRing.IsNilpotent 𝔷] in
theorem weight_space_conjugation_transfer {g g' z : Matrix ι ι F} (h1 : g * g' = 1) (c : F) (k : ℕ) (v : ι → F) :
    ((z - c • (1 : Matrix ι ι F)) ^ k) *ᵥ (g *ᵥ v) = g *ᵥ (((g' * z * g - c • (1 : Matrix ι ι F)) ^ k) *ᵥ v) := by
  have hs : SemiconjBy g (g' * z * g - c • (1 : Matrix ι ι F)) (z - c • (1 : Matrix ι ι F)) := by
    unfold SemiconjBy
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, ← mul_assoc, ← mul_assoc, h1, one_mul]
  rw [mulVec_mulVec, mulVec_mulVec, (hs.pow_right k).eq]

theorem weight_space_conjugation_map {g g' : Matrix ι ι F} (h1 : g * g' = 1) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ z ∈ 𝔷, g' * z * g ∈ 𝔷) (χ : 𝔷 → F)
    {v : ι → F} (boolean_component_weight : v ∈ genWeightSpace (ι → F) χ) :
    g *ᵥ v ∈ genWeightSpace (ι → F) (fun z : 𝔷 => χ ⟨g' * z.1 * g, one_point_weighted_sum_probabilistic_independence_bounds z.1 z.2⟩) :=
  (gen_weight_space_membership 𝔷 _ _).2 fun z => by
    obtain ⟨k, hk⟩ := (gen_weight_space_membership 𝔷 χ v).1 boolean_component_weight ⟨g' * z.1 * g, one_point_weighted_sum_probabilistic_independence_bounds z.1 z.2⟩
    exact ⟨k, (weight_space_conjugation_transfer h1 _ k v).trans ((congrArg (g *ᵥ ·) hk).trans (mulVec_zero g))⟩
end

def double_centralizer_weight_space (𝔨 : LieSubalgebra F (Matrix ι ι F)) (χ : double_centralizer 𝔨 → F) : Submodule F (ι → F) :=
  (genWeightSpace (ι → F) χ).toSubmodule

theorem weight_space_invariant_under [CharZero F] {𝔨 𝔲 : LieSubalgebra F (Matrix ι ι F)} (Γ : Subgroup (GL ι F))
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (h_stability : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) (χ : double_centralizer 𝔨 → F) :
    ∀ x ∈ 𝔲, (double_centralizer_weight_space 𝔨 χ).map x.mulVecLin ≤ double_centralizer_weight_space 𝔨 χ := by
  classical
  by_cases h0 : double_centralizer_weight_space 𝔨 χ = ⊥
  · intro x _
    simp [h0]
  have hind : iSupIndep (double_centralizer_weight_space 𝔨) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace F (double_centralizer 𝔨) (ι → F))
  letI := hind.fintypeNeBotOfFiniteDimensional
  have hcard := hind.subtype_ne_bot_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hcard
  intro x hx
  refine h_stability (double_centralizer_weight_space 𝔨 χ) ?_ x hx
  calc ((fun γ : GL ι F => (double_centralizer_weight_space 𝔨 χ).map γ.1.mulVecLin) '' Γ).encard
      ≤ (Set.range fun i : {χ // double_centralizer_weight_space 𝔨 χ ≠ ⊥} => double_centralizer_weight_space 𝔨 i.1).encard := Set.encard_le_encard ?_
    _ ≤ (Set.univ : Set {χ // double_centralizer_weight_space 𝔨 χ ≠ ⊥}).encard := by rw [← Set.image_univ]; exact Set.encard_image_le _ _
    _ = Fintype.card {χ // double_centralizer_weight_space 𝔨 χ ≠ ⊥} := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    _ ≤ Fintype.card ι := by exact_mod_cast hcard
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ' : ∀ x ∈ 𝔨, (γ⁻¹ : GL ι F).1 * x * γ.1 ∈ 𝔨 := by simpa using hΓ γ⁻¹ (Γ.inv_mem hγ)
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ z ∈ double_centralizer 𝔨, (γ⁻¹ : GL ι F).1 * z * γ.1 ∈ double_centralizer 𝔨 := fun z hz =>
    conjugation_preserves_double_centralizer (Units.mul_inv γ) (Units.inv_mul γ) (hΓ γ hγ) hγ' hz
  have hZ' : ∀ z ∈ double_centralizer 𝔨, γ.1 * z * (γ⁻¹ : GL ι F).1 ∈ double_centralizer 𝔨 := fun z hz =>
    conjugation_preserves_double_centralizer (Units.inv_mul γ) (Units.mul_inv γ) hγ' (hΓ γ hγ) hz
  set χ' : double_centralizer 𝔨 → F := fun z => χ ⟨(γ⁻¹ : GL ι F).1 * z.1 * γ.1, one_point_weighted_sum_probabilistic_independence_bounds z.1 z.2⟩ with hχ'
  have hχ : (fun z : double_centralizer 𝔨 => χ' ⟨γ.1 * z.1 * (γ⁻¹ : GL ι F).1, hZ' z.1 z.2⟩) = χ := by
    funext z
    exact congrArg χ (Subtype.ext (conjugation_inverse_identity (Units.inv_mul γ) z.1))
  have he : (double_centralizer_weight_space 𝔨 χ).map γ.1.mulVecLin = double_centralizer_weight_space 𝔨 χ' := by
    apply le_antisymm
    · rintro _ ⟨v, boolean_component_weight, rfl⟩
      exact weight_space_conjugation_map (double_centralizer 𝔨) (Units.mul_inv γ) one_point_weighted_sum_probabilistic_independence_bounds χ boolean_component_weight
    · intro u hu
      refine ⟨(γ⁻¹ : GL ι F).1 *ᵥ u, ?_, ?_⟩
      · have := weight_space_conjugation_map (double_centralizer 𝔨) (Units.inv_mul γ) hZ' χ' hu
        rw [hχ] at this
        exact this
      · show γ.1 *ᵥ ((γ⁻¹ : GL ι F).1 *ᵥ u) = u
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have kernel_nonzero : double_centralizer_weight_space 𝔨 χ' ≠ ⊥ := by
    rw [← he]
    intro hb
    apply h0
    rw [eq_bot_iff]
    intro v boolean_component_weight
    have hm : γ.1.mulVecLin v ∈ (double_centralizer_weight_space 𝔨 χ).map γ.1.mulVecLin := ⟨v, boolean_component_weight, rfl⟩
    rw [hb, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact gl_mul_vec_lin_injective γ (hm.trans (map_zero _).symm)
  exact ⟨⟨χ', kernel_nonzero⟩, he.symm⟩

theorem semisimple_central_element_commutes [CharZero F] [IsAlgClosed F] {𝔨 𝔲 : LieSubalgebra F (Matrix ι ι F)} (Γ : Subgroup (GL ι F))
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (h_stability : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) {z : Matrix ι ι F} (hz : z ∈ double_centralizer 𝔨)
    (hs : Module.End.IsSemisimple (Matrix.toLin' z)) : ∀ x ∈ 𝔲, z * x = x * z := by
  intro x hx
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ (χ : double_centralizer 𝔨 → F) (v : ι → F), v ∈ genWeightSpace (ι → F) χ → z *ᵥ v = χ ⟨z, hz⟩ • v := by
    intro χ v boolean_component_weight
    have h1 : v ∈ (toEnd F (double_centralizer 𝔨) (ι → F) ⟨z, hz⟩).maxGenEigenspace (χ ⟨z, hz⟩) :=
      (Module.End.mem_maxGenEigenspace _ _ _).2 ((mem_genWeightSpace _ _ _).1 boolean_component_weight ⟨z, hz⟩)
    have hs' : (toEnd F (double_centralizer 𝔨) (ι → F) ⟨z, hz⟩).IsSemisimple := hs
    rw [hs'.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at h1
    exact h1
  have htop := iSup_genWeightSpace_eq_top F (double_centralizer 𝔨) (ι → F)
  have cubic_diophantine_bound_for_helper_fn : ∀ v : ι → F, z *ᵥ (x *ᵥ v) = x *ᵥ (z *ᵥ v) := by
    intro v
    have boolean_component_weight : v ∈ (⨆ χ : double_centralizer 𝔨 → F, genWeightSpace (ι → F) χ) := by
      rw [htop]
      exact LieSubmodule.mem_top v
    refine LieSubmodule.iSup_induction (fun χ => genWeightSpace (ι → F) χ)
      (motive := fun v => z *ᵥ (x *ᵥ v) = x *ᵥ (z *ᵥ v)) boolean_component_weight ?_ ?_ ?_
    · intro χ w hw
      have hxw : x *ᵥ w ∈ genWeightSpace (ι → F) χ := weight_space_invariant_under Γ hΓ h_stability χ x hx ⟨w, hw, rfl⟩
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting χ _ hxw, eval2_homogeneous_scaling_compatible_embedding_lifting χ w hw, mulVec_smul]
    · simp
    · intro a b ha hb
      simp only [mulVec_add, ha, hb]
  have e : Matrix.toLin' (z * x) = Matrix.toLin' (x * z) :=
    LinearMap.ext fun v => by simpa [mulVec_mulVec] using cubic_diophantine_bound_for_helper_fn v
  exact Matrix.toLin'.injective e

theorem semisimple_of_diagonalizable [CharZero F] {c : ℕ} {x : Matrix ι ι F} (h : bounded_representation_data c x) : Module.End.IsSemisimple (Matrix.toLin' x) := by
  have hp : Polynomial.aeval x (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C (i : F))) = 0 := by
    have h' : Polynomial.aeval x (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0 := h
    rw [← Polynomial.aeval_map_algebraMap F] at h'
    simpa [Polynomial.map_prod] using h'
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := ∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C (i : F))) ?_ ?_
  · apply Polynomial.Separable.squarefree
    rw [Polynomial.separable_prod_X_sub_C_iff']
    intro a _ b _ e
    exact_mod_cast e
  · have := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := F) (n := ι)).toAlgHom x
      (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C (i : F)))
    rw [hp, map_zero] at this
    exact this

theorem semisimple_of_commutative_spanned_by_diagonalizable [CharZero F] {𝔱 : LieSubalgebra F (Matrix ι ι F)} (hab : ∀ s ∈ 𝔱, ∀ t ∈ 𝔱, s * t = t * s)
    (exists_integer_valued_element_sharing_kernel : 𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, bounded_representation_data c x}) {x : Matrix ι ι F} (hx : x ∈ 𝔱) :
    Module.End.IsSemisimple (Matrix.toLin' x) := by
  have hle : Submodule.span F {x ∈ 𝔱 | ∃ c, bounded_representation_data c x} ≤ 𝔱.toSubmodule := Submodule.span_le.2 fun y hy => hy.1
  have hx' := exists_integer_valued_element_sharing_kernel hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨_, c, hc⟩ := hy
    exact semisimple_of_diagonalizable hc
  | zero =>
    rw [map_zero]
    exact Module.End.isSemisimple_zero
  | add a b ha hb iha ihb =>
    rw [map_add]
    refine Module.End.IsSemisimple.add_of_commute ?_ iha ihb
    exact (map_mul (Matrix.toLinAlgEquiv' (R := F) (n := ι)) a b).symm.trans
      ((congrArg _ (hab a (hle ha) b (hle hb))).trans (map_mul _ b a))
  | smul t a ha iha =>
    rw [map_smul]
    exact Module.End.IsSemisimple_smul t iha

end h_section_name

theorem killing_of_cartan_chain (hw : killing_implies_complemented_lattice) (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
    (𝔱 𝔥 𝔫 𝔲 : LieSubalgebra F (Matrix ι ι F)) (Γ : Subgroup (GL ι F)) (hu : LieAlgebra.IsKilling F 𝔲)
    (h1 : 𝔱 ≤ 𝔥) (h2 : 𝔥 ≤ 𝔫) (h3 : 𝔫 ≤ 𝔲) (h4 : 𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, bounded_representation_data c x})
    (h5 : ∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) (reduction_coordinate_height_dichotomy : ∀ t ∈ 𝔱, (∀ x ∈ 𝔫, ⁅t, x⁆ = 0) → t = 0)
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔥, γ.1 * x * γ⁻¹.1 ∈ 𝔥)
    (h_stability : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) : LieAlgebra.IsKilling F 𝔥 := by
  have hab : ∀ s ∈ 𝔱, ∀ t ∈ 𝔱, s * t = t * s := fun s hs t ht => by
    have e : t * s - s * t = 0 := by simpa [Ring.lie_def] using (h5 s (h2 (h1 hs))).1 hs t ht
    exact (sub_eq_zero.1 e).symm
  haveI := complemented_lattice_of_group_action 𝔥 hw hu (h2.trans h3) Γ hΓ h_stability
  refine killing_of_center_is_trivial 𝔥 fun a ha => ?_
  have directed_by_r : ∀ x ∈ 𝔥, a.1 * x = x * a.1 := fun x hx => by
    have e : x * a.1 - a.1 * x = 0 := by simpa [Ring.lie_def] using congrArg Subtype.val (ha ⟨x, hx⟩)
    exact (sub_eq_zero.1 e).symm
  have hat : a.1 ∈ 𝔱 := (h5 a.1 (h2 a.2)).2 fun t ht => by
    rw [Ring.lie_def, directed_by_r t (h1 ht), sub_self]
  have one_point_weighted_sum_probabilistic_independence_bounds : a.1 ∈ double_centralizer 𝔥 := ⟨directed_by_r, fun c hc => (hc a.1 a.2).symm⟩
  have hu' := semisimple_central_element_commutes Γ hΓ h_stability one_point_weighted_sum_probabilistic_independence_bounds (semisimple_of_commutative_spanned_by_diagonalizable hab h4 hat)
  exact Subtype.ext (reduction_coordinate_height_dichotomy a.1 hat fun x hx => by rw [Ring.lie_def, hu' x (h3 hx), sub_self])

section section_main_2
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

theorem semisimple_double_bracket_zero [CharZero F] [IsAlgClosed F] {t : Matrix ι ι F} (ht : Module.End.IsSemisimple (Matrix.toLin' t))
    {x : Matrix ι ι F} (h : ⁅t, ⁅t, x⁆⁆ = 0) : ⁅t, x⁆ = 0 := by
  set y := ⁅t, x⁆ with hy
  have h_bound_97 : t * y = y * t := by
    have := h
    rw [Ring.lie_def, sub_eq_zero] at this
    exact this
  have boolean_component_weight : ∀ μ : F, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' t) μ, y *ᵥ v = 0 := by
    intro μ v boolean_component_weight
    have hv' : t *ᵥ v = μ • v := by simpa using Module.End.mem_eigenspace_iff.1 boolean_component_weight
    have e1 : y *ᵥ v = t *ᵥ (x *ᵥ v) - μ • (x *ᵥ v) := by
      rw [hy, Ring.lie_def, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv', mulVec_smul]
    have e2 : t *ᵥ (y *ᵥ v) = μ • (y *ᵥ v) := by
      rw [mulVec_mulVec, h_bound_97, ← mulVec_mulVec, hv', mulVec_smul]
    have hm : x *ᵥ v ∈ Module.End.maxGenEigenspace (Matrix.toLin' t) μ := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨2, ?_⟩
      rw [pow_two, Module.End.mul_apply]
      have a1 : (Matrix.toLin' t - μ • (1 : Module.End F (ι → F))) (x *ᵥ v) = y *ᵥ v := by
        rw [e1]
        simp
      rw [a1]
      simp [e2]
    rw [ht.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at hm
    rw [e1]
    have : t *ᵥ (x *ᵥ v) = μ • (x *ᵥ v) := by simpa using hm
    rw [this, sub_self]
  have htop := ht.iSup_eigenspace_eq_top
  have cubic_diophantine_bound_for_helper_fn : ∀ v, y *ᵥ v = 0 := by
    intro v
    have cons_le_sum_pairs : v ∈ ⨆ μ : F, Module.End.eigenspace (Matrix.toLin' t) μ := by
      rw [htop]
      exact Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun v => y *ᵥ v = 0) _ cons_le_sum_pairs (fun μ w hw => boolean_component_weight μ w hw) (by simp) ?_
    intro a b ha hb
    rw [mulVec_add, ha, hb, add_zero]
  exact Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using cubic_diophantine_bound_for_helper_fn v)

abbrev cartan_comap (𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)) : LieSubalgebra F 𝔫 := 𝔱.comap 𝔫.incl

theorem cartan_subalgebra_of_self_centralizing [CharZero F] [IsAlgClosed F] {𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)} (h : 𝔱 ≤ 𝔫)
    (exists_integer_valued_element_sharing_kernel : 𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, bounded_representation_data c x})
    (h5 : ∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) : (cartan_comap 𝔱 𝔫).IsCartanSubalgebra := by
  have hab : ∀ s ∈ 𝔱, ∀ t ∈ 𝔱, s * t = t * s := fun s hs t ht => by
    have e : t * s - s * t = 0 := by simpa [Ring.lie_def] using (h5 s (h hs)).1 hs t ht
    exact (sub_eq_zero.1 e).symm
  haveI : IsLieAbelian (cartan_comap 𝔱 𝔫) := ⟨fun a b => by
    apply Subtype.ext
    apply Subtype.ext
    show a.1.1 * b.1.1 - b.1.1 * a.1.1 = 0
    rw [hab a.1.1 a.2 b.1.1 b.2, sub_self]⟩
  refine ⟨inferInstance, le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)⟩
  rw [LieSubalgebra.mem_normalizer_iff'] at hx
  show x.1 ∈ 𝔱
  refine (h5 x.1 x.2).2 fun t ht => ?_
  have hm : ⁅t, x.1⁆ ∈ 𝔱 := hx ⟨t, h ht⟩ ht
  have h2 : ⁅t, ⁅t, x.1⁆⁆ = 0 := by
    rw [Ring.lie_def, hab t ht _ hm, sub_self]
  exact semisimple_double_bracket_zero (semisimple_of_commutative_spanned_by_diagonalizable hab exists_integer_valued_element_sharing_kernel ht) h2
end section_main_2

section sec_name
variable {F ι : Type} [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
attribute [local instance] lie_ring_module_of_matrix_subalgebra lie_module_of_matrix_subalgebra

theorem commuting_projection_complement {p q : Submodule F (ι → F)} (hpq : IsCompl p q) (f : Module.End F (ι → F))
    (hp : ∀ v ∈ p, f v ∈ p) (hq : ∀ v ∈ q, f v ∈ q) : f * p.projection q hpq = p.projection q hpq * f := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (show v ∈ p ⊔ q by rw [hpq.sup_eq_top]; exact Submodule.mem_top)
  simp only [Module.End.mul_apply, map_add, Submodule.projection_apply_of_mem_left hpq ha,
    Submodule.projection_apply_of_mem_right hpq hb, Submodule.projection_apply_of_mem_left hpq (hp a ha),
    Submodule.projection_apply_of_mem_right hpq (hq b hb), map_zero, add_zero]

variable (𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)) [(cartan_comap 𝔱 𝔫).IsCartanSubalgebra]
local notation "𝐇" => cartan_comap 𝔱 𝔫

theorem genWeightSpace_mem_iff (μ : 𝐇 → F) (v : ι → F) : v ∈ genWeightSpace (ι → F) μ ↔
    ∀ h : 𝐇, ∃ k : ℕ, ((h.1.1 - μ h • (1 : Matrix ι ι F)) ^ k) *ᵥ v = 0 := by
  rw [mem_genWeightSpace]
  refine forall_congr' fun h => exists_congr fun k => ?_
  show ((toEnd F 𝐇 (ι → F) h - μ h • (1 : Module.End F (ι → F))) ^ k) v = 0 ↔ _
  have e : toEnd F 𝐇 (ι → F) h - μ h • (1 : Module.End F (ι → F)) =
      Matrix.toLinAlgEquiv' (R := F) (n := ι) (h.1.1 - μ h • 1) := by
    rw [map_sub, map_smul, map_one]
    rfl
  rw [e, ← map_pow]
  rfl

def weightSpace_sum (S : Set (𝐇 → F)) : Submodule F (ι → F) := ⨆ μ ∈ S, (genWeightSpace (ι → F) μ).toSubmodule

theorem weightSpace_complement_decomposition (S : Set (𝐇 → F)) : IsCompl (weightSpace_sum 𝔱 𝔫 S) (weightSpace_sum 𝔱 𝔫 Sᶜ) := by
  have hind : iSupIndep fun μ : 𝐇 → F => (genWeightSpace (ι → F) μ).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace F 𝐇 (ι → F))
  refine ⟨hind.disjoint_biSup_biSup disjoint_compl_right, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  have htop : (⨆ μ : 𝐇 → F, (genWeightSpace (ι → F) μ).toSubmodule) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top F 𝐇 (ι → F), LieSubmodule.top_toSubmodule]
  rw [← htop]
  refine iSup_le fun μ => ?_
  by_cases h : μ ∈ S
  · exact le_sup_of_le_left (le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) h)
  · exact le_sup_of_le_right (le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) (show μ ∈ Sᶜ from h))

theorem weightSpace_invariant_under_sigma (S : Set (𝐇 → F)) (f : Module.End F (ι → F)) (σ : (𝐇 → F) → (𝐇 → F))
    (hσ : ∀ μ, σ μ ∈ S ↔ μ ∈ S)
    (hf : ∀ μ, ∀ v ∈ genWeightSpace (ι → F) μ, f v ∈ genWeightSpace (ι → F) (σ μ)) :
    (∀ v ∈ weightSpace_sum 𝔱 𝔫 S, f v ∈ weightSpace_sum 𝔱 𝔫 S) ∧ ∀ v ∈ weightSpace_sum 𝔱 𝔫 Sᶜ, f v ∈ weightSpace_sum 𝔱 𝔫 Sᶜ := by
  have key : ∀ T : Set (𝐇 → F), (∀ μ, σ μ ∈ T ↔ μ ∈ T) → weightSpace_sum 𝔱 𝔫 T ≤ (weightSpace_sum 𝔱 𝔫 T).comap f :=
    fun T hT => iSup₂_le fun μ hμ v boolean_component_weight =>
      le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) ((hT μ).2 hμ) (hf μ v boolean_component_weight)
  exact ⟨fun v boolean_component_weight => key S hσ boolean_component_weight, fun v boolean_component_weight => key Sᶜ (fun μ => not_congr (hσ μ)) boolean_component_weight⟩

def weightProjection_matrix (S : Set (𝐇 → F)) : Matrix ι ι F :=
  LinearMap.toMatrix' ((weightSpace_sum 𝔱 𝔫 S).projection (weightSpace_sum 𝔱 𝔫 Sᶜ) (weightSpace_complement_decomposition 𝔱 𝔫 S))

theorem weightProjection_matrix_toLin (S : Set (𝐇 → F)) : Matrix.toLin' (weightProjection_matrix 𝔱 𝔫 S) =
    (weightSpace_sum 𝔱 𝔫 S).projection (weightSpace_sum 𝔱 𝔫 Sᶜ) (weightSpace_complement_decomposition 𝔱 𝔫 S) :=
  Matrix.toLin'_toMatrix' _

theorem weightProjection_commutes_with_weight_shifter (S : Set (𝐇 → F)) (x : Matrix ι ι F) (σ : (𝐇 → F) → (𝐇 → F)) (hσ : ∀ μ, σ μ ∈ S ↔ μ ∈ S)
    (hf : ∀ μ, ∀ v ∈ genWeightSpace (ι → F) μ, x *ᵥ v ∈ genWeightSpace (ι → F) (σ μ)) :
    weightProjection_matrix 𝔱 𝔫 S * x = x * weightProjection_matrix 𝔱 𝔫 S := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, weightProjection_matrix_toLin]
  obtain ⟨h1, h2⟩ := weightSpace_invariant_under_sigma 𝔱 𝔫 S (Matrix.toLin' x) σ hσ (fun μ v boolean_component_weight => by simpa using hf μ v boolean_component_weight)
  exact (commuting_projection_complement _ _ h1 h2).symm

theorem weightProjection_semisimple (S : Set (𝐇 → F)) : Module.End.IsSemisimple (Matrix.toLin' (weightProjection_matrix 𝔱 𝔫 S)) := by
  classical
  rw [weightProjection_matrix_toLin]
  set p := (weightSpace_sum 𝔱 𝔫 S).projection (weightSpace_sum 𝔱 𝔫 Sᶜ) (weightSpace_complement_decomposition 𝔱 𝔫 S) with hp
  have fiber_product_construction : p * p = p := LinearMap.ext fun v =>
    Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ v)
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := ∏ i ∈ ({0, 1} : Finset F), (Polynomial.X - Polynomial.C i)) ?_ ?_
  · apply Polynomial.Separable.squarefree
    rw [Polynomial.separable_prod_X_sub_C_iff']
    exact Set.injOn_id _
  · rw [Finset.prod_pair zero_ne_one]
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_zero, sub_zero, map_one]
    rw [mul_sub, mul_one, fiber_product_construction, sub_self]
end sec_name

section section_name_100
variable {F ι : Type} [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
attribute [local instance] lie_ring_module_of_matrix_subalgebra lie_module_of_matrix_subalgebra
variable (𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)) [(cartan_comap 𝔱 𝔫).IsCartanSubalgebra]
local notation "𝐇" => cartan_comap 𝔱 𝔫

def lieSubmodule_from_subalgebra (𝔥 : LieSubalgebra F (Matrix ι ι F)) (h1 : 𝔱 ≤ 𝔥) : LieSubmodule F 𝐇 𝔫 where
  carrier := {y | y.1 ∈ 𝔥}
  add_mem' := fun ha hb => 𝔥.add_mem ha hb
  zero_mem' := 𝔥.zero_mem
  smul_mem' := fun c _ ha => 𝔥.smul_mem c ha
  lie_mem := fun {h _} hy => 𝔥.lie_mem (h1 h.2) hy

def root_space_additive_subgroup (𝔥 : LieSubalgebra F (Matrix ι ι F)) : AddSubgroup (𝐇 → F) :=
  AddSubgroup.closure {χ | ∃ e ∈ rootSpace 𝐇 χ, e ≠ 0 ∧ e.1 ∈ 𝔥}

def weight_coset (𝔥 : LieSubalgebra F (Matrix ι ι F)) (μ₀ : 𝐇 → F) : Set (𝐇 → F) := {μ | μ - μ₀ ∈ root_space_additive_subgroup 𝔱 𝔫 𝔥}

theorem coset_translation (𝔥 : LieSubalgebra F (Matrix ι ι F)) (μ₀ χ : 𝐇 → F) (hχ : χ ∈ root_space_additive_subgroup 𝔱 𝔫 𝔥) (μ : 𝐇 → F) :
    χ + μ ∈ weight_coset 𝔱 𝔫 𝔥 μ₀ ↔ μ ∈ weight_coset 𝔱 𝔫 𝔥 μ₀ := by
  show χ + μ - μ₀ ∈ root_space_additive_subgroup 𝔱 𝔫 𝔥 ↔ μ - μ₀ ∈ root_space_additive_subgroup 𝔱 𝔫 𝔥
  rw [add_sub_assoc]
  exact (root_space_additive_subgroup 𝔱 𝔫 𝔥).add_mem_cancel_left hχ

theorem weight_coset_in_lie_subalgebra (𝔥 : LieSubalgebra F (Matrix ι ι F)) (h1 : 𝔱 ≤ 𝔥) (h2 : 𝔥 ≤ 𝔫) (μ₀ : 𝐇 → F) :
    weightProjection_matrix 𝔱 𝔫 (weight_coset 𝔱 𝔫 𝔥 μ₀) ∈ double_centralizer 𝔥 := by
  refine ⟨fun x hx => ?_, fun c hc => ?_⟩
  · have hX : (⟨x, h2 hx⟩ : 𝔫) ∈ lieSubmodule_from_subalgebra 𝔱 𝔫 𝔥 h1 := hx
    rw [LieModule.eq_iSup_inf_genWeightSpace (N := lieSubmodule_from_subalgebra 𝔱 𝔫 𝔥 h1)] at hX
    exact LieSubmodule.iSup_induction _
      (motive := fun y : 𝔫 => weightProjection_matrix 𝔱 𝔫 (weight_coset 𝔱 𝔫 𝔥 μ₀) * y.1 = y.1 * weightProjection_matrix 𝔱 𝔫 (weight_coset 𝔱 𝔫 𝔥 μ₀)) hX
      (fun χ y hy => by
        obtain ⟨h_19, third_component_2⟩ := (LieSubmodule.mem_inf _ _ _).1 hy
        by_cases hy0 : y = 0
        · subst hy0
          simp
        refine weightProjection_commutes_with_weight_shifter 𝔱 𝔫 _ y.1 (fun μ => (χ : 𝐇 → F) + μ)
          (coset_translation 𝔱 𝔫 𝔥 μ₀ χ (AddSubgroup.subset_closure ⟨y, third_component_2, hy0, h_19⟩)) ?_
        intro μ v boolean_component_weight
        exact lie_mem_genWeightSpace_of_mem_genWeightSpace third_component_2 boolean_component_weight)
      (by simp)
      (fun a b ha hb => by
        show weightProjection_matrix 𝔱 𝔫 _ * (a.1 + b.1) = (a.1 + b.1) * weightProjection_matrix 𝔱 𝔫 _
        rw [mul_add, add_mul, ha, hb])
  · refine weightProjection_commutes_with_weight_shifter 𝔱 𝔫 _ c (fun μ => μ) (fun μ => Iff.rfl) ?_
    intro μ v boolean_component_weight
    show c *ᵥ v ∈ genWeightSpace (ι → F) μ
    rw [genWeightSpace_mem_iff] at boolean_component_weight ⊢
    intro h
    obtain ⟨k, hk⟩ := boolean_component_weight h
    refine ⟨k, ?_⟩
    have hcomm : Commute c (h.1.1 - μ h • (1 : Matrix ι ι F)) := by
      unfold Commute SemiconjBy
      rw [mul_sub, sub_mul, hc h.1.1 (h1 h.2), mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [mulVec_mulVec, ← (hcomm.pow_right k).eq, ← mulVec_mulVec, hk, mulVec_zero]

theorem weight_in_root_subgroup (𝔥 : LieSubalgebra F (Matrix ι ι F))
    (hP : ∀ μ₀ : 𝐇 → F, ∀ x ∈ 𝔫, weightProjection_matrix 𝔱 𝔫 (weight_coset 𝔱 𝔫 𝔥 μ₀) * x = x * weightProjection_matrix 𝔱 𝔫 (weight_coset 𝔱 𝔫 𝔥 μ₀))
    (α : Weight F 𝐇 𝔫) : (α : 𝐇 → F) ∈ root_space_additive_subgroup 𝔱 𝔫 𝔥 := by
  obtain ⟨e, he, he0⟩ := α.exists_ne_zero
  have hex : ∃ μ : 𝐇 → F, ∃ w ∈ genWeightSpace (ι → F) μ, e.1 *ᵥ w ≠ 0 := by
    by_contra hno
    push_neg at hno
    apply he0
    have cubic_diophantine_bound_for_helper_fn : ∀ v : ι → F, e.1 *ᵥ v = 0 := by
      intro v
      have boolean_component_weight : v ∈ ⨆ μ : 𝐇 → F, genWeightSpace (ι → F) μ := by
        rw [iSup_genWeightSpace_eq_top F 𝐇 (ι → F)]
        exact LieSubmodule.mem_top v
      exact LieSubmodule.iSup_induction _ (motive := fun v => e.1 *ᵥ v = 0) boolean_component_weight (fun μ w hw => hno μ w hw)
        (mulVec_zero _) (fun a b ha hb => by rw [mulVec_add, ha, hb, add_zero])
    apply Subtype.ext
    exact Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using cubic_diophantine_bound_for_helper_fn v)
  obtain ⟨μ, w, hw, e_x_times_x_minus_one⟩ := hex
  by_contra hα
  have hμ : μ ∈ weight_coset 𝔱 𝔫 𝔥 μ := by
    show μ - μ ∈ root_space_additive_subgroup 𝔱 𝔫 𝔥
    rw [sub_self]
    exact zero_mem _
  have w_in_s : w ∈ weightSpace_sum 𝔱 𝔫 (weight_coset 𝔱 𝔫 𝔥 μ) :=
    le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) hμ hw
  have h_not_le : e.1 *ᵥ w ∈ weightSpace_sum 𝔱 𝔫 (weight_coset 𝔱 𝔫 𝔥 μ)ᶜ := by
    refine le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule)
      (show (α : 𝐇 → F) + μ ∈ (weight_coset 𝔱 𝔫 𝔥 μ)ᶜ from ?_) (lie_mem_genWeightSpace_of_mem_genWeightSpace he hw)
    intro hm
    apply hα
    have : (α : 𝐇 → F) + μ - μ ∈ root_space_additive_subgroup 𝔱 𝔫 𝔥 := hm
    simpa using this
  have hc := congrArg (fun M => M *ᵥ w) (hP μ e.1 e.2)
  rw [← mulVec_mulVec, ← mulVec_mulVec] at hc
  have p1 : weightProjection_matrix 𝔱 𝔫 (weight_coset 𝔱 𝔫 𝔥 μ) *ᵥ w = w := by
    have := congrArg (fun f => f w) (weightProjection_matrix_toLin 𝔱 𝔫 (weight_coset 𝔱 𝔫 𝔥 μ))
    simp only [Matrix.toLin'_apply] at this
    rw [this]
    exact Submodule.projection_apply_of_mem_left _ w_in_s
  have p2 : weightProjection_matrix 𝔱 𝔫 (weight_coset 𝔱 𝔫 𝔥 μ) *ᵥ (e.1 *ᵥ w) = 0 := by
    have := congrArg (fun f => f (e.1 *ᵥ w)) (weightProjection_matrix_toLin 𝔱 𝔫 (weight_coset 𝔱 𝔫 𝔥 μ))
    simp only [Matrix.toLin'_apply] at this
    rw [this]
    exact Submodule.projection_apply_of_mem_right _ h_not_le
  rw [p1, p2] at hc
  exact e_x_times_x_minus_one hc.symm
end section_name_100

section section_name_77
theorem root_sum_closure {ι K M N : Type} [Fintype ι] [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced] (S : Set ι)
    (hneg : ∀ i ∈ S, ∀ k, P.root k = -P.root i → k ∈ S)
    (bound_add_diophantine_approximation_bounds_7 : ∀ i ∈ S, ∀ j ∈ S, ∀ k, P.root k = P.root i + P.root j → k ∈ S) :
    ∀ (l : List ι), (∀ j ∈ l, j ∈ S) → ∀ i, P.root i = (l.map P.root).sum → i ∈ S := by
  classical
  let B := P.posRootForm ℤ
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  intro hl i hi
  have hsum : B.posForm ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩
      ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩ =
      (l.map fun j => B.posForm ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩
        ⟨P.root j, Submodule.subset_span (Set.mem_range_self j)⟩).sum := by
    apply (algebraMap ℤ K).injective_int
    rw [B.algebraMap_posForm, map_list_sum, List.map_map]
    simp only [Function.comp_def, B.algebraMap_posForm]
    show B.form (P.root i) (P.root i) = _
    rw [hi, map_list_sum, List.map_map]
    rfl
  have hpos := B.zero_lt_posForm_apply_root i
  rw [hsum] at hpos
  have aux : ∀ l' : List ℤ, (∀ x ∈ l', x ≤ 0) → l'.sum ≤ 0 := fun l' h => by
    induction l' with
    | nil => simp
    | cons a t ih =>
      rw [List.sum_cons]
      exact add_nonpos (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
  obtain ⟨j, hjl, hj⟩ : ∃ j ∈ l, 0 < P.pairingIn ℤ i j := by
    by_contra hno
    push_neg at hno
    have : (l.map fun j => B.posForm ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩
        ⟨P.root j, Submodule.subset_span (Set.mem_range_self j)⟩).sum ≤ 0 :=
      aux _ fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact (B.posForm_apply_root_root_le_zero_iff i j).2 (hno j hj)
    exact absurd hpos (not_lt.2 this)
  by_cases hij : i = j
  · exact hij ▸ hl j hjl
  obtain ⟨k, hk⟩ := P.root_sub_root_mem_of_pairingIn_pos hj hij
  have dg_deg_bot_eq := List.perm_cons_erase hjl
  have hk' : P.root k = ((l.erase j).map P.root).sum := by
    rw [hk, hi, (dg_deg_bot_eq.map P.root).sum_eq, List.map_cons, List.sum_cons, add_sub_cancel_left]
  have hlen : (l.erase j).length < n := by
    rw [← hn, List.length_erase_of_mem hjl]
    exact Nat.pred_lt (List.length_pos_of_mem hjl).ne'
  have h_local_property := ih _ hlen (l.erase j) rfl (fun x hx => hl x (List.mem_of_mem_erase hx)) k hk'
  exact bound_add_diophantine_approximation_bounds_7 k h_local_property j (hl j hjl) i (by rw [hk]; abel)
end section_name_77

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.Box_g6_eval

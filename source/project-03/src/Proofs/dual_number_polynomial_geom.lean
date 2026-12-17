module
public import Proofs.frobenius_descent_data

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting.polynomial_formal_smoothness

open Polynomial TrivSqZeroExt

variable {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B'] [CommRing R']
  [CharP R' 2]

noncomputable def dual_number_derivation (R : Type) [CommRing R] [CharP R 2] :
    Derivation R (DualNumber R) (DualNumber R) :=
  Derivation.mk' ((Algebra.linearMap R (DualNumber R)).comp (sndHom R R)) fun a b => by
    ext
    · simp [algebraMap_eq_inl, add_comm, mul_comm]
    · have h : (2 : R) = 0 := CharTwo.two_eq_zero
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, sndHom_apply, algebraMap_eq_inl,
        snd_inl, smul_eq_mul, snd_add, DualNumber.snd_mul, fst_inl, mul_zero, zero_add]
      linear_combination (-(a.snd * b.snd)) * h

theorem dual_number_derivation_apply (z : DualNumber R) : dual_number_derivation R z = inl z.snd := rfl

noncomputable def dual_number_eval_ring_hom (π : B →+* R) : B[X] →+* DualNumber R :=
  eval₂RingHom ((algebraMap R (DualNumber R)).comp π) DualNumber.eps

theorem kaehler_diff_polynomial_expand (v : B[X]) :
    KaehlerDifferential.D B B[X] v = derivative' v • KaehlerDifferential.D B B[X] X := by
  simpa using (KaehlerDifferential.D B B[X]).map_aeval v X

noncomputable def polynomial_dual_number_geometry (π : B →+* R) : geometric_setup_linear_recurrence_and_polynomial_bounds 1 0 1 Unit B B[X] R (DualNumber R) where
  base := π
  red := dual_number_eval_ring_hom π
  residue_map_coe_eq_residue b := by simp [dual_number_eval_ring_hom]
  injective := inl_injective
  adjoin_range_eq_top := by
    refine top_unique fun z _ => ?_
    have hz : z = algebraMap R _ z.fst + z.snd • dual_number_eval_ring_hom π X := by
      ext <;> simp [dual_number_eval_ring_hom, algebraMap_eq_inl]
    rw [hz]
    exact add_mem (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self X)) _)
  lt := one_pos
  jacobian_alg_hom _ := ⊤
  adjoin_subalgebra _ := ⊤
  overlap _ _ := ⊤
  pole _ := 1
  origin := ()
  in_O _ := trivial
  pole_order := rfl
  red_in_teichmuller_prod _ _ _ := trivial
  teichmuller_overlap _ _ := le_rfl
  teich_overlap _ _ := le_rfl
  exists_unit _ _ := ⟨1, trivial, isUnit_one, trivial⟩
  h_jacobian_transfer _ _ _ _ := ⟨1, trivial, trivial, 1, trivial, by simp⟩
  smooth _ := .of_equiv Subalgebra.topEquiv.symm
  derivation_family _ := derivative'
  field _ := dual_number_derivation R
  field_red_commutes _ v := by
    induction v using Polynomial.induction_on with
    | C a => simp [dual_number_eval_ring_hom, dual_number_derivation_apply, algebraMap_eq_inl]
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial m a h =>
      have hX : dual_number_derivation R (dual_number_eval_ring_hom π X) = dual_number_eval_ring_hom π (derivative' X) := by
        simp [dual_number_eval_ring_hom, dual_number_derivation_apply]
      rw [pow_succ, ← mul_assoc, map_mul, Derivation.leibniz, Derivation.leibniz, h, hX]
      simp
  field_preserves_product _ _ _ _ := trivial
  coframe _ := KaehlerDifferential.D B B[X] X
  expand v := by simpa using kaehler_diff_polynomial_expand v
  dual _ a := ⟨1, fun _ => 1, fun _ => X, fun _ => ⟨trivial, trivial⟩, fun b => by
    simp [Subsingleton.elim a b]⟩
  cech h _ := ⟨0, fun _ => trivial⟩

def dual_number_map {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') :
    DualNumber A →+* DualNumber A' where
  toFun z := inl (φ z.fst) + inr (φ z.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

noncomputable def polynomial_dual_number_morphism (π : B →+* R) (π' : B' →+* R') (ψ : B →+* B') (φ : R →+* R')
    (h : ∀ b, π' (ψ b) = φ (π b)) : (polynomial_dual_number_geometry π).strong_morphism_of_descent_data (polynomial_dual_number_geometry π') where
  onBase := ψ
  ring_hom_3 := mapRingHom ψ
  map_coeff_addHom := φ
  onFun := dual_number_map φ
  matrix := 1
  h_base_compat b := by simp
  map_alg_hom_2 r := by ext <;> simp [algebraMap_eq_inl, dual_number_map]
  red_preserved v := by
    have : (dual_number_eval_ring_hom π').comp (mapRingHom ψ) = (dual_number_map φ).comp (dual_number_eval_ring_hom π) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;>
        ext <;> simp [dual_number_eval_ring_hom, dual_number_map, algebraMap_eq_inl, h]
    exact DFunLike.congr_fun this v
  jacobian_hom_mem _ _ _ := trivial
  maps_tpp _ _ _ := trivial
  pole_map_eq _ := map_one _
  field_action_eq b z := by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    ext <;> simp [polynomial_dual_number_geometry, dual_number_derivation_apply, dual_number_map]

theorem polynomial_in_addsubgroup_closure (v : B[X]) :
    v ∈ AddSubgroup.closure
      (⋃ d : ℤ, {w : B[X] | ∃ (m : ℕ) (b : B), d = m ∧ w = monomial m b}) := by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => exact add_mem ha hb
  | monomial m b => exact AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨m, m, b, rfl, rfl⟩)

noncomputable def filtered_subalgebra_def (π : B →+* R) : (polynomial_dual_number_geometry π).graded_torsor_data where
  graded_torsor_sets d := {_b | d = 0}
  degree d := {w | ∃ (m : ℕ) (b : B), d = m ∧ w = monomial m b}
  algebraMap_mem _ b hb := ⟨0, b, hb, rfl⟩
  closure_eq_top_x := top_unique fun _ _ => AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨0, rfl⟩)
  degrees_span := top_unique fun v _ => polynomial_in_addsubgroup_closure v
  h_jacobian_alg_hom _ v _ := by simpa [polynomial_dual_number_geometry] using polynomial_in_addsubgroup_closure v
  twist V _ ξ τ := ⟨eval₂RingHom (ξ.comp C) (τ * ξ X), by
    rintro _ _ ⟨m, b, rfl, rfl⟩
    rw [coe_eval₂RingHom, eval₂_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [RingHom.comp_apply, map_mul, map_pow, zpow_natCast, Units.val_pow_eq_pow_val]
    ring⟩

noncomputable def dual_number_component_extraction (π : B →+* R) : (polynomial_dual_number_geometry π).dual_basis_data_structure_descent_data_morphisms_pole_submodules Unit Bool where
  func _ := ⟨DualNumber.eps, fun _ => trivial⟩
  form l := (cond l (fstHom R R R).toLinearMap (sndHom R R)) ∘ₗ
    (LinearMap.proj 0) ∘ₗ (polynomial_dual_number_geometry π).triple_from_pair.subtype

theorem dual_number_span_condition (π : B →+* R) : (dual_number_component_extraction π).matrix_split_data := by
  refine ⟨fun l => ⟨fun _ => cond l 1 DualNumber.eps, fun _ _ _ => trivial⟩, fun η => ?_⟩
  ext a <;> simp [dual_number_component_extraction, Subsingleton.elim a 0]

noncomputable def comm_ring_polynomial_derivative_structure (O : Type) [CommRing O] :
    kaehler_derivation_splitting O (fun _ : Unit => (X : O[X])) 1 where
  part _ := derivative'
  h_part_identity _ _ := by simp
  expand b := by simpa using kaehler_diff_polynomial_expand b

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting.polynomial_formal_smoothness

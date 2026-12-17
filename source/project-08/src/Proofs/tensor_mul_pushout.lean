import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace pushout_main_theorem
open scoped TensorProduct
open IntermediateField Module

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K']

def mul : k' ⊗[k] K →ₐ[k'] K' :=
  Algebra.TensorProduct.lift (Algebra.ofId k' K') (IsScalarTower.toAlgHom k K K')
    (fun _ _ => Commute.all _ _)

@[simp] lemma tensor_mul_tmul (c : k') (x : K) :
    (mul (k := k) (K := K) (k' := k') (K' := K')) (c ⊗ₜ x) =
      algebraMap k' K' c * algebraMap K K' x := by
  simp [mul]

lemma alg_hom_to_field_injective {A : Type} [CommRing A] [Algebra k' A] (hA : IsField A)
    (f : A →ₐ[k'] K') : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun a ha => by_contra fun h => ?_
  obtain ⟨b, hb⟩ := hA.mul_inv_cancel h
  have := congrArg f hb
  rw [map_mul, ha, zero_mul, map_one] at this
  exact zero_ne_one this

lemma alg_hom_field_range_closed_under_inv {A : Type} [CommRing A] [Algebra k' A] (hA : IsField A) (f : A →ₐ[k'] K') :
    ∀ y ∈ f.range, y⁻¹ ∈ f.range := by
  rintro _ ⟨a, rfl⟩
  by_cases ha : a = 0
  · subst ha; exact ⟨0, by simp⟩
  · obtain ⟨b, hb⟩ := hA.mul_inv_cancel ha
    refine ⟨b, eq_inv_of_mul_eq_one_right ?_⟩
    rw [← map_mul, hb, map_one]

lemma tensor_mul_bijective (halg : Algebra.IsAlgebraic k k') [IsDomain (k' ⊗[k] K)]
    (hadj : adjoin k' (Set.range (algebraMap K K')) = ⊤) :
    Function.Bijective (mul (k := k) (K := K) (k' := k') (K' := K')) := by
  have hF : IsField (k' ⊗[k] K) :=
    Algebra.TensorProduct.isField_of_isAlgebraic k k' K (Or.inl halg)
  refine ⟨alg_hom_to_field_injective hF _, fun y => ?_⟩
  have hle : adjoin k' (Set.range (algebraMap K K')) ≤
      (mul (k := k) (K := K) (k' := k') (K' := K')).range.toIntermediateField
        (alg_hom_field_range_closed_under_inv hF _) := by
    rw [adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact (AlgHom.mem_range _).2 ⟨1 ⊗ₜ x, by simp⟩
  rw [hadj] at hle
  exact (AlgHom.mem_range _).1 (hle (IntermediateField.mem_top (x := y)))

lemma pushout_from_adjoin_and_isdomain (halg : Algebra.IsAlgebraic k k') [IsDomain (k' ⊗[k] K)]
    (hadj : adjoin k' (Set.range (algebraMap K K')) = ⊤) : Algebra.IsPushout k K k' K' :=
  Algebra.IsPushout.symm ⟨IsBaseChange.of_equiv
    (AlgEquiv.ofBijective _ (tensor_mul_bijective halg hadj)).toLinearEquiv fun x => by simp⟩

lemma kernel_derivation_subfield [PerfectField k] (geom_structure : perfect_field_integrally_closed_property) (hK : purely_transcendental k K)
    (halg : Algebra.IsAlgebraic k k') (hadj : adjoin k' (Set.range (algebraMap K K')) = ⊤)
    (x : K') (hx : IsAlgebraic k' x) : ∃ c : k', algebraMap k' K' c = x := by
  have : IsDomain (k' ⊗[k] K) := geom_structure k K hK.1 hK k'
  have hP : Algebra.IsPushout k k' K K' := (pushout_from_adjoin_and_isdomain halg hadj).symm
  have : IsScalarTower k (k'⟮x⟯) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional k' (k'⟮x⟯) := adjoin.finiteDimensional hx.isIntegral
  have := halg
  have : Algebra.IsAlgebraic k (k'⟮x⟯) := Algebra.IsAlgebraic.trans k k' (k'⟮x⟯)
  have : IsDomain ((k'⟮x⟯) ⊗[k] K) := geom_structure k K hK.1 hK (k'⟮x⟯)
  have obtain_second_component : adjoin (k'⟮x⟯) (Set.range (algebraMap K K')) = ⊤ := by
    rw [eq_top_iff]
    have : adjoin k' (Set.range (algebraMap K K')) ≤
        (adjoin (k'⟮x⟯) (Set.range (algebraMap K K'))).restrictScalars k' := by
      rw [adjoin_le_iff]
      exact subset_adjoin (k'⟮x⟯) _
    exact fun y _ => this (hadj ▸ IntermediateField.mem_top)
  have h2 : Algebra.IsPushout k (k'⟮x⟯) K K' := (pushout_from_adjoin_and_isdomain inferInstance obtain_second_component).symm
  have h3 : Algebra.IsPushout k' (k'⟮x⟯) K' K' :=
    (Algebra.IsPushout.comp_iff k k' K K' (T := k'⟮x⟯) (T' := K')).1 h2
  have h5 : finrank k' (k'⟮x⟯) = 1 := by
    rw [← Module.finrank_baseChange (R := K'), h3.symm.out.equiv.finrank_eq, Module.finrank_self]
  have reduction_coordinate_height_dichotomy : k'⟮x⟯ = ⊥ := IntermediateField.finrank_eq_one_iff.1 h5
  have : x ∈ (⊥ : IntermediateField k' K') := reduction_coordinate_height_dichotomy ▸ mem_adjoin_simple_self k' x
  exact IntermediateField.mem_bot.1 this

lemma aevalAeval_in_adjoin (φ : K) (y : k⟮φ⟯) :
    algebraMap K K' (y : K) ∈ k'⟮algebraMap K K' φ⟯ := by
  have hle : k⟮φ⟯ ≤ IntermediateField.comap (IsScalarTower.toAlgHom k K K')
      ((k'⟮algebraMap K K' φ⟯).restrictScalars k) := by
    rw [adjoin_simple_le_iff]
    exact mem_adjoin_simple_self k' (algebraMap K K' φ)
  exact hle y.2

lemma quotient_index (halg : Algebra.IsAlgebraic k k') [IsDomain (k' ⊗[k] K)]
    (hadj : adjoin k' (Set.range (algebraMap K K')) = ⊤) (φ : K) (hφ : Transcendental k φ) :
    Transcendental k' (algebraMap K K' φ) ∧
      finrank k'⟮algebraMap K K' φ⟯ K' = finrank k⟮φ⟯ K := by
  have := halg
  refine ⟨fun h => hφ ?_, ?_⟩
  · exact (isAlgebraic_algebraMap_iff (algebraMap K K').injective).1 (h.restrictScalars k)
  let ι : k⟮φ⟯ →ₐ[k] K := IsScalarTower.toAlgHom k (k⟮φ⟯) K
  let m0 : k' ⊗[k] k⟮φ⟯ →ₐ[k'] K' := (mul (k := k) (K := K) (k' := k') (K' := K')).comp
    (Algebra.TensorProduct.map (AlgHom.id k' k') ι)
  have is_unit_preserved_under_ring_map : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k' k') ι) := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := k') ι.toLinearMap
      Subtype.val_injective
    have heq : ⇑(Algebra.TensorProduct.map (AlgHom.id k' k') ι) = ⇑(ι.toLinearMap.lTensor k') := by
      funext a
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul c y => simp
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [heq]; exact h
  have hm0 : Function.Injective m0 := (tensor_mul_bijective halg hadj).1.comp is_unit_preserved_under_ring_map
  have : IsDomain (k' ⊗[k] k⟮φ⟯) := hm0.isDomain m0.toRingHom
  have hF : IsField (k' ⊗[k] k⟮φ⟯) :=
    Algebra.TensorProduct.isField_of_isAlgebraic k k' (k⟮φ⟯) (Or.inl halg)
  have tensor_map_formula : ∀ (c : k') (y : k⟮φ⟯), m0 (c ⊗ₜ y) = algebraMap k' K' c * algebraMap K K' y := by
    intro c y; simp [m0, ι]
  have hmem : ∀ a, m0 a ∈ (k'⟮algebraMap K K' φ⟯).toSubalgebra := by
    intro a
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul c y =>
      rw [tensor_map_formula]
      exact mul_mem (_root_.algebraMap_mem _ c) (aevalAeval_in_adjoin φ y)
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  have hsurj : ∀ y ∈ k'⟮algebraMap K K' φ⟯, y ∈ m0.range := by
    intro y hy
    have hle : k'⟮algebraMap K K' φ⟯ ≤ m0.range.toIntermediateField (alg_hom_field_range_closed_under_inv hF m0) := by
      rw [adjoin_simple_le_iff]
      exact (AlgHom.mem_range _).2 ⟨1 ⊗ₜ ⟨φ, mem_adjoin_simple_self k φ⟩, by simp [tensor_map_formula]⟩
    exact hle hy
  let e : k' ⊗[k] k⟮φ⟯ ≃ₐ[k'] k'⟮algebraMap K K' φ⟯ := AlgEquiv.ofBijective
    (m0.codRestrict (k'⟮algebraMap K K' φ⟯).toSubalgebra hmem)
    ⟨fun a b h => hm0 (congrArg Subtype.val h), fun y => by
      obtain ⟨a, ha⟩ := (AlgHom.mem_range _).1 (hsurj y y.2)
      exact ⟨a, Subtype.ext ha⟩⟩
  have he : ∀ a, (e a : K') = m0 a := fun _ => rfl
  letI : Algebra (k⟮φ⟯) (k' ⊗[k] k⟮φ⟯) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra (k⟮φ⟯) (k'⟮algebraMap K K' φ⟯) :=
    (e.toRingHom.comp (algebraMap (k⟮φ⟯) (k' ⊗[k] k⟮φ⟯))).toAlgebra
  have : IsScalarTower (k⟮φ⟯) (k'⟮algebraMap K K' φ⟯) K' :=
    IsScalarTower.of_algebraMap_eq fun y => by
      change _ = ((e (1 ⊗ₜ y) : k'⟮algebraMap K K' φ⟯) : K')
      rw [he, tensor_map_formula, map_one, one_mul]; rfl
  have : IsScalarTower k (k⟮φ⟯) (k'⟮algebraMap K K' φ⟯) :=
    IsScalarTower.of_algebraMap_eq fun r => Subtype.ext <| by
      change algebraMap k K' r = ((e (1 ⊗ₜ algebraMap k (k⟮φ⟯) r) : _) : K')
      rw [he, tensor_map_formula, map_one, one_mul]
      simp [← IsScalarTower.algebraMap_apply]
  have hL : Algebra.IsPushout k (k⟮φ⟯) k' (k'⟮algebraMap K K' φ⟯) :=
    (Algebra.IsPushout.of_equiv e rfl).symm
  have : IsScalarTower k (k'⟮algebraMap K K' φ⟯) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hR : Algebra.IsPushout (k⟮φ⟯) K (k'⟮algebraMap K K' φ⟯) K' :=
    (Algebra.IsPushout.comp_iff k (k⟮φ⟯) k' (k'⟮algebraMap K K' φ⟯) (T := K) (T' := K')).1
      (pushout_from_adjoin_and_isdomain halg hadj)
  rw [← hR.symm.out.equiv.finrank_eq, Module.finrank_baseChange]

end

end pushout_main_theorem

theorem pushout_main_theorem : prop_g_pushout_preservation_implication := by
  intro _ geom_structure k K k' K' _ _ _ _ _ _ _ _ _ _ _ _ hK halg hadj
  have := geom_structure k K hK.1 hK k'
  have total_coeff_degree := pushout_main_theorem.quotient_index (K' := K') halg hadj
  refine ⟨pushout_main_theorem.pushout_from_adjoin_and_isdomain halg hadj,
    ⟨?_, pushout_main_theorem.kernel_derivation_subfield geom_structure hK halg hadj⟩, total_coeff_degree⟩
  obtain ⟨t, ht, hfin⟩ := hK.1
  obtain ⟨ht', h_deriv_degree_le⟩ := total_coeff_degree t ht
  refine ⟨_, ht', Module.finite_of_finrank_pos ?_⟩
  rw [h_deriv_degree_le]
  exact Module.finrank_pos

end bounded_height_framework.smooth_proper_integral_curve

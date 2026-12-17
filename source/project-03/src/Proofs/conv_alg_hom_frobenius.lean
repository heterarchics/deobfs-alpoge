import Proofs.spec_frobenius_torsion

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField smooth_frame_approximation_height_bounds

namespace convergent_alg_hom_properties

lemma conv_alg_hom_single_pow {K L G : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup G]
    (f : WithConv (AddMonoidAlgebra K G →ₐ[K] L)) (m : ℕ) (x : G) :
    (f ^ m) (AddMonoidAlgebra.single x 1) = f (AddMonoidAlgebra.single x 1) ^ m := by
  induction m with
  | zero => simp [AlgHom.convOne_apply]
  | succ m ih => rw [pow_succ, AddMonoidAlgebra.convMul_algHom_single_one, ih, pow_succ]

lemma conv_alg_hom_ext {K L : Type} [Field K] [Field L] [Algebra K L] (r : ℕ)
    (f g : WithConv (AddMonoidAlgebra K (Fin r → ℤ) →ₐ[K] L))
    (h : ∀ i, f (AddMonoidAlgebra.single (Pi.single i 1) 1) =
      g (AddMonoidAlgebra.single (Pi.single i 1) 1)) : f = g := by
  apply WithConv.ofConv_injective
  let u : WithConv (AddMonoidAlgebra K (Fin r → ℤ) →ₐ[K] L) → ((Fin r → ℤ) →+ Additive Lˣ) :=
    fun f => MonoidHom.toAdditiveRight
      ((f.ofConv : AddMonoidAlgebra K (Fin r → ℤ) →* L).comp (AddMonoidAlgebra.of K _)).toHomUnits
  have hu : u f = u g := by
    refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
    have hx : (Pi.single i x : Fin r → ℤ) = x • Pi.single i 1 := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [hx, map_zsmul, map_zsmul]
    congr 1
    apply Units.ext
    exact h i
  apply AddMonoidAlgebra.algHom_ext
  case single_zero_left => exact Subsingleton.elim (α := K →ₐ[K] L) _ _
  intro x
  have := congrArg (fun w => ((Additive.toMul (w x) : Lˣ) : L)) hu
  simpa [u] using this

lemma conv_alg_hom_torsion_finite {K L : Type} [Field K] [Field L] [Algebra K L] (r n : ℕ) (hn : n ≠ 0) :
    {f : WithConv (AddMonoidAlgebra K (Fin r → ℤ) →ₐ[K] L) | f ^ n = 1}.Finite := by
  classical
  have hS : {x : L | x ^ n = 1}.Finite :=
    (Polynomial.nthRoots n (1 : L)).toFinset.finite_toSet.subset fun x hx => by
      simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)] using hx
  let F : WithConv (AddMonoidAlgebra K (Fin r → ℤ) →ₐ[K] L) → (Fin r → L) :=
    fun f i => f (AddMonoidAlgebra.single (Pi.single i 1) 1)
  have hF : Injective F := fun f g h => conv_alg_hom_ext r f g fun i => congrFun h i
  refine Set.Finite.of_finite_image ?_ hF.injOn
  refine (Set.Finite.pi (t := fun _ => {x : L | x ^ n = 1}) fun _ => hS).subset ?_
  rintro _ ⟨f, hf, rfl⟩ i -
  change F f i ^ n = 1
  simp only [F, ← conv_alg_hom_single_pow, (show f ^ n = 1 from hf), AlgHom.convOne_apply]
  simp

lemma spec_base_change_injective {k Ω Ω' : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω]
    [Algebra k Ω'] [Algebra Ω Ω'] [IsScalarTower k Ω Ω'] (X : Over (Spec (.of k))) :
    Injective fun P : spec k Ω ⟶ X => spec_map_of_ring_hom_galois_stabilizer_spec (IsScalarTower.toAlgHom k Ω Ω') ≫ P := by
  intro P Q h
  have hff : (CommRingCat.ofHom (algebraMap Ω Ω')).hom.FaithfullyFlat :=
    (RingHom.faithfullyFlat_algebraMap_iff).mpr inferInstance
  obtain ⟨_, _⟩ := (flat_and_surjective_SpecMap_iff _).mpr hff
  have : Epi (Spec.map (CommRingCat.ofHom (algebraMap Ω Ω'))) := Flat.epi_of_flat_of_surjective _
  ext1
  have h' : Spec.map (CommRingCat.ofHom (algebraMap Ω Ω')) ≫ P.left =
      Spec.map (CommRingCat.ofHom (algebraMap Ω Ω')) ≫ Q.left := congrArg CommaMorphism.left h
  exact (cancel_epi _).1 h'

end convergent_alg_hom_properties

theorem ring_hom_pullback_implies_connected_frobenius : main_implication_g := by
  intro h_exists_base k _ T n ⟨r, ⟨e⟩⟩ hn Ω _ _
  let Ω' := AlgebraicClosure Ω
  let emb : AlgebraicClosure k →ₐ[k] Ω' := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure k) Ω' := emb.toRingHom.toAlgebra
  have h_next_component : ∀ c : k, algebraMap (AlgebraicClosure k) Ω' (algebraMap k _ c) = algebraMap k Ω' c :=
    emb.commutes
  refine Set.Finite.of_finite_image ?_ ((convergent_alg_hom_properties.spec_base_change_injective (Ω' := Ω') T.X).injOn)
  refine Set.Finite.subset (s := {P : spec k Ω' ⟶ T.X | P ^ n = 1}) ?_ ?_
  swap
  · rintro _ ⟨P, hP, rfl⟩
    have hP' : P ^ n = 1 := hP
    show (_ ≫ P) ^ n = 1
    rw [← MonObj.comp_pow, hP']
    simp
  obtain ⟨φ, -⟩ := h_exists_base k (AlgebraicClosure k) (algebraMap k _) T (Spec (.of Ω'))
    (Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure k) Ω')))
    (Spec.map (CommRingCat.ofHom (algebraMap k Ω'))) (by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext c
      exact h_next_component c)
  let teichmuller_lift_zero_teichmuller_lift_aggregation : (map_graded_complex (algebraMap k (AlgebraicClosure k)) T).X ≅
      (finite_etale_cover_from_add_monoid_algebra (AlgebraicClosure k) r).X := (Grp.forget _).mapIso e
  have : IsMonHom teichmuller_lift_zero_teichmuller_lift_aggregation.hom := inferInstanceAs (IsMonHom e.hom.hom.hom)
  let ψ := Hom.mulEquivCongrRight teichmuller_lift_zero_teichmuller_lift_aggregation
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure k) Ω'))))
  let χ := (Spec.mapMulEquiv (R := AlgebraicClosure k) (T := Ω')
    (S := AddMonoidAlgebra (AlgebraicClosure k) (Fin r → ℤ))).trans (ψ.symm.trans φ)
  refine ((convergent_alg_hom_properties.conv_alg_hom_torsion_finite (K := AlgebraicClosure k) (L := Ω') r n hn).image χ).subset ?_
  intro P hP
  refine ⟨χ.symm P, ?_, χ.apply_symm_apply P⟩
  show (χ.symm P) ^ n = 1
  rw [← map_pow, (show P ^ n = 1 from hP), map_one]

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

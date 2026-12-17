import Proofs.spec_frobenius_torsion

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField smooth_frame_approximation_height_bounds

namespace parametrized_height_bounds

variable {k : Type} [Field k]

lemma spec_preserves_composition {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) :
    spec_map_of_ring_hom_galois_stabilizer_spec ψ ≫ spec_map_of_ring_hom_galois_stabilizer_spec φ = spec_map_of_ring_hom_galois_stabilizer_spec (ψ.comp φ) := by
  apply Over.OverMorphism.ext
  simp only [spec_map_of_ring_hom_galois_stabilizer_spec, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma frobenius_commutes_with_spectrum_map [Fintype k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (ψ : R →ₐ[k] S) (m : ℕ) : iterated_frobenius k S m ≫ spec_map_of_ring_hom_galois_stabilizer_spec ψ = spec_map_of_ring_hom_galois_stabilizer_spec ψ ≫ iterated_frobenius k R m := by
  rw [iterated_frobenius, iterated_frobenius, spec_preserves_composition, spec_preserves_composition]
  congr 1
  ext a
  simp only [AlgHom.comp_apply]
  induction m generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [_root_.pow_succ, AlgHom.mul_apply, FiniteField.frobeniusAlgHom_apply, ← map_pow, ih]

lemma spectrum_map_cancellation {A L R : Type} [CommRing A] [CommRing L] [CommRing R] (i : A →+* L)
    (hi : Injective i) (t : Spec (.of A) ⟶ Spec (.of R)) (a : R →+* A)
    (h : Spec.map (CommRingCat.ofHom i) ≫ t = Spec.map (CommRingCat.ofHom (i.comp a))) :
    t = Spec.map (CommRingCat.ofHom a) := by
  rw [← Spec.map_preimage t] at h ⊢
  rw [← Spec.map_comp, Spec.map_inj] at h
  rw [Spec.map_inj]
  ext r
  apply hi
  have := congr_arg (fun φ => φ.hom r) h
  simpa using this

lemma root_of_unity_in_valuation_subring_frobenius_spectrum_lifts {K : Type} [Field K] (O : ValuationSubring K) (y : K) (q : ℕ) (hq : 2 ≤ q)
    (h : y ^ q = y) : y ∈ O := by
  rcases O.mem_or_inv_mem y with hy | hy
  · exact hy
  · by_cases h0 : y = 0
    · rw [h0]; exact zero_mem O
    · have h2 : y * y ^ (q - 2) = 1 := by
        have h3 : y ^ (q - 2) * y * y = 1 * y := by
          rw [_root_.one_mul, ← _root_.pow_succ, ← _root_.pow_succ]
          convert h using 2
          omega
        rw [_root_.mul_comm]; exact mul_right_cancel₀ h0 h3
      rw [eq_inv_of_mul_eq_one_left h2, ← _root_.inv_pow]
      exact pow_mem hy _

end parametrized_height_bounds

open parametrized_height_bounds in
theorem valuation_lift_frobenius_implies_frobenius_factorization : lift_preserves_height_bound := by
  intro h_field_embedding h_inj_result symplectic_faithful k Ω _ _ _ _ _ B m P hm
  let X := B.toOver.left
  have hx : X.fromSpecStalk (genericPoint X) ≫ B.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k B.functionField_abelian_scheme_morphisms)) := by
    have h1 := AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv (CommRingCat.of k)
    calc X.fromSpecStalk _ ≫ B.toOver.hom
        = X.fromSpecStalk _ ≫ B.toOver.hom ≫ (Spec (.of k)).toSpecΓ ≫
            Spec.map (Scheme.ΓSpecIso _).inv := by rw [h1, Category.comp_id]
      _ = _ := by
        rw [Scheme.toSpecΓ_naturality_assoc, Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp,
          ← Spec.map_comp]
        rfl
  let x : spec k B.functionField_abelian_scheme_morphisms ⟶ B.toOver := Over.homMk (X.fromSpecStalk (genericPoint X)) hx
  obtain ⟨j, hj⟩ := symplectic_faithful k B m x hm rfl

  obtain ⟨x0, pair_zero_eq_encode_decode_state, hP⟩ : ∃ (x0 : X) (pair_zero_eq_encode_decode_state : X.presheaf.stalk x0 ⟶ CommRingCat.of Ω),
      Spec.map pair_zero_eq_encode_decode_state ≫ X.fromSpecStalk x0 = P.left :=
    ⟨_, _, Scheme.Spec_stalkClosedPointTo_fromSpecStalk P.left⟩
  let i : X.presheaf.stalk x0 →+* B.functionField_abelian_scheme_morphisms :=
    algebraMap (X.presheaf.stalk x0) X.functionField
  have hi : Injective i := IsFractionRing.injective (X.presheaf.stalk x0) X.functionField
  have hiS : Spec.map (CommRingCat.ofHom i) ≫ X.fromSpecStalk x0 =
      X.fromSpecStalk (genericPoint X) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x0)
  obtain ⟨O, e, hO, he⟩ := h_field_embedding (X.presheaf.stalk x0) B.functionField_abelian_scheme_morphisms Ω (j.toRingHom.comp i)
    pair_zero_eq_encode_decode_state.hom (j.toRingHom.injective.comp hi)
  have hk : ∀ c : k, algebraMap k B.functionField_abelian_scheme_morphisms c ∈ O := fun c =>
    root_of_unity_in_valuation_subring_frobenius_spectrum_lifts O _ (Fintype.card k) Fintype.one_lt_card
      (by rw [← map_pow, FiniteField.pow_card])
  let _ : Algebra k O := ((algebraMap k B.functionField_abelian_scheme_morphisms).codRestrict O hk).toAlgebra
  have _ : IsScalarTower k O B.functionField_abelian_scheme_morphisms := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨eval_option_sum, hxt⟩ := (h_inj_result k O B.functionField_abelian_scheme_morphisms B.toOver B.proper).2 x
  let g : X.presheaf.stalk x0 →+* O := (j.toRingHom.comp i).codRestrict O hO
  have hgi : CommRingCat.ofHom g ≫ CommRingCat.ofHom (algebraMap O B.functionField_abelian_scheme_morphisms) =
      CommRingCat.ofHom i ≫ CommRingCat.ofHom (j : B.functionField_abelian_scheme_morphisms →+* B.functionField_abelian_scheme_morphisms) := by
    ext a; rfl
  have hz : Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 ≫ B.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k O)) := by
    apply spectrum_map_cancellation (algebraMap O B.functionField_abelian_scheme_morphisms) Subtype.val_injective
    rw [← Spec.map_comp_assoc, hgi, Spec.map_comp_assoc, reassoc_of% hiS, hx, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    ext c
    exact j.commutes c

  let z : spec k O ⟶ B.toOver :=
    Over.homMk (Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0)
      ((Category.assoc _ _ _).trans hz)
  have hPz : Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 =
      P.left := by
    rw [← Spec.map_comp_assoc, ← hP]
    congr 2
    ext a
    exact he a
  have coroot_commutes_with_other_e : ∀ c, e (algebraMap k O c) = algebraMap k Ω c := by
    have h1 : Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom (algebraMap k O)) =
        Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
      calc _ = (Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom g) ≫
            X.fromSpecStalk x0) ≫ B.toOver.hom := by rw [← hz]; simp only [Category.assoc]
        _ = _ := by rw [hPz]; exact Over.w P
    rw [← Spec.map_comp, Spec.map_inj] at h1
    intro c
    exact congr_arg (fun φ => φ.hom c) h1
  let e' : O →ₐ[k] Ω := { e with commutes' := coroot_commutes_with_other_e }
  have h_x_not_in_t : spec_map_of_ring_hom_galois_stabilizer_spec (IsScalarTower.toAlgHom k O B.functionField_abelian_scheme_morphisms) ≫ eval_option_sum = x := hxt
  have apply_single_index : spec_map_of_ring_hom_galois_stabilizer_spec (IsScalarTower.toAlgHom k O B.functionField_abelian_scheme_morphisms) ≫ z = spec_map_of_ring_hom_galois_stabilizer_spec j ≫ x := by
    apply Over.OverMorphism.ext
    show Spec.map (CommRingCat.ofHom (algebraMap O B.functionField_abelian_scheme_morphisms)) ≫
        Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 =
      Spec.map (CommRingCat.ofHom (j : B.functionField_abelian_scheme_morphisms →+* B.functionField_abelian_scheme_morphisms)) ≫
        X.fromSpecStalk (genericPoint X)
    rw [← hiS, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hgi]
  have E2 : spec_map_of_ring_hom_galois_stabilizer_spec e' ≫ z = P := Over.OverMorphism.ext hPz
  have lie_adjugation_intertwining : iterated_frobenius k O m ≫ eval_option_sum = z * eval_option_sum := by
    apply (h_inj_result k O B.functionField_abelian_scheme_morphisms B.toOver B.proper).1
    show spec_map_of_ring_hom_galois_stabilizer_spec (IsScalarTower.toAlgHom k O B.functionField_abelian_scheme_morphisms) ≫ iterated_frobenius k O m ≫ eval_option_sum =
      spec_map_of_ring_hom_galois_stabilizer_spec (IsScalarTower.toAlgHom k O B.functionField_abelian_scheme_morphisms) ≫ (z * eval_option_sum)
    rw [← Category.assoc, ← frobenius_commutes_with_spectrum_map, Category.assoc, h_x_not_in_t, hj, MonObj.comp_mul, apply_single_index, h_x_not_in_t]
  refine ⟨spec_map_of_ring_hom_galois_stabilizer_spec e' ≫ eval_option_sum, ?_⟩
  rw [← Category.assoc, frobenius_commutes_with_spectrum_map, Category.assoc, lie_adjugation_intertwining, MonObj.comp_mul, E2]

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

import Proofs.scheme_section_evaluation_2

namespace vanishing_ideal_cone_geometry

open CategoryTheory AlgebraicGeometry Limits MvPolynomial galois_stabilizer_arithmetic axiom_bundle
variable {K Ω : Type} [Field K] [Field Ω] {X T : Over (Spec (.of K))} {e : K →+* Ω} {S : Set (spec e ⟶ T)}
namespace homogeneous_injective_system

section
variable {R R' : Type} [CommRing R] [CommRing R'] {Y : Scheme.{0}} {U V : Y.Opens} {P : Spec (.of R) ⟶ Y}

noncomputable def scheme_morphism_to_affine_chart (P : Spec (.of R) ⟶ Y) (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) ⟶ .of R :=
  P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom

theorem ev_eq_z (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : ev P U s = scheme_morphism_to_affine_chart P h s := dif_pos h

theorem factorization_into_roots (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) : Spec.map (scheme_morphism_to_affine_chart P h) ≫ hU.fromSpec = P := by
  rw [scheme_morphism_to_affine_chart, Spec.map_comp, Category.assoc,
    hU.SpecMap_appLE_fromSpec P (isAffineOpen_top _) h, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

theorem ev_restrict_compatible (i : V ≤ U) (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(Y, U)) :
    ev P V (Y.presheaf.map (homOfLE i).op s) = ev P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := fun x hx => i (h hx)
  rw [ev_eq_z h, ev_eq_z h', scheme_morphism_to_affine_chart, scheme_morphism_to_affine_chart, ← P.map_appLE h (homOfLE i).op]
  rfl

theorem lift_to_extended_index {A : CommRingCat.{0}} {hU : IsAffineOpen U} {y : Y ⟶ Spec A} {k : A ⟶ Γ(Y, U)}
    (hk : Spec.map k = hU.fromSpec ≫ y) (h : ⊤ ≤ P ⁻¹ᵁ U) {e : A ⟶ .of R}
    (he : P ≫ y = Spec.map e) : k ≫ scheme_morphism_to_affine_chart P h = e :=
  Spec.map_injective (by rw [Spec.map_comp, hk, ← Category.assoc, factorization_into_roots, he])

end

section
variable {Y : Scheme.{0}} {U : Y.Opens} {P : Spec (.of Ω) ⟶ Y} {M : Set (Spec (.of Ω) ⟶ Y)}

theorem top_le_preimage_iff_mem : ⊤ ≤ P ⁻¹ᵁ U ↔ P default ∈ U :=
  ⟨fun h => h (Set.mem_univ _), fun h x _ => by rwa [Subsingleton.elim x default]⟩

theorem ev_nonzero (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ ev P U s ≠ 0 := by
  have e := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq] at e
  rw [← e, ev, dif_pos h]
  refine ⟨fun a z => ?_, fun a => ?_⟩
  · rw [map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1] at z
    rw [z, Scheme.basicOpen_zero] at a
    exact a (Set.mem_univ default)
  · exact (Scheme.basicOpen_of_isUnit _ ((isUnit_map_iff
      (Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv _).1 (IsUnit.mk0 _ a))).ge

theorem cone_finite_set_vanishing [IsReduced Y] (hM : n_fibering_set M) {s : Γ(Y, U)}
    (h : ∀ Q ∈ M, ⊤ ≤ Q ⁻¹ᵁ U → ev Q U s = 0) : s = 0 := by
  refine eq_zero_of_basicOpen_eq_bot s (by_contra fun n => ?_)
  obtain ⟨Q, a, b⟩ := hM Set.univ (Y.basicOpen s) isClosed_univ (Y.basicOpen s).2
    (by simpa using (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 n)
  have c : ⊤ ≤ Q ⁻¹ᵁ Y.basicOpen s := top_le_preimage_iff_mem.2 (b ⟨_, rfl⟩).2
  have d : ⊤ ≤ Q ⁻¹ᵁ U := fun x hx => Y.basicOpen_le s (c hx)
  exact (ev_nonzero d s).1 c (h Q a d)

theorem ext' [IsReduced Y] (hM : n_fibering_set M) {W Z B : Scheme.{0}} (i : W ⟶ Y) [IsOpenImmersion i]
    (z : Z ⟶ B) [IsSeparated z] {f g : W ⟶ Z} (e : f ≫ z = g ≫ z)
    (h : ∀ q : Spec (.of Ω) ⟶ W, q ≫ i ∈ M → q ≫ f = q ≫ g) : f = g := by
  have := isReduced_of_isOpenImmersion i
  suffices IsDominant (equalizer.ι f g) from
    ext_of_isDominant_of_isSeparated z e (equalizer.ι f g) (equalizer.condition _ _)
  refine ⟨dense_iff_inter_open.2 fun O hO ⟨x, hx⟩ => ?_⟩
  obtain ⟨Q, a, b⟩ := hM Set.univ (i '' O) isClosed_univ (i.isOpenEmbedding.isOpenMap O hO)
    ⟨_, trivial, x, hx, rfl⟩
  have r : Set.range Q ⊆ Set.range i := fun y hy => Set.image_subset_range _ _ (b hy).2
  have l := IsOpenImmersion.lift_fac i Q r
  obtain ⟨y, hy, e'⟩ := (b ⟨default, rfl⟩).2
  refine ⟨y, hy, equalizer.lift _ (h _ (l.symm ▸ a)) default, i.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, equalizer.lift_ι_assoc, l, e']

theorem lift_concat [IsReduced Y] (hM : n_fibering_set M) {I : Type} {A : I → Scheme.{0}} (i : ∀ a, A a ⟶ Y)
    [∀ a, IsOpenImmersion (i a)] (hi : ∀ Q ∈ M, ∃ a, Q default ∈ Set.range (i a))
    {Z B : Scheme.{0}} (z : Z ⟶ B) [IsSeparated z] {y : Y ⟶ B} (g : ∀ a, A a ⟶ Z)
    (e : ∀ a, g a ≫ z = i a ≫ y)
    (h : ∀ Q ∈ M, ∀ a b q q', q ≫ i a = Q → q' ≫ i b = Q → q ≫ g a = q' ≫ g b) :
    ∃ f : Y ⟶ Z, f ≫ z = y ∧ ∀ a, i a ≫ f = g a := by
  let 𝒰 : Y.OpenCover :=
    { I₀ := I, X := A, f := i
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => by_contra fun n => ?_, inferInstance⟩
        obtain ⟨Q, a, b⟩ := hM (⋃ a, Set.range (i a))ᶜ Set.univ
          (isOpen_iUnion fun a => (i a).isOpenEmbedding.isOpen_range).isClosed_compl isOpen_univ
          ⟨x, fun m => n (Set.mem_iUnion.1 m), trivial⟩
        exact (b ⟨default, rfl⟩).1 (Set.mem_iUnion.2 (hi Q a)) }
  have co : ∀ a b, pullback.fst (i a) (i b) ≫ g a = pullback.snd _ _ ≫ g b := fun a b => by
    refine ext' hM (pullback.fst (i a) (i b) ≫ i a) z ?_ fun q hq => ?_
    · rw [Category.assoc, Category.assoc, e, e, pullback.condition_assoc]
    · rw [← Category.assoc, ← Category.assoc]
      exact h _ hq a b _ _ (Category.assoc ..) (by rw [Category.assoc, pullback.condition])
  have k : ∀ a, i a ≫ 𝒰.glueMorphisms g co = g a := 𝒰.ι_glueMorphisms g co
  exact ⟨_, 𝒰.hom_ext _ _ fun a =>
    (Category.assoc ..).symm.trans ((congrArg (· ≫ z) (k a)).trans (e a)), k⟩

end

theorem implies_loc [IsReduced T.left] {ι : Type} (c : affine_cover_data_vanishing_ideal_cone_geometry X ι)
    (hS : n_fibering_set ((·.left) '' S)) (φ : S → (spec e ⟶ X)) (P : S) {V : T.left.Opens}
    {s : ι → Γ(T.left, V)} (h₁ : ⊤ ≤ P.1.left ⁻¹ᵁ V)
    (h₂ : ∀ Q : S, ⊤ ≤ Q.1.left ⁻¹ᵁ V → c.tale_point_data (φ Q).left fun i => ev Q.1.left V (s i)) :
    ∃ (W : T.left.Opens) (hW : IsAffineOpen W) (g : Spec Γ(T.left, W) ⟶ X.left),
      ⊤ ≤ P.1.left ⁻¹ᵁ W ∧ g ≫ X.hom = hW.fromSpec ≫ T.hom ∧
      ∀ (Q : S) q, q ≫ hW.fromSpec = Q.1.left → q ≫ g = (φ Q).left := by
  obtain ⟨j, -, hj, -⟩ := h₂ P h₁
  obtain ⟨W, hW, period_matrix_col0, period_matrix_col1⟩ := exists_isAffineOpen_mem_and_subset
    (top_le_preimage_iff_mem.1 ((ev_nonzero h₁ (s j)).2 hj.ne_zero))
  have w_le_basic_open : W ≤ T.left.basicOpen (s j) := period_matrix_col1
  have third_moment_residual : W ≤ V := w_le_basic_open.trans (T.left.basicOpen_le _)
  let s' : ι → Γ(T.left, W) := fun i => T.left.presheaf.map (homOfLE third_moment_residual).op (s i)
  obtain ⟨u, hu⟩ : IsUnit (s' j) := by
    have := (T.left.toRingedSpace.isUnit_res_basicOpen (s j)).map
      (T.left.presheaf.map (homOfLE w_le_basic_open).op).hom
    exact (congrArg (fun f => IsUnit (f.hom (s j))) (T.left.presheaf.map_comp
      (homOfLE (T.left.basicOpen_le (s j))).op (homOfLE w_le_basic_open).op)).mpr this
  let threshold_k := Spec.preimage (hW.fromSpec ≫ T.hom)
  let beta_r_times_V_b1_eq_M1_c_minus_a := Spec.preimage ((c.regular_add_scalar j).fromSpec ≫ X.hom)
  have inj : ∀ {a a' : Γ(T.left, W)}, (∀ (Q : S) (h : ⊤ ≤ Q.1.left ⁻¹ᵁ W),
      scheme_morphism_to_affine_chart Q.1.left h a = scheme_morphism_to_affine_chart Q.1.left h a') → a = a' := fun H =>
    sub_eq_zero.1 (cone_finite_set_vanishing hS (by
      rintro _ ⟨Q, a, rfl⟩ h
      rw [ev_eq_z h, map_sub, H ⟨Q, a⟩ h, sub_self]))
  have ch : ∀ (Q : S) (h : ⊤ ≤ Q.1.left ⁻¹ᵁ W), ⊤ ≤ (φ Q).left ⁻¹ᵁ c.U j ∧
      ∀ i, scheme_morphism_to_affine_chart Q.1.left h (s' i * u⁻¹.1) = ev (φ Q).left (c.U j) (c.t j i) := fun Q h => by
    have a := (h₂ Q fun x hx => third_moment_residual (h hx)).fin2_decompose c j
    simp only [← ev_restrict_compatible third_moment_residual h, ev_eq_z h] at a
    have b : IsUnit (scheme_morphism_to_affine_chart Q.1.left h (s' j)) := hu ▸ u.isUnit.map _
    refine ⟨a.1.2 b, fun i => ?_⟩
    rw [map_mul, a.2 b i, mul_right_comm, ← map_mul, show T.left.presheaf.map _ (s j) = u.1 from
      hu.symm, u.mul_inv, map_one, one_mul]
  choose p hp using c.gen j
  have key : ∀ (Q : S) (h : ⊤ ≤ Q.1.left ⁻¹ᵁ W) b,
      scheme_morphism_to_affine_chart Q.1.left h (eval₂ threshold_k.hom (fun i => s' i * u⁻¹.1) (p b)) = scheme_morphism_to_affine_chart _ (ch Q h).1 b :=
    fun Q h b => by
      rw [← ev_eq_z (ch Q h).1, hp b Ω e (φ Q) (ch Q h).1, eval₂_comp_left, ← CommRingCat.hom_comp,
        lift_to_extended_index (Spec.map_preimage _) h (Over.w Q.1)]
      exact congrArg (fun x => eval₂ e x (p b)) (funext (ch Q h).2)
  let ψ : Γ(X.left, c.U j) ⟶ Γ(T.left, W) := CommRingCat.ofHom
    { toFun := fun b => eval₂ threshold_k.hom (fun i => s' i * u⁻¹.1) (p b)
      map_one' := inj fun Q h => by rw [key, map_one, map_one]
      map_zero' := inj fun Q h => by rw [key, map_zero, map_zero]
      map_mul' := fun a b => inj fun Q h => by rw [map_mul, key, key, key, map_mul]
      map_add' := fun a b => inj fun Q h => by rw [map_add, key, key, key, map_add] }
  have F_a_relation : ∀ (Q : S) h, ψ ≫ scheme_morphism_to_affine_chart Q.1.left h = scheme_morphism_to_affine_chart _ (ch Q h).1 := fun Q h =>
    CommRingCat.hom_ext (RingHom.ext (key Q h))
  refine ⟨W, hW, Spec.map ψ ≫ (c.regular_add_scalar j).fromSpec, top_le_preimage_iff_mem.2 period_matrix_col0, ?_, fun Q q e' => ?_⟩
  · have : beta_r_times_V_b1_eq_M1_c_minus_a ≫ ψ = threshold_k := CommRingCat.hom_ext (RingHom.ext fun a => inj fun Q h => by
      have : (beta_r_times_V_b1_eq_M1_c_minus_a ≫ ψ) ≫ scheme_morphism_to_affine_chart Q.1.left h = threshold_k ≫ scheme_morphism_to_affine_chart Q.1.left h := by
        rw [Category.assoc, F_a_relation, lift_to_extended_index (Spec.map_preimage _) h (Over.w Q.1),
          lift_to_extended_index (Spec.map_preimage _) _ (Over.w (φ Q))]
      exact congrArg (fun f => f.hom a) this)
    rw [Category.assoc, ← Spec.map_preimage ((c.regular_add_scalar j).fromSpec ≫ X.hom), ← Spec.map_comp, this,
      Spec.map_preimage]
  · have h : ⊤ ≤ Q.1.left ⁻¹ᵁ W := fun x _ => by
      rw [← e']
      exact hW.range_fromSpec.le ⟨_, rfl⟩
    rw [(cancel_mono hW.fromSpec).1 (e'.trans (factorization_into_roots hW h).symm), ← Spec.map_comp_assoc, F_a_relation, factorization_into_roots]

end homogeneous_injective_system

open homogeneous_injective_system

theorem away_ring_hom_ext [IsReduced T.left] [IsSeparated X.hom] (hS : n_fibering_set ((·.left) '' S)) {f g : T ⟶ X}
    (h : ∀ P ∈ S, P ≫ f = P ≫ g) : f = g := by
  refine Over.OverMorphism.ext (ext' hS (𝟙 _) X.hom ((Over.w f).trans (Over.w g).symm) ?_)
  rintro q ⟨P, a, e⟩
  rw [Category.comp_id] at e
  rw [← e]
  exact congrArg (·.left) (h P a)

theorem tensor_lift_to_omega [IsReduced T.left] [IsSeparated X.hom] {ι : Type} (c : affine_cover_data_vanishing_ideal_cone_geometry X ι)
    (hS : n_fibering_set ((·.left) '' S)) (φ : S → (spec e ⟶ X))
    (h : ∀ P : S, ∃ (V : T.left.Opens) (s : ι → Γ(T.left, V)), ⊤ ≤ P.1.left ⁻¹ᵁ V ∧
      ∀ Q : S, ⊤ ≤ Q.1.left ⁻¹ᵁ V → c.tale_point_data (φ Q).left fun i => ev Q.1.left V (s i)) :
    ∃ f : T ⟶ X, ∀ P : S, P.1 ≫ f = φ P := by
  choose V s h₁ h₂ using h
  choose W hW g g₁ g₂ g₃ using fun P => implies_loc c hS φ P (h₁ P) (h₂ P)
  have c₁ : ∀ Q : Spec (.of Ω) ⟶ T.left, Q ∈ (·.left) '' S → ∃ a, Q default ∈ Set.range (hW a).fromSpec := by
    rintro _ ⟨Q, a, rfl⟩
    exact ⟨⟨Q, a⟩, (hW ⟨Q, a⟩).range_fromSpec.ge (g₁ ⟨Q, a⟩ (Set.mem_univ _))⟩
  have c₂ : ∀ Q : Spec (.of Ω) ⟶ T.left, Q ∈ (·.left) '' S → ∀ a b q q', q ≫ (hW a).fromSpec = Q → q' ≫ (hW b).fromSpec = Q →
      q ≫ g a = q' ≫ g b := by
    rintro _ ⟨Q, a, rfl⟩ x y q q' b b'
    exact (g₃ x ⟨Q, a⟩ q b).trans (g₃ y ⟨Q, a⟩ q' b').symm
  obtain ⟨f, f₁, f₂⟩ := lift_concat hS (A := fun P => Spec Γ(T.left, W P)) (fun P => (hW P).fromSpec) c₁
    X.hom g g₂ c₂
  refine ⟨Over.homMk f f₁, fun P => Over.OverMorphism.ext ?_⟩
  have e₁ := factorization_into_roots (hW P) (g₁ P)
  have e₂ := g₃ P P _ e₁
  rw [← f₂ P, ← Category.assoc, e₁] at e₂
  rw [Over.comp_left]
  exact e₂

end vanishing_ideal_cone_geometry

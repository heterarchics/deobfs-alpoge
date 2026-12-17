import Proofs.section_ring_homomorphism
import Proofs.isomorphic_module_pigeonhole

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open AlgebraicGeometry CategoryTheory NumberField

structure chart_data_matrix_quadratic_forms {K : Type} [Field K] (X : Over (Spec (.of K))) (ι : Type) where
  domain : ι → X.left.Opens
  ratio : ∀ j, ι → Γ(X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  chosen_section_at_j_is_one : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → eval_rational_function P (domain j) (ratio j k) = eval_rational_function P (domain j)
      (ratio j i) * eval_rational_function P (domain i) (ratio i k)
  generate : ∀ j (s : Γ(X.left, domain j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : over_spec_of_ring_hom e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      eval_rational_function P.left (domain j) s = p.eval₂ e fun i => eval_rational_function P.left (domain j) (ratio j i)

def chart_data_matrix_quadratic_forms.lifts_to_affine {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : chart_data_matrix_quadratic_forms X ι)
    {R : Type}
    [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.domain j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * eval_rational_function P (c.domain j) (c.ratio j i)

def bounded_chart_characterization (H : ℕ) {K : intermediate_field_Q_galois_scheme_definitions} (p : K → Prop) (A : proper_integral_group_obj K) : Prop :=
  ∃ m ≤ H, ∃ d ≤ H, ∃ (c : chart_data_matrix_quadratic_forms A.X (Fin m)) (o : Fin m → K) (S : Set ((Fin d → Fin m) → K)),
    c.lifts_to_affine (0 : admissible_prime_spectrum A).to_left_component (fun i => o i) ∧ (∀ i, p (o i)) ∧
      (∀ Q ∈ S, ∀ μ, p (Q μ)) ∧
      ∀ y : Fin m → algebraic_closure_Q_galois_scheme_definitions, (∃ P : admissible_prime_spectrum A, c.lifts_to_affine P.to_left_component y) ↔
        y ≠ 0 ∧ ∀ Q ∈ S, ∑ μ, (Q μ : algebraic_closure_Q_galois_scheme_definitions) * ∏ j, y (μ j) = 0

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_evaluation_ideal_2
namespace matrix_quadratic_forms

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

private theorem universally_closed_section_unique {Y Z : Scheme.{0}} [IsIntegral Y] (y : Y ⟶ Spec (.of algebraic_closure_Q_galois_scheme_definitions))
    [UniversallyClosed y]
    {W : Z.Opens} (hW : IsAffineOpen W) {g : Y ⟶ Z} (hg : Set.range g ⊆ W)
      {s s' : Spec (.of algebraic_closure_Q_galois_scheme_definitions) ⟶ Y}
    (hs : s ≫ y = 𝟙 _) (hs' : s' ≫ y = 𝟙 _) : s ≫ g = s' ≫ g := by
  have : IsAffine W := hW
  have surjective_cover := (IsAlgClosed.ringHom_bijective_of_isIntegral _ (RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective _
      (Scheme.ΓSpecIso (.of algebraic_closure_Q_galois_scheme_definitions)).symm.commRingCatIsoToRingEquiv.surjective)
    (isIntegral_appTop_of_universallyClosed y))).2
  have : Epi y.appTop := ConcreteCategory.epi_of_surjective _ (Function.Surjective.of_comp surjective_cover)
  rw [← IsOpenImmersion.lift_fac W.ι g (by rwa [W.range_ι]), ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ W.ι) (ext_of_isAffine ?_)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    (cancel_epi y.appTop).1 (show _ ≫ s.appTop = _ ≫ s'.appTop by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hs, hs'])]

variable {K : intermediate_field_Q_galois_scheme_definitions} {A B : proper_integral_group_obj K}

theorem tensor_coequalizer_trivial {δ : A.X ⊗ A.X ⟶ B.X} (left : η ▷ A.X ≫ δ = 1)
    (right : lift (𝟙 _) 1 ≫ δ = 1) : δ = 1 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have : UniversallyClosed (fst A.X A.X).left :=
    inferInstanceAs (UniversallyClosed (pullback.fst A.X.hom A.X.hom))
  let o : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨_, ⟨W, hW, rfl⟩, mem, -⟩ := B.X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (η[B.X].left o)) isOpen_univ
  let V : A.X.left.Opens :=
    ⟨_, ((fst A.X A.X).left.isClosedMap _ (δ.left ⁻¹ᵁ W).isOpen.isClosed_compl).isOpen_compl⟩
  have origin : η[A.X].left o ∈ V := by
    rintro ⟨z, hz, e⟩
    obtain ⟨z, rfl⟩ : z ∈ Set.range (η[A.X] ▷ A.X).left := by
      rw [Over.whiskerRight_left, Scheme.Pullback.range_map]
      exact ⟨⟨o, e.symm⟩, _, rfl⟩
    refine hz (show (η ▷ A.X ≫ δ).left z ∈ W from ?_)
    rw [left]
    exact Set.mem_of_eq_of_mem (congrArg η[B.X].left
      (Subsingleton.elim (α := Spec (.of K)) ((toUnit (𝟙_ _ ⊗ A.X)).left z) o)) mem
  have : IsDominant ((fst A.X A.X).left ⁻¹ᵁ V).ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact (TopologicalSpace.Opens.isOpen _).dense ⟨(lift η[A.X] η[A.X]).left o,
      show (lift η[A.X] η[A.X] ≫ fst _ _).left o ∈ V by rwa [lift_fst]⟩⟩
  have base := (Over.w δ).trans (Over.w (1 : _ ⟶ B.X)).symm
  refine Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated B.X.hom base
    ((fst A.X A.X).left ⁻¹ᵁ V).ι
    (morphism_agreement_on_dense (algebraically_closed_points_dense (algebraMap K algebraic_closure_Q_galois_scheme_definitions)
      (A.X ⊗ A.X)) (Scheme.Opens.ι _) B.X.hom
      (by rw [Category.assoc, Category.assoc, base]) fun q ⟨Q, hQ⟩ => ?_))
  replace hQ : Q.left = q ≫ _ := hQ
  rw [← Category.assoc, ← Category.assoc, ← hQ]
  have : IsIntegral (over_spec_of_ring_hom (algebraMap K algebraic_closure_Q_galois_scheme_definitions) ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (pullback (X := Spec (.of algebraic_closure_Q_galois_scheme_definitions)) (spec_map_of_ring_hom_galois_scheme_definitions (algebraMap K algebraic_closure_Q_galois_scheme_definitions))
      A.X.hom))
  have : UniversallyClosed (fst (over_spec_of_ring_hom (algebraMap K algebraic_closure_Q_galois_scheme_definitions)) A.X).left :=
    inferInstanceAs (UniversallyClosed (pullback.fst _ A.X.hom))
  have := universally_closed_section_unique (fst (over_spec_of_ring_hom (algebraMap K algebraic_closure_Q_galois_scheme_definitions)) A.X).left hW
    (g := ((Q ≫ fst _ _) ▷ A.X ≫ δ).left) (by
      rintro _ ⟨z, rfl⟩
      refine by_contra fun hz => (q ((fst _ A.X).left z)).2 ⟨((Q ≫ fst _ _) ▷ A.X).left z, hz, ?_⟩
      exact (congrArg (·.left z) (whiskerRight_fst (Q ≫ fst A.X A.X) A.X)).trans
        (congrArg (fun f : Spec (.of algebraic_closure_Q_galois_scheme_definitions) ⟶ _ =>
          (fst A.X A.X).left (f ((fst (over_spec_of_ring_hom (algebraMap K algebraic_closure_Q_galois_scheme_definitions)) A.X).left z))) hQ))
    (congrArg Over.Hom.left (lift_fst (𝟙 _) (Q ≫ snd A.X A.X))) (congrArg Over.Hom.left
      (lift_fst (𝟙 _) (1 : _ ⟶ A.X)))
  rw [← Over.comp_left, ← Over.comp_left, lift_whiskerRight_assoc, lift_whiskerRight_assoc,
    Category.id_comp,
    lift_comp_fst_snd, show lift (Q ≫ fst _ _) 1 = (Q ≫ fst _ _) ≫ lift (𝟙 A.X) 1 by
      simp, Category.assoc, right,
    comp_one] at this
  exact this.trans (congrArg Over.Hom.left (comp_one (M := B.X) Q).symm)

variable {I : Type}

theorem chart_morphism_existence (c : chart_data_matrix_quadratic_forms A.X I) (c' : chart_data_matrix_quadratic_forms B.X I)
    (h : ∀ (y : I → algebraic_closure_Q_galois_scheme_definitions) (P : admissible_prime_spectrum A), c.lifts_to_affine P.to_left_component y →
      ∃ Q : admissible_prime_spectrum B, c'.lifts_to_affine Q.to_left_component y) :
    ∃ f : A.X ⟶ B.X, ∀ (y : I → algebraic_closure_Q_galois_scheme_definitions) (P : admissible_prime_spectrum A) (Q : admissible_prime_spectrum B),
      c.lifts_to_affine P.to_left_component y → c'.lifts_to_affine Q.to_left_component y →
      P.to_monoid_hom ≫ f = Q.to_monoid_hom := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  let d : affine_cover_data_galois_evaluation_ideal A.X I := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  let d' : affine_cover_data_galois_evaluation_ideal B.X I := ⟨c'.1, c'.2, c'.3, c'.4, c'.5, c'.6, c'.7, c'.8⟩
  choose x hx using fun P : admissible_prime_spectrum A => d.exists_chart_data P.to_left_component
  choose φ hφ using fun P => h _ P (hx P)
  have key {P : admissible_prime_spectrum A} {y} (k : d.G_property_transference_main_8 P.to_left_component y) :
    d'.G_property_transference_main_8 (φ P).to_left_component y :=
    (affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.chart_data_scalar_equiv d' (hφ P)).2 ((affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.chart_data_scalar_equiv d
      (hx P)).1 k)
  obtain ⟨f, hf⟩ :=
    gluing_local_morphisms_into_global (S := Set.univ) d' (Set.image_univ ▸ algebraically_closed_points_dense
    (algebraMap K algebraic_closure_Q_galois_scheme_definitions) A.X)
    (fun P => (φ P.1).to_monoid_hom) fun P => (hx P.1).elim fun j k => ⟨_, c.ratio j, k.1, fun Q m =>
      key (P := Q.1) (by
      have one : eval_rational_function Q.1.left _ (c.ratio j j) = (1 : algebraic_closure_Q_galois_scheme_definitions) := by
        rw [c.chosen_section_at_j_is_one]
        exact (eval_eq_spec_to_ring_hom m _).trans (map_one _)
      exact ⟨j, m, .of_mul_eq_one 1 ((_root_.mul_one _).trans one), fun i =>
        ((congrArg (· * _) one).trans (_root_.one_mul _)).symm⟩)⟩
  exact ⟨f, fun y P Q k k' => (hf ⟨P.to_monoid_hom, trivial⟩).trans (affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.ext d'
    (key k) k')⟩

theorem chart_equivalence_implies_module_isomorphism (c : chart_data_matrix_quadratic_forms A.X I) (c' : chart_data_matrix_quadratic_forms B.X I)
    (h : ∀ y : I → algebraic_closure_Q_galois_scheme_definitions, (∃ P : admissible_prime_spectrum A, c.lifts_to_affine P.to_left_component y) ↔
      ∃ Q : admissible_prime_spectrum B, c'.lifts_to_affine Q.to_left_component y) {o : I → algebraic_closure_Q_galois_scheme_definitions}
    (zero : c.lifts_to_affine (0 : admissible_prime_spectrum A).to_left_component o) (zero' : c'.lifts_to_affine
      (0 : admissible_prime_spectrum B).to_left_component o) : isomorphic_modules_with_compatible_map A B := by
  obtain ⟨f, hf⟩ := chart_morphism_existence c c' fun y P k => (h y).1 ⟨P, k⟩
  obtain ⟨g, hg⟩ := chart_morphism_existence c' c fun y P k => (h y).2 ⟨P, k⟩
  have ext {T : Over (Spec (.of K))} [IsReduced T.left] [LocallyOfFiniteType T.hom]
    {C : proper_integral_group_obj K} {u v : T ⟶ C.X}
      (k : ∀ P : over_spec_of_ring_hom (algebraMap K algebraic_closure_Q_galois_scheme_definitions) ⟶ T, P ≫ u = P ≫ v) : u = v :=
    morphism_equality_on_dense_subset (S := Set.univ) (Set.image_univ ▸ algebraically_closed_points_dense
      (algebraMap K algebraic_closure_Q_galois_scheme_definitions) T) fun P _ => k P
  have point {C : proper_integral_group_obj K} (d : chart_data_matrix_quadratic_forms C.X I) (P : admissible_prime_spectrum C) :
    ∃ y, d.lifts_to_affine P.to_left_component y :=
    affine_cover_data_galois_evaluation_ideal.exists_chart_data ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8⟩ P.to_left_component
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  have one : (1 : A.X ⟶ A.X) ≫ f = 1 := ext fun P => by
    rw [← Category.assoc, comp_one, comp_one]
    exact hf o 0 0 zero zero'
  have unit : η[A.X] ≫ f = 1 := by
    rw [← comp_one η[A.X], ← one, ← Category.assoc, comp_one, one_eq_one]
  have mul := tensor_coequalizer_trivial (δ := (μ ≫ f) / (fst _ _ ≫ f * snd _ _ ≫ f))
    (by simp [GrpObj.comp_div, comp_mul, unit, leftUnitor_hom])
    (by simp [GrpObj.comp_div, comp_mul, one, ← Hom.mul_def, ← Category.assoc])
  refine ⟨⟨f, g, ext fun P => ?_, ext fun Q => ?_⟩,
    .mk' (fun P => Additive.ofMul (P.to_monoid_hom ≫ f)) fun P Q => ?_,
    fun _ => rfl⟩
  · obtain ⟨y, k⟩ := point c P
    obtain ⟨Q, k'⟩ := (h y).1 ⟨P, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (hf y P Q k k')).trans
      (hg y Q P k' k))
  · obtain ⟨y, k⟩ := point c' Q
    obtain ⟨P, k'⟩ := (h y).2 ⟨Q, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (hg y Q P k k')).trans
      (hf y P Q k' k))
  change (P.to_monoid_hom * Q.to_monoid_hom) ≫ f = P.to_monoid_hom ≫ f * Q.to_monoid_hom ≫ f
  rw [Hom.mul_def, Category.assoc, div_eq_one.1 mul, comp_mul, lift_fst_assoc, lift_snd_assoc]

end matrix_quadratic_forms

end

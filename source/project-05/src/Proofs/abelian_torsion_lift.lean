import Proofs.block_diagonal_decomposition
import Proofs.bounded_height_integer

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace matrix_quadratic_forms

open IntermediateField CategoryTheory AlgebraicGeometry Limits

def scalar_invariant_liftability : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) (A : proper_integral_group_obj K) (P : admissible_prime_spectrum A), (∀ s : intermediate_field_degree_as_set_function K,
  s • P = P) →
  ∃ Q : points_over_algebra A (RingHom.id K), points_over_algebra.points_map_galois_scheme_definitions A (algebraMap K algebraic_closure_Q_galois_scheme_definitions) rfl Q = P

def torsion_cardinality_bound : Prop :=
  ∀ g n : ℕ, n ≠ 0 → ∃ (K : intermediate_field_Q_galois_scheme_definitions) (_ : NumberField K) (A : proper_integral_group_obj K),
  topological_krull_dim A = g ∧
  {P : points_over_algebra A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * g) : ℕ)

theorem abelian_variety_scalar_invariant_liftability : scalar_invariant_liftability := by
  intro K A P fix
  obtain ⟨x⟩ : Nonempty (Spec (.of algebraic_closure_Q_galois_scheme_definitions)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top
    (P.to_left_component x))
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.to_left_component (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]))
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.to_left_component := ha ▸ IsOpenImmersion.lift_fac ..
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K algebraic_closure_Q_galois_scheme_definitions) := Spec.map_injective (by
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact Over.w P.to_monoid_hom)
  have mem (z : R) : a z ∈ K := galois_invariant_element_in_base_field K fun s => by
    have k : spec_map_of_ring_hom_galois_scheme_definitions (s.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions) ≫ P.to_left_component = P.to_left_component :=
      congrArg points_over_algebra.to_left_component (fix s)
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at k
    exact congrArg (fun f : R ⟶ .of algebraic_closure_Q_galois_scheme_definitions => f z) (Spec.map_injective k)
  let c : R ⟶ .of K := CommRingCat.ofHom (a.hom.codRestrict K mem)
  refine ⟨Additive.ofMul (Over.homMk (Spec.map c ≫ j) ?_), points_over_algebra.ext ?_⟩
  · refine (Category.assoc ..).trans ?_
    rw [← hb, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
      Subtype.ext (congrArg (fun f : CommRingCat.of K ⟶ .of algebraic_closure_Q_galois_scheme_definitions => f y) hab)))
  · change spec_map_of_ring_hom_galois_scheme_definitions (algebraMap K algebraic_closure_Q_galois_scheme_definitions) ≫ Spec.map c ≫ j = P.to_left_component
    rw [← e, ← Category.assoc, ← Spec.map_comp]
    rfl

section
variable {K L R : Type} [Field K] [Field L] [CommRing R] (j : K →+* L) (A : proper_integral_group_obj K)
    (i : L →+* R)

noncomputable def base_change_abelian_scheme : proper_integral_group_obj L where
  X := (Over.pullback (spec_map_of_ring_hom_galois_scheme_definitions j)).obj A.X
  grp := ((Over.pullback (spec_map_of_ring_hom_galois_scheme_definitions j)).mapGrp.obj ⟨A.X⟩).grp
  proper := inferInstanceAs (IsProper (pullback.snd A.X.hom (spec_map_of_ring_hom_galois_scheme_definitions j)))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.X.hom (spec_map_of_ring_hom_galois_scheme_definitions j)))

theorem base_change_tate_module_compat :
    ∃ u : points_over_algebra A (i.comp j) ≃+ points_over_algebra (base_change_abelian_scheme j A) i,
    ∀ P, (u P).to_left_component ≫ pullback.fst A.X.hom (spec_map_of_ring_hom_galois_scheme_definitions j) = P.to_left_component := by
  have comp : spec_map_of_ring_hom_galois_scheme_definitions (i.comp j) = spec_map_of_ring_hom_galois_scheme_definitions i ≫ spec_map_of_ring_hom_galois_scheme_definitions j := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let v : over_spec_of_ring_hom i ⟶ (Over.pullback (spec_map_of_ring_hom_galois_scheme_definitions j)).obj (over_spec_of_ring_hom (i.comp j)) :=
    Over.homMk (pullback.lift (𝟙 _) (spec_map_of_ring_hom_galois_scheme_definitions i) ((Category.id_comp _).trans comp))
      (pullback.lift_snd ..)
  let u : points_over_algebra A (i.comp j) →+ points_over_algebra (base_change_abelian_scheme j A) i :=
    .mk' (fun P => Additive.ofMul (v ≫ (Over.pullback (spec_map_of_ring_hom_galois_scheme_definitions j)).map P.to_monoid_hom)) fun P Q =>
      (congrArg (v ≫ ·) (Functor.map_mul (Over.pullback (spec_map_of_ring_hom_galois_scheme_definitions j)) P.to_monoid_hom
        Q.to_monoid_hom)).trans
        (MonObj.comp_mul (M := (base_change_abelian_scheme j A).X) ..)
  have fst (P) : (u P).to_left_component ≫ pullback.fst A.X.hom (spec_map_of_ring_hom_galois_scheme_definitions j) = P.to_left_component := by
    change (pullback.lift (𝟙 _) (spec_map_of_ring_hom_galois_scheme_definitions i) _ ≫ pullback.lift _ _ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    rfl
  refine ⟨.ofBijective u ⟨fun P Q e => points_over_algebra.ext (by rw [← fst P, e, fst]), fun Q =>
    ⟨Additive.ofMul (Over.homMk (Q.to_left_component ≫ pullback.fst A.X.hom (spec_map_of_ring_hom_galois_scheme_definitions j)) ?_),
      points_over_algebra.ext (pullback.hom_ext (fst _) ((Over.w (points_over_algebra.to_monoid_hom _)).trans
        (Over.w Q.to_monoid_hom).symm))⟩⟩, fst⟩
  refine (Category.assoc ..).trans ((congrArg (Q.to_left_component ≫ ·) pullback.condition).trans
    ((Category.assoc ..).symm.trans ?_))
  exact (congrArg (· ≫ spec_map_of_ring_hom_galois_scheme_definitions j) (Over.w Q.to_monoid_hom)).trans comp.symm

end

theorem encard_n_torsion_points {K : intermediate_field_Q_galois_scheme_definitions} (A : proper_integral_group_obj K) {n : ℕ} (n₀ : n ≠ 0) :
    {P : admissible_prime_spectrum A | n • P = 0}.encard = (n ^ (2 * topological_krull_dim A) : ℕ) := by
  have e : {P : admissible_prime_spectrum A | n • P = 0}.ncard = n ^ (2 * topological_krull_dim A) :=
    (torsion_surjective_and_cardinality K ⟨A.X, A.grp, A.proper, A.integral⟩ n n₀).2
  rw [← e, (Set.finite_of_ncard_ne_zero (e.trans_ne (pow_ne_zero _ n₀))).cast_ncard_eq]

theorem encard_n_torsion_points_fixed {K : intermediate_field_Q_galois_scheme_definitions} (A : proper_integral_group_obj K) {n : ℕ} (n₀ : n ≠ 0)
    (fix : ∀ P : admissible_prime_spectrum A, n • P = 0 → ∀ s : intermediate_field_degree_as_set_function K, s • P = P) :
    {P : points_over_algebra A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * topological_krull_dim A) : ℕ) := by
  let f : points_over_algebra A (RingHom.id K) →+ admissible_prime_spectrum A :=
    points_over_algebra.points_map_galois_scheme_definitions A (algebraMap K algebraic_closure_Q_galois_scheme_definitions) rfl
  have inj : Function.Injective f :=
    base_change_map_injective ⟨A.X, A.grp, A.proper, A.integral⟩ (i := RingHom.id K)
    (i' := algebraMap K algebraic_closure_Q_galois_scheme_definitions) (algebraMap K algebraic_closure_Q_galois_scheme_definitions) rfl
  rw [← encard_n_torsion_points A n₀, ← inj.encard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ fun P hP => ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [Set.mem_ofPred, ← map_nsmul, hQ, map_zero]
  · obtain ⟨Q, rfl⟩ : ∃ Q, f Q = P := abelian_variety_scalar_invariant_liftability K A P (fix P hP)
    exact ⟨Q, inj (by rw [map_nsmul, hP, map_zero]), rfl⟩

theorem torsion_cardinality_bound_main : torsion_cardinality_bound := by
  intro g n n₀
  obtain ⟨K, _, A, -, -, -, -, -, -, rfl, -⟩ := period_lattice_condition_holds g
  obtain ⟨Z, morphism_evaluation_at_points⟩ := finite_set_stabilizer (X := ⟨A.X, A.grp, A.proper, A.integral⟩)
    (Set.finite_of_encard_eq_coe (encard_n_torsion_points A n₀))
  have : FiniteDimensional ℚ (adjoin ℚ (Z : Set algebraic_closure_Q_galois_scheme_definitions)) :=
    finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let L : intermediate_field_Q_galois_scheme_definitions := K ⊔ adjoin ℚ (Z : Set algebraic_closure_Q_galois_scheme_definitions)
  have : FiniteDimensional ℚ L := finiteDimensional_sup _ _
  let j : K →+* L := (inclusion (le_sup_left : K ≤ L)).toRingHom
  obtain ⟨u, hu⟩ : ∃ u : admissible_prime_spectrum A ≃+ admissible_prime_spectrum (base_change_abelian_scheme j A), _ :=
    base_change_tate_module_compat j A (algebraMap L algebraic_closure_Q_galois_scheme_definitions)
  have zero {m : ℕ} {P} : m • u P = 0 ↔ m • P = 0 := by rw [← map_nsmul, u.map_eq_zero_iff]
  have T_r_determine_point : topological_krull_dim (base_change_abelian_scheme j A) = topological_krull_dim A := by
    have e := encard_n_torsion_points (base_change_abelian_scheme j A) two_ne_zero
    rw [← u.surjective.image_preimage {P | 2 • P = 0}, u.injective.encard_image,
      show u ⁻¹' {P | 2 • P = 0} = {P | 2 • P = 0} from Set.ext fun _ => zero,
        encard_n_torsion_points A two_ne_zero,
      Nat.cast_inj, Nat.pow_right_inj one_lt_two] at e
    omega
  refine ⟨L, {}, base_change_abelian_scheme j A, T_r_determine_point,
    T_r_determine_point ▸ encard_n_torsion_points_fixed _ n₀ (u.surjective.forall.2 fun P hP s => ?_)⟩
  have fix : spec_map_of_ring_hom_galois_scheme_definitions (s.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions) ≫ P.to_left_component = P.to_left_component :=
    congrArg additive_monoid_hom_to_obj.to_left_component
    (morphism_evaluation_at_points ⟨s.1, fun z hz => s.2 z ((le_sup_left : K ≤ L) hz)⟩
      (fun z hz => s.2 z ((le_sup_right : _ ≤ L) (subset_adjoin _ _ hz))) P (zero.1 hP))
  refine points_over_algebra.ext (pullback.hom_ext ?_ ((Over.w (points_over_algebra.to_monoid_hom _)).trans
    (Over.w (points_over_algebra.to_monoid_hom _)).symm))
  exact ((Category.assoc (spec_map_of_ring_hom_galois_scheme_definitions (s.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions)) _ _).trans
    (congrArg (spec_map_of_ring_hom_galois_scheme_definitions (s.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions) ≫ ·) (hu P))).trans (fix.trans (hu P).symm)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open CategoryTheory AlgebraicGeometry Limits

private theorem pair_size_bound {F : Type} [Field F] (A : proper_integral_group_obj F) {g : ℕ}
    (hg : topologicalKrullDim A.X.left ≤ g) : topological_krull_dim A ≤ g := by
  unfold topological_krull_dim
  generalize topologicalKrullDim A.X.left = k at hg
  induction k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have : k ≤ (g : ℕ∞) := by exact_mod_cast hg
    simpa using ENat.toNat_le_of_le_natCast this

private theorem dimension_invariant_under_field_iso {F K : Type} [Field F] [Field K] (φ : F ≃+* K)
    (A : proper_integral_group_obj F) :
    topological_krull_dim (base_change_abelian_scheme φ.toRingHom A) = topological_krull_dim A := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  have e : topologicalKrullDim (pullback A.X.hom (spec_map_of_ring_hom_galois_scheme_definitions φ.toRingHom) : Scheme) =
    topologicalKrullDim A.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (pullback.fst A.X.hom (spec_map_of_ring_hom_galois_scheme_definitions φ.toRingHom)))).isHomeomorph
  exact congrArg (fun k : WithBot ℕ∞ => (k.unbotD 0).toNat) e

private theorem encard_finite_order_monotone {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (inj : Function.Injective f) :
    {P : G | IsOfFinAddOrder P}.encard ≤ {P : H | IsOfFinAddOrder P}.encard := by
  rw [← inj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact AddMonoidHom.isOfFinAddOrder _ hP

private theorem encard_finite_order_base_change_epi {F K : Type} [Field F] [Field K] (j : F →+* K)
    [Epi (spec_map_of_ring_hom_galois_scheme_definitions j)] (A : proper_integral_group_obj F) :
    {P : points_over_algebra A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : points_over_algebra (base_change_abelian_scheme j A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  obtain ⟨u, -⟩ := base_change_tate_module_compat j A (RingHom.id K)
  refine le_trans (encard_finite_order_monotone
    (points_over_algebra.points_map_galois_scheme_definitions A (i := RingHom.id F) (i' :=
      (RingHom.id K).comp j) j (RingHom.ext fun _ => rfl))
    fun P Q e => points_over_algebra.ext ?_) (encard_finite_order_monotone u.toAddMonoidHom u.injective)
  have k : spec_map_of_ring_hom_galois_scheme_definitions j ≫ P.to_left_component = spec_map_of_ring_hom_galois_scheme_definitions j ≫ Q.to_left_component :=
    congrArg points_over_algebra.to_left_component e
  exact (cancel_epi _).1 k

private theorem encard_finite_order_field_iso {F K : Type} [Field F] [Field K] (φ : F ≃+* K)
    (A : proper_integral_group_obj F) :
    {P : points_over_algebra A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : points_over_algebra (base_change_abelian_scheme φ.toRingHom A) (RingHom.id K) | IsOfFinAddOrder
        P}.encard := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  exact encard_finite_order_base_change_epi φ.toRingHom A

theorem bounded_torsion_points_matrix_quadratic_forms_3.encard_finite_order_bounded {g d t : ℕ} (h : bounded_torsion_points_matrix_quadratic_forms_3 g d t) (F : Type) [Field F]
    [NumberField F] (A : proper_integral_group_obj F)
    (hd : Module.finrank ℚ F ≤ d) (hg : topologicalKrullDim A.X.left ≤ g) :
    {P : points_over_algebra A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤ t := by
  have := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨K, ⟨φ⟩⟩ : ∃ K : intermediate_field_Q_galois_scheme_definitions, Nonempty (F ≃ₐ[ℚ] K) :=
    ⟨(IsAlgClosed.lift : F →ₐ[ℚ] algebraic_closure_Q_galois_scheme_definitions).fieldRange,
      ⟨AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] algebraic_closure_Q_galois_scheme_definitions)⟩⟩
  have fin : FiniteDimensional ℚ K := φ.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  have hK : Module.finrank ℚ K ≤ d := φ.toLinearEquiv.finrank_eq.symm.trans_le hd
  exact (encard_finite_order_field_iso φ.toRingEquiv A).trans
    (h K _ hK ((dimension_invariant_under_field_iso φ.toRingEquiv A).trans_le (pair_size_bound A hg))).1

end matrix_quadratic_forms

end

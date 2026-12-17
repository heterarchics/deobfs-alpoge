import Proofs.effective_torsion_bound_2
import Proofs.integral_points_abelian_variety
import Proofs.matrix_block_identity
import Proofs.nsmul_kernel_finiteness

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec IntermediateField CategoryTheory AlgebraicGeometry Limits

def invariant_element_lift : Prop := ∀ (K : field_structure_def) (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (P : main_structure_unitary_approximation_setup A), (∀ s : stabilizer_of_intermediate_field K, s • P = P) →
  ∃ Q : valuation_ring_structure A (RingHom.id K), valuation_ring_structure.map A (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) rfl Q = P

def torsion_cardinality_property : Prop := ∀ g n : ℕ, n ≠ 0 → ∃ (K : field_structure_def) (_ : NumberField K) (A : proper_integral_group_object_galois_stabilizer_arithmetic K), dim A = g ∧
  {P : valuation_ring_structure A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * g) : ℕ)

def nonrepresentability_property_matrix_quadratic_forms_2 : Prop := ∀ g ≠ 0, ∀ t, ∃ d, ¬ bounded_torsion_points_matrix_quadratic_forms_2 g d t

theorem invariant_lift_proved : invariant_element_lift := by
  intro K A P fix
  obtain ⟨x⟩ : Nonempty (Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top (P.additive_spec_hom_left_component x))
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.additive_spec_hom_left_component (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]))
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.additive_spec_hom_left_component := ha ▸ IsOpenImmersion.lift_fac ..
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) := Spec.map_injective (by
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact Over.w P.hom)
  have mem (z : R) : a z ∈ K := galois_stabilizer_arithmetic.ideal_theory_prime.fixed_point_in_subfield K fun s => by
    have k : spec_map_of_ring_hom_abelian_variety_classification (s.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ P.additive_spec_hom_left_component = P.additive_spec_hom_left_component := congrArg valuation_ring_structure.additive_spec_hom_left_component (fix s)
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at k
    exact congrArg (fun f : R ⟶ .of algebraic_closure_Q_galois_stabilizer_arithmetic => f z) (Spec.map_injective k)
  let c : R ⟶ .of K := CommRingCat.ofHom (a.hom.codRestrict K mem)
  refine ⟨Additive.ofMul (Over.homMk (Spec.map c ≫ j) ?_), valuation_ring_structure.ext ?_⟩
  · refine (Category.assoc ..).trans ?_
    rw [← hb, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
      Subtype.ext (congrArg (fun f : CommRingCat.of K ⟶ .of algebraic_closure_Q_galois_stabilizer_arithmetic => f y) hab)))
  · change spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ Spec.map c ≫ j = P.additive_spec_hom_left_component
    rw [← e, ← Category.assoc, ← Spec.map_comp]
    rfl

section
variable {K L R : Type} [Field K] [Field L] [CommRing R] (j : K →+* L) (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (i : L →+* R)

noncomputable def pullback_algebra_construction : proper_integral_group_object_galois_stabilizer_arithmetic L where
  X := (Over.pullback (spec_map_of_ring_hom_abelian_variety_classification j)).obj A.X
  grp := ((Over.pullback (spec_map_of_ring_hom_abelian_variety_classification j)).mapGrp.obj ⟨A.X⟩).grp
  proper := inferInstanceAs (IsProper (pullback.snd A.X.hom (spec_map_of_ring_hom_abelian_variety_classification j)))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.X.hom (spec_map_of_ring_hom_abelian_variety_classification j)))

theorem additive_equiv_compatible_with_pullback_projection : ∃ u : valuation_ring_structure A (i.comp j) ≃+ valuation_ring_structure (pullback_algebra_construction j A) i,
    ∀ P, (u P).additive_spec_hom_left_component ≫ pullback.fst A.X.hom (spec_map_of_ring_hom_abelian_variety_classification j) = P.additive_spec_hom_left_component := by
  have comp : spec_map_of_ring_hom_abelian_variety_classification (i.comp j) = spec_map_of_ring_hom_abelian_variety_classification i ≫ spec_map_of_ring_hom_abelian_variety_classification j := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let v : spec i ⟶ (Over.pullback (spec_map_of_ring_hom_abelian_variety_classification j)).obj (spec (i.comp j)) :=
    Over.homMk (pullback.lift (𝟙 _) (spec_map_of_ring_hom_abelian_variety_classification i) ((Category.id_comp _).trans comp)) (pullback.lift_snd ..)
  let u : valuation_ring_structure A (i.comp j) →+ valuation_ring_structure (pullback_algebra_construction j A) i :=
    .mk' (fun P => Additive.ofMul (v ≫ (Over.pullback (spec_map_of_ring_hom_abelian_variety_classification j)).map P.hom)) fun P Q =>
      (congrArg (v ≫ ·) (Functor.map_mul (Over.pullback (spec_map_of_ring_hom_abelian_variety_classification j)) P.hom Q.hom)).trans
        (MonObj.comp_mul (M := (pullback_algebra_construction j A).X) ..)
  have fst (P) : (u P).additive_spec_hom_left_component ≫ pullback.fst A.X.hom (spec_map_of_ring_hom_abelian_variety_classification j) = P.additive_spec_hom_left_component := by
    change (pullback.lift (𝟙 _) (spec_map_of_ring_hom_abelian_variety_classification i) _ ≫ pullback.lift _ _ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    rfl
  refine ⟨.ofBijective u ⟨fun P Q e => valuation_ring_structure.ext (by rw [← fst P, e, fst]), fun Q =>
    ⟨Additive.ofMul (Over.homMk (Q.additive_spec_hom_left_component ≫ pullback.fst A.X.hom (spec_map_of_ring_hom_abelian_variety_classification j)) ?_),
      valuation_ring_structure.ext (pullback.hom_ext (fst _) ((Over.w (valuation_ring_structure.hom _)).trans (Over.w Q.hom).symm))⟩⟩, fst⟩
  refine (Category.assoc ..).trans ((congrArg (Q.additive_spec_hom_left_component ≫ ·) pullback.condition).trans ((Category.assoc ..).symm.trans ?_))
  exact (congrArg (· ≫ spec_map_of_ring_hom_abelian_variety_classification j) (Over.w Q.hom)).trans comp.symm

end

theorem n_torsion_subgroup_cardinality {K : field_structure_def} (A : proper_integral_group_object_galois_stabilizer_arithmetic K) {n : ℕ} (n₀ : n ≠ 0) :
    {P : main_structure_unitary_approximation_setup A | n • P = 0}.encard = (n ^ (2 * dim A) : ℕ) := by
  have e : {P : main_structure_unitary_approximation_setup A | n • P = 0}.ncard = n ^ (2 * dim A) :=
    (vanishing_ideal_cone_geometry.summand_weight K ⟨A.X, A.grp, A.proper, A.integral⟩ n n₀).2
  rw [← e, (Set.finite_of_ncard_ne_zero (e.trans_ne (pow_ne_zero _ n₀))).cast_ncard_eq]

theorem encard_n_torsion_points_frobenius_fixed {K : field_structure_def} (A : proper_integral_group_object_galois_stabilizer_arithmetic K) {n : ℕ} (n₀ : n ≠ 0)
    (fix : ∀ P : main_structure_unitary_approximation_setup A, n • P = 0 → ∀ s : stabilizer_of_intermediate_field K, s • P = P) :
    {P : valuation_ring_structure A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * dim A) : ℕ) := by
  let f : valuation_ring_structure A (RingHom.id K) →+ main_structure_unitary_approximation_setup A := valuation_ring_structure.map A (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) rfl
  have inj : Function.Injective f := axiom_bundle.map_injective_for_fields ⟨A.X, A.grp, A.proper, A.integral⟩ (i := RingHom.id K)
    (i' := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) rfl
  rw [← n_torsion_subgroup_cardinality A n₀, ← inj.encard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ fun P hP => ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [Set.mem_ofPred, ← map_nsmul, hQ, map_zero]
  · obtain ⟨Q, rfl⟩ : ∃ Q, f Q = P := invariant_lift_proved K A P (fix P hP)
    exact ⟨Q, inj (by rw [map_nsmul, hP, map_zero]), rfl⟩

theorem torsion_cardinality_property_exists : torsion_cardinality_property := by
  intro g n n₀
  obtain ⟨K, _, A, -, -, -, -, -, -, rfl, -⟩ := integral_points_condition_holds g
  obtain ⟨Z, morphism_evaluation_at_points⟩ := axiom_bundle.lie_adjugation_intertwining.finite_set_fixed_point_via_finset (X := ⟨A.X, A.grp, A.proper, A.integral⟩)
    (Set.finite_of_encard_eq_coe (n_torsion_subgroup_cardinality A n₀))
  have : FiniteDimensional ℚ (adjoin ℚ (Z : Set algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
    finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let L : field_structure_def := K ⊔ adjoin ℚ (Z : Set algebraic_closure_Q_galois_stabilizer_arithmetic)
  have : FiniteDimensional ℚ L := finiteDimensional_sup _ _
  let j : K →+* L := (inclusion (le_sup_left : K ≤ L)).toRingHom
  obtain ⟨u, hu⟩ : ∃ u : main_structure_unitary_approximation_setup A ≃+ main_structure_unitary_approximation_setup (pullback_algebra_construction j A), _ := additive_equiv_compatible_with_pullback_projection j A (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic)
  have zero {m : ℕ} {P} : m • u P = 0 ↔ m • P = 0 := by rw [← map_nsmul, u.map_eq_zero_iff]
  have equiv_centers : dim (pullback_algebra_construction j A) = dim A := by
    have e := n_torsion_subgroup_cardinality (pullback_algebra_construction j A) two_ne_zero
    rw [← u.surjective.image_preimage {P | 2 • P = 0}, u.injective.encard_image,
      show u ⁻¹' {P | 2 • P = 0} = {P | 2 • P = 0} from Set.ext fun _ => zero, n_torsion_subgroup_cardinality A two_ne_zero,
      Nat.cast_inj, Nat.pow_right_inj one_lt_two] at e
    omega
  refine ⟨L, {}, pullback_algebra_construction j A, equiv_centers, equiv_centers ▸ encard_n_torsion_points_frobenius_fixed _ n₀ (u.surjective.forall.2 fun P hP s => ?_)⟩
  have fix : spec_map_of_ring_hom_abelian_variety_classification (s.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ P.additive_spec_hom_left_component = P.additive_spec_hom_left_component := congrArg axiom_bundle.valuation_ring_structure.additive_spec_hom_left_component
    (morphism_evaluation_at_points ⟨s.1, fun z hz => s.2 z ((le_sup_left : K ≤ L) hz)⟩
      (fun z hz => s.2 z ((le_sup_right : _ ≤ L) (subset_adjoin _ _ hz))) P (zero.1 hP))
  refine valuation_ring_structure.ext (pullback.hom_ext ?_ ((Over.w (valuation_ring_structure.hom _)).trans (Over.w (valuation_ring_structure.hom _)).symm))
  exact ((Category.assoc (spec_map_of_ring_hom_abelian_variety_classification (s.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic)) _ _).trans
    (congrArg (spec_map_of_ring_hom_abelian_variety_classification (s.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ ·) (hu P))).trans (fix.trans (hu P).symm)

theorem nonrepresentability_property_matrix_quadratic_forms_3 : nonrepresentability_property_matrix_quadratic_forms_2 := by
  intro g g₀ t
  obtain ⟨K, _, A, hA, e⟩ := torsion_cardinality_property_exists g (t + 1) t.succ_ne_zero
  refine ⟨Module.finrank ℚ K, fun h =>
    (Nat.le_self_pow (mul_ne_zero two_ne_zero g₀) (t + 1)).not_gt (Nat.lt_succ_of_le ?_)⟩
  exact Nat.cast_le.1 (e.symm.trans_le ((Set.encard_le_encard fun P hP =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, t.succ_pos, hP⟩).trans (h K A le_rfl hA.le).1))

end matrix_quadratic_forms_2

import Proofs.scheme_sections_uniqueness
import Proofs.scheme_open_preimage_ideal
import Proofs.nullstellensatz_decomposition

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial valuation_height_bounds_4.derivation_height_main

noncomputable section

namespace proper_integral_group_scheme

variable {K : intermediate_field_Q_abelian_variety_classification} (A : proper_integral_group_scheme K)

instance X_is_comm_mon_obj : IsCommMonObj A.X :=
  haveI := A.proper
  haveI := A.integral
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

variable {A} {R S T : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

def algebra_hom_induces_spec_map (f : R →ₐ[K] S) :
    Over.mk (spec_map_of_ring_hom_abelian_variety_computability (algebraMap K S)) ⟶ Over.mk (spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R)) :=
  Over.homMk (spec_map_of_ring_hom_abelian_variety_computability (f : R →+* S)) (by
    simp only [Over.mk_hom, spec_map_of_ring_hom_abelian_variety_computability]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

theorem spec_map_id_eq_id : algebra_hom_induces_spec_map (AlgHom.id K R) = 𝟙 _ := by
  ext1
  simp [algebra_hom_induces_spec_map, spec_map_of_ring_hom_abelian_variety_computability]

theorem spec_map_comp_arithmetic_geometry_torsors_and_heights (f : R →ₐ[K] S) (f' : S →ₐ[K] T) :
    algebra_hom_induces_spec_map (f'.comp f) = algebra_hom_induces_spec_map f' ≫ algebra_hom_induces_spec_map f := by
  ext1
  simp [algebra_hom_induces_spec_map, spec_map_of_ring_hom_abelian_variety_computability, ← Spec.map_comp]
  rfl

def spec_map_alg_hom (f : R →ₐ[K] S) : A.pointed_stalk_hom (algebraMap K R) →* A.pointed_stalk_hom (algebraMap K S) where
  toFun P := algebra_hom_induces_spec_map f ≫ P
  map_one' := MonObj.comp_one _
  map_mul' P Q := MonObj.comp_mul _ _ _

end proper_integral_group_scheme

open proper_integral_group_scheme

variable {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {r : ℕ} (c : A.chart_data_matrix_quadratic_forms (r + 1)) {n : ℕ}
  (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)

def blowup_cover_instance (boolean_component_weight : ∀ i k, c.eval_chart_hom k (ρ i) = 0)
    (hk : ∀ k q, c.eval_chart_hom k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
        (∀ i, aeval x (ρ i) = 0) → aeval x q = 0) : functor_structure ρ where
  tree_truncation_data R _ _ := Additive (A.pointed_stalk_hom (algebraMap K R))
  group R _ _ := inferInstance
  map f := (spec_map_alg_hom f).toAdditive
  map_id P := by
    change algebra_hom_induces_spec_map (AlgHom.id K _) ≫ Additive.toMul P = Additive.toMul P
    rw [spec_map_id_eq_id, Category.id_comp]
  map_map f f' P := by
    change algebra_hom_induces_spec_map f' ≫ algebra_hom_induces_spec_map f ≫ Additive.toMul P = algebra_hom_induces_spec_map (f'.comp f) ≫ Additive.toMul P
    rw [spec_map_comp_arithmetic_geometry_torsors_and_heights, Category.assoc]
  extended_graph_type P j x := ⊤ ≤ P.toMul.left ⁻¹ᵁ c.domain j ∧ ∀ i, x i = gen_element_of_index_schanuel_main_existence P.toMul.left _ (c.ratio j i)
  chart_covering_bijection _ := True
  affine_open_contains_evaluation_range _ := trivial
  valuation_condition_equiv_invariance := by
    rintro R _ _ P j x ⟨hP, hx⟩
    have hx' : x = fun i => gen_element_of_index_schanuel_main_existence P.toMul.left _ (c.ratio j i) := funext hx
    subst hx'
    refine ⟨c.ratio_diagonal_is_unit hP, fun i => ?_⟩
    rw [aeval_def, ← c.eval_chart_hom_factorization _ hP, boolean_component_weight, sections_eq_ring_hom hP, map_zero]
  existence_of_specialization_graded_lifts_homogeneous := by
    intro R _ _ j x _ hxj hρ
    have surj := c.eval_chart_hom_surjective j
    let φ := (c.eval_chart_hom j).liftOfRightInverse _ (Function.rightInverse_surjInv surj)
      ⟨(aeval x).toRingHom, fun q hq => hk j q hq R x hxj hρ⟩
    have hφ : ∀ q, φ (c.eval_chart_hom j q) = aeval x q := fun q =>
      RingHom.liftOfRightInverse_comp_apply _ _ _ _ q
    have hc : φ.comp (c.const j) = algebraMap K R := by
      ext a
      have := hφ (C a)
      simp only [proper_integral_group_scheme.chart_data_matrix_quadratic_forms.eval_chart_hom, coe_eval₂Hom, eval₂_C, aeval_C] at this
      exact this
    obtain ⟨P, hP, complex_sign_to_zmod2⟩ := c.chart_hom_existence φ hc
    refine ⟨Additive.ofMul P, hP, fun i => ?_⟩
    change x i = gen_element_of_index_schanuel_main_existence P.left _ (c.ratio j i)
    rw [complex_sign_to_zmod2]
    have := hφ (X i)
    simp only [proper_integral_group_scheme.chart_data_matrix_quadratic_forms.eval_chart_hom, coe_eval₂Hom, eval₂_X, aeval_X] at this
    exact this.symm
  ext := by
    rintro R _ _ P Q j x ⟨hP, hx⟩ ⟨hQ, hy⟩
    exact c.chart_hom_injective_on_ratios hP hQ fun i => (hx i).symm.trans (hy i)
  shift_le_eq_smul := by
    rintro R _ _ P i j x y ⟨h_coset_prop, hx⟩ ⟨hPi, hy⟩
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx l, hx i, hy l]
    exact c.ratio_mul R _ i j l hPi h_coset_prop
  smul := by
    rintro R _ _ P i j x u - ⟨hP, hx⟩ hu
    have hi : ⊤ ≤ P.toMul.left ⁻¹ᵁ c.domain i :=
      (c.domain_containment_iff_unit_ratio hP i).2 (hx i ▸ ⟨⟨x i, u, by rw [mul_comm]; exact hu, hu⟩, rfl⟩)
    refine ⟨hi, fun l => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx l, c.ratio_mul R _ i j l hi hP, ← _root_.mul_assoc, ← hx i, hu, _root_.one_mul]
  divisibility_condition_sigma_equiv := by
    rintro R S _ _ _ _ f P j x ⟨hP, hx⟩
    obtain ⟨h', hv'⟩ := functoriality_sections hP (f : R →+* S)
    refine ⟨h', fun l => ?_⟩
    change f (x l) = gen_element_of_index_schanuel_main_existence (spec_map_of_ring_hom_abelian_variety_computability (f : R →+* S) ≫ P.toMul.left) _ _
    rw [hx l]
    exact (hv' _).symm
  cover := by
    intro L _ _ P
    have : Subsingleton (Spec (.of L)) := inferInstanceAs (Subsingleton (PrimeSpectrum L))
    obtain ⟨x₀⟩ : Nonempty (Spec (.of L)) := inferInstanceAs (Nonempty (PrimeSpectrum L))
    have hy : P.toMul.left x₀ ∈ (⨆ j, c.domain j) := by rw [c.cover]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
    exact ⟨j, _, fun x _ => Subsingleton.elim x₀ x ▸ hj, fun _ => rfl⟩
  isOpen := by
    intro R _ _ P j
    obtain ⟨I, hI⟩ := scheme_opens_preimage_ideal P.toMul.left (c.domain j)
    refine ⟨I, fun S _ _ f => ?_⟩
    exact Iff.trans ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, fun _ => rfl⟩⟩ (hI S (f : R →+* S))

theorem blowup_cover_main : power_annihilation := by
  intro K A r c
  obtain ⟨n, ρ, hh, boolean_component_weight, hk⟩ := dual_basis_of_independent c
  refine ⟨n, ρ, blowup_cover_instance c ρ boolean_component_weight hk, AddEquiv.refl _, hh, fun _ => trivial, fun P y => ?_⟩
  constructor
  · rintro ⟨j, hj, hP, hy⟩
    refine ⟨j, hP, Ne.isUnit hj, fun i => ?_⟩
    have : (y j)⁻¹ * y i = gen_element_of_index_schanuel_main_existence P.left _ (c.ratio j i) := hy i
    rw [← this, ← _root_.mul_assoc, mul_inv_cancel₀ hj, _root_.one_mul]
  · rintro ⟨j, hP, hu, hy⟩
    refine ⟨j, hu.ne_zero, hP, fun i => ?_⟩
    change (y j)⁻¹ * y i = gen_element_of_index_schanuel_main_existence P.left _ (c.ratio j i)
    rw [hy i, ← _root_.mul_assoc, inv_mul_cancel₀ hu.ne_zero, _root_.one_mul]

end

end abelian_variety_computability

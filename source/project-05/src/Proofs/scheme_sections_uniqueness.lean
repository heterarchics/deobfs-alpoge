import Proofs.abelian_variety_nullstellensatz

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MvPolynomial

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme} {U : Y.Opens} {P Q : Spec (.of R) ⟶ Y}

def sections_to_ring_hom (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem sections_eq_ring_hom (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : gen_element_of_index_schanuel_main_existence P U s = sections_to_ring_hom h s :=
  dite_eq_left h

theorem functoriality_sections (h : ⊤ ≤ P ⁻¹ᵁ U) (f : R →+* S) :
    ⊤ ≤ (spec_map_of_ring_hom_abelian_variety_computability f ≫ P) ⁻¹ᵁ U ∧ ∀ s, gen_element_of_index_schanuel_main_existence (spec_map_of_ring_hom_abelian_variety_computability f ≫ P) U s = f (gen_element_of_index_schanuel_main_existence P U s) := by
  have h' : ⊤ ≤ (spec_map_of_ring_hom_abelian_variety_computability f ≫ P) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ (spec_map_of_ring_hom_abelian_variety_computability f x))
  refine ⟨h', fun s => ?_⟩
  rw [gen_element_of_index_schanuel_main_existence, gen_element_of_index_schanuel_main_existence, dite_eq_left h, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (spec_map_of_ring_hom_abelian_variety_computability f) P U ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (P.appLE U ⊤ h s)) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))

theorem sections_roundtrip (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    spec_map_of_ring_hom_abelian_variety_computability (sections_to_ring_hom h) ≫ hU.fromSpec = P := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem scheme_from_sections_spec (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    ⊤ ≤ (spec_map_of_ring_hom_abelian_variety_computability φ ≫ hU.fromSpec) ⁻¹ᵁ U ∧ ∀ s, gen_element_of_index_schanuel_main_existence (spec_map_of_ring_hom_abelian_variety_computability φ ≫ hU.fromSpec) U s = φ s := by
  have h : ⊤ ≤ (spec_map_of_ring_hom_abelian_variety_computability φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_rfl
  refine ⟨h, fun s => ?_⟩
  have := Spec.map_injective ((cancel_mono hU.fromSpec).1 (sections_roundtrip hU h))
  rw [sections_eq_ring_hom h]
  exact congrArg (fun f => f.hom s) this

theorem scheme_uniqueness (hU : IsAffineOpen U) (hP : ⊤ ≤ P ⁻¹ᵁ U) (hQ : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, gen_element_of_index_schanuel_main_existence P U s = gen_element_of_index_schanuel_main_existence Q U s) : P = Q := by
  rw [← sections_roundtrip hU hP, ← sections_roundtrip hU hQ,
    show sections_to_ring_hom hP = sections_to_ring_hom hQ from RingHom.ext fun s => by
    rw [← sections_eq_ring_hom, ← sections_eq_ring_hom, e]]

theorem basic_open_unit_criterion (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (gen_element_of_index_schanuel_main_existence P U s) := by
  have := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine'] at this
  rw [← this, gen_element_of_index_schanuel_main_existence, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = r
  refine ⟨fun k => by_contra fun n => ?_,
    fun k p _ m => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m k)⟩
  obtain ⟨I, hI, m⟩ := exists_max_ideal_of_mem_nonunits n
  exact k (Set.mem_univ (⟨I, hI.isPrime⟩ : PrimeSpectrum R)) m

namespace proper_integral_group_scheme

variable {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {m : ℕ} (c : A.chart_data_matrix_quadratic_forms m)

namespace chart_data_matrix_quadratic_forms

def const (j : Fin m) : K →+* Γ(A.X.left, c.domain j) :=
  (Spec.preimage ((c.affine j).fromSpec ≫ A.X.hom)).hom

theorem const_spec_eq_compose (j : Fin m) : spec_map_of_ring_hom_abelian_variety_computability (c.const j) = (c.affine j).fromSpec ≫ A.X.hom :=
  Spec.map_preimage _

def eval_chart_hom (j : Fin m) : MvPolynomial (Fin m) K →+* Γ(A.X.left, c.domain j) :=
  eval₂Hom (c.const j) (c.ratio j)

variable {c} {e : K →+* R} {j : Fin m}

theorem localization_comp_const_eq (P : A.pointed_stalk_hom e) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) :
    (sections_to_ring_hom h).comp (c.const j) = e := by
  have w : P.left ≫ A.X.hom = spec_map_of_ring_hom_abelian_variety_computability e := Over.w P
  rw [← sections_roundtrip (c.affine j) h, Category.assoc, ← const_spec_eq_compose] at w
  simp only [spec_map_of_ring_hom_abelian_variety_computability] at w
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at w
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective w)

theorem eval_chart_hom_factorization (P : A.pointed_stalk_hom e) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) (p : MvPolynomial (Fin m) K) :
    gen_element_of_index_schanuel_main_existence P.left _ (c.eval_chart_hom j p) = p.eval₂ e fun i => gen_element_of_index_schanuel_main_existence P.left _ (c.ratio j i) := by
  simp only [sections_eq_ring_hom h, eval_chart_hom, coe_eval₂Hom, eval₂_comp_left, localization_comp_const_eq P h]
  rfl

theorem eval_chart_hom_surjective (j : Fin m) : Function.Surjective (c.eval_chart_hom j) := by
  intro s
  obtain ⟨p, hp⟩ := c.generate j s
  let P : A.pointed_stalk_hom (c.const j) := Over.homMk (c.affine j).fromSpec (c.const_spec_eq_compose j).symm
  have key := scheme_from_sections_spec (c.affine j) (RingHom.id _)
  simp only [spec_map_of_ring_hom_abelian_variety_computability, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at key
  refine ⟨p, ?_⟩
  have := hp _ (c.const j) P key.1
  simp only [P, Over.homMk_left, key.2, RingHom.id_apply] at this
  rw [this]
  rfl

theorem ratio_diagonal_is_unit {P : Spec (.of R) ⟶ A.X.left} (h : ⊤ ≤ P ⁻¹ᵁ c.domain j) : gen_element_of_index_schanuel_main_existence P _ (c.ratio j j) = 1 := by
  rw [c.chosen_section_at_j_is_one, sections_eq_ring_hom h, map_one]

theorem domain_containment_iff_unit_ratio {P : Spec (.of R) ⟶ A.X.left} (h : ⊤ ≤ P ⁻¹ᵁ c.domain j) (i : Fin m) :
    ⊤ ≤ P ⁻¹ᵁ c.domain i ↔ IsUnit (gen_element_of_index_schanuel_main_existence P _ (c.ratio j i)) := by
  rw [← basic_open_unit_criterion h, ← c.inf_eq]
  exact ⟨fun hi x hx => ⟨h hx, hi hx⟩, fun hu x hx => (hu hx).2⟩

theorem chart_hom_injective_on_ratios {P Q : A.pointed_stalk_hom e} (hP : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) (hQ : ⊤ ≤ Q.left ⁻¹ᵁ c.domain j)
    (boolean_component_weight : ∀ i, gen_element_of_index_schanuel_main_existence P.left _ (c.ratio j i) = gen_element_of_index_schanuel_main_existence Q.left _ (c.ratio j i)) : P = Q := by
  refine Over.OverMorphism.ext (scheme_uniqueness (c.affine j) hP hQ fun s => ?_)
  obtain ⟨p, rfl⟩ := c.eval_chart_hom_surjective j s
  rw [eval_chart_hom_factorization P hP, eval_chart_hom_factorization Q hQ]
  exact congrArg (fun g => eval₂ e g p) (funext boolean_component_weight)

theorem chart_hom_existence (φ : Γ(A.X.left, c.domain j) →+* R) (hφ : φ.comp (c.const j) = e) :
    ∃ P : A.pointed_stalk_hom e, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ ∀ s, gen_element_of_index_schanuel_main_existence P.left _ s = φ s := by
  refine ⟨Over.homMk (spec_map_of_ring_hom_abelian_variety_computability φ ≫ (c.affine j).fromSpec) ?_, scheme_from_sections_spec (c.affine j) φ⟩
  change (spec_map_of_ring_hom_abelian_variety_computability φ ≫ (c.affine j).fromSpec) ≫ A.X.hom = spec_map_of_ring_hom_abelian_variety_computability e
  rw [Category.assoc, ← const_spec_eq_compose, ← hφ]
  simp [spec_map_of_ring_hom_abelian_variety_computability, Spec.map_comp]

end chart_data_matrix_quadratic_forms

end proper_integral_group_scheme

end

end abelian_variety_computability

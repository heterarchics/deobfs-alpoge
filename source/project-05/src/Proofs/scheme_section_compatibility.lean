import Mathlib.Analysis.Calculus.FDeriv.Mul
import Proofs.proper_group_torsion_fixed

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme
namespace multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

open CategoryTheory AlgebraicGeometry MvPolynomial Topology
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def proportional_local_section_condition {J : Type} {ι : J → Type} (U : Set E) (g : ∀ j, E → ι j → ℂ) : Prop :=
  ∀ u ∈ U, ∀ u' ∈ U, (∀ j, ∃ c : ℂ, g j u' = c • g j u) →
    ∀ N ∈ 𝓝 u, ∀ᶠ w in 𝓝 u', ∃ w' ∈ N, ∀ j, ∃ c : ℂ, g j w = c • g j w'

end

def weighted_homogeneous_span_condition {A Ω α J κ : Type} [CommRing A] [Field Ω] {ι : J → Type} (e : A →+* Ω)
    (x : α → ∀ j, ι j → Ω) (y : α → κ → Ω) : Prop :=
  ∀ a₀, ∃ (p : κ → MvPolynomial (Σ j, ι j) A) (d : J →₀ ℕ),
    (∀ k, IsWeightedHomogeneous (fun s : Σ j, ι j => Finsupp.single s.1 1) (p k) d) ∧
    (fun k => eval₂ e (fun s => x a₀ s.1 s.2) (p k)) ≠ 0 ∧
    ∀ a, ∃ c : Ω, (fun k => eval₂ e (fun s => x a s.1 s.2) (p k)) = c • y a

variable {K : Type} [Field K]

structure affine_cover_data_galois_evaluation_ideal (X : Over (Spec (.of K))) (ι : Type) where
  U : ι → X.left.Opens
  t : ∀ j, ι → Γ(X.left, U j)
  choose_integral_root : ∀ j, IsAffineOpen (U j)
  cover : ⨆ j, U j = ⊤
  one : ∀ j, t j j = 1
  inf : ∀ i j, U j ⊓ U i = X.left.basicOpen (t j i)
  mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ U i →
    ⊤ ≤ P ⁻¹ᵁ U j → section_to_ring_hom_eval P (U j) (t j k) = section_to_ring_hom_eval P (U j) (t j i) * section_to_ring_hom_eval P
      (U i) (t i k)
  gen : ∀ j (s : Γ(X.left, U j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : over_category_object_from_ring_hom e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ U j →
      section_to_ring_hom_eval P.left (U j) s = eval₂ e (fun i => section_to_ring_hom_eval P.left (U j) (t j i)) p

def affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8 {X : Over (Spec (.of K))} {ι : Type} (c : affine_cover_data_galois_evaluation_ideal X ι)
    {R : Type} [CommRing R]
    (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.U j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * section_to_ring_hom_eval P (c.U j) (c.t j i)

def scheme_point_density {T : Scheme} {Ω : Type} [Field Ω] (S : Set (Spec (.of Ω) ⟶ T)) : Prop :=
  ∀ C V : Set T, IsClosed C → IsOpen V → (C ∩ V).Nonempty → ∃ P ∈ S, Set.range P ⊆ C ∩ V

end multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

end

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme
namespace multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
section
variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} {U : Y.Opens}
    {P Q : Spec (.of R) ⟶ Y}

noncomputable def section_ring_map (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem section_map_agrees_with_ring_map (h : ⊤ ≤ P ⁻¹ᵁ U) (s) : section_to_ring_hom_eval P U s = section_ring_map h s :=
  dite_eq_left h

theorem functoriality_sections (h : ⊤ ≤ P ⁻¹ᵁ U) (w : R →+* S) :
    ⊤ ≤ (spec_map_of_ring_hom_etale_derivations_galois_spectrum w ≫ P) ⁻¹ᵁ U ∧ ∀ s,
      section_to_ring_hom_eval (spec_map_of_ring_hom_etale_derivations_galois_spectrum w ≫ P) U s = w (section_to_ring_hom_eval P U s) := by
  have h' : ⊤ ≤ (spec_map_of_ring_hom_etale_derivations_galois_spectrum w ≫ P) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ (spec_map_of_ring_hom_etale_derivations_galois_spectrum w x))
  refine ⟨h', fun s => ?_⟩
  rw [section_to_ring_hom_eval, section_to_ring_hom_eval, dite_eq_left h, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (spec_map_of_ring_hom_etale_derivations_galois_spectrum w) P U ⊤ ⊤ h le_rfl]
  exact congrArg (fun f => f.hom (P.appLE U ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom w))

theorem from_spec_roundtrip (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    spec_map_of_ring_hom_etale_derivations_galois_spectrum (section_ring_map h) ≫ hU.fromSpec = P := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem morphism_determined_by_sections (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) (h' : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, section_to_ring_hom_eval P U s = section_to_ring_hom_eval Q U s) : P = Q := by
  rw [← from_spec_roundtrip hU h, ← from_spec_roundtrip hU h',
    show section_ring_map h = section_ring_map h' from RingHom.ext fun s => by
    rw [← section_map_agrees_with_ring_map, ← section_map_agrees_with_ring_map, e]]

theorem scheme_from_sections_spec (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    ⊤ ≤ (spec_map_of_ring_hom_etale_derivations_galois_spectrum φ ≫ hU.fromSpec) ⁻¹ᵁ U ∧ ∀ s,
      section_to_ring_hom_eval (spec_map_of_ring_hom_etale_derivations_galois_spectrum φ ≫ hU.fromSpec) U s = φ s := by
  have h : ⊤ ≤ (spec_map_of_ring_hom_etale_derivations_galois_spectrum φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_rfl
  refine ⟨h, fun s => ?_⟩
  have := Spec.map_injective ((cancel_mono hU.fromSpec).1 (from_spec_roundtrip hU h))
  rw [section_map_agrees_with_ring_map h]
  exact congrArg (fun f => f.hom s) this

theorem basic_open_preimage_unit (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (section_to_ring_hom_eval P U s) := by
  have := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine'] at this
  rw [← this, section_to_ring_hom_eval, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = r
  refine ⟨fun k => by_contra fun n => ?_,
    fun k p _ m => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m k)⟩
  obtain ⟨I, hI, m⟩ := exists_max_ideal_of_mem_nonunits n
  exact k (Set.mem_univ (⟨I, hI.isPrime⟩ : PrimeSpectrum R)) m

end

variable {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : affine_cover_data_galois_evaluation_ideal X ι)

theorem affine_cover_data_galois_evaluation_ideal.exists_chart_data {R : Type} [CommRing R] [IsLocalRing R]
    (P : Spec (.of R) ⟶ X.left) :
    ∃ x, c.G_property_transference_main_8 P x := by
  have : P (IsLocalRing.closedPoint R) ∈ ⨆ j, c.U j := by rw [c.cover]; trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 this
  have h := (Scheme.preimage_eq_top_of_closedPoint_mem P hj).ge
  have e : section_to_ring_hom_eval P (c.U j) (c.t j j) = 1 := by rw [c.one, section_map_agrees_with_ring_map h, map_one]
  exact ⟨fun i => section_to_ring_hom_eval P (c.U j) (c.t j i), j, h, by simp [e], fun i => by simp [e]⟩

theorem affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.base_change_index {R : Type} [CommRing R] {P : Spec (.of R) ⟶ X.left} {x : ι →
    R}
    (h : c.G_property_transference_main_8 P x) (j : ι) : (⊤ ≤ P ⁻¹ᵁ c.U j ↔ IsUnit (x j)) ∧
      (IsUnit (x j) → ∀ i, x i = x j * section_to_ring_hom_eval P (c.U j) (c.t j i)) := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have e : ⊤ ≤ P ⁻¹ᵁ c.U j ↔ IsUnit (x j) := by
    rw [h3 j, IsUnit.mul_iff, and_iff_right h2, ← basic_open_preimage_unit h1, ← c.inf,
      Scheme.Hom.preimage_inf, le_inf_iff,
      and_iff_right h1]
  refine ⟨e, fun u i => ?_⟩
  rw [h3 i, h3 j, c.mul R P j k i (e.2 u) h1, mul_assoc]

theorem affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.chart_data_scalar_equiv {R : Type} [CommRing R] {P : Spec (.of R) ⟶ X.left}
    {x y : ι → R}
    (h : c.G_property_transference_main_8 P x) : c.G_property_transference_main_8 P y ↔ ∃ a : Rˣ, y = a • x := by
  constructor
  · rintro ⟨j, h1, ⟨b, hb⟩, h3⟩
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := h.base_change_index c j
    obtain ⟨a, ha⟩ := ceiling_quotient_formula.1 h1
    refine ⟨b * a⁻¹, funext fun i => ?_⟩
    rw [h3 i, Pi.smul_apply, degree_formula_local_embedding_approximation ⟨a, ha⟩ i, ← ha, ← hb, Units.smul_def, smul_eq_mul, Units.val_mul,
      mul_assoc, Units.inv_mul_cancel_left]
  · rintro ⟨a, rfl⟩
    obtain ⟨j, h1, h2, h3⟩ := h
    refine ⟨j, h1, a.isUnit.mul h2, fun i => ?_⟩
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    rw [h3 i, mul_assoc]

theorem affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.map {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R')
    {P : Spec (.of R) ⟶ X.left} {x : ι → R} (h : c.G_property_transference_main_8 P x) :
    c.G_property_transference_main_8 (spec_map_of_ring_hom_etale_derivations_galois_spectrum ψ ≫ P) fun i => ψ (x i) := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := functoriality_sections h1 ψ
  exact ⟨j, ceiling_quotient_formula, h2.map ψ, fun i => by rw [degree_formula_local_embedding_approximation, ← map_mul, ← h3]⟩

theorem affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.ext {R : Type} [CommRing R] {e : K →+* R}
    {P Q : over_category_object_from_ring_hom e ⟶ X} {x : ι → R}
    (h : c.G_property_transference_main_8 P.left x) (k : c.G_property_transference_main_8 Q.left x) : P = Q := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := k.base_change_index c j
  refine Over.OverMorphism.ext (morphism_determined_by_sections (c.choose_integral_root j) h1 (ceiling_quotient_formula.2 h2) fun s => ?_)
  obtain ⟨p, hp⟩ := c.gen j s
  rw [hp R e P h1, hp R e Q (ceiling_quotient_formula.2 h2)]
  exact congrArg (eval₂ e · p) (funext fun i => h2.mul_left_cancel ((h3 i).symm.trans (degree_formula_local_embedding_approximation h2 i)))

theorem affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.pair_growth_function {F Ω : Type} [Field F] [Field Ω] (e : K →+* F)
    (ψ : F →+* Ω)
    {P : over_category_object_from_ring_hom (ψ.comp e) ⟶ X} {x : ι → F} (h : c.G_property_transference_main_8 P.left fun i => ψ (x i)) :
    ∃ Q : over_category_object_from_ring_hom e ⟶ X, c.G_property_transference_main_8 Q.left x ∧ spec_map_of_ring_hom_etale_derivations_galois_spectrum ψ ≫ Q.left = P.left := by
  obtain ⟨j, h1, h2, h3⟩ := h
  have e1 : ∀ s, ∃ y, ψ y = section_ring_map h1 s := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine ⟨eval₂ e (fun i => x i / x j) p, ?_⟩
    rw [← section_map_agrees_with_ring_map, hp Ω _ P h1, eval₂_comp_left]
    refine congrArg (eval₂ _ · p) (funext fun i => ?_)
    rw [Function.comp_apply, map_div₀, div_eq_iff h2.ne_zero, mul_comm]
    exact h3 i
  choose f hf using e1
  let φ : Γ(X.left, c.U j) →+* F :=
    { toFun := f
      map_one' := ψ.injective (by simp [hf])
      map_mul' a b := ψ.injective (by simp [hf])
      map_zero' := ψ.injective (by simp [hf])
      map_add' a b := ψ.injective (by simp [hf]) }
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := scheme_from_sections_spec (c.choose_integral_root j) φ
  have e2 : spec_map_of_ring_hom_etale_derivations_galois_spectrum ψ ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum φ ≫ (c.choose_integral_root j).fromSpec = P.left := by
    rw [← from_spec_roundtrip (c.choose_integral_root j) h1,
      show section_ring_map h1 = ψ.comp φ from RingHom.ext fun s => (hf s).symm,
      ← Category.assoc]
    exact congrArg (· ≫ _) (Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ)).symm
  refine ⟨Over.homMk (spec_map_of_ring_hom_etale_derivations_galois_spectrum φ ≫ (c.choose_integral_root j).fromSpec) ?_, ⟨j, ceiling_quotient_formula, ?_, fun i => ψ.injective ?_⟩,
    e2⟩
  · obtain ⟨g, hg⟩ := Spec.map_surjective ((spec_map_of_ring_hom_etale_derivations_galois_spectrum φ ≫ (c.choose_integral_root j).fromSpec) ≫ X.hom)
    have eval_rename_sum_inr_eq_aeval_map : Spec.map (g ≫ CommRingCat.ofHom ψ) = spec_map_of_ring_hom_etale_derivations_galois_spectrum (ψ.comp e) := by
      rw [Spec.map_comp, hg, ← Category.assoc]
      exact (congrArg (· ≫ X.hom) e2).trans (Over.w P)
    have bounded_rational_projection_from_linear_map : g = CommRingCat.ofHom e := CommRingCat.hom_ext (RingHom.ext fun a =>
      ψ.injective (congrArg (fun f => f.hom a) (Spec.map_injective eval_rename_sum_inr_eq_aeval_map)))
    exact hg.symm.trans (congrArg Spec.map bounded_rational_projection_from_linear_map)
  · exact Ne.isUnit fun m => h2.ne_zero (by simp [m])
  · refine (h3 i).trans ?_
    rw [map_mul, section_map_agrees_with_ring_map h1, ← hf]
    exact congrArg (fun a => ψ (x j) * ψ a) (degree_formula_local_embedding_approximation _).symm

theorem algebraically_closed_points_dense {Ω : Type} [Field Ω] [IsAlgClosed Ω] (e : K →+* Ω)
    (T : Over (Spec (.of K)))
    [LocallyOfFiniteType T.hom] : scheme_point_density (Set.range fun P : over_category_object_from_ring_hom e ⟶ T => P.left) := by
  intro C V hC hV h
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  obtain ⟨x, h1, hx⟩ := nonempty_inter_closedPoints h (hC.isLocallyClosed.inter hV.isLocallyClosed)
  have : IsFinite (T.left.fromSpecResidueField x ≫ T.hom) := by
    have := isClosed_singleton_iff_isClosedImmersion.1 hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  obtain ⟨g, hg⟩ := Spec.map_surjective (T.left.fromSpecResidueField x ≫ T.hom)
  have i : g.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, hg]
    infer_instance
  let _ := g.hom.toAlgebra
  let _ := e.toAlgebra
  have : Algebra.IsIntegral K (T.left.residueField x) := ⟨i⟩
  let l : T.left.residueField x →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨_, ⟨Over.homMk (spec_map_of_ring_hom_etale_derivations_galois_spectrum l.toRingHom ≫ T.left.fromSpecResidueField x) ?_, rfl⟩, ?_⟩
  · rw [Category.assoc, ← hg]
    exact (Spec.map_comp _ _).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext l.commutes)))
  · rintro _ ⟨y, rfl⟩
    change T.left.fromSpecResidueField x (spec_map_of_ring_hom_etale_derivations_galois_spectrum l.toRingHom y) ∈ _
    rwa [Scheme.fromSpecResidueField_apply]

end multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

end

namespace multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

open CategoryTheory Matrix MvPolynomial

structure algebraically_independent_family {k G ι : Type} [Field k] (x : G → ι → k) : Prop where
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : k), x a = c • x b → a = b
  closed : ∀ y : ι → k, y ≠ 0 → (∀ p : MvPolynomial ι k,
    (∀ a (c : k), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : k), y = c • x a
  irreducible_of_monic_mod_maximal : ∀ p q : MvPolynomial ι k, (∀ a (c : k), eval (c • x a) (p * q) = 0) →
    (∀ a (c : k), eval (c • x a) p = 0) ∨ ∀ a (c : k), eval (c • x a) q = 0

structure theta_function_analyticity {k E ι : Type} [Field k] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    (e : k →+* ℂ) (Λ : AddSubgroup E) (X : E → ι → ℂ) : Prop where
  diff : Differentiable ℂ X
  ne : ∀ z, X z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, X z = c • X w) ↔ z - w ∈ Λ
  derivative_injectivity : ∀ z t (c : ℂ), fderiv ℂ X z t = c • X z → t = 0
  q_bounded_closed_is_compact : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → k), X z = c • fun i => e (y i)

def pair_difference_chart_data {A k G ι : Type} [CommRing A] [Field k] [AddCommGroup G] (e : A →+* k)
    (x : G → ι → k) :
    Prop := weighted_homogeneous_span_condition e (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j)) fun a =>
      x (a.1 - a.2)

end multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

open CategoryTheory AlgebraicGeometry MvPolynomial Topology
variable {K : Type} [Field K]

structure equivariant_algebraically_independent_family (k : intermediate_field_Q_galois_automorphisms_alg_closure) {G ι : Type} [MulAction (field_fixing_subgroup k) G]
    (x : G → ι → alg_closure_Q) : Prop where
  nonempty : Nonempty G
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : alg_closure_Q), x a = c • x b → a = b
  smul : ∀ (g : field_fixing_subgroup k) a, ∃ c : alg_closure_Q, (fun i => g.1 (x a i)) = c • x (g • a)
  closed : ∀ y : ι → alg_closure_Q, y ≠ 0 → (∀ p : MvPolynomial ι alg_closure_Q,
    (∀ a (c : alg_closure_Q), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : alg_closure_Q),
      y = c • x a
  irreducible_of_monic_mod_maximal : ∀ p q : MvPolynomial ι alg_closure_Q, (∀ a (c : alg_closure_Q), eval (c • x a) (p * q) = 0) →
    (∀ a (c : alg_closure_Q), eval (c • x a) p = 0) ∨ ∀ a (c : alg_closure_Q), eval (c • x a) q = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure analytic_theta_conditions (e : alg_closure_Q →+* ℂ) (Λ : AddSubgroup E) {ι : Type} [Fintype ι]
    (f : E → ι → ℂ) :
    Prop where
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  derivative_injectivity : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  q_bounded_closed_is_compact : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → alg_closure_Q), f z = c • fun i => e (y i)

def ring_aut_compatible_with_phi {Λ : AddSubgroup E} {ι : Type} (f : E → ι → ℂ) (σ : RingAut ℂ)
    (φ : E ⧸ Λ →+ E ⧸ Λ) : Prop :=
  ∀ z w : E, φ z = w → ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

structure abelian_chart_lifting_data (e : alg_closure_Q →+* ℂ) {k : intermediate_field_Q_galois_automorphisms_alg_closure} (A : proper_integral_group_object_etale_derivations_galois_spectrum k) {ι : Type}
    (c : affine_cover_data_galois_evaluation_ideal A.X ι)
    (Λ : AddSubgroup E) (f : E → ι →
      ℂ) (u : E →+ additive_monoid_hom_to_obj A (e.comp (algebraMap k alg_closure_Q))) : Prop where
  surj : Function.Surjective u
  ker : u.ker = Λ
  co : ∀ z, c.G_property_transference_main_8 (u z).to_left_component (f z)

end multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E']
  {e : alg_closure_Q →+* ℂ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]
    {Λ : AddSubgroup E}
  {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ} {K : intermediate_field_Q_galois_automorphisms_alg_closure}

omit [Fintype ι] in
private theorem product_update_factorization_galois_evaluation_ideal (a : J → ι → ℂ) (x : J → ι) (j : J) (i : ι) :
    ∏ k, a k (Function.update x j i k) = a j i * ∏ k ∈ Finset.univ.erase j, a k (x k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

omit [Fintype ι] in
theorem product_scalar_proportionality {a b : J → ι → ℂ} (ha : ∀ j, a j ≠ 0) :
    (∃ c : ℂ, (fun x : J → ι => ∏ j, a j (x j)) = c • fun x : J → ι => ∏ j, b j (x j)) ↔
      ∀ j, ∃ c : ℂ, a j = c • b j := by
  constructor
  · rintro ⟨c, hc⟩ j
    choose x hx using fun j => Function.ne_iff.1 (ha j)
    have A : ∏ k ∈ Finset.univ.erase j, a k (x k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hx k
    refine ⟨c * (∏ k ∈ Finset.univ.erase j, b k (x k)) / ∏ k ∈ Finset.univ.erase j, a k (x k),
      funext fun i => ?_⟩
    have := congrFun hc (Function.update x j i)
    simp only [Pi.smul_apply, smul_eq_mul, product_update_factorization_galois_evaluation_ideal] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff A, this]
    ring
  · intro h
    choose c hc using h
    exact ⟨∏ j, c j, funext fun x => by simp [hc, Finset.prod_mul_distrib]⟩

private theorem differentiable_finset_prod_galois_evaluation_ideal {α : Type} (s : Finset α) {g : α → E →
    ℂ} (h : ∀ a, Differentiable ℂ (g a)) :
    Differentiable ℂ fun z => ∏ a ∈ s, g a z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp only [Finset.prod_cons]; exact (h a).mul ih

theorem analytic_function_pi_product (h : analytic_theta_conditions e Λ f) :
    analytic_theta_conditions e (AddSubgroup.pi Set.univ fun _ : J => Λ)
    fun (z : J → E) (x : J → ι) => ∏ j, f (z j) (x j) := by
  have d : ∀ j i, Differentiable ℂ fun z : J → E => f (z j) i := fun j i =>
    (differentiable_pi.1 h.diff i).comp (differentiable_apply j)
  have vec_val_fin_to_nat_valued : Differentiable ℂ fun (z : J → E) (x : J → ι) => ∏ j, f (z j) (x j) :=
    differentiable_pi.2 fun x => differentiable_finset_prod_galois_evaluation_ideal _ fun j => d j _
  refine ⟨vec_val_fin_to_nat_valued, fun z => ?_, fun z w => ?_, fun z t c k => ?_, ?_, fun z n hn hz => ?_⟩
  · choose x hx using fun j => Function.ne_iff.1 (h.ne (z j))
    exact Function.ne_iff.2 ⟨x, Finset.prod_ne_zero_iff.2 fun k _ => hx k⟩
  · rw [product_scalar_proportionality fun j => h.ne (z j)]
    simp [h.inj, AddSubgroup.mem_pi]
  · funext j
    choose x hx using fun j => Function.ne_iff.1 (h.ne (z j))
    have A : ∏ k ∈ Finset.univ.erase j, f (z k) (x k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hx k
    have hom_exists := (differentiable_finset_prod_galois_evaluation_ideal (Finset.univ.erase j) (fun k =>
      d k (x k)) z).hasFDerivAt
    generalize fderiv ℂ (fun z : J → E => ∏ k ∈ Finset.univ.erase j, f (z k) (x k)) z = H at hom_exists
    refine h.derivative_injectivity (z j) (t j) (c - H t / ∏ k ∈ Finset.univ.erase j, f (z k) (x k)) (funext fun i =>
      ?_)
    have a := hasFDerivAt_pi'.1 (vec_val_fin_to_nat_valued z).hasFDerivAt (Function.update x j i)
    have b := ((hasFDerivAt_pi'.1 (h.diff (z j)).hasFDerivAt i).comp z
      (hasFDerivAt_apply (𝕜 := ℂ) j z)).fun_mul hom_exists
    simp only [product_update_factorization_galois_evaluation_ideal] at a
    have ceiling_quotient_formula := DFunLike.congr_fun (a.unique b) t
    have degree_formula_local_embedding_approximation := congrFun k (Function.update x j i)
    simp only [Pi.smul_apply, smul_eq_mul, product_update_factorization_galois_evaluation_ideal] at degree_formula_local_embedding_approximation
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, degree_formula_local_embedding_approximation,
      add_apply, smul_apply, smul_eq_mul,
      Function.comp_apply] at ceiling_quotient_formula
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -ceiling_quotient_formula
  · obtain ⟨C, c1, c2⟩ := h.q_bounded_closed_is_compact
    refine ⟨Set.pi Set.univ fun _ => C, isCompact_univ_pi fun _ => c1, fun z => ?_⟩
    choose w period_matrix_col0 between_points_inequality using fun j => c2 (z j)
    exact ⟨w, fun j _ => period_matrix_col0 j, fun j _ => between_points_inequality j⟩
  · choose c y hy using fun j => h.alg (z j) n hn (hz j trivial)
    exact ⟨∏ j, c j, fun x => ∏ j, y j (x j), funext fun x => by
      simp [hy, Finset.prod_mul_distrib]⟩

end multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

end

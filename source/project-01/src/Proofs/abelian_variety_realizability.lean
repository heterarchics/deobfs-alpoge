import Proofs.scheme_morphism_lift
import Proofs.padic_norm_bounds

namespace matrix_quadratic_forms_2

open CategoryTheory AlgebraicGeometry galois_stabilizer_spec galois_stabilizer_arithmetic.approximation_spec_factorization MonObj Obj

variable {K : field_structure_def} [NumberField K]

noncomputable abbrev germ_image_set (w : rule_entry K) : ValuationSubring K := (w.valuation K).valuationSubring

def abelian_variety_realizable (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (w : rule_entry K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (germ_image_set w)))), IsProper G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (spec_map_of_ring_hom_abelian_variety_classification (germ_image_set w).subtype)).mapGrp.obj G)

def realizability_implies_property : Prop := ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (w : rule_entry K), abelian_variety_realizable A w → ramification_condition_ramification_uniformization A w

noncomputable def padic_integral_closure {p : ℕ} [Fact p.Prime] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) : ValuationSubring algebraic_closure_Q_galois_stabilizer_arithmetic :=
  ((NormedField.valuation (K := PadicAlgCl p)).comap e).valuationSubring

theorem padic_integral_closure_membership {p : ℕ} [Fact p.Prime] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} {z : algebraic_closure_Q_galois_stabilizer_arithmetic} : z ∈ padic_integral_closure e ↔ ‖e z‖ ≤ 1 := Iff.rfl

theorem padic_maximal_ideal_characterization {p : ℕ} [Fact p.Prime] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} {z : padic_integral_closure e} :
    z ∈ IsLocalRing.maximalIdeal (padic_integral_closure e) ↔ ‖e z‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [NumberField K] in
theorem bijection_compatible_with_galois {O : ValuationSubring K} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {G : Grp (Over (Spec (.of O)))} [IsProper G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (spec_map_of_ring_hom_abelian_variety_classification O.subtype)).mapGrp.obj G) {R : ValuationSubring algebraic_closure_Q_galois_stabilizer_arithmetic} {a : O →+* R}
    (ha : R.subtype.comp a = (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic).comp O.subtype) :
    ∃ j : (spec a ⟶ G.X) →* (spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) ⟶ A.X), Function.Bijective j ∧
      ∀ (ρ : R →+* R) (g : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) h h', R.subtype.comp ρ = g.comp R.subtype →
        ∀ x, j (spec_over_morphism ρ h ≫ x) = spec_over_morphism g h' ≫ j x := by
  let adj := Over.mapPullbackAdj (spec_map_of_ring_hom_abelian_variety_classification O.subtype)
  let κ : (Over.map (spec_map_of_ring_hom_abelian_variety_classification O.subtype)).obj (spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ spec a :=
    Over.homMk (spec_map_of_ring_hom_abelian_variety_classification R.subtype) ((spec_map_of_ring_hom_comp _ _).symm.trans ((congrArg card_product_bound_T ha).trans (spec_map_of_ring_hom_comp _ _)))
  have : IsDominant (spec_map_of_ring_hom_abelian_variety_classification R.subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective).le.trans bot_le)⟩
  have bij : Function.Bijective fun x : spec a ⟶ G.X => κ ≫ x := by
    refine ⟨fun x y e => ?_, fun P => ?_⟩
    · exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) G.X.hom
        ((Over.w x).trans (Over.w y).symm) (spec_map_of_ring_hom_abelian_variety_classification R.subtype) (congrArg (·.left) e))
    · have w : P.left ≫ G.X.hom = card_product_bound_T (R.subtype.comp a) := (Over.w P).trans ((Over.w κ).symm.trans (spec_map_of_ring_hom_comp _ _).symm)
      obtain ⟨Q, hQ⟩ := gen_sub_iterate G.X.hom R a P.left w
      obtain ⟨a', ha'⟩ := extension_exists (Q ≫ G.X.hom)
      have w' : card_product_bound_T (R.subtype.comp a') = card_product_bound_T (R.subtype.comp a) := by
        rw [← w, hQ, spec_map_of_ring_hom_comp, ← ha']
        exact (Category.assoc _ _ _).symm
      obtain rfl : a' = a := RingHom.ext fun z => R.subtype_injective (RingHom.congr_fun (spec_map_injective_approximation_spec_factorization w') z)
      exact ⟨Over.homMk Q ha', Over.OverMorphism.ext hQ.symm⟩
  refine ⟨MonoidHom.mk' (fun x => adj.homEquiv _ _ (κ ≫ x) ≫ φ.inv.hom.hom) fun x y => ?_,
    ((Grp.forget _).mapIso φ).symm.homToEquiv.bijective.comp ((adj.homEquiv _ _).bijective.comp bij),
    fun ρ g h h' e x => ?_⟩
  · simp only [Adjunction.homEquiv_unit, comp_mul, Functor.map_mul]
    exact mul_comp _ _ φ.inv.hom.hom
  · have : κ ≫ spec_over_morphism ρ h = (Over.map _).map (spec_over_morphism g h') ≫ κ :=
      Over.OverMorphism.ext ((spec_map_of_ring_hom_comp _ _).symm.trans ((congrArg card_product_bound_T e).trans (spec_map_of_ring_hom_comp _ _)))
    simp only [MonoidHom.mk'_apply]
    rw [← Category.assoc κ, this, Category.assoc, adj.homEquiv_naturality_left]
    exact Category.assoc _ _ _

theorem realizability_main_theorem : realizability_implies_property := by
  rintro K _ A w ⟨G, _, ⟨φ⟩⟩ g ⟨E, hg⟩ n P hn hP
  simp only [p_adic_power_condition, pow_one] at hg
  have hw : w = galois_stabilizer_arithmetic.padic_norm_roots_of_unity.height_one_ideal (E.e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) := by
    ext z
    exact E.above z
  let a : germ_image_set w →+* padic_integral_closure E.e := ((algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic).comp (germ_image_set w).subtype).codRestrict _ fun z =>
    (galois_stabilizer_arithmetic.padic_norm_roots_of_unity.valuation_le_one_iff_norm_le_one_padic_norm_bounds_and_embeddings (E.e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))).1 (hw ▸ z.2)
  let ρ : padic_integral_closure E.e →+* padic_integral_closure E.e := ((g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic).comp (padic_integral_closure E.e).subtype).codRestrict _ fun z => by
    simpa using add_mem (padic_integral_closure_membership.2 (hg z z.2).le) z.2
  have hρ : ρ.comp a = a := RingHom.ext fun z => Subtype.ext (g.2 _ z.1.2)
  obtain ⟨j, ⟨inj, posdef_matrix_surjectivity⟩, nat⟩ := bijection_compatible_with_galois φ (a := a) rfl
  obtain ⟨x, hx⟩ := posdef_matrix_surjectivity P.hom
  have e : j (spec_over_morphism ρ hρ ≫ x / x) = (g • P - P).hom := by
    rw [map_div, nat ρ g.1 hρ (galois_aut_compatible g) rfl, hx]
    rfl
  have one := trivialize_section_local_ring (P := spec_over_morphism ρ hρ ≫ x / x) (n := n)
    (by_contra fun u => hn ((E.above _).2 (by simpa using padic_maximal_ideal_characterization.1 u)))
    (inj (by
      rw [map_pow, e, map_one]
      change n • (g • P - P) = 0
      rw [smul_sub, smul_comm, hP, smul_zero, sub_zero]))
    (by
      rw [GrpObj.comp_div, div_eq_one, ← Category.assoc]
      exact congrArg (· ≫ x) (Over.OverMorphism.ext ((spec_map_of_ring_hom_comp _ _).symm.trans (congrArg card_product_bound_T (RingHom.ext fun z =>
        Ideal.Quotient.eq.2 (padic_maximal_ideal_characterization.2 (hg z z.2)))))))
  rw [one, map_one] at e
  exact sub_eq_zero.1 e.symm

end matrix_quadratic_forms_2

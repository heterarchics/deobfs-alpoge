import Mathlib.Data.Nat.Prime.Factorial
import Proofs.eventually_large_m_approximation

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open CategoryTheory AlgebraicGeometry MonObj

variable {O R T : Type} [CommRing O] [CommRing R] [CommRing T] {G : Over (Spec (.of O))}
    {C : Affine.affine_chart_data_affine_approximation_torsion_lifts G.hom}
  {a : O →+* R} {b : O →+* T} {P Q : over_spec_of_ring_hom a ⟶ G} {u v o : C.R →+* R}

variable (C) in
def lifts_to_affine (P : over_spec_of_ring_hom a ⟶ G) (u : C.R →+* R) : Prop :=
  P.left = Affine.affine_spec_map u ≫ C.ι

theorem lifts_to_affine.lifts_to_affine_comp_algebra_map (h : lifts_to_affine C P u) : u.comp (algebraMap O C.R) = a :=
  Affine.affine_spec_map_injective (by
    rw [Affine.affine_spec_map_comp, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P)

theorem lifts_to_affine.unique_2 (h : lifts_to_affine C P u) (h' : lifts_to_affine C P v) : u = v :=
  Affine.affine_spec_map_cancel C.ι (h.symm.trans h')

theorem lifts_to_affine.eq (h : lifts_to_affine C P u) (h' : lifts_to_affine C Q u) : P = Q :=
  Over.OverMorphism.ext (h.trans h'.symm)

theorem lifts_to_affine.map (h : lifts_to_affine C P u) (ψ : R →+* T) (e : ψ.comp a = b) :
    lifts_to_affine C (over_morphism_from_compatible_hom_galois_scheme_definitions ψ e ≫ P) (ψ.comp u) := by
  change Affine.affine_spec_map ψ ≫ P.left = _
  rw [Affine.affine_spec_map_comp, Category.assoc]
  exact congrArg _ h

theorem lifts_to_affine.congr (h : lifts_to_affine C P u) (e : P = Q) : lifts_to_affine C Q u := e ▸ h

theorem lifts_to_affine.lift {ψ : R →+* T} {e : ψ.comp a = b} {w : C.R →+* T} (h : lifts_to_affine C
    (over_morphism_from_compatible_hom_galois_scheme_definitions ψ e ≫ P) w)
    (surjectivity_alpha : Function.Surjective ψ) (nil : ∀ x, ψ x = 0 → x * x = 0) : ∃ u, lifts_to_affine C P u :=
  Affine.affine_spec_factorization C.ι _ (by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap ψ) := by
      rw [range_comap_of_surjective _ _ surjectivity_alpha]
      exact fun x hx => (p.2.mem_or_mem (nil x hx ▸ zero_mem _)).elim id id
    exact ⟨Affine.affine_spec_map w q, (congrArg (fun f => f q) h.symm :)⟩)

private theorem lifts_to_affine_exists (e : u.comp (algebraMap O C.R) = a) :
    ∃ P : over_spec_of_ring_hom a ⟶ G, lifts_to_affine C P u :=
  ⟨Over.homMk (Affine.affine_spec_map u ≫ C.ι) (by
    rw [Category.assoc, C.comp, ← Affine.affine_spec_map_comp, e]
    rfl), rfl⟩

def subring_diff_from_index_one (J : Ideal R) : Subring (Fin 3 → R) where
  carrier := {x | ∀ i, x i - x 1 ∈ J}
  mul_mem' hx hy i := Ideal.mul_sub_mul_mem J (hx i) (hy i)
  one_mem' i := by simp
  add_mem' hx hy i := by simpa only [Pi.add_apply, add_sub_add_comm] using add_mem (hx i) (hy i)
  zero_mem' i := by simp
  neg_mem' hx i := by simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using neg_mem (hx i)

def ring_hom_from_subring {J : Ideal R} (left_kernel_of_one_minus_eps : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) : subring_diff_from_index_one J →+* R where
  toFun x := x.1 0 - x.1 1 + x.1 2
  map_one' := by simp
  map_mul' x y := by
    simp only [Subring.coe_mul, Pi.mul_apply]
    linear_combination -left_kernel_of_one_minus_eps _ (x.2 0) _ (y.2 2) - left_kernel_of_one_minus_eps _ (x.2 2) _ (y.2 0)
  map_zero' := by simp
  map_add' x y := by
    simp only [Subring.coe_add, Pi.add_apply]
    ring

theorem lifts_to_affine_glue {J : Ideal R} (left_kernel_of_one_minus_eps : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) {u v o : T →+* R}
    (hu : u.comp b = o.comp b)
    (boolean_component_weight : v.comp b = o.comp b) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x, v x - o x ∈ J) :
    ∃ (S : Type) (_ : CommRing S) (π₀ π₁ π₂ σ : S →+* R) (U V : T →+* S), V.comp b = U.comp b ∧
      Function.Surjective π₁ ∧ (∀ x, π₁ x = 0 → x * x = 0) ∧ (∀ x, σ x = π₀ x - π₁ x + π₂ x) ∧
      π₀.comp U = u ∧ π₁.comp U = o ∧ π₂.comp U = o ∧ π₀.comp V = o ∧ π₁.comp V = o ∧
        π₂.comp V = v := by
  let π : Fin 3 → subring_diff_from_index_one J →+* R :=
    fun i => (Pi.evalRingHom (fun _ => R) i).comp (subring_diff_from_index_one J).subtype
  refine ⟨subring_diff_from_index_one J, inferInstance, π 0, π 1, π 2, ring_hom_from_subring left_kernel_of_one_minus_eps,
    (RingHom.pi ![u, o, o]).codRestrict _ fun x i => by fin_cases i <;> simp [hu' x],
    (RingHom.pi ![o, o, v]).codRestrict _ fun x i => by fin_cases i <;> simp [hv' x],
    RingHom.ext fun x => Subtype.ext (funext fun i => ?_), fun x => ⟨⟨fun _ => x, fun i => by
      simp⟩, rfl⟩,
    fun x hx => ?_, fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl,
      RingHom.ext fun _ => rfl,
    RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl⟩
  · fin_cases i
    exacts [(RingHom.congr_fun hu x).symm, rfl, RingHom.congr_fun boolean_component_weight x]
  · have m := fun i => x.2 i
    simp only [show x.1 1 = 0 from hx, sub_zero] at m
    exact Subtype.ext (funext fun i => left_kernel_of_one_minus_eps _ (m i) _ (m i))

variable [GrpObj G]

theorem lifts_to_affine.mul {J : Ideal R} (left_kernel_of_one_minus_eps : ∀ x ∈ J, ∀ y ∈ J,
    x * y = 0) (ho : lifts_to_affine C (1 : over_spec_of_ring_hom a ⟶ G) o)
    (hu : lifts_to_affine C P u) (boolean_component_weight : lifts_to_affine C Q v) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x,
      v x - o x ∈ J) :
    ∃ w, lifts_to_affine C (P * Q) w ∧ ∀ x, w x = u x - o x + v x := by
  obtain ⟨S, _, π₀, π₁, π₂, σ, U, V, k, surjectivity_alpha, nil, hσ, u₀, u₁, sum_problem_instance_parameters, v₀, v₁, v₂⟩ := lifts_to_affine_glue left_kernel_of_one_minus_eps
    (hu.lifts_to_affine_comp_algebra_map.trans ho.lifts_to_affine_comp_algebra_map.symm)
      (boolean_component_weight.lifts_to_affine_comp_algebra_map.trans ho.lifts_to_affine_comp_algebra_map.symm) hu' hv'
  obtain ⟨P', hP⟩ := lifts_to_affine_exists (u := U) rfl
  obtain ⟨Q', hQ⟩ := lifts_to_affine_exists k
  have e : ∀ (ψ : S →+* R) {P Q : over_spec_of_ring_hom a ⟶ G} {u v}, lifts_to_affine C P u →
    lifts_to_affine C Q v →
      ψ.comp U = u → ψ.comp V = v → ∃ s, over_morphism_from_compatible_hom_galois_scheme_definitions ψ s ≫ (P' * Q') = P * Q := by
    rintro ψ P Q _ _ hu boolean_component_weight rfl rfl
    exact ⟨hu.lifts_to_affine_comp_algebra_map, by rw [comp_mul, (hP.map ψ _).eq hu, (hQ.map ψ _).eq boolean_component_weight]⟩
  obtain ⟨s₀, e₀⟩ := e π₀ hu ho u₀ v₀
  obtain ⟨s₁, e₁⟩ := e π₁ ho ho u₁ v₁
  obtain ⟨s₂, e₂⟩ := e π₂ ho boolean_component_weight sum_problem_instance_parameters v₂
  simp only [RingHom.ext_iff, RingHom.comp_apply] at u₀ u₁ sum_problem_instance_parameters v₀ v₁ v₂
  obtain ⟨s₃, e₃⟩ := e σ hu boolean_component_weight (RingHom.ext fun x => by simp [*]) (RingHom.ext fun x => by simp [*])
  rw [_root_.mul_one] at e₀ e₁
  rw [_root_.one_mul] at e₂
  obtain ⟨W, hW⟩ := (ho.congr e₁.symm).lift surjectivity_alpha nil
  refine ⟨_, (hW.map _ s₃).congr e₃, fun x => ?_⟩
  rw [hu.unique_2 ((hW.map _ s₀).congr e₀), ho.unique_2 ((hW.map _ s₁).congr e₁),
    boolean_component_weight.unique_2 ((hW.map _ s₂).congr e₂)]
  exact hσ _

theorem lifts_to_affine.pow {J : Ideal R} (left_kernel_of_one_minus_eps : ∀ x ∈ J, ∀ y ∈ J,
    x * y = 0) (ho : lifts_to_affine C (1 : over_spec_of_ring_hom a ⟶ G) o)
    (hu : lifts_to_affine C P u) (hu' : ∀ x, u x - o x ∈ J) (n : ℕ) :
    ∃ w, lifts_to_affine C (P ^ n) w ∧ ∀ x, w x - o x = n * (u x - o x) := by
  induction n with
  | zero => exact ⟨o, pow_zero P ▸ ho, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    obtain ⟨w', k, k'⟩ := ho.mul left_kernel_of_one_minus_eps hw hu (fun x => hw' x ▸ J.mul_mem_left _ (hu' x)) hu'
    exact ⟨w', pow_succ P n ▸ k, fun x => by rw [k', hw']; push_cast; ring⟩

theorem torsion_free_proper_local [IsProper G.hom] [IsLocalRing R] {n : ℕ} (hn : IsUnit (n : R))
    (hP : P ^ n = 1)
    (red : over_morphism_from_compatible_hom_galois_scheme_definitions (IsLocalRing.residue R) rfl ≫ P = 1) : P = 1 := by
  obtain ⟨_, -, C, hC⟩ := Affine.proper_cover_by_affine_charts G.hom
  obtain ⟨j, hj⟩ := hC ((1 : over_spec_of_ring_hom a ⟶ G).left (IsLocalRing.closedPoint R))
  obtain ⟨o, ho⟩ : ∃ o, lifts_to_affine (C j) (1 : over_spec_of_ring_hom a ⟶ G) o :=
    Affine.affine_spec_local_factorization _ _ hj
  have ho' := ho.map (IsLocalRing.residue R) rfl
  rw [comp_one, ← red] at ho'
  obtain ⟨u, hu⟩ : ∃ u, lifts_to_affine (C j) P u :=
    Affine.affine_spec_local_factorization _ _ (by
    rw [← IsLocalRing.comap_closedPoint (IsLocalRing.residue R)]
    exact ⟨_, (congrArg (fun f => f (IsLocalRing.closedPoint _)) ho'.symm :)⟩)
  let I := Ideal.span (Set.range fun l => u ((C j).x l) - o ((C j).x l))
  have mem : ∀ x, u x - o x ∈ I := fun x => by
    induction (C j).gen.ge (Algebra.mem_top (x := x)) using Algebra.adjoin_induction with
    | mem x hx => exact hx.elim fun l e => e ▸ Ideal.subset_span ⟨l, rfl⟩
    | algebraMap r =>
      exact Ideal.Quotient.eq.1
        (congrArg _ (RingHom.congr_fun (hu.lifts_to_affine_comp_algebra_map.trans ho.lifts_to_affine_comp_algebra_map.symm) r))
    | add x y _ _ hx hy => simpa only [map_add, add_sub_add_comm] using add_mem hx hy
    | mul x y _ _ hx hy => simpa only [map_mul] using Ideal.mul_sub_mul_mem I hx hy
  let π := Ideal.Quotient.mk (I * I)
  have h₁ := ho.map π rfl
  rw [comp_one] at h₁
  obtain ⟨w, hw, hw'⟩ := h₁.pow (J := I.map π) (fun x hx y hy => by
    simpa [← Ideal.map_mul, π] using Ideal.mul_mem_mul hx hy) (hu.map π rfl)
    (fun x => (map_sub π _ _).symm ▸ Ideal.mem_map_of_mem π (mem x)) n
  rw [← comp_pow, hP, comp_one] at hw
  have bot : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I I
    (Submodule.fg_span (Set.finite_range _)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      have := hw' ((C j).x l)
      rw [hw.unique_2 h₁, sub_self, ← map_natCast π, eq_comm, (hn.map π).mul_right_eq_zero,
        sub_eq_zero] at this
      exact Ideal.Quotient.eq.1 this)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      exact Ideal.Quotient.eq.1 (RingHom.congr_fun ((hu.map _ rfl).unique_2 ho') _)))
  exact hu.eq ((RingHom.ext fun x => sub_eq_zero.1 ((bot ▸ mem x :) : _ ∈ (⊥ : Ideal R)) : u = o) ▸
    ho)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace matrix_quadratic_forms

open CategoryTheory AlgebraicGeometry MonObj Obj

variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K]

noncomputable abbrev stalk_image_subring (w : height_one_spectrum_of_ring_of_integers K) : ValuationSubring K :=
  (w.valuation K).valuationSubring

def is_proper_over_valuation_subring (A : proper_integral_group_obj K) (w : height_one_spectrum_of_ring_of_integers K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (stalk_image_subring w)))), IsProper G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (spec_map_of_ring_hom_galois_scheme_definitions (stalk_image_subring w).subtype)).mapGrp.obj G)

def main_statement_prop : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : proper_integral_group_obj K) (w : height_one_spectrum_of_ring_of_integers K),
  is_proper_over_valuation_subring A w → torsion_fixed_by_automorphism A w

noncomputable def padic_valuation_subring {p : ℕ} [Fact p.Prime] (e : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p) :
    ValuationSubring algebraic_closure_Q_galois_scheme_definitions :=
  ((NormedField.valuation (K := PadicAlgCl p)).comap e).valuationSubring

theorem padic_valuation_subring_mem_iff {p : ℕ} [Fact p.Prime] {e : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p} {z : algebraic_closure_Q_galois_scheme_definitions} :
    z ∈ padic_valuation_subring e ↔ ‖e z‖ ≤ 1 := Iff.rfl

private theorem mem_maximal_ideal_iff_norm_lt_one_matrix_quadratic_forms {p : ℕ} [Fact p.Prime] {e : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p}
    {z : padic_valuation_subring e} :
    z ∈ IsLocalRing.maximalIdeal (padic_valuation_subring e) ↔ ‖e z‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [NumberField K] in
theorem bijection_of_proper_group_actions {O : ValuationSubring K} {A : proper_integral_group_obj K}
    {G : Grp (Over (Spec (.of O)))} [IsProper G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (spec_map_of_ring_hom_galois_scheme_definitions O.subtype)).mapGrp.obj G)
      {R : ValuationSubring algebraic_closure_Q_galois_scheme_definitions} {a : O →+* R}
    (ha : R.subtype.comp a = (algebraMap K algebraic_closure_Q_galois_scheme_definitions).comp O.subtype) :
    ∃ j : (over_spec_of_ring_hom a ⟶ G.X) →* (over_spec_of_ring_hom (algebraMap K algebraic_closure_Q_galois_scheme_definitions) ⟶ A.X), Function.Bijective j ∧
      ∀ (ρ : R →+* R) (g : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions) h h', R.subtype.comp ρ = g.comp R.subtype →
        ∀ x, j (over_morphism_from_compatible_hom_galois_scheme_definitions ρ h ≫ x) = over_morphism_from_compatible_hom_galois_scheme_definitions g h' ≫ j x := by
  let adj := Over.mapPullbackAdj (spec_map_of_ring_hom_galois_scheme_definitions O.subtype)
  let κ : (Over.map (spec_map_of_ring_hom_galois_scheme_definitions O.subtype)).obj (over_spec_of_ring_hom (algebraMap K algebraic_closure_Q_galois_scheme_definitions)) ⟶ over_spec_of_ring_hom
    a :=
    Over.homMk (spec_map_of_ring_hom_galois_scheme_definitions R.subtype) ((Affine.affine_spec_map_comp _ _).symm.trans
      ((congrArg Affine.affine_spec_map ha).trans (Affine.affine_spec_map_comp _ _)))
  have : IsDominant (spec_map_of_ring_hom_galois_scheme_definitions R.subtype) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective).le.trans bot_le)⟩
  have bij : Function.Bijective fun x : over_spec_of_ring_hom a ⟶ G.X => κ ≫ x := by
    refine ⟨fun x y e => ?_, fun P => ?_⟩
    · exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) G.X.hom
        ((Over.w x).trans (Over.w y).symm) (spec_map_of_ring_hom_galois_scheme_definitions R.subtype) (congrArg (·.left) e))
    · have w : P.left ≫ G.X.hom = Affine.affine_spec_map (R.subtype.comp a) :=
        (Over.w P).trans ((Over.w κ).symm.trans (Affine.affine_spec_map_comp _ _).symm)
      obtain ⟨Q, hQ⟩ := Affine.valuation_ring_lifting_affine_approximation_torsion_lifts G.X.hom R a P.left w
      obtain ⟨a', ha'⟩ := Affine.affine_spec_morphism_surjective (Q ≫ G.X.hom)
      have w' : Affine.affine_spec_map (R.subtype.comp a') = Affine.affine_spec_map (R.subtype.comp a) := by
        rw [← w, hQ, Affine.affine_spec_map_comp, ← ha']
        exact (Category.assoc _ _ _).symm
      obtain rfl : a' = a :=
        RingHom.ext fun z =>
        R.subtype_injective (RingHom.congr_fun (Affine.affine_spec_map_injective w') z)
      exact ⟨Over.homMk Q ha', Over.OverMorphism.ext hQ.symm⟩
  refine ⟨MonoidHom.mk' (fun x => adj.homEquiv _ _ (κ ≫ x) ≫ φ.inv.hom.hom) fun x y => ?_,
    ((Grp.forget _).mapIso φ).symm.homToEquiv.bijective.comp
      ((adj.homEquiv _ _).bijective.comp bij),
    fun ρ g h h' e x => ?_⟩
  · simp only [Adjunction.homEquiv_unit, comp_mul, Functor.map_mul]
    exact mul_comp _ _ φ.inv.hom.hom
  · have : κ ≫ over_morphism_from_compatible_hom_galois_scheme_definitions ρ h = (Over.map _).map (over_morphism_from_compatible_hom_galois_scheme_definitions g h') ≫ κ :=
      Over.OverMorphism.ext ((Affine.affine_spec_map_comp _ _).symm.trans
        ((congrArg Affine.affine_spec_map e).trans (Affine.affine_spec_map_comp _ _)))
    simp only [MonoidHom.mk'_apply]
    rw [← Category.assoc κ, this, Category.assoc, adj.homEquiv_naturality_left]
    exact Category.assoc _ _ _

theorem number_field_subalgebra_property_holds : main_statement_prop := by
  rintro K _ A w ⟨G, _, ⟨φ⟩⟩ g ⟨E, hg⟩ n P hn hP
  simp only [padic_power_compatibility, pow_one] at hg
  have hw : w = theory_with_continuous_lub.height_one_spectrum_ideal_padic_norm_valuation_ideals (E.e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions)) := by
    ext z
    exact E.above z
  let a : stalk_image_subring w →+* padic_valuation_subring E.e :=
    ((algebraMap K algebraic_closure_Q_galois_scheme_definitions).comp (stalk_image_subring w).subtype).codRestrict _ fun z =>
    (theory_with_continuous_lub.valuation_le_one_iff_norm_le_one_padic_norm_valuation_ideals (E.e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))).1 (hw ▸ z.2)
  let ρ : padic_valuation_subring E.e →+* padic_valuation_subring E.e :=
    ((g.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions).comp (padic_valuation_subring E.e).subtype).codRestrict _ fun z => by
    simpa using add_mem (padic_valuation_subring_mem_iff.2 (hg z z.2).le) z.2
  have hρ : ρ.comp a = a := RingHom.ext fun z => Subtype.ext (g.2 _ z.1.2)
  obtain ⟨j, ⟨inj, surjectivity_alpha⟩, nat⟩ := bijection_of_proper_group_actions φ (a := a) rfl
  obtain ⟨x, hx⟩ := surjectivity_alpha P.to_monoid_hom
  have e : j (over_morphism_from_compatible_hom_galois_scheme_definitions ρ hρ ≫ x / x) = (g • P - P).to_monoid_hom := by
    rw [map_div, nat ρ g.1 hρ (galois_ringhom_compat_algebra_map g) rfl, hx]
    rfl
  have one := torsion_free_proper_local (P := over_morphism_from_compatible_hom_galois_scheme_definitions ρ hρ ≫ x / x) (n := n)
    (by_contra fun u => hn ((E.above _).2 (by simpa using mem_maximal_ideal_iff_norm_lt_one_matrix_quadratic_forms.1 u)))
    (inj (by
      rw [map_pow, e, map_one]
      change n • (g • P - P) = 0
      rw [smul_sub, smul_comm, hP, smul_zero, sub_zero]))
    (by
      rw [GrpObj.comp_div, div_eq_one, ← Category.assoc]
      exact congrArg (· ≫ x) (Over.OverMorphism.ext ((Affine.affine_spec_map_comp _ _).symm.trans
        (congrArg Affine.affine_spec_map (RingHom.ext fun z =>
        Ideal.Quotient.eq.2 (mem_maximal_ideal_iff_norm_lt_one_matrix_quadratic_forms.2 (hg z z.2)))))))
  rw [one, map_one] at e
  exact sub_eq_zero.1 e.symm

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace matrix_quadratic_forms

open NumberField

def uniform_boundedness_property_matrix_quadratic_forms : Prop := ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (X : proper_integral_group_obj K),
  (∃ n, ∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w), n < E.p → torsion_fixed_by_automorphism X w) ∧
    ∃ S : Finset (height_one_spectrum_of_ring_of_integers K), ∀ w ∉ S, torsion_fixed_by_automorphism X w

theorem conductor_dvd_iff_rational_integer_in_ideal {K : intermediate_field_Q_galois_scheme_definitions} {w : height_one_spectrum_of_ring_of_integers K} (E : prime_above_structure w) (n : ℕ) :
    rational_integer_in_ideal w n ↔ E.p ∣ n := by
  rw [rational_integer_in_ideal, E.above, show ((((n : ℤ) : 𝓞 K) : K) : algebraic_closure_Q_galois_scheme_definitions) = (n : ℤ) from map_intCast
    (algebraMap (𝓞 K) algebraic_closure_Q_galois_scheme_definitions) n,
    map_intCast, theory_with_continuous_lub.padic_algcl_norm_eq_rat, Padic.norm_intCast_lt_one_iff,
      Int.natCast_dvd_natCast]

theorem uniform_boundedness_holds : uniform_boundedness_property_matrix_quadratic_forms := by
  intro K _ X
  obtain ⟨m, hm⟩ := Affine.uniform_torsion_invariance_affine_main K ⟨X.X, X.grp, X.proper, X.integral⟩
  have key : ∀ w : height_one_spectrum_of_ring_of_integers K, ¬ rational_integer_in_ideal w m.factorial → torsion_fixed_by_automorphism X w :=
    fun w hw g ⟨E, hg⟩ n P hn hP =>
    points_over_algebra.ext (hm E.p E.e (not_le.1 fun le =>
      hw ((conductor_dvd_iff_rational_integer_in_ideal E _).2 (Nat.dvd_factorial E.prime.1.pos le))) n
      (E.prime.1.coprime_iff_not_dvd.2 (mt (conductor_dvd_iff_rational_integer_in_ideal E n).2 hn)).symm g.1
      (by rintro _ ⟨z, rfl⟩; exact g.2 z z.2) hg P.to_monoid_hom hP)
  have fin := Ideal.finite_factors (I := Ideal.span {((m.factorial : ℤ) : 𝓞 K)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast m.factorial_ne_zero)
  exact ⟨⟨m, fun w E lt => key w fun d => (E.prime.1.dvd_factorial.1 ((conductor_dvd_iff_rational_integer_in_ideal E _).1 d)).not_gt lt⟩,
    fin.toFinset, fun w hw => key w fun d => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 d))⟩

end matrix_quadratic_forms

end

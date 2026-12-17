import Proofs.spectrum_map_comp
import Proofs.nsmul_kernel_cardinality
import Proofs.galois_torsion_lifts

namespace kz_exponential_property

open CategoryTheory AlgebraicGeometry NumberField galois_stabilizer_arithmetic
namespace fg_subalgebra_separation

section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem fg_subalgebra_has_character {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem fg_subalgebra_separates_points {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ := fg_subalgebra_has_character (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have ceiling_quotient_formula : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← ceiling_quotient_formula, map_mul]
  exact mul_eq_zero_of_left e _

theorem choice_function_in_family {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := fg_subalgebra_separates_points h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : intermediate_field_Q_galois_stabilizer_arithmetic} {X : proper_integral_group_object_galois_stabilizer_arithmetic K}

theorem sub_map_map {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R} {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : tree_truncation_data X i) :
    tree_truncation_data.map X ψ h' (tree_truncation_data.map X φ h P) = tree_truncation_data.map X χ h'' P := by
  apply tree_truncation_data.ext
  rw [map_compose_ring_hom, map_compose_ring_hom, map_compose_ring_hom, ← Category.assoc, spectrum_map_composition.spec_preserves_composition, e]

theorem map_id_eq_self_fg_subalgebra_separation {R : Type} [CommRing R] {i : K →+* R} (h) (P : tree_truncation_data X i) :
    tree_truncation_data.map X (RingHom.id R) h P = P := by
  apply tree_truncation_data.ext
  rw [map_compose_ring_hom]
  simp [spec_map_of_ring_hom_galois_stabilizer_spec]

theorem map_injective_on_points {R S : Type} [CommRing R] [IsDomain R] [CommRing S] {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (tree_truncation_data.map X φ h) := by
  intro P Q e
  have : IsDominant (spec_map_of_ring_hom_galois_stabilizer_spec φ) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact tree_truncation_data.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((spectrum_map_composition.spectrum_map_coordinate_composition P).trans (spectrum_map_composition.spectrum_map_coordinate_composition Q).symm) (spec_map_of_ring_hom_galois_stabilizer_spec φ) (congrArg tree_truncation_data.additive_spec_hom_left_component e))

variable {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]

noncomputable abbrev alg_map_composite_fg_subalgebra_separation (K : intermediate_field_Q_galois_stabilizer_arithmetic) (R : Type) [CommRing R] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic R] : K →+* R :=
  (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic R).comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)

theorem alg_hom_compat_alg_map_composite {R S : Type} [CommRing R] [CommRing S] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic R] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic S]
    (s : R →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] S) : (s : R →+* S).comp (alg_map_composite_fg_subalgebra_separation K R) = alg_map_composite_fg_subalgebra_separation K S :=
  RingHom.ext fun _ => s.commutes _

theorem lift_to_QD (Q : tree_truncation_data X (alg_map_composite_fg_subalgebra_separation K Ω)) : ∃ (S : Subalgebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω) (_ : S.FG) (Q' : tree_truncation_data X (alg_map_composite_fg_subalgebra_separation K S)),
    tree_truncation_data.map X (S.val : S →+* Ω) (alg_hom_compat_alg_map_composite _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] algebraic_closure_Q_galois_stabilizer_arithmetic => tree_truncation_data.map X (s : S →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (alg_hom_compat_alg_map_composite s) Q').Finite →
      ∃ P : main_structure_unitary_approximation_setup X, tree_truncation_data.map X (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.additive_spec_hom_left_component x))
  have hr : Set.range Q.additive_spec_hom_left_component ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.additive_spec_hom_left_component hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.additive_spec_hom_left_component := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (alg_map_composite_fg_subalgebra_separation K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact spectrum_map_composition.spectrum_map_coordinate_composition Q
  have hab' : ∀ y : K, a (b y) = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : tree_truncation_data X i, P.additive_spec_hom_left_component = spec_map_of_ring_hom_galois_stabilizer_spec c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (spec_map_of_ring_hom_galois_stabilizer_spec c ≫ j) ?_), rfl⟩
    change (spec_map_of_ring_hom_galois_stabilizer_spec c ≫ j) ≫ X.X.hom = spec_map_of_ring_hom_galois_stabilizer_spec i
    rw [Category.assoc, ← hb, ← hc, ← spectrum_map_composition.spec_preserves_composition]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := alg_map_composite_fg_subalgebra_separation K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', tree_truncation_data.ext ?_, fun hf => ?_⟩
  · rw [map_compose_ring_hom, hQ', ← Category.assoc, spectrum_map_composition.spec_preserves_composition, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] algebraic_closure_Q_galois_stabilizer_arithmetic, (tree_truncation_data.map X (s : S →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (alg_hom_compat_alg_map_composite s) Q').additive_spec_hom_left_component =
        spec_map_of_ring_hom_galois_stabilizer_spec ((s : S →+* algebraic_closure_Q_galois_stabilizer_arithmetic).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [map_compose_ring_hom, hQ', ← Category.assoc, spectrum_map_composition.spec_preserves_composition]
    have k : ∀ z, ∃ c, algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine choice_function_in_family ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] algebraic_closure_Q_galois_stabilizer_arithmetic => tree_truncation_data.map X (s : S →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (alg_hom_compat_alg_map_composite s) Q')
        fun s : S →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] algebraic_closure_Q_galois_stabilizer_arithmetic => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg tree_truncation_data.additive_spec_hom_left_component h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of algebraic_closure_Q_galois_stabilizer_arithmetic => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := fg_subalgebra_has_character (S := S) ⟨_, rfl⟩
    refine ⟨tree_truncation_data.map X (s : S →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (alg_hom_compat_alg_map_composite s) Q', tree_truncation_data.ext ?_⟩
    rw [map_compose_ring_hom]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, spectrum_map_composition.spec_preserves_composition, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem nsmul_map_descent {n : ℕ} {P : main_structure_unitary_approximation_setup X} {Q : tree_truncation_data X (alg_map_composite_fg_subalgebra_separation K Ω)}
    (h : n • Q = tree_truncation_data.map X (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω) rfl P) : ∃ Q₀ : main_structure_unitary_approximation_setup X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := lift_to_QD Q
  obtain ⟨s⟩ := fg_subalgebra_has_character hS
  have k : n • Q' = tree_truncation_data.map X (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic S) rfl P := by
    apply map_injective_on_points (φ := (S.val : S →+* Ω)) Subtype.val_injective (alg_hom_compat_alg_map_composite _)
    rw [map_nsmul, e, h, sub_map_map _ _ _ _ (χ := algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω) rfl]
  refine ⟨tree_truncation_data.map X (s : S →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (alg_hom_compat_alg_map_composite s) Q', ?_⟩
  have := congrArg (tree_truncation_data.map X (s : S →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (alg_hom_compat_alg_map_composite s)) k
  rw [map_nsmul] at this
  exact this.trans ((sub_map_map _ (s : S →+* algebraic_closure_Q_galois_stabilizer_arithmetic) _ _ (χ := RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (RingHom.ext s.commutes)
    rfl P).trans (map_id_eq_self_fg_subalgebra_separation _ P))

theorem nsmul_kernel_card_eq {n : ℕ} (hf : Finite (nsmulAddMonoidHom (α := main_structure_unitary_approximation_setup X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := main_structure_unitary_approximation_setup X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := tree_truncation_data X (alg_map_composite_fg_subalgebra_separation K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P => ⟨tree_truncation_data.map X (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (map_injective_for_fields X _ rfl (congrArg Subtype.val e)), fun Q => ?_⟩
  · show n • tree_truncation_data.map X (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := lift_to_QD Q.1
    have k : n • Q' = 0 := by
      apply map_injective_on_points (φ := (S.val : S →+* Ω)) Subtype.val_injective (alg_hom_compat_alg_map_composite _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ := h ((Set.toFinite ((nsmulAddMonoidHom (α := main_structure_unitary_approximation_setup X) n).ker : Set (main_structure_unitary_approximation_setup X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (tree_truncation_data.map X (s : S →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (alg_hom_compat_alg_map_composite s)) n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, map_injective_for_fields X (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω) rfl ?_⟩, Subtype.ext hP⟩
    show tree_truncation_data.map X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem nsmul_surjective_and_kernel_card {I G : Type} [Fintype I] [AddCommGroup G] {u : (I → ℂ) →+ G}
    (hs : Function.Surjective u) (h1 : DiscreteTopology u.ker)
    (h2 : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (nsmulAddMonoidHom (α := G) n) ∧
      Nat.card (nsmulAddMonoidHom (α := G) n).ker = n ^ (2 * Fintype.card I) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have d : ∀ z : I → ℂ, n • ((n : ℂ)⁻¹ • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ n0]
  have d' : ∀ z : I → ℂ, (n : ℂ)⁻¹ • (n • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ n0]
  refine ⟨fun P => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hs P
    exact ⟨u ((n : ℂ)⁻¹ • z), (map_nsmul u n _).symm.trans (congrArg u (d z))⟩
  have : DiscreteTopology u.ker.toIntSubmodule := h1
  have : IsZLattice ℝ u.ker.toIntSubmodule := ⟨h2⟩
  have := ZLattice.module_finite ℝ u.ker.toIntSubmodule
  have := ZLattice.module_free ℝ u.ker.toIntSubmodule
  let f : u.ker.toIntSubmodule →+ G :=
    AddMonoidHom.mk' (fun z => u ((n : ℂ)⁻¹ • z.1)) fun z z' => by
      rw [← map_add, ← smul_add]; rfl
  have e1 : f.range = (nsmulAddMonoidHom (α := G) n).ker := by
    ext P
    constructor
    · rintro ⟨z, rfl⟩
      exact ((map_nsmul u n _).symm.trans (congrArg u (d z.1))).trans z.2
    · intro hP
      obtain ⟨z, rfl⟩ := hs P
      exact ⟨⟨n • z, (map_nsmul u n z).trans hP⟩, congrArg u (d' z)⟩
  have e2 : f.ker = (nsmulAddMonoidHom (α := u.ker.toIntSubmodule) n).range := by
    ext z
    constructor
    · exact fun hz => ⟨⟨_, hz⟩, Subtype.ext (d z.1)⟩
    · rintro ⟨y, rfl⟩
      exact (congrArg u (d' y.1)).trans y.2
  rw [← e1, ← AddSubgroup.index_ker, e2, AddSubgroup.index_range_nsmul, ZLattice.rank ℝ]
  simp [Module.finrank_pi_fintype, mul_comm]

end fg_subalgebra_separation

theorem main_hypotheses_imp_conclusion (h₁ : kz_exponential_property_2) (h₂ : tangent_space_surjectivity_condition) : nsmul_surjective_kernel_card := by
  intro K X n hn
  obtain ⟨e⟩ := pi_T_nonzero_implies_sigma
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (fg_subalgebra_separation.alg_map_composite_fg_subalgebra_separation K ℂ)
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := fg_subalgebra_separation.nsmul_surjective_and_kernel_card hu.surj ceiling_quotient_formula degree_formula_local_embedding_approximation hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := tree_truncation_data X (fg_subalgebra_separation.alg_map_composite_fg_subalgebra_separation K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (fg_subalgebra_separation.nsmul_kernel_card_eq ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (tree_truncation_data.map X (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) rfl P)
    exact fg_subalgebra_separation.nsmul_map_descent hQ
  · refine Finite.of_injective (β := (nsmulAddMonoidHom (α := tree_truncation_data X (fg_subalgebra_separation.alg_map_composite_fg_subalgebra_separation K ℂ)) n).ker)
      (fun P => ⟨tree_truncation_data.map X (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (map_injective_for_fields X _ rfl (congrArg Subtype.val e))
    show n • tree_truncation_data.map X (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem conclusion_implies_final (h : nsmul_surjective_kernel_card) : n_torsion_cardinality_formula := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K algebraic_closure_Q_galois_stabilizer_arithmetic := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω, e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = i := by
    let _ := i.toAlgebra
    let e : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (fg_subalgebra_separation.nsmul_kernel_card_eq (Ω := Ω) (Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn))).symm.trans k

end kz_exponential_property

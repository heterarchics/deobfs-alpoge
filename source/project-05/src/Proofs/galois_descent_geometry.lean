import Mathlib
import Proofs.abelian_variety_period_map
import Proofs.place_finiteness_galois
import Proofs.weighted_homogeneous_eval
import Proofs.padic_embedding_uniqueness
import Proofs.periodic_lattice_invariance
import Proofs.proper_flat_group_law
import Proofs.theta_series_derivative

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace matrix_quadratic_forms

open NumberField IntermediateField Matrix

variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {n : ℕ}

theorem integral_point_in_span {p : ℕ} [Fact p.Prime] {ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p} {v : Fin n → algebraic_closure_Q_galois_scheme_definitions}
    (h : ∀ γ : intermediate_field_degree_as_set_function K, padic_power_compatibility ι 1 γ.1 → ∀ i,
      γ.1 (v i) = v i) {M : Submodule (padic_valuation_subring ι) (Fin n → algebraic_closure_Q_galois_scheme_definitions)}
    (hM : ∀ γ : intermediate_field_degree_as_set_function K, γ.1 ∘ v ∈ M) :
      v ∈ Submodule.span (padic_valuation_subring ι) {u ∈ M | ∀ i, u i ∈ K} := by
  classical
  have := is_galois_extension_galois_automorphisms_alg_closure K
  let L := adjoin K (Set.range v)
  have : FiniteDimensional K L :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField L := .of_module_finite K L
  let x (i) : L := ⟨v i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have int (τ : L →ₐ[K] algebraic_closure_Q_galois_scheme_definitions) (y : 𝓞 L) : τ y ∈ padic_valuation_subring ι :=
    theory_with_continuous_lub.norm_integer_embedding_le_one (ι.comp τ.toRingHom) y
  have sep (τ : L →ₐ[K] algebraic_closure_Q_galois_scheme_definitions) : ∃ y : 𝓞 L, τ ≠ L.val → 1 ≤ ‖ι (L.val y - τ y)‖ := by
    by_contra! c
    refine (c 0).1 (AlgHom.ext fun z =>
      ι.injective (RingHom.congr_fun (padic_embedding_uniqueness_matrix_quadratic_forms_3 (ι := ι.comp L.val.toRingHom)
      (τ := ι.comp τ.toRingHom) (fun z => ?_) fun y =>
        (congrArg norm (map_sub ι _ _)).ge.trans_lt (c y).2) z).symm)
    obtain ⟨w, e⟩ := theory_with_continuous_lub.main_result_instance_padic_norm_valuation_ideals K p ι z fun γ f =>
      (adjoin_le_iff (F := K) (T := ((γ.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions).eqLocusField
      (RingHom.id algebraic_closure_Q_galois_scheme_definitions)).toIntermediateField fun a : K =>
        γ.2 a a.2)).2 (Set.range_subset_iff.2 (h γ f)) z.2
    exact ⟨algebraMap K L w, e, congrArg ι (τ.commutes w)⟩
  choose y hy using sep
  have key (S : Finset (L →ₐ[K] algebraic_closure_Q_galois_scheme_definitions)) :
    ∀ a : 𝓞 L, ∑ τ : L →ₐ[K] algebraic_closure_Q_galois_scheme_definitions, ((∏ s ∈ S, (τ (y s) - s (y s))) * τ a) • τ ∘ x ∈
      Submodule.span (padic_valuation_subring ι) {u ∈ M | ∀ i, u i ∈ K} := by
    induction S using Finset.induction_on with
    | empty =>
      refine fun a => Submodule.subset_span ⟨sum_mem fun τ _ => ?_, fun i => ?_⟩
      · let γ := AlgEquiv.ofBijective (τ.liftNormal algebraic_closure_Q_galois_scheme_definitions) (AlgHom.normal_bijective K algebraic_closure_Q_galois_scheme_definitions algebraic_closure_Q_galois_scheme_definitions _)
        rw [Finset.prod_empty, one_mul, show τ ∘ x = γ ∘ v from funext fun i =>
          (τ.liftNormal_commutes algebraic_closure_Q_galois_scheme_definitions (x i)).symm]
        exact M.smul_mem ⟨_, int τ a⟩ (hM ⟨γ.toRingEquiv, fun z m => γ.commutes ⟨z, m⟩⟩)
      · simp only [Finset.prod_empty, one_mul, Finset.sum_apply, Pi.smul_apply, Function.comp,
          smul_eq_mul, ← map_mul,
          ← trace_eq_sum_embeddings]
        exact Subtype.mem _
    | insert s S o ih =>
      intro a
      convert sub_mem (ih (y s * a)) (Submodule.smul_mem _ ⟨_, int s (y s)⟩ (ih a)) using 1
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change _ = _ - (s (y s) : algebraic_closure_Q_galois_scheme_definitions) • (_ : Fin n → algebraic_closure_Q_galois_scheme_definitions)
      push_cast
      rw [Finset.prod_insert o, map_mul, smul_smul, ← sub_smul]
      congr 1
      ring
  have := key (Finset.univ.erase L.val) 1
  rw [Finset.sum_eq_single L.val (fun τ _ o => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨o, Finset.mem_univ _⟩) (sub_self _), zero_mul,
      zero_smul])
    fun o => (o (Finset.mem_univ _)).elim] at this
  generalize hu : (∏ s ∈ _, _ : algebraic_closure_Q_galois_scheme_definitions) * _ = u at this
  have one : 1 ≤ ‖ι u‖ := by
    rw [← hu, show L.val (1 : 𝓞 L) = 1 from rfl, mul_one, map_prod, norm_prod]
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun s m => hy s (Finset.ne_of_mem_erase m)
  convert Submodule.smul_mem _ ⟨u⁻¹, by
    rw [padic_valuation_subring_mem_iff, map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ one⟩ this
  exact (inv_smul_smul₀ (fun o : u = 0 => by
    rw [o, map_zero, norm_zero] at one; exact one.not_gt one_pos) v).symm

theorem galois_descent_matrix_factorization {w : height_one_spectrum_of_ring_of_integers K} (E : prime_above_structure w) (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) {T : Type}
    {v : T → Fin n → algebraic_closure_Q_galois_scheme_definitions}
    (int : ∀ t i, v t i ∈ padic_valuation_subring E.e) (upper_range_set_is_closed : ∀ (γ : intermediate_field_degree_as_set_function K) t, ∃ t',
      γ.1 ∘ v t = v t')
    (fixed : ∀ γ : intermediate_field_degree_as_set_function K, padic_power_compatibility E.e 1 γ.1 → ∀ t i, γ.1 (v t i) = v t i) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) algebraic_closure_Q_galois_scheme_definitions) (B : Matrix (Fin n) (Fin m) algebraic_closure_Q_galois_scheme_definitions),
      (∀ l i, A l i ∈ K) ∧
      (∀ t, B *ᵥ A *ᵥ v t = v t ∧ ∀ l, (A *ᵥ v t) l ∈ padic_valuation_subring E.e) ∧ ∀ c : Fin m → ℂ,
        (∀ t, c ⬝ᵥ e ∘ (A *ᵥ v t) ∈ (padic_valuation_subring E.e).toSubring.map e) → ∀ l,
          c l ∈ (padic_valuation_subring E.e).toSubring.map e := by
  have val {a : K} : a ∈ stalk_image_subring w ↔ (a : algebraic_closure_Q_galois_scheme_definitions) ∈ padic_valuation_subring E.e :=
    valuation_norm_equivalence_etale_derivations_galois_spectrum ⟨E.p, E.e, E.above⟩
  let N := Submodule.span (padic_valuation_subring E.e) (Set.range v)
  let M : Submodule (stalk_image_subring w) (Fin n → stalk_image_subring w) :=
    { carrier := {u | (fun i => ((u i : K) : algebraic_closure_Q_galois_scheme_definitions)) ∈ N}
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun a _ => N.smul_mem ⟨_, val.1 a.2⟩ }
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun _ _) M
  obtain ⟨f, hf⟩ := (Matrix.of fun i l => ((b l).1 i : K)).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (mulVec_injective_iff.2
      ((LinearIndependent.iff_fractionRing (stalk_image_subring w) K).1
      (b.linearIndependent.map' ((Algebra.linearMap _ K).compLeft _ ∘ₗ M.subtype)
        (LinearMap.ker_eq_bot.2
        fun x y q => Subtype.ext (funext fun i => Subtype.ext (congrFun q i)))))))
  replace hf := congrArg (fun g => (LinearMap.toMatrix' g).map (algebraMap K algebraic_closure_Q_galois_scheme_definitions)) hf
  simp only [LinearMap.toMatrix'_comp, ← toLin'_apply', LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_id,
    Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hf
  set A := (LinearMap.toMatrix' f).map (algebraMap K algebraic_closure_Q_galois_scheme_definitions)
  set B := (Matrix.of fun i l => ((b l).1 i : K)).map (algebraMap K algebraic_closure_Q_galois_scheme_definitions)
  refine ⟨m, A, B, fun _ _ => Subtype.mem _, fun t => ?_, fun c h l => ?_⟩
  · have := integral_point_in_span (M := N) (fun γ q => fixed γ q t) fun γ =>
      (upper_range_set_is_closed γ t).elim fun t' q => Submodule.subset_span ⟨t', q.symm⟩
    generalize v t = u at this
    induction this using Submodule.span_induction with
    | mem u q =>
      have all : N ≤ Submodule.pi Set.univ fun _ =>
        LinearMap.range (Algebra.linearMap (padic_valuation_subring E.e) algebraic_closure_Q_galois_scheme_definitions) :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun t i _ => ⟨⟨_, int t i⟩, rfl⟩)
      let u' : M :=
        ⟨fun i => ⟨⟨u i, q.2 i⟩, val.2 ((all q.1 i trivial).elim fun z (r : z.1 = u i) =>
        r ▸ z.2 :)⟩, q.1⟩
      rw [show u = B *ᵥ fun l => ((b.repr u' l : K) : algebraic_closure_Q_galois_scheme_definitions) from funext fun i => by
        refine (congrArg (fun z => ((z.1 i : K) : algebraic_closure_Q_galois_scheme_definitions)) (b.sum_repr u')).symm.trans ?_
        generalize b.repr u' = c
        simp [B, mulVec, dotProduct, mul_comm],
        mulVec_mulVec _ A, hf, one_mulVec]
      exact ⟨rfl, fun l => val.1 (Subtype.mem _)⟩
    | zero => simp
    | add _ _ _ _ p q => exact ⟨by rw [mulVec_add, mulVec_add, p.1, q.1], fun l => by
        rw [mulVec_add]
        exact add_mem (p.2 l) (q.2 l)⟩
    | smul a _ _ p => exact ⟨by rw [mulVec_smul, mulVec_smul, p.1], fun l => by
        rw [mulVec_smul]
        exact mul_mem a.2 (p.2 l)⟩
  have all (u) (q : u ∈ N) : c ⬝ᵥ e ∘ (A *ᵥ u) ∈ (padic_valuation_subring E.e).toSubring.map e := by
    induction q using Submodule.span_induction with
    | mem _ q => exact q.elim fun t r => r ▸ h t
    | zero => simp [dotProduct]
    | add _ _ _ _ p q =>
      simpa [mulVec_add, dotProduct, mul_add, Finset.sum_add_distrib,
        -Subring.mem_map] using add_mem p q
    | smul a u _ p =>
      rw [mulVec_smul, show e ∘ (a • A *ᵥ u) = e a • e ∘ (A *ᵥ u) from funext fun _ =>
        map_mul e _ _, dotProduct_smul]
      exact mul_mem ⟨a, a.2, rfl⟩ p
  have := all (B *ᵥ Pi.single l 1) (mulVec_single_one B l ▸ (b l).2)
  rw [mulVec_mulVec, hf, one_mulVec] at this
  simpa [dotProduct, Pi.single_apply, apply_ite e, -Subring.mem_map] using this

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_evaluation_ideal_2
namespace matrix_quadratic_forms

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace

private theorem noetherian_space_finite_clopens (X : Type) [TopologicalSpace X] [NoetherianSpace X] :
    Finite (Clopens X) := by
  have := (NoetherianSpace.finite_irreducibleComponents (α := X)).to_subtype
  let f (U : Clopens X) : Set (irreducibleComponents X) := {Z | Z.1 ⊆ (U : Set X)}
  have le {U V : Clopens X} (h : f U = f V) : U ≤ V := fun x hx =>
    (Set.ext_iff.1 h ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩).1
      (isIrreducible_irreducibleComponent.2.isPreconnected.subset_isClopen U.isClopen ⟨x,
        mem_irreducibleComponent, hx⟩)
      mem_irreducibleComponent
  exact .of_injective _ fun U V h => le_antisymm (le h) (le h.symm)

private theorem proper_group_object_connected {κ : Type} [Field κ] [IsAlgClosed κ]
    (H : Over (Spec (.of κ))) [GrpObj H]
    [IsProper H.hom] (h : ∀ n : ℕ, n ≠ 0 → Surjective (𝟙 H ^ n).left) : ConnectedSpace H.left := by
  have := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have := QuasiCompact.compactSpace_of_compactSpace H.hom
  have : IsNoetherian H.left := {}
  have := noetherian_space_finite_clopens H.left
  have := LocallyOfFiniteType.jacobsonSpace H.hom
  let o : Spec (.of κ) := IsLocalRing.closedPoint κ
  have point {C : Set H.left} (hC : IsClosed C) (ne : C.Nonempty) :
    ∃ x : 𝟙_ _ ⟶ H, x.left o ∈ C := by
    obtain ⟨z, hz, closed⟩ := nonempty_inter_closedPoints ne hC.isLocallyClosed
    exact ⟨Over.homMk _ (pointOfClosedPoint_comp H.hom z closed),
      (pointOfClosedPoint_apply H.hom z closed o).symm ▸ hz⟩
  let t (x : 𝟙_ _ ⟶ H) : H ⟶ H := 𝟙 H * toUnit H ≫ x
  let _ : MulAction (𝟙_ _ ⟶ H) (Clopens H.left) :=
    { smul x U := ⟨(t x).left ⁻¹' U, U.isClopen.preimage (t x).left.continuous⟩
      one_smul U :=
        Clopens.ext (congrArg (fun f : H ⟶ H => f.left ⁻¹' U) (show t 1 = 𝟙 H by simp [t]))
      mul_smul x y U :=
        Clopens.ext (congrArg (fun f : H ⟶ H => f.left ⁻¹' U) (show t (x * y) = t x ≫ t y by
        simp [t, comp_mul, _root_.mul_assoc, ← Category.assoc])) }
  have fixed (x : 𝟙_ _ ⟶ H) (U : Clopens H.left) : x • U = U := by
    have := h _ (Nat.card_pos (α := Equiv.Perm (Clopens H.left))).ne'
    have : IsClosedImmersion x.left :=
      isClosedImmersion_of_comp_eq_id (Y := Spec (.of κ)) H.hom _ (Over.w x)
    obtain ⟨y, hy⟩ :=
      point (C := (𝟙 H ^ Nat.card (Equiv.Perm (Clopens H.left))).left ⁻¹' Set.range x.left)
      (x.left.isClosedEmbedding.isClosed_range.preimage (Scheme.Hom.continuous _))
      ((Set.nonempty_of_mem (Set.mem_range_self o)).preimage (Scheme.Hom.surjective _))
    obtain rfl : y ≫ 𝟙 H ^ _ = x :=
      Over.OverMorphism.ext (ext_of_apply_closedPoint_eq H.hom (Over.w _) (Over.w _)
      (hy.choose_spec.symm.trans (congrArg x.left (Subsingleton.elim (α := Spec (.of κ)) _ _))))
    rw [comp_pow, ← MulAction.toPerm_apply, ← MulAction.toPermHom_apply, map_pow, pow_card_eq_one',
      Equiv.Perm.one_apply]
  refine { isPreconnected_univ := fun u v hu boolean_component_weight cover ⟨a, _, ha⟩ ⟨b, _, hb⟩ => by_contra fun c => ?_
           toNonempty := ⟨η[H].left o⟩ }
  obtain rfl : v = uᶜ :=
    Set.ext fun z => ⟨fun p q => c ⟨z, trivial, q, p⟩, (cover trivial).resolve_left⟩
  obtain ⟨x, hx⟩ := point (isOpen_compl_iff.1 boolean_component_weight) ⟨a, ha⟩
  obtain ⟨y, hy⟩ := point hu.isClosed_compl ⟨b, hb⟩
  have : (x ≫ t (x⁻¹ * y)).left o ∈ u := (fixed (x⁻¹ * y) ⟨u, isOpen_compl_iff.1 boolean_component_weight, hu⟩).ge hx
  rw [show x ≫ t (x⁻¹ * y) = y by simp [t, comp_mul, ← Category.assoc]] at this
  exact hy this

variable {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {O : ValuationSubring K}
    {G : Grp (Over (Spec (.of O)))}

private theorem power_map_is_dominant (A : proper_integral_group_obj K) {n : ℕ} (n₀ : n ≠ 0) :
    IsDominant (𝟙 A.X ^ n).left := by
  refine ⟨dense_iff_inter_open.2 fun U hU ne => ?_⟩
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ :=
    algebraically_closed_points_dense (algebraMap K algebraic_closure_Q_galois_scheme_definitions) A.X _ U isClosed_univ hU (by
      rwa [Set.univ_inter])
  obtain ⟨Q, rfl⟩ : ∃ Q, Q ≫ 𝟙 A.X ^ n = P :=
    ((torsion_surjective_and_cardinality K (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) n n₀).1 P).imp fun Q h => by
    rw [comp_pow, Category.comp_id]
    exact h
  exact ⟨_, (hP ⟨IsLocalRing.closedPoint algebraic_closure_Q_galois_scheme_definitions, rfl⟩).2, Q.left _, rfl⟩

theorem geometrically_connected_from_proper_flat_matrix_quadratic_forms_3 [IsProper G.X.hom] [Flat G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (spec_map_of_ring_hom_galois_scheme_definitions O.subtype)).mapGrp.obj G) :
      GeometricallyConnected G.X.hom := by
  have power {S : Scheme} (f : S ⟶ _) (n : ℕ) :
      (Over.pullback f).map (𝟙 G.X ^ n) = 𝟙 ((Over.pullback f).mapGrp.obj G).X ^ n := by
    let _ : GrpObj ((Over.pullback f).obj G.X) := Functor.grpObjObj
    exact (map_pow (Over.pullback f).homMonoidHom _ n).trans
      (congrArg (· ^ n) ((Over.pullback f).map_id _))
  have surjective_cover (n : ℕ) (n₀ : n ≠ 0) : Surjective (𝟙 G.X ^ n).left := by
    have := valuation_subring_dominant_matrix_quadratic_forms_3 O
    have := power_map_is_dominant A n₀
    have : IsIso φ.hom.hom.hom.left := (((Grp.forget _) ⋙ Over.forget _).mapIso φ).isIso_hom
    let f : A.X.left ⟶ pullback G.X.hom (spec_map_of_ring_hom_galois_scheme_definitions O.subtype) := φ.hom.hom.hom.left
    have : IsIso f := this
    have e : φ.hom.hom.hom ≫ 𝟙 _ ^ n = (𝟙 _ ^ n) ≫ φ.hom.hom.hom := by
      rw [comp_pow, pow_comp, Category.comp_id, Category.id_comp]
    replace e : f ≫ ((Over.pullback _).map (𝟙 G.X ^ n)).left = (𝟙 A.X ^ n).left ≫ f :=
      congrArg Over.Hom.left ((congrArg _ (power _ n)).trans e)
    have : IsDominant ((f ≫ pullback.fst _ _) ≫ (𝟙 G.X ^ n).left) := by
      rw [show (f ≫ pullback.fst _ _) ≫ (𝟙 G.X ^ n).left = ((𝟙 A.X ^ n).left ≫ f) ≫ pullback.fst _
        _ by
        simp [← e, pullback.lift_fst]]
      infer_instance
    have := IsDominant.of_comp (f ≫ pullback.fst _ _) (𝟙 G.X ^ n).left
    have : IsProper ((𝟙 G.X ^ n).left ≫ G.X.hom) := by rwa [Over.w]
    have := IsProper.of_comp (𝟙 G.X ^ n).left G.X.hom
    exact surjective_of_isDominant_of_isClosed_range _ (Scheme.Hom.isClosedMap _).isClosed_range
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.2 fun k _ y => ?_⟩
  let i := spec_map_of_ring_hom_galois_scheme_definitions (algebraMap k (AlgebraicClosure k))
  have : Surjective i := ⟨Function.surjective_to_subsingleton _⟩
  have : IsProper ((Over.pullback (i ≫ y)).mapGrp.obj G).X.hom :=
    inferInstanceAs (IsProper (pullback.snd _ _))
  have : ConnectedSpace (pullback G.X.hom (i ≫ y) :) := proper_group_object_connected
    ((Over.pullback (i ≫ y)).mapGrp.obj G).X fun n n₀ =>
      power _ n ▸ MorphismProperty.overPullbackMap _ _ (surjective_cover n n₀)
  exact ((pullbackLeftPullbackSndIso G.X.hom y i).inv ≫ pullback.fst _ _).surjective.connectedSpace
    (Scheme.Hom.continuous _)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.galois_evaluation_ideal_2 multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open NumberField MvPolynomial

variable {K : intermediate_field_Q_galois_scheme_definitions} {B : proper_integral_group_obj K} {ι F : Type} [Field F] {c : chart_data_matrix_quadratic_forms B.X ι}
    {R : Subring F}

theorem chart_data_matrix_quadratic_forms.lifts_to_affine.orbit_equiv_scalar_multiple {P : AlgebraicGeometry.Spec (.of F) ⟶ B.X.left} {x y : ι → F}
    (h : c.lifts_to_affine P x) : c.lifts_to_affine P y ↔ ∃ a : Fˣ, y = a • x :=
  affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.chart_data_scalar_equiv ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ h

theorem chart_data_matrix_quadratic_forms.lifts_to_affine.pair_growth_function {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {P : points_over_algebra B
    (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))} {x : ι → ℂ} {y : ι → algebraic_closure_Q_galois_scheme_definitions}
    (h : c.lifts_to_affine P.to_left_component x) (hy : ∀ i, e (y i) = x i) :
      ∃ Q : admissible_prime_spectrum B, c.lifts_to_affine Q.to_left_component y := by
  obtain rfl := funext hy
  exact (affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.pair_growth_function ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7,
    c.8⟩ (algebraMap K algebraic_closure_Q_galois_scheme_definitions) e (P := P.to_monoid_hom) h).imp
    fun _ => And.left

theorem stalk_image_membership_iff [NumberField K] {w : height_one_spectrum_of_ring_of_integers K} (E : prime_above_structure w) (z : K) :
    z ∈ stalk_image_subring w ↔ ‖E.e z‖ ≤ 1 := by
  have : w = theory_with_continuous_lub.height_one_spectrum_ideal_padic_norm_valuation_ideals (E.e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions)) :=
    IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext E.above)
  exact (congrArg (z ∈ stalk_image_subring ·) this).to_iff.trans (theory_with_continuous_lub.valuation_le_one_iff_norm_le_one_padic_norm_valuation_ideals _)

theorem p_adic_polynomial_norm_bound {p : ℕ} [Fact p.Prime] {ε : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p} {O : Subring K}
    (mem : ∀ z : K, z ∈ O ↔ ‖ε (algebraMap K algebraic_closure_Q_galois_scheme_definitions z)‖ ≤ 1) {π : O} (hπ : Irreducible π) {y : ι →
      algebraic_closure_Q_galois_scheme_definitions}
    (int : ∀ i, y i ∈ padic_valuation_subring ε) {Φ Ψ : MvPolynomial ι O} {l : ℕ}
    (zero : aeval y (map O.subtype (Φ ^ l - C π * Ψ)) = 0) :
    ‖ε (eval₂ ((algebraMap K algebraic_closure_Q_galois_scheme_definitions).comp O.subtype) y Φ)‖ < 1 := by
  have small : ‖ε (algebraMap K algebraic_closure_Q_galois_scheme_definitions π)‖ < 1 :=
    not_le.1 fun h => hπ.not_isUnit (.of_mul_eq_one ⟨(π : K)⁻¹, by
    rw [mem, map_inv₀, map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ h⟩ (Subtype.ext (mul_inv_cancel₀ fun z =>
      hπ.ne_zero (Subtype.ext z))))
  rw [aeval_def, eval₂_map, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, sub_eq_zero] at zero
  refine lt_of_pow_lt_pow_left₀ l zero_le_one ?_
  rw [one_pow, ← norm_pow, ← map_pow, zero, map_mul, norm_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) small (padic_valuation_subring_mem_iff.1 ?_)
  rw [eval₂_eq]
  exact sum_mem fun m _ => mul_mem (padic_valuation_subring_mem_iff.2 ((mem _).1 (Ψ.coeff m).2)) (prod_mem fun i _ =>
    pow_mem (int i) _)

theorem unit_scaling_valuation_equiv {x : ι → F} {a : Fˣ} : is_denominator R (a • x) 1 ↔ is_denominator R x (a⁻¹ : Fˣ) := by
  simp [is_denominator, Units.smul_def, div_eq_mul_inv, mul_comm]

section
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : abelian_scheme_data g k Γ} {ψ : ι → phase_space_pair (Fin g) →
    ℂ} {S : Type} [CommRing S]

private theorem lattice_function_even_multiple {q : ℕ} {F : phase_space_pair (Fin g) → ℂ} (h : is_modular_form_condition X.Ω X.lattice q F) :
    periodic_function_structure (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : rational_pair_type (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ integer_lattice_subgroup (Fin g) :=
    ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • cast_integer_to_real_pair l = cast_rat_to_real_pair (2 • k • m) := by
    ext <;> simp [cast_rat_to_real_pair, cast_integer_to_real_pair, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

private theorem homogeneous_poly_lattice_condition {q : ℕ} (h : ∀ l, is_modular_form_condition X.Ω X.lattice q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : is_modular_form_condition X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(periodic_function_structure.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l =>
    lattice_function_even_multiple (h l)) fun d hd => ?_).gaussians_is_gaussian,
    fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = complex_exponential_factor ((q : ℝ) * symplectic_form_gaussian_sum_identities (cast_rat_to_real_pair l) a) • (ψ ·
      (a + cast_rat_to_real_pair l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, eval_homogeneous_smul_matrix_quadratic_forms hQ, gauss_kernel_twist, ← zpow_natCast, ← exp_int_mul_2]
    push_cast
    rw [mul_assoc]

theorem lattice_condition_eval2_homogeneous {q n : ℕ} (h : ∀ i, is_modular_form_condition X.Ω X.lattice q (ψ i)) (f : S →+* ℂ)
    {Φ : MvPolynomial ι S} (hΦ : Φ.IsHomogeneous n) :
      is_modular_form_condition X.Ω X.lattice (n * q) (fun a => eval₂ f (ψ · a) Φ) ∧
      ∀ z : ℂ, is_modular_form_condition X.Ω X.lattice (n * q) (z • fun a => eval₂ f (ψ · a) Φ) := by
  have form := homogeneous_poly_lattice_condition h (hΦ.map f)
  simp only [eval_map] at form
  exact ⟨form, fun z => (analytic_submodule X.Ω X.lattice (n * q)).smul_mem z form⟩

theorem galois_action_preserves_relation {σ : Γ} (h : ∀ i, equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) (ψ i) (ψ i))
    {f : S →+* ℂ}
    (hf : ∀ s, σ.1 (f s) = f s) (Φ : MvPolynomial ι S) :
    equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) (fun a => eval₂ f (ψ · a) Φ) fun a => eval₂ f (ψ · a) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C s => exact fun a => ⟨1, one_ne_zero, fun _ _ => by simp [hf]⟩
  | add p q hp hq =>
    intro a
    obtain ⟨⟨n, n₀, hn⟩, m, m₀, hm⟩ := And.intro (hp a) (hq a)
    exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' k => by
      simp only [eval₂_add, map_add, hn a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
        hm a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))]⟩
  | mul_X p i hp => simpa only [eval₂_mul, eval₂_X, Pi.mul_def] using X.equiv_pair_mul_theta_series_lattice_action_3 hp (h i)

end

theorem prime_exclusion_property {r : ℕ} (hr : r.Prime) (scheme : irreducible_implies_proper_smooth) (regular : complex_reduction_implies_uniform)
    (iso : isogeny_transfer) (h_integrality : integrality_main_property r) (retract : existence_polarization_integrality r)
      (basis : p_adic_integrality_result)
    (bounded : existence_intertwining_scalar r) (model : modular_form_spanning_result) : implies_proper_smooth (· ≠ r) := by
  intro K _ A w E ne good
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_scheme_definitions := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (algebraic_closure_Q_galois_scheme_definitions →+* ℂ) := ⟨(IsAlgClosed.lift : algebraic_closure_Q_galois_scheme_definitions →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, X, cont, automorphism_separating_valuation, model⟩ := model K A e
  replace automorphism_separating_valuation := automorphism_separating_valuation w E r hr ne.symm good
  have nd : ¬ E.p ∣ r := fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out hr).1 d)
  obtain ⟨W, N, Q', Q, q, n, κ, tensor_extraction, bal⟩ := retract K e _ k X E.p E.e nd automorphism_separating_valuation cont
  obtain ⟨infinite_place_coefficient_data, -, -, low⟩ := bounded K e _ k X E.p E.e nd automorphism_separating_valuation cont
  obtain ⟨π, hπ⟩ : ∃ π : (stalk_image_subring w).toSubring, Irreducible π :=
    IsDiscreteValuationRing.exists_irreducible (stalk_image_subring w)
  have s₀ : 16 * r ^ 2 * q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hr.ne_zero)) tensor_extraction.ne_zero
  have even : Even (16 * r ^ 2 * q) := ⟨8 * r ^ 2 * q, by ring⟩
  obtain ⟨⟨m, ψ, b, rat⟩, step⟩ := basis K e _ k X w E r _ π hr.two_le s₀ even hπ automorphism_separating_valuation cont
    ⟨infinite_place_coefficient_data, fun z => (low 0).2.2.elim fun _ h => h.1 (by simp [z]), fun a => by
      have b₀ : pair_of_fin_functions (Fin (topological_krull_dim A)) r := (low 0).2.2.choose
      simpa using (low (a - scale_lattice_point_rat b₀)).2.1 b₀⟩
  obtain ⟨B, c, u, i, surjective_cover, co⟩ := model _ m ψ s₀ ⟨r ^ 2 * q, mul_assoc ..⟩ b.form (fun F h => by
    obtain ⟨x, rfl, -⟩ := b.y_bound_implies_integral F h
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,
      rfl⟩)) rat
  refine iso K A B w i (scheme K B w _ c π hπ (regular K B w E e _ c π fun R _ hR => ?_))
  have key := h_integrality _ _ k _ X W N Q' Q q n κ _ R m ψ tensor_extraction bal
    (Subring.map_le_iff_le_comap.2 hR.ge) b
  refine ⟨fun P P' x y hx hy nested_aeval_evaluation_map gy => ?_, fun Φ Ψ d l hΦ hΨ rel P x hx nested_aeval_evaluation_map => ?_⟩
  · obtain ⟨⟨a, rfl⟩, a', rfl⟩ := And.intro (surjective_cover P) (surjective_cover P')
    obtain ⟨⟨μ, rfl⟩, ν, rfl⟩ := And.intro ((co a).orbit_equiv_scalar_multiple.1 hx) ((co a').orbit_equiv_scalar_multiple.1 hy)
    obtain ⟨ξ, h⟩ := (key a _ (unit_scaling_valuation_equiv.1 nested_aeval_evaluation_map)).1 a' _ (unit_scaling_valuation_equiv.1 gy)
    exact ⟨(Units.mk0 ξ h.1)⁻¹ • (ψ · (a - a')), map_sub u a a' ▸ (co _).orbit_equiv_scalar_multiple.2 ⟨_, rfl⟩,
      unit_scaling_valuation_equiv.2 h⟩
  obtain ⟨a, rfl⟩ := surjective_cover P
  obtain ⟨μ, rfl⟩ := (co a).orbit_equiv_scalar_multiple.1 hx
  let f := (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions)).comp (stalk_image_subring w).toSubring.subtype
  have form := lattice_condition_eval2_homogeneous b.form f hΦ
  have low : X.minimal_at_v r ((padic_valuation_subring E.e).toSubring.map e) ((f π)⁻¹ • fun a =>
    eval₂ f (ψ · a) Φ) := by
    intro j t ht
    choose y int hy using fun i => b.integral i j t ht
    obtain ⟨P, p⟩ := (co (cast_rat_to_real_pair t)).pair_growth_function hy
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    have fix : ∀ (σ : fixing_subgroup_galois_scheme_definitions (e '' K)) s, σ.1 (f s) = f s :=
      fun σ s => σ.2 _ (Set.mem_image_of_mem e s.1.2)
    have val : eval₂ f (ψ · (cast_rat_to_real_pair t)) Φ = e
      (eval₂ ((algebraMap K algebraic_closure_Q_galois_scheme_definitions).comp (stalk_image_subring w).toSubring.subtype) y Φ) := by
      rw [eval₂_comp_left, show e ∘ y = (ψ · (cast_rat_to_real_pair t)) from funext hy, ← RingHom.comp_assoc]
    have lt := p_adic_polynomial_norm_bound (O := (stalk_image_subring w).toSubring) (stalk_image_membership_iff E) hπ int (rel P y p)
    exact step _ (fun a => eval₂ f (ψ · a) Φ) ((even.pow_of_ne_zero two_ne_zero).mul_left d) form.1
      (fun σ => galois_action_preserves_relation (rat σ) (fix σ) Φ) j t ht _ val lt
  have := (key a _ (unit_scaling_valuation_equiv.1 nested_aeval_evaluation_map)).2 d _ (form.2 _) low
  rw [Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, inv_pow, div_inv_eq_mul, mul_assoc,
    ← div_eq_inv_mul, mul_comm] at this
  rwa [Units.smul_def, eval_homogeneous_scaling_galois_evaluation_ideal_2 _ hΦ]

end matrix_quadratic_forms

end

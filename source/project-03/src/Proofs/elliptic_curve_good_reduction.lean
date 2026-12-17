import Proofs.elliptic_curve_height_bound

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain WeierstrassCurve
open IntermediateField MonObj

def elliptic_curve_representability : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (W : WeierstrassCurve K)
  [W.IsElliptic], ∃ (A : geometrically_integral_proper_over_spec K) (c : ∀ {F : Type} [Field F], (Spec (.of F) ⟶ A.toOver.left) → (Fin 3 → F) → Prop)
    (θ : A.morphism_group_algebraic_closure ≃+ (W.baseChange (AlgebraicClosure ℚ)).toProjective.Point), A.dim = 1 ∧
    (∀ P, ∃ y, c P.toMul.left y ∧ (θ P).point = ⟦y⟧) ∧ ∀ (F : Type) [Field F] (P : Spec (.of F) ⟶ A.toOver.left),
      (∃ x, c P x) ∧ ∀ x, c P x → (∃ j, IsUnit (x j)) ∧ (∀ y, c P y ↔ ∃ a : Fˣ, y = a • x) ∧
        (∀ σ : F →+* F, c (Spec.map (CommRingCat.ofHom σ) ≫ P) fun i => σ (x i)) ∧
        ∀ (E : Type) [Field E] (e : K →+* E) (i : E →+* F),
          P ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (i.comp e)) → W.toProjective.polynomial.eval₂ (i.comp e) x = 0 ∧
            ∀ v : Fin 3 → E, (x = fun j => i (v j)) → ∃ Q, Spec.map (CommRingCat.ofHom i) ≫ Q = P

def fiber_product_existence_neron_group_law_main_theorems : Prop := ∀ K : IntermediateField ℚ (AlgebraicClosure ℚ),
  (∃ A : geometrically_integral_proper_over_spec K, A.dim = 0 ∧ IsIso A.toOver.hom) ∧ ∀ A B : geometrically_integral_proper_over_spec K, ∃ (C : geometrically_integral_proper_over_spec K)
    (p : C.toOver ⟶ A.toOver) (q : C.toOver ⟶ B.toOver), C.dim = A.dim + B.dim ∧ IsIso (lift p q) ∧
      IsMonHom p ∧ IsMonHom q

namespace derivation_extension_data

theorem ring_hom_preserves_nonsingular_good_reduction_existence {k : Type} [Field k] [DecidableEq k] {W : WeierstrassCurve.Projective k} (σ : k →+* k) {Q : W.Point}
    {z : Fin 3 → k} {x y : k} {h : W.toAffine.Nonsingular x y}
    (hz : ((WeierstrassCurve.Projective.Point.toAffineAddEquiv W).symm (.some x y h)).point = ⟦z⟧) (hQ : Q.point = ⟦fun i => σ (z i)⟧) :
    ∃ h', WeierstrassCurve.Projective.Point.toAffineAddEquiv W Q = .some (σ x) (σ y) h' := by
  obtain ⟨u, rfl⟩ : ∃ u : kˣ, u • ![x, y, 1] = z := Quotient.eq.1 hz.symm
  obtain @⟨Q, n⟩ := Q
  obtain rfl : Q = ⟦![σ x, σ y, 1]⟧ := hQ.trans (Quotient.eq.2 ⟨Units.map σ u, funext fun i => by
    fin_cases i <;> simp [Units.smul_def]⟩)
  exact ⟨_, WeierstrassCurve.Projective.Point.toAffineLift_some n⟩

theorem generic_point_composition {K : Type} [Field K] (A : geometrically_integral_proper_over_spec K) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K A.functionField_abelian_scheme_morphisms)) := by
  change _ = Spec.map (_ ≫ _ ≫ A.toOver.left.presheaf.germ ⊤ _ trivial)
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ, Category.assoc, Category.assoc,
    ← Scheme.toSpecΓ_naturality_assoc]
  simp

variable (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (t : ℕ)

def matrix_action_submodule_transfer (g : ℕ) (A : geometrically_integral_proper_over_spec K) : Prop := A.dim = g ∧ (∃ x y : Fin g → A.functionField_abelian_scheme_morphisms, generating_tuple_condition K t x y) ∧
  ∀ w : HeightOneSpectrum (𝓞 K), ((t * (16 * t - 1) : ℕ) : 𝓞 K) ∉ w.asIdeal → A.galois_triviality_on_torsion w

theorem to_multilinear_map (elliptic_curve_set : elliptic_curve_representability) (good : valuation_torsion_point_uniqueness) (gen : integral_scheme_function_field_surjective_neron_group_law_main_theorems_2) (ht : 0 < t) : ∃ A, matrix_action_submodule_transfer K t 1 A := by
  classical
  let W : WeierstrassCurve ℤ := ⟨1, 4 * t, 0, t, 0⟩
  have hΔ : W.Δ = ((t * (16 * t - 1) : ℕ) : ℤ) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    push_cast
    ring
  have : (W.baseChange K).IsElliptic := ⟨by
    rw [WeierstrassCurve.baseChange, map_Δ, hΔ, isUnit_iff_ne_zero, map_pow, map_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.mul_pos ht (by omega)).ne')⟩
  obtain ⟨B, c, θ, dim, hθ, hc⟩ := elliptic_curve_set K (W.baseChange K)
  refine ⟨B, dim, ?_, fun w hw σ hσ ⟨p, _, e, above, inertia_subgroup_reduction_valuation_roth⟩ n P hn hP => ?_⟩
  · obtain ⟨⟨z, hz⟩, hc⟩ := hc B.functionField_abelian_scheme_morphisms (B.toOver.left.fromSpecStalk (genericPoint _))
    obtain ⟨unit, smul, -, eq⟩ := hc z hz
    have top (E : IntermediateField K B.functionField_abelian_scheme_morphisms) (v : Fin 3 → E)
        (h : ∃ a : B.functionField_abelian_scheme_morphismsˣ, (fun i => (v i).1) = a • z) : E = ⊤ := by
      obtain ⟨Q, hQ⟩ := ((hc _ ((smul _).2 h)).2.2.2 E (algebraMap K E) (algebraMap E _) (generic_point_composition B)).2 v rfl
      exact eq_top_iff.2 fun x _ => (gen _ E _ _ hQ x).elim fun y e => e ▸ y.2
    replace eq := (eq K (RingHom.id K) (algebraMap K _) (generic_point_composition B)).1
    simp only [WeierstrassCurve.Projective.polynomial, W, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      ← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂Hom_X', map_sub, map_add, map_pow, map_one, map_zero, map_mul,
      map_natCast, map_ofNat] at eq
    by_cases h : z 2 = 0
    · have h₀ : z 0 = 0 := by simpa [h] using eq
      obtain ⟨u, hu⟩ : IsUnit (z 1) := unit.elim fun j => by fin_cases j <;> simp [h, h₀]
      refine ⟨0, 0, fun _ => by simp [elliptic_curve_relation], top _ ![0, 1, 0] ⟨u⁻¹, funext fun i => ?_⟩⟩
      fin_cases i <;> simp [h, h₀, ← hu, Units.smul_def]
    · refine ⟨fun _ => z 0 / z 2, fun _ => z 1 / z 2, fun _ => ?_, top _ ![⟨z 0 / z 2, subset_adjoin _ _ (by simp)⟩,
        ⟨z 1 / z 2, subset_adjoin _ _ (by simp)⟩, 1] ⟨(Units.mk0 _ h)⁻¹, funext fun i => ?_⟩⟩
      · unfold elliptic_curve_relation
        field_simp
        linear_combination eq
      · fin_cases i <;> simp [h, Units.smul_def, div_eq_inv_mul]
  · let v := (NormedField.valuation (K := PadicAlgCl p)).comap e
    have one (m : ℕ) (h : (m : 𝓞 K) ∉ w.asIdeal) : v m = 1 := le_antisymm
      (show ‖e m‖ ≤ 1 from map_natCast e m ▸ IsUltrametricDist.norm_natCast_le_one _ m)
      (show 1 ≤ ‖e m‖ by simpa using (above m).not.1 h)
    have sep := good _ v W n
    rw [show @WeierstrassCurve.baseChange _ _ W _ _ (Ring.toIntAlgebra _) = (W.baseChange K).baseChange _ from
      (congrArg W.map (RingHom.ext_int _ _)).trans (W.map_map _ _).symm] at sep
    let ϑ := θ.trans (WeierstrassCurve.Projective.Point.toAffineAddEquiv _)
    obtain ⟨R, rfl⟩ := ϑ.symm.surjective P
    have hR : n • R = 0 := ϑ.symm.injective (by rw [map_nsmul, map_zero]; exact hP)
    obtain _ | ⟨x, y, h⟩ := R
    · exact (congrArg _ ϑ.symm.map_zero).trans ((map_zero _).trans ϑ.symm.map_zero.symm)
    obtain ⟨z, hz, int_mv_polynomial_eval⟩ := hθ (ϑ.symm (.some x y h))
    obtain ⟨z', hz', w_relation_result⟩ := hθ (B.galois_action_morphism_group σ hσ (ϑ.symm (.some x y h)))
    obtain ⟨u, hu⟩ := (((hc _ _).2 _ (((hc _ _).2 z hz).2.2.1 σ)).2.1 z').1 hz'
    obtain ⟨h', e'⟩ := ring_hom_preserves_nonsingular_good_reduction_existence (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)
      ((congrArg _ (θ.apply_symm_apply _).symm).trans int_mv_polynomial_eval) (w_relation_result.trans (Quotient.eq.2 ⟨u, hu.symm⟩))
    obtain ⟨⟨hx, hy⟩, k⟩ := sep x y _ _ h h' (by rw [hΔ, Int.cast_pow, map_pow, Int.cast_natCast, one _ hw, one_pow])
      (one n hn) hR
    obtain ⟨ex, eval_mv_poly_map⟩ := k (by
      rw [← e']
      exact (map_nsmul ϑ n _).symm.trans ((congrArg ϑ ((map_nsmul (B.galois_action_morphism_group σ hσ) n _).symm.trans
        ((congrArg _ hP).trans (map_zero _)))).trans (map_zero ϑ))) (inertia_subgroup_reduction_valuation_roth x hx) (inertia_subgroup_reduction_valuation_roth y hy)
    refine ϑ.injective (e'.trans (.trans ?_ (ϑ.apply_symm_apply _).symm))
    simp only [ex, eval_mv_poly_map]

end derivation_extension_data

open derivation_extension_data in
theorem number_field_elliptic_curve_existence_main (elliptic_curve_set : elliptic_curve_representability) (prods : fiber_product_existence_neron_group_law_main_theorems) (good : valuation_torsion_point_uniqueness) (gen : integral_scheme_function_field_surjective_neron_group_law_main_theorems_2)
    (ring_aut_compatible_with_period_relation : congruence_symmetry) : number_field_elliptic_curve_existence := by
  intro K _ t g ht
  obtain ⟨E, lifted_point_value, ⟨a, b, index_map_fin2_to_fin7, top⟩, hE⟩ := to_multilinear_map K t elliptic_curve_set good gen ht
  suffices ∃ A, matrix_action_submodule_transfer K t g A by
    obtain ⟨A, rfl, ⟨x, y, h⟩, k⟩ := this
    exact ⟨A, x, y, rfl, h, k⟩
  induction g with
  | zero =>
    obtain ⟨A, d, iso⟩ := (prods K).1
    refine ⟨A, d, ⟨0, 0, nofun, eq_top_iff.2 fun x _ => ?_⟩, fun _ _ _ _ _ _ _ _ _ => Over.OverMorphism.ext
      ((cancel_mono A.toOver.hom).1 ((Over.w _).trans (Over.w _).symm))⟩
    obtain ⟨c, rfl⟩ := gen _ K (algebraMap K A.functionField_abelian_scheme_morphisms) (inv A.toOver.hom) (by simp [← generic_point_composition]) x
    exact IntermediateField.algebraMap_mem _ c
  | succ g ih =>
    obtain ⟨A, dA, ⟨x, y, image_of_X_in_quotient, top'⟩, hA⟩ := ih
    obtain ⟨C, p, q, d, iso, _, _⟩ := (prods K).2 E A
    obtain ⟨i, j, nat_log_eval⟩ := ring_aut_compatible_with_period_relation K E A C p q iso
    refine ⟨C, by omega, ⟨Fin.cons (i (a 0)) (j ∘ x), Fin.cons (i (b 0)) (j ∘ y),
      Fin.forall_fin_succ.2 ⟨?_, fun l => ?_⟩, eq_top_iff.2 (nat_log_eval.ge.trans (adjoin_le_iff.2 ?_))⟩,
      fun w hw σ hσ s n P hn hP => ?_⟩
    · simpa [elliptic_curve_relation, map_ofNat] using congrArg i (index_map_fin2_to_fin7 0)
    · simpa [elliptic_curve_relation, map_ofNat] using congrArg j (image_of_X_in_quotient l)
    · have key {F : Type} [Field F] [Algebra K F] (f : F →ₐ[K] C.functionField_abelian_scheme_morphisms) {s : Set F} (h : adjoin K s = ⊤) {s'}
          (le : f '' s ⊆ s') (z : F) : f z ∈ adjoin K s' :=
        adjoin.mono _ _ _ le ((adjoin_map K s f).le ⟨z, h.ge trivial, rfl⟩)
      rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · refine key i top ?_ z
        rintro _ ⟨_, ⟨l, rfl⟩ | ⟨l, rfl⟩, rfl⟩ <;> obtain rfl := Subsingleton.elim l 0
        exacts [.inl ⟨0, rfl⟩, .inr ⟨0, rfl⟩]
      · refine key j top' ?_ z
        rintro _ ⟨_, ⟨l, rfl⟩ | ⟨l, rfl⟩, rfl⟩
        exacts [.inl ⟨l.succ, rfl⟩, .inr ⟨l.succ, rfl⟩]
    · have z {X : geometrically_integral_proper_over_spec K} (f : C.toOver ⟶ X.toOver) [IsMonHom f] : (P.toMul ≫ f) ^ n = 1 := by
        rw [← pow_comp, show P.toMul ^ n = 1 from hP, one_comp]
      refine (cancel_mono (CartesianMonoidalCategory.lift p q)).1 (.trans (comp_lift _ _ _) (.trans ?_ (comp_lift _ _ _).symm))
      exact congrArg₂ CartesianMonoidalCategory.lift ((Category.assoc _ _ _).trans (hE w hw σ hσ s n (.ofMul _) hn (z p)))
        ((Category.assoc _ _ _).trans (hA w hw σ hσ s n (.ofMul _) hn (z q)))

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

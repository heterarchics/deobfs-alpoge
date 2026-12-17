import Proofs.elliptic_curve_dual_construction
import Proofs.weighted_homogeneous_eval
import Proofs.matrix_block_identity

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
namespace galois_weierstrass_points
open WeierstrassCurve.Projective galois_stabilizer_arithmetic

variable {K : intermediate_field_Q_galois_stabilizer_arithmetic}

def dual_ring_hom_of_galois (g : stabilizer_of_intermediate_field K) : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[K] algebraic_closure_Q_galois_stabilizer_arithmetic :=
  { (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) with commutes' := fun r => g.2 _ r.2 }

theorem dual_ring_hom_injective (g : stabilizer_of_intermediate_field K) : Function.Injective (dual_ring_hom_of_galois g) := fun _ _ h => g.1.injective h

theorem dual_hom_preserves_proportionality (g : stabilizer_of_intermediate_field K) {v w : Fin 3 → algebraic_closure_Q_galois_stabilizer_arithmetic} (h : v ≈ w) : dual_ring_hom_of_galois g ∘ v ≈ dual_ring_hom_of_galois g ∘ w := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Units.map (dual_ring_hom_of_galois g : algebraic_closure_Q_galois_stabilizer_arithmetic →* algebraic_closure_Q_galois_stabilizer_arithmetic) u, ?_⟩
  subst hu
  ext i
  simp [Units.smul_def]

theorem eval_homogeneous_scalar_mul_gaussian_theta_transformations {p : MvPolynomial (Fin 3) algebraic_closure_Q_galois_stabilizer_arithmetic} {d : ℕ} (hp : p.IsHomogeneous d) (c : algebraic_closure_Q_galois_stabilizer_arithmetic)
    (v : Fin 3 → algebraic_closure_Q_galois_stabilizer_arithmetic) : MvPolynomial.eval (c • v) p = c ^ d * MvPolynomial.eval v p :=
  vanishing_ideal_cone_geometry.eval_homogeneous_scaling_vanishing_ideal_cone_geometry_2 (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) hp c v

theorem weierstrass_polynomial_is_homogeneous_3 {R : Type*} [CommRing R] (W : WeierstrassCurve.Projective R) :
    W.polynomial.IsHomogeneous 3 := by
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
    fun i => MvPolynomial.isHomogeneous_X (R := R) (i := i)
  have hC : ∀ a : R, (MvPolynomial.C a : MvPolynomial (Fin 3) R).IsHomogeneous 0 :=
    fun a => MvPolynomial.isHomogeneous_C (σ := Fin 3) (r := a)
  have h3 : ∀ {p : MvPolynomial (Fin 3) R} {n : ℕ}, p.IsHomogeneous n → n = 3 → p.IsHomogeneous 3 :=
    fun h e => e ▸ h
  rw [WeierstrassCurve.Projective.polynomial]
  refine ((((h3 (((hX 1).pow 2).mul (hX 2)) rfl).add (h3 ((((hC _).mul (hX 0)).mul (hX 1)).mul (hX 2)) rfl)).add
    (h3 (((hC _).mul (hX 1)).mul ((hX 2).pow 2)) rfl)).sub ?_)
  exact (((h3 ((hX 0).pow 3) rfl).add (h3 (((hC _).mul ((hX 0).pow 2)).mul (hX 2)) rfl)).add
    (h3 (((hC _).mul (hX 0)).mul ((hX 2).pow 2)) rfl)).add (h3 ((hC _).mul ((hX 2).pow 3)) rfl)

variable {W : WeierstrassCurve.Projective K}

theorem base_change_point_nonsingular (P : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point) : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Nonsingular P.point.out := by
  have h := P.nonsingular
  rw [← Quotient.out_eq P.point, nonsingularLift_iff] at h
  exact h

theorem base_change_point_nonzero (P : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point) : P.point.out ≠ 0 := by
  intro h
  have hn := (base_change_point_nonsingular P).2
  rw [h, eval_polynomialX, eval_polynomialY, eval_polynomialZ] at hn
  simp at hn

theorem galois_preserves_nonsingular (g : stabilizer_of_intermediate_field K) (P : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point) :
    (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Nonsingular (dual_ring_hom_of_galois g ∘ P.point.out) :=
  (baseChange_nonsingular W (dual_ring_hom_injective g) _).2 (base_change_point_nonsingular P)

instance : SMul (stabilizer_of_intermediate_field K) (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point where
  smul g P := ⟨(nonsingularLift_iff _).2 (galois_preserves_nonsingular g P)⟩

theorem galois_smul_point_eq (g : stabilizer_of_intermediate_field K) (P : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point) :
    (g • P).point = ⟦dual_ring_hom_of_galois g ∘ P.point.out⟧ := rfl

theorem galois_smul_point_rep (g : stabilizer_of_intermediate_field K) (P : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point) {v : Fin 3 → algebraic_closure_Q_galois_stabilizer_arithmetic} (boolean_component_weight : P.point = ⟦v⟧) :
    (g • P).point = ⟦dual_ring_hom_of_galois g ∘ v⟧ := by
  rw [galois_smul_point_eq]
  refine Quotient.sound (dual_hom_preserves_proportionality g ?_)
  have h := Quotient.mk_out (s := MulAction.orbitRel algebraic_closure_Q_galois_stabilizer_arithmeticˣ (Fin 3 → algebraic_closure_Q_galois_stabilizer_arithmetic)) v
  rw [← boolean_component_weight] at h
  exact h

theorem galois_smul_point_proportional (g : stabilizer_of_intermediate_field K) (P : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point) :
    (g • P).point.out ≈ dual_ring_hom_of_galois g ∘ P.point.out :=
  Quotient.mk_out (s := MulAction.orbitRel algebraic_closure_Q_galois_stabilizer_arithmeticˣ (Fin 3 → algebraic_closure_Q_galois_stabilizer_arithmetic)) _

theorem point_add_via_lift (P Q : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point) :
    (P + Q).point = ⟦(W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).add P.point.out Q.point.out⟧ := by
  rw [WeierstrassCurve.Projective.Point.add_point, ← addMap_eq, Quotient.out_eq, Quotient.out_eq]

instance : DistribMulAction (stabilizer_of_intermediate_field K) (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point where
  one_smul P := by
    ext1
    exact Quotient.out_eq P.point
  mul_smul g h P := by
    ext1
    rw [galois_smul_point_eq, galois_smul_point_rep g (h • P) (galois_smul_point_eq h P)]
    rfl
  smul_zero g := by
    ext1
    rw [galois_smul_point_rep g 0 WeierstrassCurve.Projective.Point.zero_point,
      WeierstrassCurve.Projective.Point.zero_point]
    congr 1
    ext i
    fin_cases i <;> simp
  smul_add g P Q := by
    ext1
    rw [galois_smul_point_rep g (P + Q) (point_add_via_lift P Q),
      ← baseChange_add (dual_ring_hom_of_galois g) (base_change_point_nonsingular P) (base_change_point_nonsingular Q), point_add_via_lift]
    exact Quotient.sound (add_equiv (Setoid.symm (galois_smul_point_proportional g P)) (Setoid.symm (galois_smul_point_proportional g Q)))

theorem divisibility_lifts_through_algebra_map {σ : Type} {f p : MvPolynomial σ K} (hf : f ≠ 0)
    (h : MvPolynomial.map (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) f ∣ MvPolynomial.map (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) p) : f ∣ p := by
  obtain ⟨Q, hQ⟩ := h
  have hinj : Function.Injective (MvPolynomial.map (σ := σ) (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
    MvPolynomial.map_injective (f := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic).injective
  have hf' : MvPolynomial.map (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) f ≠ 0 := fun h0 => hf (hinj (h0.trans (map_zero _).symm))
  have hfix : ∀ m, Q.coeff m ∈ K := by
    intro m
    have := kz_exponential_property.galois_ring_of_integers.is_galois_extension_galois_ring_of_integers ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    let g : stabilizer_of_intermediate_field K := ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    have hc : (dual_ring_hom_of_galois g : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic).comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic :=
      RingHom.ext fun r => (dual_ring_hom_of_galois g).commutes r
    have e := congrArg (MvPolynomial.map (dual_ring_hom_of_galois g : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic)) hQ
    rw [map_mul, MvPolynomial.map_map, MvPolynomial.map_map, hc] at e
    have hQ' : MvPolynomial.map (dual_ring_hom_of_galois g : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) Q = Q := mul_left_cancel₀ hf' (e.symm.trans hQ)
    have := congrArg (fun P => P.coeff m) hQ'
    simp only [MvPolynomial.coeff_map] at this
    exact this
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m ⟨Q.coeff m, hfix m⟩, hinj ?_⟩
  rw [hQ, map_mul, map_sum]
  simp only [MvPolynomial.map_monomial]
  congr 1
  exact (MvPolynomial.support_sum_monomial_coeff Q).symm

theorem nonsingular_points_are_scalar_multiples (hsmooth : ∀ y : Fin 3 → algebraic_closure_Q_galois_stabilizer_arithmetic, y ≠ 0 → (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Equation y →
    (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Nonsingular y) (y : Fin 3 → algebraic_closure_Q_galois_stabilizer_arithmetic) (hy : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Equation y) :
    ∃ (a : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point) (c : algebraic_closure_Q_galois_stabilizer_arithmetic), y = c • a.point.out := by
  by_cases residual_vector : y = 0
  · exact ⟨0, 0, by rw [residual_vector, zero_smul]⟩
  obtain ⟨u, hu⟩ := Quotient.mk_out (s := MulAction.orbitRel algebraic_closure_Q_galois_stabilizer_arithmeticˣ (Fin 3 → algebraic_closure_Q_galois_stabilizer_arithmetic)) y
  change u • y = _ at hu
  refine ⟨⟨(nonsingularLift_iff y).2 (hsmooth y residual_vector hy)⟩, ((u⁻¹ : algebraic_closure_Q_galois_stabilizer_arithmeticˣ) : algebraic_closure_Q_galois_stabilizer_arithmetic), ?_⟩
  show y = ((u⁻¹ : algebraic_closure_Q_galois_stabilizer_arithmeticˣ) : algebraic_closure_Q_galois_stabilizer_arithmetic) • (⟦y⟧ : PointClass algebraic_closure_Q_galois_stabilizer_arithmetic).out
  rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul]

theorem eval_smul_point_is_zero (P : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point) (c : algebraic_closure_Q_galois_stabilizer_arithmetic) :
    MvPolynomial.eval (c • P.point.out) (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).polynomial = 0 := by
  rw [eval_homogeneous_scalar_mul_gaussian_theta_transformations (weierstrass_polynomial_is_homogeneous_3 _), (base_change_point_nonsingular P).1, mul_zero]

theorem points_form_nonempty_subtype (hprime : Prime (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).polynomial)
    (h_homogeneous_in_set : ∀ p : MvPolynomial (Fin 3) algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ y, (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Equation y → MvPolynomial.eval y p = 0) →
      (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).polynomial ∣ p)
    (hsmooth : ∀ y : Fin 3 → algebraic_closure_Q_galois_stabilizer_arithmetic, y ≠ 0 → (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Equation y → (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Nonsingular y) :
    vanishing_ideal_cone_geometry.group_action_frame K fun P : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point => P.point.out where
  nonempty := ⟨0⟩
  ne a := base_change_point_nonzero a
  inj a b c h := by
    have h' : a.point.out = c • b.point.out := h
    have c0 : c ≠ 0 := by
      rintro rfl
      exact base_change_point_nonzero a (by rw [h', zero_smul])
    ext1
    rw [← Quotient.out_eq a.point, ← Quotient.out_eq b.point]
    refine Quotient.sound ⟨Units.mk0 c c0, ?_⟩
    show Units.mk0 c c0 • b.point.out = a.point.out
    rw [Units.smul_def, Units.val_mk0, ← h']
  smul g a := by
    obtain ⟨u, hu⟩ := galois_smul_point_proportional g a
    change u • _ = _ at hu
    refine ⟨((u⁻¹ : algebraic_closure_Q_galois_stabilizer_arithmeticˣ) : algebraic_closure_Q_galois_stabilizer_arithmetic), ?_⟩
    show dual_ring_hom_of_galois g ∘ a.point.out = ((u⁻¹ : algebraic_closure_Q_galois_stabilizer_arithmeticˣ) : algebraic_closure_Q_galois_stabilizer_arithmetic) • (g • a).point.out
    rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
  closed y _ h := nonsingular_points_are_scalar_multiples hsmooth y (h _ fun a c => eval_smul_point_is_zero a c)
  irreducible_of_monic_mod_maximal p q h := by
    have hd : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).polynomial ∣ p * q := h_homogeneous_in_set _ fun y hy => by
      obtain ⟨a, c, rfl⟩ := nonsingular_points_are_scalar_multiples hsmooth y hy
      exact h a c
    refine (hprime.dvd_or_dvd hd).imp (fun ⟨r, hr⟩ a c => ?_) fun ⟨r, hr⟩ a c => ?_
    · rw [hr, map_mul, eval_smul_point_is_zero, zero_mul]
    · rw [hr, map_mul, eval_smul_point_is_zero, zero_mul]

theorem dim_one_from_four_two_torsion_points (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (θ : kz_exponential_property.main_structure_unitary_approximation_setup A ≃+ (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point)
    (h_house_bound : Nat.card {P : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point // 2 • P = 0} = 4) : kz_exponential_property.dim A = 1 := by
  have h2 := (vanishing_ideal_cone_geometry.summand_weight K A 2 two_ne_zero).2
  have hcard : Nat.card (nsmulAddMonoidHom (α := kz_exponential_property.main_structure_unitary_approximation_setup A) 2).ker =
      Nat.card {P : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point // 2 • P = 0} := by
    refine Nat.card_congr (θ.toEquiv.subtypeEquiv fun P => ?_)
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
    change 2 • P = 0 ↔ 2 • θ P = 0
    rw [← map_nsmul, AddEquiv.map_eq_zero_iff]
  rw [h2, h_house_bound] at hcard
  have blocks_eq : 2 ^ (2 * kz_exponential_property.dim A) = 2 ^ 2 := by rw [hcard]; norm_num
  have := Nat.pow_right_injective (le_refl 2) blocks_eq
  omega

theorem homogeneous_vanishing_iff_polynomial_vanishing (hprime : Prime (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).polynomial)
    (h_homogeneous_in_set : ∀ p : MvPolynomial (Fin 3) algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ y, (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Equation y → MvPolynomial.eval y p = 0) →
      (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).polynomial ∣ p)
    (hsmooth : ∀ y : Fin 3 → algebraic_closure_Q_galois_stabilizer_arithmetic, y ≠ 0 → (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Equation y → (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Nonsingular y)
    {R : Type} [CommRing R] (e : K →+* R) (y : Fin 3 → R) :
    (∀ (p : MvPolynomial (Fin 3) K) d, p.IsHomogeneous d →
      (∀ a : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).Point, MvPolynomial.eval₂ (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) a.point.out p = 0) →
        MvPolynomial.eval₂ e y p = 0) ↔ MvPolynomial.eval₂ e y W.polynomial = 0 := by
  have coefficients_realizable_as_mvpolynomials : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).polynomial = MvPolynomial.map (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) W.polynomial :=
    map_polynomial W (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)
  constructor
  · intro h
    refine h _ 3 (weierstrass_polynomial_is_homogeneous_3 W) fun a => ?_
    rw [← MvPolynomial.eval_map, ← coefficients_realizable_as_mvpolynomials]
    exact (base_change_point_nonsingular a).1
  · intro h p d hp hp0
    have is_unit_preserved_under_ring_map : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).polynomial ∣ MvPolynomial.map (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) p :=
      h_homogeneous_in_set _ fun y' hy' => by
        obtain ⟨a, c', rfl⟩ := nonsingular_points_are_scalar_multiples hsmooth y' hy'
        rw [MvPolynomial.eval_map, vanishing_ideal_cone_geometry.eval_homogeneous_scaling_vanishing_ideal_cone_geometry_2 _ hp, hp0, mul_zero]
    have h_w_nonneg : W.polynomial ≠ 0 := fun h0 => hprime.ne_zero (by rw [coefficients_realizable_as_mvpolynomials, h0, map_zero])
    rw [coefficients_realizable_as_mvpolynomials] at is_unit_preserved_under_ring_map
    obtain ⟨q, rfl⟩ := divisibility_lifts_through_algebra_map h_w_nonneg is_unit_preserved_under_ring_map
    rw [MvPolynomial.eval₂_mul, h, zero_mul]

end galois_weierstrass_points

open galois_weierstrass_points galois_stabilizer_arithmetic in
theorem dual_module_statement : galois_weierstrass_points := by
  intro h_closed_bound h_ideal_vanishes K _ W _
  haveI : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map W (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)).IsElliptic
  obtain ⟨hprime, h_homogeneous_in_set, hsmooth, h_house_bound⟩ := h_ideal_vanishes (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic)
  obtain ⟨A, c, θ, -, -, hA⟩ :=
    (points_form_nonempty_subtype hprime h_homogeneous_in_set hsmooth).equivariant_bijejection_and_evaluation
      (h_closed_bound (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic) (fun P => P.point.out) fun P => (Quotient.out_eq P.point).symm)
  exact ⟨A, c, dim_one_from_four_two_torsion_points A θ h_house_bound, fun R _ e y hy =>
    (hA R e y hy).trans (homogeneous_vanishing_iff_polynomial_vanishing hprime h_homogeneous_in_set hsmooth e y)⟩

end bounded_height_framework.gaussian_theta_transformations.Dual

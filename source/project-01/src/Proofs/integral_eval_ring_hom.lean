import Proofs.galois_descent_vanishing_transfer
import Proofs.linear_derivation_polynomial
import Proofs.analytic_local_inverse

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.polynomially_bounded_transcendence_valuation_bounds
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial Filter Topology

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

def mvPolynomial_eval_ring_hom (T : σ → L) : MvPolynomial σ ℚ →+* L := (aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom

@[simp] theorem eval_ring_hom_X_analytic_subring_integrality (i : σ) : mvPolynomial_eval_ring_hom T (X i) = T i := by simp [mvPolynomial_eval_ring_hom]

@[simp] theorem eval_ring_hom_C_analytic_subring_integrality (q : ℚ) : mvPolynomial_eval_ring_hom T (C q) = q := by simp [mvPolynomial_eval_ring_hom]

theorem mvPolynomial_eval_mem_subring {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h1 : ∀ i, T i ∈ A) (h2 : ∀ q : ℚ, (q : L) ∈ A)
    (f : MvPolynomial σ ℚ) : mvPolynomial_eval_ring_hom T f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C q => rw [eval_ring_hom_C_analytic_subring_integrality]; exact h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval_ring_hom_X_analytic_subring_integrality]; exact mul_mem hp (h1 i)

theorem integral_iff_is_integral_elem {a : L} : a ∈ integral_closure_with_rationals T ↔ (mvPolynomial_eval_ring_hom T).IsIntegralElem a := by
  rw [mem_iff_valuation_subring_transcendence_valuation_bounds_3, int_independent_of_index]
  exact forall_congr' fun O => ⟨fun h hx => h (fun i => by simpa using hx (X i)) fun q => by simpa using hx (C q),
    fun h h1 h2 => h (mvPolynomial_eval_mem_subring O h1 h2)⟩

theorem away_ring_hom_ext {R : Type} [CommRing R] {f g : MvPolynomial σ ℚ →+* R} (h : ∀ i, f (X i) = g (X i)) : f = g :=
  ringHom_ext' (RingHom.ext_rat _ _) h

theorem integral_descends_injective {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} {i : A →+* B}
    (hi : Function.Injective i) {a : A} (h : (i.comp f).IsIntegralElem (i a)) : f.IsIntegralElem a := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, hi (by rw [Polynomial.hom_eval₂, e, map_zero])⟩

theorem integral_maps_forward {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} (i : A →+* B)
    {a : A} (h : f.IsIntegralElem a) : (i.comp f).IsIntegralElem (i a) := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, by rw [← Polynomial.hom_eval₂, e, map_zero]⟩

def alg_hom_to_integral_closure (T : σ → L) : MvPolynomial σ ℚ →+* integral_closure_with_rationals T := (mvPolynomial_eval_ring_hom T).codRestrict _ (mvPolynomial_eval_mem_subring _ (mem_adjoin_of_mem_transcendence_valuation_bounds T) (mem_adjoin_of_ratCast T))

theorem alg_hom_is_integral : (alg_hom_to_integral_closure T).IsIntegral := fun a =>
  integral_descends_injective (i := (integral_closure_with_rationals T).subtype) Subtype.val_injective (integral_iff_is_integral_elem.1 a.2)

theorem alg_hom_comp_eq_aeval {F : Type} [Field F] [CharZero F] (φ : integral_closure_with_rationals T →+* F) :
    φ.comp (alg_hom_to_integral_closure T) = mvPolynomial_eval_ring_hom fun i => val φ (T i) :=
  away_ring_hom_ext fun i => by
    rw [eval_ring_hom_X_analytic_subring_integrality, val_apply_coe φ (mem_adjoin_of_mem_transcendence_valuation_bounds T i)]
    exact congrArg φ (Subtype.ext (eval_ring_hom_X_analytic_subring_integrality i))

theorem val_commutes_with_aeval {F : Type} [Field F] [CharZero F] (φ : integral_closure_with_rationals T →+* F) (f : MvPolynomial σ ℚ) :
    val φ (mvPolynomial_eval_ring_hom T f) = mvPolynomial_eval_ring_hom (fun i => val φ (T i)) f := by
  rw [← alg_hom_comp_eq_aeval]; exact val_apply_coe φ (alg_hom_to_integral_closure T f).2

theorem eval2_ring_hom_compatibility {F : Type} [Field F] [CharZero F] (φ : integral_closure_with_rationals T →+* F) {a : L} (ha : a ∈ integral_closure_with_rationals T)
    {p : Polynomial (MvPolynomial σ ℚ)} (h : p.eval₂ (mvPolynomial_eval_ring_hom T) a = 0) :
    p.eval₂ (mvPolynomial_eval_ring_hom fun i => val φ (T i)) (val φ a) = 0 := by
  have : p.eval₂ (alg_hom_to_integral_closure T) ⟨a, ha⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ p (alg_hom_to_integral_closure T) (integral_closure_with_rationals T).subtype _).trans h)
  rw [← alg_hom_comp_eq_aeval, val_apply_coe φ ha, ← Polynomial.hom_eval₂, this, map_zero]

theorem algebraic_element_in_integral_closure_analytic_subring_integrality {a : L} (h : IsAlgebraic ℚ a) : a ∈ integral_closure_with_rationals T := by
  obtain ⟨p, hp, e⟩ := h.isIntegral
  exact monic_poly_root_in_integral_closure (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact mem_adjoin_of_ratCast T _)
    (by rwa [Polynomial.eval_map])

theorem injective_of_integral_composite {R B C : Type} [CommRing R] [Nontrivial R] [CommRing B] [IsDomain B] [CommRing C] {j : R →+* B}
    (hj : j.IsIntegral) (e : B →+* C) (h : Function.Injective (e.comp j)) : Function.Injective e := by
  letI := j.toAlgebra
  haveI : Algebra.IsIntegral R B := ⟨hj⟩
  rw [RingHom.injective_iff_ker_eq_bot] at h ⊢
  exact Ideal.eq_bot_of_comap_eq_bot (R := R) h

theorem existence_bounded_section {F : Type} [Field F] [CharZero F] (hT : IsTranscendenceBasis ℚ T) (φ : integral_closure_with_rationals T →+* F)
    (hφ : AlgebraicIndependent ℚ fun i => val φ (T i)) : ∃ j : L →+* F, ∀ a ∈ integral_closure_with_rationals T, j a = val φ a := by
  have hinj : Function.Injective φ := injective_of_integral_composite alg_hom_is_integral φ (by rw [alg_hom_comp_eq_aeval]; exact hφ)
  have hle : ∀ x : Algebra.adjoin ℚ (Set.range T), (x : L) ∈ integral_closure_with_rationals T := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact (alg_hom_to_integral_closure T f).2
  haveI : IsFractionRing (integral_closure_with_rationals T) L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨y, hy, p, hp, e⟩ := (hT.isAlgebraic.1 z).exists_integral_multiple
    refine ⟨⟨y • z, monic_poly_root_in_integral_closure (hp.map (algebraMap _ L)) (fun k => by rw [Polynomial.coeff_map]; exact hle _)
      (by rwa [Polynomial.eval_map])⟩, ⟨y, hle y⟩, ?_⟩
    have hy' : (y : L) ≠ 0 := fun h => hy (Subtype.ext h)
    show z = (y : L) * z / y
    field_simp
  exact ⟨IsFractionRing.lift hinj, fun a ha => by
    rw [val_apply_coe φ ha]; exact IsFractionRing.lift_algebraMap hinj ⟨a, ha⟩⟩

theorem lift_through_injective_map {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (j : A →+* C)
    (hj : Function.Injective j) (e : B →+* C) (h : ∀ b, ∃ a, j a = e b) : ∃ ι : B →+* A, ∀ b, j (ι b) = e b := by
  choose f hf using h
  exact ⟨⟨⟨⟨f, hj (by simp [hf])⟩, fun a b => hj (by simp [hf])⟩, hj (by simp [hf]), fun a b => hj (by simp [hf])⟩, hf⟩

variable [IsAlgClosed L]

theorem integral_elem_in_range_analytic_subring_integrality {F : Type} [Field F] (j : L →+* F) {x : F} (h : (j.comp (mvPolynomial_eval_ring_hom T)).IsIntegralElem x) :
    ∃ a ∈ integral_closure_with_rationals T, j a = x := by
  obtain ⟨p, hp, e⟩ := id h
  obtain ⟨a, rfl⟩ := (IsAlgClosed.splits (p.map (mvPolynomial_eval_ring_hom T))).mem_range_of_isRoot (hp.map _).ne_zero (i := j) (x := x)
    (by rwa [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map])
  exact ⟨a, integral_iff_is_integral_elem.2 (integral_descends_injective j.injective h), rfl⟩

theorem embeddings_differ_by_ring_aut {F : Type} [Field F] (hT : IsTranscendenceBasis ℚ T) (j j' : L →+* F)
    (h : ∀ i, j' (T i) = j (T i)) : ∃ g : L ≃ₐ[kernel_sub T] L, ∀ a, j (g a) = j' a := by
  haveI := hT.isAlgebraic_field
  have hK : j'.comp (algebraMap (kernel_sub T) L) = j.comp (algebraMap (kernel_sub T) L) := by
    ext ⟨b, hb⟩
    show j' b = j b
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | algebraMap q => exact DFunLike.congr_fun (RingHom.ext_rat (j'.comp (algebraMap ℚ L)) (j.comp (algebraMap ℚ L))) q
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  obtain ⟨ι, hι⟩ := lift_through_injective_map j j.injective j' fun b => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := kernel_sub T) b).isIntegral
    exact (IsAlgClosed.splits (p.map (algebraMap (kernel_sub T) L))).mem_range_of_isRoot (hp.map _).ne_zero
      (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, ← hK, ← Polynomial.hom_eval₂, e, map_zero])
  let ι' : L →ₐ[kernel_sub T] L := { ι with commutes' := fun b => j.injective ((hι _).trans (DFunLike.congr_fun hK b)) }
  exact ⟨AlgEquiv.ofBijective ι' (Algebra.IsAlgebraic.algHom_bijective ι'), hι⟩

theorem integral_extension_property_analytic_subring_integrality (hE : field_extension_lift_root_data) {𝒜 : Type} [CommRing 𝒜] [IsDomain 𝒜] (hT : AlgebraicIndependent ℚ T)
    (option_eval_selector : MvPolynomial σ ℚ →+* 𝒜) (e₀ : 𝒜 →+* ℂ) (j : L →+* ℂ) (hj : e₀.comp option_eval_selector = j.comp (mvPolynomial_eval_ring_hom T)) :
    (∀ b, option_eval_selector.IsIntegralElem b → ∃ a ∈ integral_closure_with_rationals T, j a = e₀ b) ∧ ∀ e : 𝒜 →+* ℂ, ∃ ψ : integral_closure_with_rationals T →+* ℂ,
      ∀ b, option_eval_selector.IsIntegralElem b → ∀ a, j a = e₀ b → val ψ a = e b := by
  have h1 : ∀ b, option_eval_selector.IsIntegralElem b → ∃ a ∈ integral_closure_with_rationals T, j a = e₀ b := fun b hb => integral_elem_in_range_analytic_subring_integrality j (hj ▸ integral_maps_forward e₀ hb)
  refine ⟨h1, fun e => ?_⟩
  letI := option_eval_selector.toAlgebra
  let B := (integralClosure (MvPolynomial σ ℚ) 𝒜).toSubring
  let f_alg_map : MvPolynomial σ ℚ →+* B := option_eval_selector.codRestrict B fun f => option_eval_selector.isIntegralElem_map
  have hB : f_alg_map.IsIntegral := fun b => integral_descends_injective (i := B.subtype) Subtype.val_injective b.2
  have hinj : Function.Injective (e₀.comp B.subtype) := injective_of_integral_composite hB _ (by
    show Function.Injective (e₀.comp option_eval_selector)
    rw [hj]; exact j.injective.comp hT)
  have hji : Function.Injective (j.comp (integral_closure_with_rationals T).subtype) := j.injective.comp Subtype.val_injective
  obtain ⟨ι, hι⟩ := lift_through_injective_map _ hji (e₀.comp B.subtype) fun b =>
    let ⟨a, ha, e⟩ := h1 b b.2; ⟨⟨a, ha⟩, e⟩
  have hc : ι.comp f_alg_map = alg_hom_to_integral_closure T := RingHom.ext fun f => hji ((hι _).trans (DFunLike.congr_fun hj f))
  obtain ⟨ψ, hψ⟩ := hE B (integral_closure_with_rationals T) ℂ ι (e.comp B.subtype) (RingHom.IsIntegral.tower_top f_alg_map ι (hc ▸ alg_hom_is_integral)) fun b hb => by
    have : b = 0 := hinj (by rw [← hι, RingHom.mem_ker.1 hb, map_zero, map_zero])
    rw [this]; exact zero_mem _
  refine ⟨ψ, fun b hb a ha => ?_⟩
  have : a = ι ⟨b, hb⟩ := j.injective (ha.trans (hι ⟨b, hb⟩).symm)
  rw [this, val_apply_coe ψ (ι ⟨b, hb⟩).2]
  exact DFunLike.congr_fun hψ ⟨b, hb⟩

theorem integral_from_power_relation {R 𝒜 ι κ : Type} [CommRing R] [CommRing 𝒜] [IsDomain 𝒜] [Fintype κ] (option_eval_selector : R →+* 𝒜)
    (u : ι → 𝒜) (hf : (Set.range u).Finite)
    (h : ∀ a, ∃ (c : κ → 𝒜) (b : κ → ι), (∀ m, option_eval_selector.IsIntegralElem (c m)) ∧ u a ^ 4 = ∑ m, c m * u (b m)) (a : ι) :
    option_eval_selector.IsIntegralElem (u a) := by
  let i := algebraMap 𝒜 (FractionRing 𝒜)
  refine integral_descends_injective (i := i) (IsFractionRing.injective _ _) ((int_independent_of_index _).2 fun O hO => ?_)
  obtain ⟨_, ⟨a₀, rfl⟩, hm⟩ := Set.exists_max_image _ (fun x => O.valuation (i x)) hf ⟨_, a, rfl⟩
  refine (O.valuation_le_one_iff _).1 ((hm _ ⟨a, rfl⟩).trans (not_lt.1 fun hlt => ?_))
  obtain ⟨c, b, hc, e⟩ := h a₀
  have h1 : O.valuation (i (u a₀)) ^ 4 ≤ O.valuation (i (u a₀)) ^ 1 := by
    rw [← map_pow, ← map_pow, e, map_sum, pow_one]
    refine O.valuation.map_sum_le fun m _ => ?_
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((int_independent_of_index _).1 (integral_maps_forward i (hc m)) O hO))).trans
      (hm _ ⟨_, rfl⟩)
  exact absurd h1 (not_le.2 (pow_lt_pow_right₀ hlt (by norm_num)))

end matrix_quadratic_form_bounds.number_theoretic_transfer.polynomially_bounded_transcendence_valuation_bounds

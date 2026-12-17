import Proofs.base_change_galois_invariance

section

section
open Module
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

private theorem geometric_sum_even_split {R : Type} [Ring R] (T : R) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), T ^ i = (1 + T) * ∑ i ∈ Finset.range k, (T ^ 2) ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      mul_add, ← pow_mul, add_mul 1 T (T ^ _), one_mul, pow_succ' T (2 * k), add_assoc]

private theorem sum_pow_one_plus_fourS_parity {R : Type} [Ring R] (S : R) (k : ℕ) :
    ∃ U V : R, ∑ i ∈ Finset.range k, (1 + 4 * S) ^ i = k + 2 * U ∧ (1 + 4 * S) ^ k = 1 + 2 * V := by
  induction k with
  | zero => exact ⟨0, 0, by simp⟩
  | succ k ih =>
    obtain ⟨U, V, a, b⟩ := ih
    refine ⟨U + V, V + 2 * S + 4 * (V * S), ?_, ?_⟩
    · rw [Finset.sum_range_succ, a, b]
      push_cast
      noncomm_ring
    · rw [pow_succ, b]
      noncomm_ring

theorem sum_pow_one_plus_fourS_two_power {R : Type} [Ring R] {k : ℕ} (drop_first_var_aeval : k ≠ 0) :
    ∃ v : ℕ, ∀ S : R, ∃ U : R,
    ∑ i ∈ Finset.range k, (1 + 4 * S) ^ i = 2 ^ v • (1 + 2 * U) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
    · obtain ⟨v, h⟩ := ih m (by omega) (by omega)
      refine ⟨v + 1, fun S => ?_⟩
      obtain ⟨U, e⟩ := h (2 * S + 4 * (S * S))
      refine ⟨S + U + 2 * (S * U), ?_⟩
      rw [geometric_sum_even_split, show (1 + 4 * S) ^ 2 = 1 + 4 * (2 * S + 4 * (S * S)) by noncomm_ring, e,
        mul_smul_comm, pow_succ, mul_smul]
      congr 1
      noncomm_ring
    · refine ⟨0, fun S => ?_⟩
      obtain ⟨U, -, a, -⟩ := sum_pow_one_plus_fourS_parity S (2 * m + 1)
      refine ⟨m + U, ?_⟩
      rw [a, pow_zero, one_smul]
      push_cast
      noncomm_ring

theorem free_module_step_descent {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] (B : ℕ →
    Λ) {k : ℕ} (drop_first_var_aeval : k ≠ 0)
    (h : B k = B 0) (T : ∀ j : ℕ, ∃ S : Λ →+ Λ, ∀ i < k, ∃ z,
      B (i + 1) = B i + 4 • S (B i) + 2 ^ j • z) :
    B 1 = B 0 := by
  obtain ⟨v, boolean_component_weight⟩ := sum_pow_one_plus_fourS_two_power (R := Module.End ℤ Λ) drop_first_var_aeval
  have c {a b : Λ} {m : ℕ} (e : 2 ^ m • a = 2 ^ m • b) : a = b :=
    smul_right_injective Λ (pow_ne_zero m (two_ne_zero' ℤ)) (by
      simpa only [← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat] using e)
  have monomial_weight (U : Module.End ℤ Λ) (m : ℕ) :
    ∀ D z : Λ, D + 2 • U D = 2 ^ m • z → ∃ w, D = 2 ^ m • w := by
    induction m with
    | zero => exact fun D _ _ => ⟨D, by simp⟩
    | succ m ih =>
      intro D z e
      obtain ⟨D', rfl⟩ : ∃ D', D = 2 • D' :=
        ⟨2 ^ m • z - U D, by rw [smul_sub, ← mul_smul, ← pow_succ', ← e, add_sub_cancel_right]⟩
      obtain ⟨w, rfl⟩ := ih D' z (c (m := 1) (by
        rw [pow_one, smul_add, ← mul_smul 2 (2 ^ m), ← pow_succ', ← e, map_nsmul]))
      exact ⟨w, by rw [← mul_smul, ← pow_succ']⟩
  have key (m : ℕ) : ∃ w, B 1 - B 0 = 2 ^ m • w := by
    obtain ⟨S, hS⟩ := T (v + m)
    obtain ⟨U, hU⟩ := boolean_component_weight S.toIntLinearMap
    set A : Module.End ℤ Λ := 1 + 4 * S.toIntLinearMap with hA
    have a (x) : A x = x + 4 • S x := by simp [hA]
    have d (i) (l : i < k) : ∃ z, B (i + 1) - B i = (A ^ i) (B 1 - B 0) + 2 ^ (v + m) • z := by
      induction i with
      | zero => exact ⟨0, by simp⟩
      | succ i ih =>
        obtain ⟨z, e⟩ := ih (by omega)
        obtain ⟨x, ex⟩ := hS i (by omega)
        obtain ⟨y, eval_mv_poly_map⟩ := hS (i + 1) l
        rw [← a] at ex eval_mv_poly_map
        refine ⟨A z + y - x, ?_⟩
        rw [pow_succ', Module.End.mul_apply, smul_sub, smul_add, ← map_nsmul, add_sub, ← add_assoc,
          ← map_add, ← e, map_sub, eval_mv_poly_map]
        nth_rw 2 [ex]
        abel
    choose! z hz using d
    have s := Finset.sum_range_sub B k
    rw [Finset.sum_congr rfl fun i l => hz i (Finset.mem_range.1 l), Finset.sum_add_distrib,
      ← LinearMap.sum_apply, hU, ← Finset.smul_sum, h, sub_self, pow_add, mul_smul] at s
    refine monomial_weight U m _ (-∑ i ∈ Finset.range k, z i) (c (m := v) ?_)
    rw [smul_neg, smul_neg, eq_neg_iff_add_eq_zero, ← s, LinearMap.smul_apply]
    simp
  let b := Free.chooseBasis ℤ Λ
  refine sub_eq_zero.1 (b.ext_elem fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  obtain ⟨w, e⟩ := key (b.repr (B 1 - B 0) i).natAbs
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := 2 ^ (b.repr (B 1 - B 0) i).natAbs)
    ⟨b.repr w i, ?_⟩ ?_
  · conv_lhs => rw [e]
    simp
  · rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {V B C G ι : Type} [AddCommGroup V] [AddCommGroup B] [AddCommGroup C]

theorem induced_quotient_representation [Monoid G] (w : G →* AddMonoid.End C) (ρ : ι →
    V →+ C) (Λ : AddSubgroup V)
    (k : ∀ a, (∀ i, ρ i a = 0) → a ∈ Λ) (t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a')
    (s : ∀ γ, ∀ a ∈ Λ, ∃ a' ∈ Λ, ∀ i, w γ (ρ i a) = ρ i a') :
    ∃ Φ : G →* AddMonoid.End (V ⧸ Λ), ∀ γ (a a' : V), (∀ i, w γ (ρ i a) = ρ i a') → Φ γ a = a' := by
  have q : ∀ a b : V, (∀ i, ρ i a = ρ i b) → (a : V ⧸ Λ) = b := fun a b h =>
    QuotientAddGroup.eq_iff_sub_mem.2 (k _ fun i => by rw [map_sub, h, sub_self])
  choose F hF using t
  let f : G → V →+ V ⧸ Λ := fun γ => AddMonoidHom.mk' (fun a => (F γ a : V ⧸ Λ)) fun a b =>
    (q _ (F γ a + F γ b) fun i => by simp only [map_add, ← hF]).trans (QuotientAddGroup.mk_add ..)
  let φ : G → AddMonoid.End (V ⧸ Λ) := fun γ => QuotientAddGroup.lift Λ (f γ) fun a ha => by
    obtain ⟨a', m, e⟩ := s γ a ha
    exact (q (F γ a) a' fun i => by rw [← hF, e]).trans ((QuotientAddGroup.eq_zero_iff _).2 m)
  have h : ∀ γ (a a' : V), (∀ i, w γ (ρ i a) = ρ i a') → φ γ a = a' := fun γ a a' e =>
    q (F γ a) a' fun i => by rw [← hF, e]
  refine ⟨⟨⟨φ, AddMonoidHom.ext fun y => ?_⟩, fun γ γ' => AddMonoidHom.ext fun y => ?_⟩, h⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact h 1 a a fun i => by rw [map_one]; rfl
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    change φ (γ * γ') a = φ γ (φ γ' a)
    rw [h γ' a _ (hF γ' a), h γ _ _ (hF γ _)]
    exact h _ _ _ fun i => by rw [← hF, ← hF, map_mul]; rfl

theorem coprime_torsion_vanishing {c j : ℕ} (hc : c.Coprime 2) {x : C} (p : c • x = 0)
    (q : 2 ^ j • x = 0) : x = 0 := by
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right j)
  rw [← one_smul ℤ x, ← e, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, p, q]
  simp

theorem divisibility_implies_vanishing_abelian_variety_period_torsor (π : V →+ B) (D : B →+ C) {n c k : ℕ} (hc : c.Coprime 2)
    (d : n ∣ c * 2 ^ k)
    (v : ∀ a : V, ∃ b, a = 2 ^ k • b) (h : ∀ (j : ℕ) a, 2 ^ j • π a = 0 → n • D (π a) = 0) (j : ℕ)
    (a : V) (p : 2 ^ j • π a = 0) : D (π a) = 0 := by
  obtain ⟨b, rfl⟩ := v a
  obtain ⟨d, e⟩ := d
  refine coprime_torsion_vanishing (j := j) hc ?_ (by rw [← map_nsmul, p, map_zero])
  rw [map_nsmul, map_nsmul, smul_smul, e, mul_comm, mul_smul, h (j + k) b (by
    rw [pow_add, mul_smul, ← map_nsmul π (2 ^ k), p]), smul_zero]

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

section
open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M L : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_etale_derivations_galois_spectrum K}
  {e : alg_closure_Q →+* ℂ} {ε : ℚ → alg_closure_Q} {g l : ℕ} {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ}

theorem finite_torsion_normal_subgroup {G C : Type} [Group G] [AddCommGroup C]
    (w : G →* AddMonoid.End C) {N c : ℕ}
    (f : {y : C | N • y = 0}.Finite) (h : {y : C | N • y = 0}.ncard ≤ c) : ∃ H : Subgroup G,
      H.Normal ∧ H.index ≠ 0 ∧ H.index ≤ c.factorial ∧ ∀ γ, γ ∈ H ↔ ∀ y, N • y = 0 → w γ y = y := by
  let S := {y : C | N • y = 0}
  have := f.fintype
  let a : G →* Function.End S :=
    { toFun γ y := ⟨w γ y, show N • _ = 0 by rw [← map_nsmul, show N • y.1 = 0 from y.2, map_zero]⟩
      map_one' := funext fun y => Subtype.ext (DFunLike.congr_fun w.map_one y.1)
      map_mul' γ δ := funext fun y => Subtype.ext (DFunLike.congr_fun (w.map_mul γ δ) y.1) }
  have k := Subgroup.index_ker a.toHomPerm
  refine ⟨a.toHomPerm.ker, inferInstance, k ▸ Nat.card_pos.ne',
    k ▸ (Subgroup.card_le_card_group _).trans
    (Nat.card_perm.trans_le (Nat.factorial_le h)), fun γ => ⟨fun q y o =>
      (congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.1 q) (⟨y, o⟩ : S)) :), fun q =>
        Equiv.ext fun y =>
        Subtype.ext (q _ y.2)⟩⟩

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

end

section

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open Filter Topology CategoryTheory AlgebraicGeometry multivariate_polynomial_homogeneous.proper_integral_group_scheme.Complex MonObj Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F : intermediate_field_Q_galois_automorphisms_alg_closure} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {A : proper_integral_group_object_etale_derivations_galois_spectrum F} {σ : F →+* ℂ}
  {V : A.X.left.Opens}

structure differentiable_at_zero_section (u : E → additive_monoid_hom_to_obj A σ) : Prop where
  zero : u 0 = 0
  gaussians_is_gaussian : ∀ (V : A.X.left.Opens) (s : Γ(A.X.left, V)), ⊤ ≤ (u 0).to_left_component ⁻¹ᵁ V →
    (∀ᶠ z in 𝓝 0, ⊤ ≤ (u z).to_left_component ⁻¹ᵁ V) ∧ DifferentiableAt ℂ (fun z =>
      section_to_ring_hom_eval (u z).to_left_component V s) 0

theorem linear_combination_differentiable_at_zero {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ additive_monoid_hom_to_obj A σ}
    (h : uniformizable_at_zero t u) : differentiable_at_zero_section u :=
  ⟨u.map_zero, fun W s hs => have := (h.gaussians_is_gaussian W s).1.mem_nhds hs
    ⟨this, (h.gaussians_is_gaussian W s).2.differentiableAt this⟩⟩

theorem differentiable_at_zero_section.comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {u : E →
    additive_monoid_hom_to_obj A σ}
    (h : differentiable_at_zero_section u) (L : E' →L[ℂ] E) : differentiable_at_zero_section fun z => u (L z) :=
  ⟨by rw [map_zero, h.zero], fun W s hs => by
    rw [map_zero] at hs
    exact ⟨(L.continuous.tendsto' 0 0 L.map_zero).eventually (h.gaussians_is_gaussian W s hs).1,
      DifferentiableAt.comp (g := fun z => section_to_ring_hom_eval (u z).to_left_component W s) 0
        (L.map_zero ▸ (h.gaussians_is_gaussian W s hs).2)
        L.differentiableAt⟩⟩

section
variable (C : tale_chart_data A n)

noncomputable def tale_chart_data.embed_option_sigma (l : Fin n) : C.S :=
  algebraMap (MvPolynomial (Fin n) F) C.S (.X l)

noncomputable def tale_chart_data.section_from_variable (l : Fin n) : Γ(A.X.left, C.U) :=
  (C.sec (C.embed_option_sigma l)).choose

theorem tale_chart_data.coordinate_evaluation_via_ring_homomorphism {R : Type} [CommRing R] (w : C.S →+* R) (l : Fin n) :
    section_to_ring_hom_eval (Affine.affine_spec_map w ≫ Complex.over_morphism_left_projection C.θ) C.U (C.section_from_variable l) = w
      (C.embed_option_sigma l) :=
  ((affine_map_section_compatibility C.le w).2 _).trans (congrArg w (C.sec (C.embed_option_sigma l)).choose_spec)

theorem tale_chart_data.exp_formula {R : Type} [CommRing R] [Algebra F R] :
    (1 : Complex.algebra_hom_induces_spec_map F R ⟶ A.X) = Complex.over_morphisms_of_alg_hom ((Algebra.ofId F R).comp C.o) ≫ C.θ := by
  rw [Complex.over_morphisms_composition, Category.assoc, ← C.one, MonObj.comp_one]

theorem tale_chart_data.zero_morphism_val_composition (σ : F →+* ℂ) :
    (0 : additive_monoid_hom_to_obj A σ).to_left_component = Affine.affine_spec_map (σ.comp C.o.toRingHom) ≫ Complex.over_morphism_left_projection
    C.θ :=
  letI := σ.toAlgebra
  congrArg Complex.over_morphism_left_projection C.exp_formula

theorem tale_chart_data.valuation_preimage_top_equiv :
    ⊤ ≤ (0 : additive_monoid_hom_to_obj A σ).to_left_component ⁻¹ᵁ V ↔
    ⊤ ≤ (Affine.affine_spec_map C.o.toRingHom ≫ Complex.over_morphism_left_projection C.θ) ⁻¹ᵁ V := by
  rw [C.zero_morphism_val_composition]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, g, h1, h2⟩ := local_section_ratio_representation _ h 0
    exact (h2 F _ ((map_ne_zero σ).1 h1)).1
  · simpa only [Affine.affine_spec_map_comp, Category.assoc] using (affine_map_section_compatibility h σ).1

theorem tale_chart_data.ring_hom_factorization_derivation_valuation_restriction_tools_dup {u : E → additive_monoid_hom_to_obj A σ} (h : differentiable_at_zero_section u) :
    ∃ Z : E → C.S →+* ℂ,
    Z 0 = σ.comp C.o.toRingHom ∧ (∀ x q, Z x (algebraMap F _ q) = σ q) ∧
    (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) ∧ ∀ᶠ x in 𝓝 0,
      (u x).to_left_component = Affine.affine_spec_map (Z x) ≫ Complex.over_morphism_left_projection C.θ := by
  let _ := σ.toAlgebra
  have ex : ∀ x, ∃ w : C.S →+* ℂ, (∀ q, w (algebraMap F _ q) = σ q) ∧
      (⊤ ≤ (u x).to_left_component ⁻¹ᵁ C.U →
        (u x).to_left_component = Affine.affine_spec_map w ≫ Complex.over_morphism_left_projection C.θ) := fun x => by
    by_cases hx : ⊤ ≤ (u x).to_left_component ⁻¹ᵁ C.U
    · obtain ⟨w, hw⟩ :=
        Affine.affine_spec_factorization (Complex.over_morphism_left_projection C.θ) (u x).to_left_component (by
        rintro _ ⟨y, rfl⟩
        exact C.mem _ (hx (Set.mem_univ y)))
      obtain ⟨w', -, h2⟩ := Complex.factorization_through_open_immersion C.θ (P := (u x).to_monoid_hom) hw
      exact ⟨w, fun q => (h2 _).symm.trans (w'.commutes q), fun _ => hw⟩
    · exact ⟨σ.comp C.o.toRingHom, fun q => congrArg σ (C.o.commutes q), fun h => (hx h).elim⟩
  choose Z h1 h2 using ex
  have h0 : ⊤ ≤ (u 0).to_left_component ⁻¹ᵁ C.U :=
    h.zero ▸ C.zero_morphism_val_composition σ ▸ (affine_map_section_compatibility C.le _).1
  have h3 := (h.gaussians_is_gaussian _ 0 h0).1.mono h2
  refine ⟨Z, Affine.affine_spec_map_cancel (Complex.over_morphism_left_projection C.θ)
    ((h2 0 h0).symm.trans (h.zero ▸ C.zero_morphism_val_composition σ)), h1,
    fun a => ?_, h3⟩
  obtain ⟨s, rfl⟩ := C.sec a
  exact (h.gaussians_is_gaussian _ s h0).2.congr_of_eventuallyEq (h3.mono fun x hx => by
    simp only [hx, (affine_map_section_compatibility C.le _).2])

theorem tale_chart_data.matrix_factorization_of_derivatives {I : Type} [Fintype I]
    (h0 : ⊤ ≤ (Affine.affine_spec_map C.o.toRingHom ≫ Complex.over_morphism_left_projection C.θ) ⁻¹ᵁ V)
    (t : I → Γ(A.X.left, V)) : ∃ c : Matrix I (Fin n) F, ∀ (σ : F →+* ℂ) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℂ E] (u : E → additive_monoid_hom_to_obj A σ), differentiable_at_zero_section u →
      ∃ (L : E →L[ℂ] Fin n → ℂ) (M : E →L[ℂ] I → ℂ),
        HasFDerivAt (fun z l => section_to_ring_hom_eval (u z).to_left_component C.U (C.section_from_variable l)) L 0 ∧
        HasFDerivAt (fun z i => section_to_ring_hom_eval (u z).to_left_component V (t i)) M 0 ∧ ∀ v,
          M v = c.map σ *ᵥ L v := by
  choose c hc using fun i => derivative_linear_combination_etale_derivations_galois_spectrum (fun a =>
    standard_etale_zero_derivative_etale_derivations_galois_spectrum (n := n) C.o.toRingHom a 0) _ h0 (t i)
  refine ⟨of c, fun σ E _ _ u h => ?_⟩
  obtain ⟨Z, z0, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := C.ring_hom_factorization_derivation_valuation_restriction_tools_dup h
  refine ⟨_, _, hasFDerivAt_pi.2 fun l => ((total_scale (C.embed_option_sigma l)).hasFDerivAt).congr_of_eventuallyEq
    (power_p_minus_one_in_closure.mono fun x hx => by simp only [hx, tale_chart_data.coordinate_evaluation_via_ring_homomorphism]), hasFDerivAt_pi.2 fun i =>
    ((parametric_section_differentiability _ total_scale (by
      simpa only [z0, Affine.affine_spec_map_comp,
        Category.assoc] using (affine_map_section_compatibility h0 σ).1)
      (t i)).2.hasFDerivAt).congr_of_eventuallyEq (power_p_minus_one_in_closure.mono fun x hx => by simp only [hx]),
    fun v => funext fun i => ?_⟩
  simp [hc i σ E Z z0 derivation_pair_in_closure total_scale, mulVec, dotProduct, tale_chart_data.embed_option_sigma]

theorem tale_chart_data.existence_surjective_lift_with_discrete_kernel (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ additive_monoid_hom_to_obj A σ, uniformizable_at_zero C.section_from_variable u ∧
    DiscreteTopology u.ker ∧
    Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ additive_monoid_hom_to_obj A σ)
      (L : E →L[ℂ] Fin n → ℂ), differentiable_at_zero_section w → HasFDerivAt (fun z l =>
        section_to_ring_hom_eval (w z).to_left_component C.U (C.section_from_variable l)) L 0 →
      ∀ v, w v = u (L v) := by
  let _ := σ.toAlgebra
  obtain ⟨o, shift_odd_indexed_linear_map⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = Complex.over_morphisms_of_alg_hom o ≫ C.θ := shift_odd_indexed_linear_map ▸ C.exp_formula
  obtain ⟨e₀, a1, a2, a3⟩ := standard_etale_local_chart_etale_derivations_galois_spectrum (n := n) o
  have index_three : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have exponential_size_bound : e₀.symm 0 = o := by rw [← index_three, e₀.left_inv a1]
  obtain ⟨e, e1, e2, eval_rename_sum_inr_eq_aeval_map⟩ : ∃ e : OpenPartialHomeomorph (Complex.algebra_hom_induces_spec_map F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (Complex.over_morphisms_of_alg_hom w ≫ C.θ) = e₀ w) ∧ ∀ x,
        e.symm x = Complex.over_morphisms_of_alg_hom (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (Complex.open_embedding_instantiation C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (Complex.open_embedding_instantiation C.θ), fun _ =>
        rfl⟩
  have and_of_pred : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : Complex.algebra_hom_induces_spec_map F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      Complex.over_morphisms_of_alg_hom (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x =>
        e (Complex.over_morphisms_of_alg_hom (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z morphism_evaluation_at_points h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      Complex.localization_factorization C.θ h (congrArg Complex.over_morphism_left_projection (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l =>
      ((((morphism_evaluation_at_points (g (C.embed_option_sigma l))).div ((morphism_evaluation_at_points f).pow (k (C.embed_option_sigma l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (C.embed_option_sigma l)))).congr ?_
    filter_upwards [(morphism_evaluation_at_points f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : analytic_group_chart_structure e := ⟨e1, by rw [ho, e2, index_three], by
    simp only [eval_rename_sum_inr_eq_aeval_map, Complex.complex_product_map_mul_compat]
    refine and_of_pred _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← Complex.complex_product_map_mul_compat, Prod.fst_zero, Prod.snd_zero, exponential_size_bound, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := Complex.complex_hom_compact_space (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := Complex.complex_group_structure_on_affine A
  obtain ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, ⟨k, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩, u4⟩ := compact_group_exponential_classification_etale_derivations_galois_spectrum hc hd
  have prod_map_scalar_id : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [degree_formula_local_embedding_approximation]; exact (a3 a).differentiableAt)
      unit_shift_lemma.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ Complex.over_morphism_left_projection (u z).toMul ⁻¹ᵁ W →
        (∀ᶠ x in 𝓝 z, ⊤ ≤ Complex.over_morphism_left_projection (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => section_to_ring_hom_eval (Complex.over_morphism_left_projection (u x).toMul) W s) z :=
          fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := Complex.existence_open_immersion_factorization (u z).toMul
    have eval_fst_map : ∀ᶠ x in 𝓝 0, Complex.over_morphism_left_projection (u (z + x)).toMul = Affine.affine_spec_map
      (productMap w (e₀.symm (k x))).toRingHom ≫
        Complex.over_morphism_left_projection ((Complex.over_morphisms_of_alg_hom includeLeft ≫ κ) *
          (Complex.over_morphisms_of_alg_hom includeRight ≫ C.θ)) := ceiling_quotient_formula.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, eval_rename_sum_inr_eq_aeval_map, Complex.complex_product_map_mul_compat]; rfl
    obtain ⟨q_bracket_bound, pm_identity⟩ :=
      parametric_section_differentiability (V := W) (Z := fun x =>
      (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (prod_map_scalar_id b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← eval_fst_map.self_of_nhds, add_zero]; exact hz) s
    have poly_size_bound : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(poly_size_bound.eventually (eval_fst_map.and q_bracket_bound)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ pm_identity)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((poly_size_bound.eventually eval_fst_map).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (section_to_ring_hom_eval · W s) hx
  refine ⟨u, ⟨u1, fun W s => ⟨isOpen_iff_mem_nhds.2 fun z hz => (key z W s hz).1,
    fun z hz => (key z W s hz).2.differentiableWithinAt⟩, ?_, ?_⟩, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2,
    fun E _ _ w L hw hL => ?_⟩
  · exact (congrArg (fun P : additive_monoid_hom_to_obj A σ => ⊤ ≤ P.to_left_component ⁻¹ᵁ C.U) u.map_zero).mpr
      (C.zero_morphism_val_composition σ ▸ (affine_map_section_compatibility C.le _).1)
  · refine (unit_shift_lemma.add_const fun l => o (C.embed_option_sigma l)).congr_of_eventuallyEq ?_
    filter_upwards [ceiling_quotient_formula, (degree_formula_local_embedding_approximation ▸ unit_shift_lemma.continuousAt.tendsto :).eventually
      (index_three ▸ e₀.eventually_right_inverse' a1)] with x h1 h2
    funext l
    rw [eval_rename_sum_inr_eq_aeval_map] at h1
    refine (congrArg (fun P => section_to_ring_hom_eval (Complex.over_morphism_left_projection P) C.U (C.section_from_variable l))
      h1).trans ((C.coordinate_evaluation_via_ring_homomorphism _ l).trans ?_)
    rw [Pi.add_apply, ← congrFun h2 l, a2]
    exact (sub_add_cancel _ _).symm
  · obtain ⟨Z, z0, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := C.ring_hom_factorization_derivation_valuation_restriction_tools_dup hw
    let Z' : E → C.S →ₐ[F] ℂ := fun x => ⟨Z x, derivation_pair_in_closure x⟩
    have four_vector_interleave : ∀ᶠ x in 𝓝 0, (w x).to_monoid_hom = Complex.over_morphisms_of_alg_hom (Z' x) ≫ C.θ :=
      power_p_minus_one_in_closure.mono fun x hx => Over.OverMorphism.ext hx
    have convexity_bound_2 : Z' 0 = o := shift_odd_indexed_linear_map ▸ AlgHom.coe_ringHom_injective z0
    let _ := NormedSpace.complexToReal (E := E)
    refine u4 E w (L.restrictScalars ℝ) ?_ ?_
    · refine Tendsto.congr' (four_vector_interleave.mono fun x hx => hx.symm) ?_
      rw [ho, ← convexity_bound_2]
      exact ((Complex.instantiation_map_continuous C.θ).tendsto _).comp
        (Complex.tendsto_iff_pointwise_tendsto.2 fun a => (total_scale a).continuousAt)
    · refine ((hL.sub_const fun l => o (C.embed_option_sigma l)).restrictScalars ℝ).congr_of_eventuallyEq ?_
      filter_upwards [power_p_minus_one_in_closure, four_vector_interleave] with x h1 h2
      funext l
      refine (congrFun ((congrArg e h2).trans (e2 _)) l).trans ((a2 _ l).trans ?_)
      rw [Pi.sub_apply, h1, tale_chart_data.coordinate_evaluation_via_ring_homomorphism]
      rfl

end

theorem matrix_invertibility_from_relation_etale_derivations_galois_spectrum {c : Matrix (Fin n) (Fin n) F} {L : (Fin n → ℂ) →L[ℂ] Fin n → ℂ}
    (h : ∀ v, v = c.map σ *ᵥ L v) : IsUnit c.det ∧ ∀ v, L v = c⁻¹.map σ *ᵥ v := by
  have h1 : IsUnit (c.map σ) := mulVec_surjective_iff_isUnit.1 fun v => ⟨_, (h v).symm⟩
  have h2 : IsUnit c.det := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
      _root_.map_ne_zero] at h1
    exact h1.isUnit
  refine ⟨h2, fun v => ?_⟩
  conv_rhs => rw [h v, mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ h2]
  simp

theorem universal_property_of_sections_lift {t : Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum A) →
    Γ(A.X.left, V)} {u : (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum A) → ℂ) →+ additive_monoid_hom_to_obj A σ}
    (h : uniformizable_at_zero t u) : (DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum A) → ℂ)) = ⊤) ∧
    (∀ τ : F →+* ℂ, ∃ v : (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum A) → ℂ) →+ additive_monoid_hom_to_obj A τ, uniformizable_at_zero t v) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ additive_monoid_hom_to_obj A σ)
      (M : E →L[ℂ] Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum A) → ℂ), differentiable_at_zero_section w → HasFDerivAt (fun z i =>
        section_to_ring_hom_eval (w z).to_left_component V (t i)) M 0 →
      ∀ z, w z = u (M z) := by
  obtain ⟨C⟩ := condition_C_exists_at_invariant A
  have h0 := C.valuation_preimage_top_equiv.1 (u.map_zero ▸ h.mem)
  obtain ⟨c, hc⟩ := C.matrix_factorization_of_derivatives h0 t
  obtain ⟨L, M, l1, q_times_H1_times_exp_le_H1_pi, H1_pi_plus_terms_le_exp_T⟩ := hc σ _ u (linear_combination_differentiable_at_zero h)
  obtain rfl := h.deriv.unique q_times_H1_times_exp_le_H1_pi
  obtain ⟨c1, c2⟩ := matrix_invertibility_from_relation_etale_derivations_galois_spectrum H1_pi_plus_terms_le_exp_T
  obtain ⟨u₀, -, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2⟩ := C.existence_surjective_lift_with_discrete_kernel σ
  have e := pair_four_eq_neg_2 _ u L (linear_combination_differentiable_at_zero h) l1
  have inv : ∀ (τ : F →+* ℂ) v, c⁻¹.map τ *ᵥ c.map τ *ᵥ v = v ∧ c.map τ *ᵥ c⁻¹.map τ *ᵥ v = v :=
    fun τ v => by
      simp [mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ c1, mul_nonsing_inv _ c1]
  refine ⟨⟨?_, ?_⟩, fun τ => ?_, fun E _ _ w M hw hM z => ?_⟩
  · exact DiscreteTopology.of_continuous_injective (β := u₀.ker)
      (f := fun x => ⟨L x.1, (e x.1).symm.trans x.2⟩) (by fun_prop)
      fun x y h => Subtype.ext ((H1_pi_plus_terms_le_exp_T _).trans ((congrArg (c.map σ *ᵥ ·)
        (congrArg Subtype.val h)).trans (H1_pi_plus_terms_le_exp_T _).symm))
  · refine eq_top_iff.2 fun v _ => ?_
    have := Submodule.mem_map_of_mem (f := ((c.map σ).mulVecLin).restrictScalars ℝ)
      (unit_shift_lemma.ge (Submodule.mem_top (x := L v)))
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ ((congrArg (· ∈ _) (H1_pi_plus_terms_le_exp_T v)).mpr this)
    rintro _ ⟨x, hx, rfl⟩
    exact (e _).trans ((congrArg u₀ ((c2 _).trans (inv σ x).1)).trans hx)
  · obtain ⟨v, v1, -⟩ := C.existence_surjective_lift_with_discrete_kernel τ
    let N := LinearMap.toContinuousLinearMap (c⁻¹.map τ).mulVecLin
    obtain ⟨L', M', m1, double_poly_map, implication_chain_3⟩ := hc τ _ _ ((linear_combination_differentiable_at_zero v1).comp N)
    have := m1.unique (HasFDerivAt.comp (g := fun z l =>
      section_to_ring_hom_eval (v z).to_left_component C.U (C.section_from_variable l)) 0
      (N.map_zero ▸ v1.deriv) N.hasFDerivAt)
    refine ⟨v.comp N.toLinearMap.toAddMonoidHom,
      v1.surj.comp fun x => ⟨_, (inv τ x).1⟩, fun W s => ⟨(v1.gaussians_is_gaussian W s).1.preimage N.continuous,
        (v1.gaussians_is_gaussian W s).2.comp N.differentiable.differentiableOn fun _ hx => hx⟩,
      by rw [map_zero]; exact C.valuation_preimage_top_equiv.2 h0, double_poly_map.congr_fderiv (ContinuousLinearMap.ext
        fun x => ?_)⟩
    rw [implication_chain_3, this]
    exact (inv τ x).2
  · obtain ⟨L', M', m1, double_poly_map, implication_chain_3⟩ := hc σ _ w hw
    rw [pair_four_eq_neg_2 E w L' hw m1, e, hM.unique double_poly_map, c2, implication_chain_3, (inv σ _).1]

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open Filter Topology CategoryTheory AlgebraicGeometry Limits multivariate_polynomial_homogeneous.proper_integral_group_scheme.Complex Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem uniformization_conjecture_etale_derivations_galois_spectrum_3 : uniformization_conjecture_etale_derivations_galois_spectrum_2 := fun _ X => by
  obtain ⟨C⟩ := condition_C_exists_at_invariant X
  exact ⟨⟨C.U, C.section_from_variable, fun σ => (C.existence_surjective_lift_with_discrete_kernel σ).imp fun _ h => h.1⟩⟩

theorem uniformization_kernel_dense_etale_derivations_galois_spectrum_3 : uniformization_kernel_dense_etale_derivations_galois_spectrum_2 :=
  fun _ _ _ _ _ _ h => (universal_property_of_sections_lift h).1

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open NumberField
variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K]

theorem torsion_surjective_and_cardinality : torsion_surjective_and_card := by
  exact main_result_from_hypotheses_torsion uniformization_conjecture_etale_derivations_galois_spectrum_3 uniformization_kernel_dense_etale_derivations_galois_spectrum_3

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open Filter Topology CategoryTheory AlgebraicGeometry Limits multivariate_polynomial_homogeneous.proper_integral_group_scheme.Complex Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem analytic_continuation_property_etale_derivations_galois_spectrum_2 : analytic_continuation_property_etale_derivations_galois_spectrum_3 :=
  fun _ _ _ _ _ τ _ h => (universal_property_of_sections_lift h).2.1 τ

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

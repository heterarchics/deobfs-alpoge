import Proofs.schanuel_height_dichotomy
import Proofs.countable_field_transcendence
import Proofs.dehomogenize_weighted_homogeneous
import Proofs.ball_containment_height_bounds

noncomputable section

namespace bounded_height_framework.algebraic_independence_derivations

open MvPolynomial NumberField Module V.extended_scheme_height_properties V.algebraic_independence_bounding transcendence_height_bounds main_multivariable_approximation transcendence_height_bounds_2

namespace lift_construction

variable {M : ℕ} (b : Fin (M + 1))

def build_triple : Option (Fin (M + 1)) → Fin (M + 2) :=
  fun o => o.elim (Fin.last (M + 1)) fun i => (Equiv.swap 0 b i).castSucc

def lift {R : Type} [Field R] (y : Fin (M + 1) → R) (θ : R) : Fin (M + 2) → R :=
  Fin.snoc (α := fun _ => R) (fun j => y (Equiv.swap 0 b j) / y b) θ

variable {b}

theorem lift_last_eq_theta {R : Type} [Field R] (y : Fin (M + 1) → R) (θ : R) : lift b y θ (Fin.last (M + 1)) = θ := by
  simp [lift]

theorem lift_compose_option_to_fin {R : Type} [Field R] (y : Fin (M + 1) → R) (θ : R) :
    lift b y θ ∘ build_triple b = fun o => o.elim θ ((y b)⁻¹ • y) := by
  funext o
  cases o <;> simp [lift, build_triple, div_eq_inv_mul]

theorem lift_zero_eq_self {R : Type} [Field R] {y : Fin (M + 1) → R} (θ : R) (hb : y b ≠ 0) : lift b y θ 0 = 1 := by
  change lift b y θ (Fin.castSucc 0) = 1
  simp [lift, hb]

theorem log_height_lift_monotone {F : Type} [Field F] [NumberField F] {y : Fin (M + 1) → F} (θ : F)
    (hb : y b ≠ 0) : Height.logHeight y ≤ Height.logHeight (lift b y θ) := by
  rw [← Height.logHeight_smul_eq_logHeight y (inv_ne_zero hb)]
  have : (y b)⁻¹ • y = lift b y θ ∘ fun i => (Equiv.swap 0 b i).castSucc :=
    funext fun i => by simp [lift, div_eq_inv_mul]
  rw [this]
  exact Height.logHeight_comp_le _ _

theorem ring_hom_commutes_aeval_lift_construction {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (f : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval f P) = aeval (fun i => φ (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

end lift_construction

theorem factorial_ratio_integer {σ : Type} (Q : MvPolynomial σ ℚ) :
    ∃ (P : MvPolynomial σ ℤ) (c : ℤ), c ≠ 0 ∧ map (algebraMap ℤ ℚ) P = Q * C (algebraMap ℤ ℚ c) := by
  let _ := MvPolynomial.algebraMvPolynomial (σ := σ) (R := ℤ) (S := ℚ)
  obtain ⟨⟨P, s⟩, hP⟩ := IsLocalization.surj (Submonoid.map (C (σ := σ)) (nonZeroDivisors ℤ)) Q
  obtain ⟨c, hc, hcs⟩ := Submonoid.mem_map.mp s.2
  refine ⟨P, c, mem_nonZeroDivisors_iff_ne_zero.mp hc, ?_⟩
  rw [MvPolynomial.algebraMap_def] at hP
  rw [← hP, ← hcs, map_C]

theorem adjoin_simple_polynomial_lift {M : ℕ} {α : ℂ} (hα : IsIntegral ℚ α)
    (f : MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {α})) :
    ∃ Q : MvPolynomial (Option (Fin (M + 1))) ℚ,
      aeval (fun o : Option (Fin (M + 1)) => o.elim (C (IntermediateField.AdjoinSimple.gen ℚ α)) X) Q = f := by
  let Φ : MvPolynomial (Option (Fin (M + 1))) ℚ →ₐ[ℚ] MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {α}) :=
    aeval fun o => o.elim (C (IntermediateField.AdjoinSimple.gen ℚ α)) X
  suffices f ∈ Φ.range from (AlgHom.mem_range Φ).mp this
  induction f using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨p, -, hp⟩ := (IntermediateField.adjoin.powerBasis hα).exists_eq_aeval c
    rw [IntermediateField.adjoin.powerBasis_gen] at hp
    refine ⟨Polynomial.aeval (X none) p, ?_⟩
    have hX : Φ (X none) = algebraMap _ _ (IntermediateField.AdjoinSimple.gen ℚ α) := by simp [Φ, algebraMap_eq]
    show Φ (Polynomial.aeval (X none) p) = C c
    rw [← Polynomial.aeval_algHom_apply Φ, hX, Polynomial.aeval_algebraMap_apply, algebraMap_eq, hp]
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp => exact Subalgebra.mul_mem _ hp ⟨X (some i), by simp [Φ]⟩

open lift_construction in
theorem height_bound_or_field_extension_dichotomy (intro_hypothesis_2 : computable_polynomial_axioms_and_schanuel.number_field_and_isomorphism_invariance) {G : ℕ → ℕ} (h_meromorphic_entries : field_nonvanishing_polynomial G) {g M : ℕ}
    {E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)} (hMg : M ≤ g) (hE : ∀ P ∈ E, ∃ a, separated_uniform_bound g a P)
    {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ) {θ : F} (hθ : bounded_algebraic_dependence g ![θ])
    {y : Fin (M + 1) → F} (hy : y ∈ nonvanishing_solution_set_algebraic_independence_derivations_3 θ E) :
    Height.logHeight y ≤ G (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k) (η : Fin (M + 1) → ℂ) (b : Fin (M + 1)),
        σ θ ∈ k ∧ η b = 1 ∧ η ∈ nonvanishing_solution_set_algebraic_independence_derivations_3 (σ θ) E ∧
        (∀ a (f : MvPolynomial (Fin (M + 1)) k), f.IsHomogeneous a → aeval η f = 0 → aeval (σ ∘ y) f = 0) ∧
        ¬ computable_polynomial_axioms_and_schanuel.height_bound_ackermann_19_transcendence_schanuel (IntermediateField.adjoin k (Set.range η)) := by
  obtain ⟨hy0, h_y_witness_2⟩ := hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy0
  rcases h_meromorphic_entries (g + 1) (M + 1) (by omega) F (lift b y θ) (lift_zero_eq_self θ hb) with hle | ⟨V, -, -, homogeneous_submodule_as_span, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hgen⟩
  · left
    refine ((log_height_lift_monotone θ hb).trans hle).trans_eq ?_
    rw [Nat.add_right_comm]
  right
  have h_pderiv_zero_2 : ∀ P ∈ E, aeval V.x (rename (build_triple b) P) = 0 := by
    intro P hP
    obtain ⟨a, ha⟩ := hE P hP
    refine nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ (poly_degree_monotone_algebraic_independence_bounding (Nat.le_succ g) (height_rename_algebraic_independence_bounding ha.2 _)) ?_
    rw [aeval_rename, lift_compose_option_to_fin]
    change extend_eval_to_K θ ((y b)⁻¹ • y) P = 0
    rw [eval_scaled_weighted_homogeneous ha.1, h_y_witness_2 P hP, mul_zero]
  obtain ⟨H, h_alg_indep_apply, h_second_component_18, h_exists_h⟩ := hθ
  have h_def_eq : aeval (fun _ : Fin 1 => V.x (Fin.last (M + 1))) H = 0 := by
    have h1 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (rename (fun _ => Fin.last (M + 1)) H) (poly_degree_monotone_algebraic_independence_bounding (Nat.le_succ g) (height_rename_algebraic_independence_bounding h_second_component_18 _)) (by
      rw [aeval_rename]
      refine (congrArg (fun f => aeval f H) (funext fun i => ?_)).trans h_exists_h
      fin_cases i
      simp [lift_last_eq_theta])
    rwa [aeval_rename] at h1
  have h_is_algebraic_10 : IsAlgebraic ℤ (V.x (Fin.last (M + 1))) := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Fin 1 => V.x (Fin.last (M + 1)) :=
      algebraicIndependent_unique_type_iff.mpr h
    exact h_alg_indep_apply (algebraicIndependent_iff_injective_aeval.mp hind (h_def_eq.trans (map_zero _).symm))
  have h_integral_2 : IsIntegral ℚ (V.x (Fin.last (M + 1))) :=
    isAlgebraic_iff_isIntegral.mp (h_is_algebraic_10.extendScalars (algebraMap ℤ ℚ).injective_int)
  obtain ⟨c, hc, cq_ne_zero⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
    (minpoly ℚ (V.x (Fin.last (M + 1))))
  have hqt := IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ)
    (minpoly ℚ (V.x (Fin.last (M + 1)))) (minpoly.aeval ℚ (V.x (Fin.last (M + 1))))
  have h_nonneg_product_2 : Polynomial.aeval θ (IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (minpoly ℚ (V.x (Fin.last (M + 1))))) = 0 := by
    have h1 := homogeneous_submodule_as_span (Polynomial.aeval (X (Fin.last (M + 1)) : MvPolynomial (Fin (M + 2)) ℤ)
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (V.x (Fin.last (M + 1))))))
      (by rw [← Polynomial.aeval_algHom_apply, aeval_X]; exact hqt)
    rwa [← Polynomial.aeval_algHom_apply, aeval_X, lift_last_eq_theta] at h1
  have hw : Polynomial.aeval (σ θ) (minpoly ℚ (V.x (Fin.last (M + 1)))) = 0 := by
    have h2 := Polynomial.aeval_algHom_apply σ.toIntAlgHom θ
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (V.x (Fin.last (M + 1)))))
    rw [h_nonneg_product_2, map_zero] at h2
    change Polynomial.aeval (σ θ) _ = 0 at h2
    rw [← Polynomial.aeval_map_algebraMap ℚ, cq_ne_zero, map_zsmul] at h2
    exact (smul_eq_zero.mp h2).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  obtain ⟨φ, hφ⟩ := integral_element_embedding_extension V.basis h_integral_2 hw
  let η : Fin (M + 1) → ℂ := fun i => φ (V.x (build_triple b (some i)))
  have h_weight_bounded : η b = 1 := by simp [η, build_triple, V.one]
  have phi_eq_aeval : ∀ P, φ (aeval V.x (rename (build_triple b) P)) = extend_eval_to_K (σ θ) η P := by
    intro P
    rw [aeval_rename, ring_hom_commutes_aeval_lift_construction, extend_eval_to_K]
    refine congrArg (fun f => aeval f P) (funext fun o => ?_)
    cases o
    · exact hφ
    · rfl
  have hint : IsIntegral ℚ (σ θ) := (Algebra.IsIntegral.isIntegral θ).map σ.toRatAlgHom
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {σ θ}) := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ {σ θ}) := ⟨⟩
  refine ⟨IntermediateField.adjoin ℚ {σ θ}, inferInstance, η, b, IntermediateField.mem_adjoin_simple_self ℚ (σ θ),
    h_weight_bounded, ⟨fun h0 => one_ne_zero (h_weight_bounded.symm.trans (congrFun h0 b)), fun P hP => ?_⟩, ?_, ?_⟩
  · rw [← phi_eq_aeval, h_pderiv_zero_2 P hP, map_zero]
  ·
    intro a f hf eventually_eq_f
    obtain ⟨Qq, hQq⟩ := adjoin_simple_polynomial_lift hint f
    obtain ⟨Q, c, hc, hQ⟩ := factorial_ratio_integer Qq
    have complex_sign_to_zmod2 : ∀ x : Fin (M + 1) → ℂ, extend_eval_to_K (σ θ) x Q = aeval x f * c := by
      intro x
      rw [show extend_eval_to_K (σ θ) x Q = extend_eval_to_K (algebraMap _ ℂ (IntermediateField.AdjoinSimple.gen ℚ (σ θ))) x Q from rfl,
        ← aeval_dehomogenize_commutes (IntermediateField.AdjoinSimple.gen ℚ (σ θ)) Q x, dehomogenize_algebraic_independence_derivations_3,
        ← MvPolynomial.aeval_map_algebraMap ℚ
          (fun o : Option (Fin (M + 1)) => o.elim (C (IntermediateField.AdjoinSimple.gen ℚ (σ θ))) X) Q,
        hQ, map_mul, hQq, map_mul]
      simp
    have h1 : aeval V.x (rename (build_triple b) Q) = 0 := by
      rw [← map_eq_zero φ, phi_eq_aeval, complex_sign_to_zmod2, eventually_eq_f, zero_mul]
    have h2 := homogeneous_submodule_as_span _ h1
    rw [aeval_rename, lift_compose_option_to_fin] at h2
    have h3 := congrArg σ h2
    rw [ring_hom_commutes_aeval_lift_construction, map_zero] at h3
    have h4 : extend_eval_to_K (σ θ) (σ (y b)⁻¹ • (σ ∘ y)) Q = 0 := by
      rw [extend_eval_to_K]
      refine (congrArg (fun f => aeval f Q) (funext fun o => ?_)).trans h3
      cases o <;> simp
    have e : σ (y b)⁻¹ • (⇑σ ∘ y) = fun i => σ (y b)⁻¹ ^ (1 : Fin (M + 1) → ℕ) i * (σ ∘ y) i :=
      funext fun i => by simp
    rw [complex_sign_to_zmod2, e, aeval_scaled_weighted_homogeneous hf] at h4
    rcases mul_eq_zero.mp h4 with h | h
    · exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ((map_ne_zero σ).mpr (inv_ne_zero hb)))
    · exact absurd h (Int.cast_ne_zero.mpr hc)
  · intro symplectic_faithful
    have hrange : Set.range (fun j => φ (V.x j)) = insert (σ θ) (Set.range η) := by
      ext z
      constructor
      · rintro ⟨j, rfl⟩
        induction j using Fin.lastCases with
        | last => exact Or.inl hφ
        | cast i =>
          refine Or.inr ⟨Equiv.swap 0 b i, ?_⟩
          simp [η, build_triple]
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨_, hφ⟩
        · exact ⟨_, rfl⟩
    have hL : (IntermediateField.adjoin (IntermediateField.adjoin ℚ {σ θ}) (Set.range η)).restrictScalars ℚ =
        φ.toRatAlgHom.fieldRange := by
      rw [IntermediateField.adjoin_adjoin_left, Set.singleton_union, ← hrange,
        show Set.range (fun j => φ (V.x j)) = φ.toRatAlgHom '' Set.range V.x from Set.range_comp _ _,
        ← IntermediateField.adjoin_map, V.top]
      apply SetLike.coe_injective
      rw [IntermediateField.coe_map, AlgHom.coe_fieldRange]
      simp
    let e : V.K ≃+* (IntermediateField.adjoin (IntermediateField.adjoin ℚ {σ θ}) (Set.range η)).restrictScalars ℚ :=
      ((AlgHom.equivFieldRange φ.toRatAlgHom).trans (IntermediateField.equivOfEq hL.symm)).toRingEquiv
    exact hgen (intro_hypothesis_2.2 _ _ e.symm symplectic_faithful)

end bounded_height_framework.algebraic_independence_derivations

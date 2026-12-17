import Proofs.gaussian_theta_vanishing_2
import Proofs.mv_poly_coefficient_map
import Proofs.theta_evaluation_bounds
import Proofs.theta_two_modular

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix bounded_height_framework_2.gaussian_theta_transformations MvPolynomial MeasureTheory

variable {g M : ℕ} {L F : Type} [Field L] [Field F] [Algebra L F] {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}
  {τ : Matrix (Fin g) (Fin g) ℂ}

section
variable {ι : Type} {θ : (Fin g → ℂ) → ι → ℂ}

private theorem ker_eval_iff {i : L →+* ℂ} {P : MvPolynomial ι L} :
    P ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) fun c z => θ z c) ↔
      ∀ z, eval (θ z) (map i P) = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  rw [eval_map]
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

private theorem nonvanishing_ae [Fintype ι] (hθ : Differentiable ℂ θ) {G : MvPolynomial ι ℂ}
    (h : ¬ ∀ z, eval (θ z) G = 0) : ∀ᵐ z, eval (θ z) G ≠ 0 := by
  rw [ae_iff]
  simpa only [ne_eq, not_not] using zero_set_measure_zero_matrix_quadratic_forms (f := fun z => eval (θ z) G)
    (fun z => (AnalyticOnNhd.eval_mvPolynomial G _ trivial).differentiableAt.comp z (hθ z)) fun e => h (congrFun e)

private theorem surj_units_and_elements [Fintype ι] (hθ : Differentiable ℂ θ) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (x : ι → K),
      ∀ G : MvPolynomial ι ℂ, aeval x G = 0 ↔ ∀ z, eval (θ z) G = 0 := by
  let I := RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) fun c z => θ z c)
  have mem (G) : G ∈ I ↔ ∀ z, eval (θ z) G = 0 := by rw [ker_eval_iff, MvPolynomial.map_id]
  have : I.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun e => by simpa using (mem 1).1 e 0, fun {P Q} e => ?_⟩
    simp only [mem, map_mul, mul_eq_zero] at e ⊢
    by_contra o
    rw [not_or] at o
    obtain ⟨z, h₁, h₂⟩ := ((nonvanishing_ae hθ o.1).and (nonvanishing_ae hθ o.2)).exists
    exact (e z).elim h₁ h₂
  let π := (IsScalarTower.toAlgHom ℂ (_ ⧸ I) (FractionRing (_ ⧸ I))).comp (Ideal.Quotient.mkₐ ℂ I)
  refine ⟨_, inferInstance, inferInstance, fun c => π (X c), fun G => ?_⟩
  rw [← comp_aeval_apply, aeval_X_left_apply, ← mem]
  exact (FaithfulSMul.algebraMap_eq_zero_iff (_ ⧸ I) _).trans Ideal.Quotient.eq_zero_iff_mem

private theorem tensor_lift_to_omega {F' : Type} [Field F'] [Algebra L F'] (ρ : MvPolynomial ι L →ₐ[L] F)
    (ρ' : MvPolynomial ι L →ₐ[L] F') (h : RingHom.ker ρ = RingHom.ker ρ') {o : ι} (S : IntermediateField L F)
    (hS : S = .adjoin L (Set.range fun c => ρ (X c) / ρ (X o))) :
    ∃ φ : S →ₐ[L] F', (∀ k P Q, k.1 = ρ P / ρ Q → φ k = ρ' P / ρ' Q) ∧
      ∀ k : S, ∃ PQ : MvPolynomial ι L × MvPolynomial ι L, ρ PQ.2 ≠ 0 ∧ k.1 = ρ PQ.1 / ρ PQ.2 := by
  have : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  let R := MvPolynomial ι L ⧸ RingHom.ker ρ
  let m : R →ₐ[L] F := Ideal.kerLiftAlg ρ
  let m' : R →ₐ[L] F' := (Ideal.kerLiftAlg ρ').comp (Ideal.quotientEquivAlgOfEq L h).toAlgHom
  have hm : Function.Injective m := Ideal.kerLiftAlg_injective ρ
  have hm' : Function.Injective m' :=
    (Ideal.kerLiftAlg_injective ρ').comp (Ideal.quotientEquivAlgOfEq L h).injective
  let a : FractionRing R →ₐ[L] F := IsFractionRing.liftAlgHom hm
  let a' : FractionRing R →ₐ[L] F' := IsFractionRing.liftAlgHom hm'
  let r (P Q : MvPolynomial ι L) : FractionRing R :=
    algebraMap R _ (Ideal.Quotient.mk _ P) / algebraMap R _ (Ideal.Quotient.mk _ Q)
  have ha (P Q) : a (r P Q) = ρ P / ρ Q := by
    simp only [a, r, map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  have ha' (P Q) : a' (r P Q) = ρ' P / ρ' Q := by
    simp only [a', r, map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  have hle : S ≤ a.fieldRange := by
    rw [hS, IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    exact ⟨_, ha _ _⟩
  refine ⟨(a'.comp (AlgEquiv.ofInjectiveField a).symm.toAlgHom).comp (IntermediateField.inclusion hle),
    fun k P Q e => (congrArg a' ((AlgEquiv.symm_apply_eq (AlgEquiv.ofInjectiveField a)).mpr
      (Subtype.ext (e.trans (ha P Q).symm)))).trans (ha' P Q), fun k => ?_⟩
  obtain ⟨t, ht⟩ := hle k.2
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := R) t
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨(p, q), fun e => nonZeroDivisors.ne_zero hq (Ideal.Quotient.eq_zero_iff_mem.2 e), ht.symm.trans (ha p q)⟩

private theorem algebraic_independence_from_homogeneous {K : Type} [Field K] [Algebra ℂ K] {x : Option ι → K} (x₀ : x none ≠ 0)
    (free : ∀ (H : MvPolynomial (Option ι) ℂ) n, H.IsHomogeneous n → aeval x H = 0 → H = 0) :
    AlgebraicIndependent ℂ fun j => x (some j) / x none := by
  have key (G : MvPolynomial ι ℂ) : ∃ (n : ℕ) (H : MvPolynomial (Option ι) ℂ), H.IsHomogeneous n ∧
      aeval (fun o : Option ι => o.elim 1 X) H = G ∧
        aeval x H = x none ^ n * aeval (fun j => x (some j) / x none) G := by
    induction G using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, isHomogeneous_C _ _, by simp, by simp⟩
    | add P Q hP hQ =>
      obtain ⟨n, H, h₁, h₂, h₃⟩ := hP
      obtain ⟨m, H', k₁, k₂, k₃⟩ := hQ
      refine ⟨n + m, H * X none ^ m + X none ^ n * H',
        (h₁.mul (isHomogeneous_X_pow _ _)).add ((isHomogeneous_X_pow _ _).mul k₁), by simp [← h₂, ← k₂], ?_⟩
      simp only [map_add, map_mul, map_pow, aeval_X, h₃, k₃]
      ring
    | mul_X P j hP =>
      obtain ⟨n, H, h₁, h₂, h₃⟩ := hP
      refine ⟨n + 1, H * X (some j), h₁.mul (isHomogeneous_X _ _), by simp [← h₂], ?_⟩
      simp only [map_mul, aeval_X, h₃]
      field_simp
      ring
  refine algebraicIndependent_iff.2 fun G hG => ?_
  obtain ⟨n, H, h₁, h₂, h₃⟩ := key G
  rw [← h₂, free H n h₁ (by rw [h₃, hG, mul_zero]), map_zero]

end

private theorem homogeneous_vanishing_construction (hM : M ≠ 0) (h₂ : Even M) (h : symmetric_positive_definite_imaginary τ) :
    ∃ f : Option (Fin g) → derivation_rank_kernel_structure g M, ∀ w : Option (Fin g) → ℂ, (∀ o, w o ≠ 0) →
      ∀ (H : MvPolynomial (Option (Fin g)) ℂ) n, H.IsHomogeneous n →
        (∀ z, eval (fun o => w o * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (f o)) H = 0) → H = 0 := by
  obtain ⟨f, free⟩ := homogeneous_vanishing_height.free_extension_exists (p := evaluation_2 2 τ) (extend_derivations_to_adjoin 2 τ) (homogeneous_vanishing_height.injective_map_on_support h even_two id)
    (fun n Q => main_theorem_39 g 2 n τ Q h) fun a => Function.ne_iff.1 (property_holds_matrix_quadratic_forms g τ h a)
  obtain ⟨m, rfl⟩ := h₂.two_dvd
  have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hM)
  let e (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (2 * m) := (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
    fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩)
  have he (b) : scaled_y0 (e b) = scaled_y0 b := by
    ext i <;> simp only [e, scaled_y0, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero (R := ℝ).2 m₀.ne')]
  refine ⟨e ∘ f, fun w w₀ H n hH zero => ?_⟩
  let v (o : Option (Fin g)) : ℂ := w o * bilinear_form_evaluation_matrix_quadratic_forms (e (f o))
  have v₀ (o) : v o ≠ 0 := mul_ne_zero (w₀ o) (complex_exp_ne_zero_complex_exponential_fundamentals _)
  have k := free (aeval (fun o => C (v o) * X o) H) (1 * n)
    (hH.aeval _ fun o => (isHomogeneous_X _ o).C_mul _) fun a => by
      obtain ⟨d, d₀, hd⟩ := theta_function_proportional_to_lattice_sum (M := 2 * m) h a
      have z := zero (affine_transform τ a)
      rw [show (fun o => w o * theta_series_with_shift_gaussian_theta_transformations_3 (2 * m) τ (affine_transform τ a) ((e ∘ f) o)) =
          d • fun o => v o * evaluation_2 2 τ a (f o) from funext fun o => by
        simp only [Function.comp_apply, hd, v, theta_shift_identity_matrix_quadratic_forms_2 h, he, Pi.smul_apply, smul_eq_mul]
        ring, eval_homogeneous_scalar_mul_gaussian_theta_transformations hH] at z
      rw [← aeval_eq_eval, comp_aeval_apply]
      simpa using (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ d₀)
  have l := congrArg (aeval fun o => (C (v o)⁻¹ * X o : MvPolynomial (Option (Fin g)) ℂ)) k
  rw [comp_aeval_apply, map_zero] at l
  simpa [← mul_assoc, ← C_mul, v₀] using l

theorem constant_maclaurin_implies_algebraic (hM : 0 < M) (h₂ : Even M) {δ : ℕ} (hδ : algebraic_independence_finite_rank hM ρ δ) {s : L →+* ℂ}
    {σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M} {ε : derivation_rank_kernel_structure g M → ℂ} (h : symmetric_positive_definite_complex_matrix τ) (hε : ∀ c, ‖ε c‖ = 1)
    (ker : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε) {k : intermediate_field_from_ratio hM ρ} {c : ℂ}
    (hc : ∀ᵐ z, twisted_rational_eval s τ σ ε ρ (k : F) z = c) : IsAlgebraic L k := by
  have ε₀ (c) : ε c ≠ 0 := norm_ne_zero_iff.1 ((hε c).trans_ne one_ne_zero)
  have hθ : Differentiable ℂ fun z c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c) :=
    differentiable_pi.2 fun c => (differentiability_of_complex_matrix_function h (σ c)).const_mul _
  obtain ⟨K, _, _, x, hx⟩ := surj_units_and_elements hθ
  let _ := s.toAlgebra
  let _ : Algebra L K := ((algebraMap ℂ K).comp s).toAlgebra
  have : IsScalarTower L ℂ K := .of_algebraMap_eq' rfl
  have up (P : MvPolynomial (derivation_rank_kernel_structure g M) L) : aeval x (map s P) = aeval x P := aeval_map_algebraMap ℂ x P
  have mem (P) : ρ P = 0 ↔ aeval x (map s P) = 0 := by
    rw [← RingHom.mem_ker, ker, hx]
    exact ker_eval_iff (θ := fun z c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c))
  obtain ⟨φ, hφ, rep⟩ := tensor_lift_to_omega ρ (aeval x) (Ideal.ext fun P => (mem P).trans (up P).congr_left)
    (intermediate_field_from_ratio hM ρ) rfl
  have x₀ (b) : x b ≠ 0 := fun e => theta_function_nonvanishing_matrix_quadratic_forms h (σ b) (funext fun z => by
    simpa [ε₀] using (hx (X b)).1 ((aeval_X _ _).trans e) z)
  have value : φ k = algebraMap ℂ K c := by
    obtain ⟨p, q⟩ := (rep k).choose_spec
    have q₀ := mt (mem _).2 p
    have e : aeval x (map s (rep k).choose.1 - C c * map s (rep k).choose.2) = 0 := by
      by_contra n
      obtain ⟨z, ⟨z₁, z₂⟩, z₃⟩ :=
        (((nonvanishing_ae hθ (mt (hx _).2 n)).and (nonvanishing_ae hθ (mt (hx _).2 q₀))).and hc).exists
      rw [twisted_rational_eval, dite_eq_left (rep k), twisted_polynomial_eval, twisted_polynomial_eval, ← eval_map, ← eval_map,
        div_eq_iff z₂] at z₃
      exact z₁ (by rw [map_sub, map_mul, eval_C, z₃, sub_self])
    rw [map_sub, map_mul, aeval_C, sub_eq_zero] at e
    rw [hφ k _ _ q, ← up, ← up, e, mul_div_cancel_right₀ _ q₀]
  obtain ⟨f, free⟩ := homogeneous_vanishing_construction hM.ne' h₂ h
  have ind := algebraic_independence_from_homogeneous (x := fun o => x (σ.symm (f o))) (x₀ _) fun H n hH e =>
    free (fun o => ε (σ.symm (f o))) (fun o => ε₀ _) H n hH fun z => by
      simpa [eval_rename, Function.comp_def] using
        (hx (rename (fun o => σ.symm (f o)) H)).1 ((aeval_rename _ _ _).trans e) z
  let a (j : Fin (g + 1)) : derivation_rank_kernel_structure g M → L := Pi.single (σ.symm (f (finSuccEquiv g j))) 1
  have ratio (j) : φ (sum_over_coefficient_times_generator hM ρ (a j)) = x (σ.symm (f (finSuccEquiv g j))) / x (zero_cocycle hM) := by
    rw [← aeval_X (R := L) x, ← aeval_X (R := L) x (zero_cocycle hM)]
    refine hφ _ _ _ ?_
    simp [sum_over_coefficient_times_generator, a, Pi.single_apply, apply_ite, normalized_evaluation]
  let u (j : Fin g) : intermediate_field_from_ratio hM ρ := sum_over_coefficient_times_generator hM ρ (a j.succ) / sum_over_coefficient_times_generator hM ρ (a 0)
  have hu : φ ∘ u = fun j => x (σ.symm (f (some j))) / x (σ.symm (f none)) := funext fun j => by
    simp only [Function.comp_apply, u, map_div₀, ratio, finSuccEquiv_zero, finSuccEquiv_succ,
      div_div_div_cancel_right₀ (x₀ _)]
  have : IsScalarTower L L (intermediate_field_from_ratio hM ρ) := .of_algebraMap_eq fun _ => rfl
  obtain ⟨fin, -⟩ := hδ L (intermediate_field_from_ratio hM ρ) a (by simp [IntermediateField.adjoin_univ])
    (.of_comp φ (hu ▸ ind.restrictScalars s.injective))
  rw [← isAlgebraic_algHom_iff φ φ.injective, value]
  refine IsAlgebraic.algebraMap (by_contra fun t => ?_)
  have both : AlgebraicIndependent L (Sum.elim u fun _ : Unit => k) := by
    refine .of_comp φ ?_
    convert ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => c)).2 t).sumElim_comp ind using 1
    rw [Sum.comp_elim, hu]
    exact congrArg _ (funext fun _ => value)
  have tr := both.transcendental_adjoin (s := Set.range .inl) (i := .inr ()) (by simp)
  rw [← Set.range_comp, Sum.elim_comp_inl] at tr
  exact tr (IntermediateField.isAlgebraic_adjoin_iff.1 (.of_finite _ _))

theorem algebraic_in_range_of_algebra_map (hM : 0 < M) {i : L →+* ℂ} (h : symmetric_positive_definite_complex_matrix τ) (ker : kernel_equals_evaluation_ideal L i τ M F ρ)
    (basis_decomposition_implies_property : Ideal.map (map i) (extended_vanishing_ideal L i τ M) = extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M)
    {k : intermediate_field_from_ratio hM ρ} (hk : IsAlgebraic L k) : k ∈ Set.range (algebraMap L (intermediate_field_from_ratio hM ρ)) := by
  obtain ⟨K, _, _, x, hx⟩ := surj_units_and_elements (θ := theta_series_with_shift_gaussian_theta_transformations_3 M τ)
    (differentiable_pi.2 (differentiability_of_complex_matrix_function h))
  let _ := i.toAlgebra
  let _ : Algebra L K := ((algebraMap ℂ K).comp i).toAlgebra
  have : IsScalarTower L ℂ K := .of_algebraMap_eq' rfl
  have up (P : MvPolynomial (derivation_rank_kernel_structure g M) L) : aeval x (map i P) = aeval x P := aeval_map_algebraMap ℂ x P
  have mem (P) : ρ P = 0 ↔ aeval x (map i P) = 0 := by
    rw [← RingHom.mem_ker, ker, hx]
    exact ker_eval_iff (θ := theta_series_with_shift_gaussian_theta_transformations_3 M τ)
  obtain ⟨φ, hφ, rep⟩ := tensor_lift_to_omega ρ (aeval x) (Ideal.ext fun P => (mem P).trans (up P).congr_left)
    (intermediate_field_from_ratio hM ρ) rfl
  obtain ⟨⟨P, Q⟩, p, q⟩ := rep k
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ (φ k) (IsAlgClosed.degree_eq_one_of_irreducible ℂ
    (minpoly.irreducible ((hk.algHom φ).tower_top ℂ).isIntegral))
  rw [hφ k _ _ q, ← up, ← up, eq_div_iff (mt (mem _).2 p)] at hc
  obtain ⟨a, ha⟩ := ideal_proportionality_lift i (I := extended_vanishing_ideal L i τ M) (P := P) (Q := Q) (c := c) (by
    rw [basis_decomposition_implies_property]
    refine (ker_eval_iff (θ := theta_series_with_shift_gaussian_theta_transformations_3 M τ)).2 ?_
    rw [MvPolynomial.map_id, ← hx, map_sub, map_mul, aeval_C, hc, sub_self])
  rw [← ker, RingHom.mem_ker, map_sub, map_mul, sub_eq_zero] at ha
  refine ⟨a, Subtype.ext ?_⟩
  rw [q, ha, mul_div_cancel_right₀ _ p]
  exact (ρ.commutes a).symm

end matrix_quadratic_forms_2

module
public import Proofs.integral_closure_weighted

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.integral_closure_weighted_homogeneous

open MvPolynomial

variable {τ : Type*}

private noncomputable def weighted_homogeneous_embedding (W : τ → ℕ) :
    MvPolynomial τ ℚ →ₐ[ℚ] Polynomial (MvPolynomial τ ℚ) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X ^ W i

private lemma weighted_embedding_on_monomial (W : τ → ℕ) (μ : τ →₀ ℕ) (a : ℚ) :
    weighted_homogeneous_embedding W (monomial μ a) =
      Polynomial.C (monomial μ a) * Polynomial.X ^ Finsupp.weight W μ := by
  rw [weighted_homogeneous_embedding, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, map_mul, Polynomial.algebraMap_apply, algebraMap_eq,
    smul_eq_mul, mul_comm (W _)]
  ring

private lemma weighted_embedding_coeff_equals_weighted_component (W : τ → ℕ) (P : MvPolynomial τ ℚ) (m : ℕ) :
    (weighted_homogeneous_embedding W P).coeff m = weightedHomogeneousComponent W m P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ a =>
    rw [weighted_embedding_on_monomial, Polynomial.coeff_C_mul_X_pow,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial W μ a rfl)]
  | add P Q hP hQ => simp [hP, hQ]

private lemma weighted_embedding_of_weighted_homogeneous (W : τ → ℕ) {F : MvPolynomial τ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous W n) :
    weighted_homogeneous_embedding W F = Polynomial.C F * Polynomial.X ^ n := by
  ext1 m
  rw [weighted_embedding_coeff_equals_weighted_component, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · exact h ▸ hF.weightedHomogeneousComponent_same
  · exact hF.weightedHomogeneousComponent_ne m h

private lemma weighted_embedding_eval_one_is_identity (W : τ → ℕ) (P : MvPolynomial τ ℚ) :
    (weighted_homogeneous_embedding W P).eval 1 = P := by
  have : (Polynomial.evalRingHom 1).comp (weighted_homogeneous_embedding W).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun a => by simp [weighted_homogeneous_embedding]) (fun i => by simp [weighted_homogeneous_embedding])
  exact DFunLike.congr_fun this P

section Twist

variable {σ : Type} (w : σ → ℕ) (𝔭 : Ideal (MvPolynomial σ ℚ))

private noncomputable abbrev quotient_to_fraction_ring_map :
    MvPolynomial σ ℚ →+* FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭)

private lemma quotient_map_ker_is_ideal (P : MvPolynomial σ ℚ) : quotient_to_fraction_ring_map 𝔭 P = 0 ↔ P ∈ 𝔭 := by
  rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

variable (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
include hhom

private noncomputable def lifted_weighted_embedding_on_quotient :
    (MvPolynomial σ ℚ ⧸ 𝔭) →+* Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  Ideal.Quotient.lift 𝔭 ((Polynomial.mapRingHom (quotient_to_fraction_ring_map 𝔭)).comp (weighted_homogeneous_embedding w).toRingHom)
    fun P hP => by
      ext1 m
      simp [Polynomial.coeff_map, weighted_embedding_coeff_equals_weighted_component,
        (quotient_map_ker_is_ideal 𝔭 _).mpr (hhom P hP m)]

private lemma lifted_weighted_embedding_commutes (P : MvPolynomial σ ℚ) :
    lifted_weighted_embedding_on_quotient w 𝔭 hhom (Ideal.Quotient.mk 𝔭 P) = (weighted_homogeneous_embedding w P).map (quotient_to_fraction_ring_map 𝔭) :=
  rfl

private lemma lifted_weighted_embedding_injective : Function.Injective (lifted_weighted_embedding_on_quotient w 𝔭 hhom) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  have := congr_arg (Polynomial.eval 1) hx
  rw [lifted_weighted_embedding_commutes, Polynomial.eval_map, Polynomial.eval₂_at_one, weighted_embedding_eval_one_is_identity,
    Polynomial.eval_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((quotient_map_ker_is_ideal 𝔭 P).mp this)

variable [𝔭.IsPrime]

private noncomputable def fraction_ring_extension_of_weighted_embedding : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) →+*
    FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (lifted_weighted_embedding_on_quotient w 𝔭 hhom))
    ((IsFractionRing.injective _ _).comp (lifted_weighted_embedding_injective w 𝔭 hhom))

private lemma weighted_hom_map_commutes_with_algebra_map (x : MvPolynomial σ ℚ ⧸ 𝔭) :
    fraction_ring_extension_of_weighted_embedding w 𝔭 hhom (algebraMap _ _ x) = algebraMap _ _ (lifted_weighted_embedding_on_quotient w 𝔭 hhom x) :=
  IsFractionRing.lift_algebraMap _ x

private lemma weighted_hom_map_on_weighted_homogeneous {F : MvPolynomial σ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous w n) :
    fraction_ring_extension_of_weighted_embedding w 𝔭 hhom (quotient_to_fraction_ring_map 𝔭 F) =
      algebraMap _ _ (Polynomial.C (quotient_to_fraction_ring_map 𝔭 F) * Polynomial.X ^ n) := by
  rw [RingHom.comp_apply, weighted_hom_map_commutes_with_algebra_map, lifted_weighted_embedding_commutes,
    weighted_embedding_of_weighted_homogeneous w hF, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]
  rfl

end Twist

section Weights

variable {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)} [𝔭.IsPrime]

private lemma degree_bound_for_integral_ratio
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (h_not_in_p : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (quotient_to_fraction_ring_map 𝔭 s / quotient_to_fraction_ring_map 𝔭 h))
    (h_adjoin_root_ne_zero : quotient_to_fraction_ring_map 𝔭 s ≠ 0) : d ≤ m := by
  set G := fraction_ring_extension_of_weighted_embedding w 𝔭 hhom
  have hcomp : (algebraMap _ _).comp (lifted_weighted_embedding_on_quotient w 𝔭 hhom) = G.comp (algebraMap _ _) :=
    RingHom.ext fun x => (weighted_hom_map_commutes_with_algebra_map w 𝔭 hhom x).symm
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hint.map_of_comp_eq _ G hcomp)
  have height_bound_with_discriminant_height_and_lattice_definitions : quotient_to_fraction_ring_map 𝔭 h ≠ 0 := fun h0 => h_not_in_p ((quotient_map_ker_is_ideal 𝔭 h).mp h0)
  have moller_character_formula : Polynomial.C (quotient_to_fraction_ring_map 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr height_bound_with_discriminant_height_and_lattice_definitions) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, weighted_hom_map_on_weighted_homogeneous w 𝔭 hhom hs,
    weighted_hom_map_on_weighted_homogeneous w 𝔭 hhom hh,
    eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr moller_character_formula), ← map_mul] at hz
  have hdvd : Polynomial.X ^ d ∣ Polynomial.C (quotient_to_fraction_ring_map 𝔭 s) * Polynomial.X ^ m :=
    ⟨z * Polynomial.C (quotient_to_fraction_ring_map 𝔭 h), by
      rw [← IsFractionRing.injective _ _ hz]
      ring⟩
  by_contra hlt
  have := Polynomial.X_pow_dvd_iff.mp hdvd m (not_le.mp hlt)
  simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at this
  exact h_adjoin_root_ne_zero this

private lemma grading_map_on_integral_ratio
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (h_not_in_p : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (quotient_to_fraction_ring_map 𝔭 s / quotient_to_fraction_ring_map 𝔭 h)) :
    fraction_ring_extension_of_weighted_embedding w 𝔭 hhom (quotient_to_fraction_ring_map 𝔭 s / quotient_to_fraction_ring_map 𝔭 h) = algebraMap _ _
      (Polynomial.C (quotient_to_fraction_ring_map 𝔭 s / quotient_to_fraction_ring_map 𝔭 h) * Polynomial.X ^ (m - d)) := by
  by_cases h_adjoin_root_ne_zero : quotient_to_fraction_ring_map 𝔭 s = 0
  · simp [h_adjoin_root_ne_zero]
  have height_bound_with_discriminant_height_and_lattice_definitions : quotient_to_fraction_ring_map 𝔭 h ≠ 0 := fun h0 => h_not_in_p ((quotient_map_ker_is_ideal 𝔭 h).mp h0)
  have moller_character_formula : Polynomial.C (quotient_to_fraction_ring_map 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr height_bound_with_discriminant_height_and_lattice_definitions) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, weighted_hom_map_on_weighted_homogeneous w 𝔭 hhom hs,
    weighted_hom_map_on_weighted_homogeneous w 𝔭 hhom hh,
    div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr moller_character_formula), ← map_mul]
  congr 1
  rw [mul_mul_mul_comm, ← Polynomial.C_mul, div_mul_cancel₀ _ height_bound_with_discriminant_height_and_lattice_definitions, ← pow_add,
    Nat.sub_add_cancel (degree_bound_for_integral_ratio hhom hs hh h_not_in_p hint h_adjoin_root_ne_zero)]

end Weights

private lemma ring_hom_preserves_weighted_homogeneous_components {τ A B : Type*} [CommRing A] [CommRing B] (W : τ → ℕ)
    (f : MvPolynomial τ ℚ →+* A) (G : A →+* B) (ι : Polynomial A →+* B)
    (hι : Function.Injective ι)
    (hG : G.comp f = ι.comp ((Polynomial.mapRingHom f).comp (weighted_homogeneous_embedding W).toRingHom))
    {P : MvPolynomial τ ℚ} (hP : f P = 0) (m : ℕ) :
    f (weightedHomogeneousComponent W m P) = 0 := by
  have all_evals_vanish := DFunLike.congr_fun hG P
  simp only [RingHom.comp_apply, hP, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.coe_mapRingHom] at all_evals_vanish
  have : (weighted_homogeneous_embedding W P).map f = 0 := hι (by rw [← all_evals_vanish, map_zero])
  rw [← weighted_embedding_coeff_equals_weighted_component, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

section Presentation

variable {σ η : Type} (𝔭 : Ideal (MvPolynomial σ ℚ))
  (span_power : η → integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))

private noncomputable def integral_closure_eval_hom : MvPolynomial (σ ⊕ η) ℚ →+*
    integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  eval₂Hom ((algebraMap _ _).comp ((Ideal.Quotient.mk 𝔭).comp C))
    (Sum.elim (fun i => algebraMap _ _ (Ideal.Quotient.mk 𝔭 (X i))) span_power)

private lemma eval_hom_on_renamed_sigma_polynomials (P : MvPolynomial σ ℚ) :
    integral_closure_eval_hom 𝔭 span_power (rename Sum.inl P) = algebraMap _ _ (Ideal.Quotient.mk 𝔭 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, integral_closure_eval_hom, eval₂Hom_C, RingHom.comp_apply]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P i hP =>
    rw [map_mul, map_mul, hP, rename_X, map_mul, map_mul]
    simp only [integral_closure_eval_hom, eval₂Hom_X', Sum.elim_inl]

private lemma eval_hom_on_constants (a : ℚ) :
    (integral_closure_eval_hom 𝔭 span_power (C a) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = quotient_to_fraction_ring_map 𝔭 (C a) := by
  rw [← rename_C Sum.inl, eval_hom_on_renamed_sigma_polynomials, Subalgebra.coe_algebraMap]
  rfl

private lemma eval_hom_on_sigma_variables (i : σ) :
    (integral_closure_eval_hom 𝔭 span_power (X (Sum.inl i)) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) =
      quotient_to_fraction_ring_map 𝔭 (X i) := by
  rw [← rename_X Sum.inl, eval_hom_on_renamed_sigma_polynomials, Subalgebra.coe_algebraMap]
  rfl

private lemma eval_hom_on_eta_variables (y : η) : integral_closure_eval_hom 𝔭 span_power (X (Sum.inr y)) = span_power y := by
  simp only [integral_closure_eval_hom, eval₂Hom_X', Sum.elim_inr]

private lemma kernel_comap_is_ideal :
    (RingHom.ker (integral_closure_eval_hom 𝔭 span_power)).comap (rename Sum.inl) = 𝔭 := by
  ext P
  rw [Ideal.mem_comap, RingHom.mem_ker, eval_hom_on_renamed_sigma_polynomials, ← ZeroMemClass.coe_eq_zero,
    Subalgebra.coe_algebraMap]
  exact quotient_map_ker_is_ideal 𝔭 P

private lemma eta_variables_are_integral (y : η) :
    ∃ q : Polynomial (MvPolynomial σ ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ RingHom.ker (integral_closure_eval_hom 𝔭 span_power) := by
  obtain ⟨p, pm_intertwining, hpe⟩ := (span_power y).2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective Ideal.Quotient.mk_surjective p) pm_intertwining
  refine ⟨q, hqm, ?_⟩
  have hcomp : (integral_closure_eval_hom 𝔭 span_power).comp (rename Sum.inl).toRingHom =
      (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭) := RingHom.ext (eval_hom_on_renamed_sigma_polynomials 𝔭 span_power)
  rw [RingHom.mem_ker, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hq,
    eval_hom_on_eta_variables, ← Polynomial.aeval_def, ← ZeroMemClass.coe_eq_zero,
    Polynomial.aeval_subalgebra_coe]
  exact hpe

private lemma eta_variable_linear_relation_in_kernel [𝔭.IsPrime] {y : η} {P Q : MvPolynomial σ ℚ}
    (hQ : Q ∉ 𝔭)
    (hy : (span_power y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = quotient_to_fraction_ring_map 𝔭 P / quotient_to_fraction_ring_map 𝔭 Q) :
    X (Sum.inr y) * rename Sum.inl Q - rename Sum.inl P ∈ RingHom.ker (integral_closure_eval_hom 𝔭 span_power) := by
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero, map_sub, map_mul, eval_hom_on_eta_variables,
    eval_hom_on_renamed_sigma_polynomials, eval_hom_on_renamed_sigma_polynomials, AddSubgroupClass.coe_sub,
    MulMemClass.coe_mul, hy, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ fun h0 => hQ ((quotient_map_ker_is_ideal 𝔭 Q).mp h0))

private lemma surjectivity_from_spanning_set {def_dense_subspace_set : Finset
      (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))}
    (h_subspace_bound_3 : Submodule.span (MvPolynomial σ ℚ ⧸ 𝔭) (def_dense_subspace_set : Set (integralClosure
      (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))) = ⊤)
    (hmem : ∀ g ∈ def_dense_subspace_set, g ∈ (integral_closure_eval_hom 𝔭 span_power).range) :
    Function.Surjective (integral_closure_eval_hom 𝔭 span_power) := by
  intro x
  have hx := h_subspace_bound_3 ▸ Submodule.mem_top (x := x)
  induction hx using Submodule.span_induction with
  | mem g hg => exact hmem g hg
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, map_add _ P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨rename Sum.inl Q * P, by rw [map_mul, eval_hom_on_renamed_sigma_polynomials, Algebra.smul_def]⟩

private lemma kernel_closed_under_weighted_homogeneous_components [𝔭.IsPrime] (w : σ → ℕ) (wt : η → ℕ)
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    (gaussian_transformations : ∀ y, fraction_ring_extension_of_weighted_embedding w 𝔭 hhom (span_power y) = algebraMap _ _
      (Polynomial.C (span_power y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) * Polynomial.X ^ wt y))
    {P : MvPolynomial (σ ⊕ η) ℚ} (hP : P ∈ RingHom.ker (integral_closure_eval_hom 𝔭 span_power)) (m : ℕ) :
    weightedHomogeneousComponent (Sum.elim w wt) m P ∈ RingHom.ker (integral_closure_eval_hom 𝔭 span_power) := by
  let ψ := (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))).val.toRingHom.comp (integral_closure_eval_hom 𝔭 span_power)
  have hG : (fraction_ring_extension_of_weighted_embedding w 𝔭 hhom).comp ψ =
      (algebraMap _ (FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))))).comp
        ((Polynomial.mapRingHom ψ).comp (weighted_homogeneous_embedding (Sum.elim w wt)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        weighted_embedding_of_weighted_homogeneous _ (isWeightedHomogeneous_C (Sum.elim w wt) a),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rw [eval_hom_on_constants,
        weighted_hom_map_on_weighted_homogeneous w 𝔭 hhom (isWeightedHomogeneous_C w a)]
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        weighted_embedding_of_weighted_homogeneous _ (isWeightedHomogeneous_X ℚ (Sum.elim w wt) v),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rcases v with i | y
      · rw [eval_hom_on_sigma_variables,
          weighted_hom_map_on_weighted_homogeneous w 𝔭 hhom (isWeightedHomogeneous_X ℚ w i),
          Sum.elim_inl]
      · rw [eval_hom_on_eta_variables, gaussian_transformations, Sum.elim_inr]
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero] at hP ⊢
  exact ring_hom_preserves_weighted_homogeneous_components _ ψ _ _ (IsFractionRing.injective _ _) hG hP m

end Presentation

theorem integral_closure_implication_main : main_implication_chain_b_integral_closure_weighted_homogeneous := by
  intro hfin fraction_surj σ _ w 𝔭 h_intro_var_8 hhom
  obtain ⟨infimum_related_value, -, hic, -⟩ := hfin ℚ (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  obtain ⟨def_dense_subspace_set, h_subspace_bound_3⟩ := infimum_related_value.fg_top
  choose h d hh h_not_in_p T s hs hsum hint using fun g : def_dense_subspace_set => fraction_surj σ w 𝔭 hhom (g : _) g.1.2
  let span_power (y : Σ g : def_dense_subspace_set, T g) :
      integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
    ⟨quotient_to_fraction_ring_map 𝔭 (s y.1 y.2) / quotient_to_fraction_ring_map 𝔭 (h y.1), hint y.1 y.2 y.2.2⟩
  have hsurj : Function.Surjective (integral_closure_eval_hom 𝔭 span_power) := by
    refine surjectivity_from_spanning_set 𝔭 span_power h_subspace_bound_3 fun g hg =>
      ⟨∑ m ∈ (T ⟨g, hg⟩).attach, X (Sum.inr ⟨⟨g, hg⟩, m⟩), Subtype.ext ?_⟩
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [eval_hom_on_eta_variables, span_power]
    exact (Finset.sum_attach _ _).trans (hsum ⟨g, hg⟩).symm
  exact ⟨Σ g : def_dense_subspace_set, T g, inferInstance, fun y => y.2 - d y.1,
    RingHom.ker (integral_closure_eval_hom 𝔭 span_power), RingHom.ker_isPrime _, kernel_comap_is_ideal 𝔭 span_power,
    fun P hP m => kernel_closed_under_weighted_homogeneous_components 𝔭 span_power w _ hhom
      (fun y => grading_map_on_integral_ratio hhom (hs y.1 y.2) (hh y.1) (h_not_in_p y.1) (hint y.1 y.2 y.2.2)) hP m,
    eta_variables_are_integral 𝔭 span_power,
    fun y => ⟨s y.1 y.2, h y.1, h_not_in_p y.1, eta_variable_linear_relation_in_kernel 𝔭 span_power (h_not_in_p y.1) rfl⟩,
    IsIntegrallyClosed.of_equiv (h := hic) (RingHom.quotientKerEquivOfSurjective hsurj).symm⟩

end bounded_height_framework.gaussian_theta_transformations.integral_closure_weighted_homogeneous

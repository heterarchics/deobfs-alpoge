module
public import Proofs.cyclotomic_quotient_ring
public import Proofs.cyclotomic_specialization
public import Proofs.radical_ideal_scalar_lift
public import Proofs.aeval_evaluation_identity
public import Proofs.cyclotomic_quotient_zeta
public import Proofs.wronskian_nonempty_derivations
public import Proofs.etale_away_localization
public import Proofs.kaehler_differential_etale
public import Proofs.kahler_differential_etale

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ}

open MvPolynomial

private theorem common_scaling_weighted_homogeneous_lift (P : structure_weighted_generators g M) {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : ι → mv_polynomial_over_mv g) (F' : κ → mv_polynomial_over_mv g) (d d' : ℕ)
    (hF : ∀ i, F i ∈ generated_subalgebra_closure g M ∧ is_polynomial_of_degree d (F i))
    (hF' : ∀ j, F' j ∈ generated_subalgebra_closure g M ∧ is_polynomial_of_degree d' (F' j)) :
    ∃ c : ℕ, 0 < c ∧ ∃ W : ι → MvPolynomial P.witt_polynomial_data_index_type ℤ, (∀ i, (W i).IsWeightedHomogeneous P.action_2 d) ∧
      (∀ i, aeval P.eval_map_cyclotomic_quotient_ring_construction (W i) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (F i)) ∧
      ∃ D : κ → MvPolynomial P.witt_polynomial_data_index_type ℤ, (∀ j, (D j).IsWeightedHomogeneous P.action_2 d') ∧
        ∀ j, aeval P.eval_map_cyclotomic_quotient_ring_construction (D j) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (F' j) := by
  classical
  choose n G hn hG e using fun i => P.exists_weighted_homogeneous_polynomial_multiple (hF i).1 (hF i).2
  choose n' G' hn' hG' e' using fun j => P.exists_weighted_homogeneous_polynomial_multiple (hF' j).1 (hF' j).2
  have hdvd : ∀ i, n i ∣ (∏ i, n i) * ∏ j, n' j := fun i =>
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have h_extra_59 : ∀ j, n' j ∣ (∏ i, n i) * ∏ j, n' j := fun j =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  refine ⟨(∏ i, n i) * ∏ j, n' j,
    Nat.mul_pos (Finset.prod_pos fun i _ => hn i) (Finset.prod_pos fun j _ => hn' j),
    fun i => C ((((∏ i, n i) * ∏ j, n' j) / n i : ℕ) : ℤ) * G i, fun i => (hG i).C_mul _, fun i => ?_,
    fun j => C ((((∏ i, n i) * ∏ j, n' j) / n' j : ℕ) : ℤ) * G' j, fun j => (hG' j).C_mul _, fun j => ?_⟩
  · rw [map_mul, aeval_C, e i, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (hdvd i)]
  · rw [map_mul, aeval_C, e' j, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (h_extra_59 j)]

private theorem nonvanishing_polynomial_cover (P : structure_weighted_generators g M) (n₂ : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → parity_preserving_map σ) (h₂ : weighted_sum_element_gaussian_theta_transformations M n₂ ≠ 0)
    (σ₀ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) (h_convolution : parity_preserving_map σ₀)
    (h₀ : (product_over_parity_maps M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.witt_polynomial_data_index_type ℤ), (∀ k, (ch k).IsWeightedHomogeneous P.action_2 (4 ^ g)) ∧
      (∀ k, ∃ n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ, (∀ σ, n σ ≠ 0 → parity_preserving_map σ) ∧
        aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n)) ∧
      (∀ k, aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) ≠ 0) ∧
      (∀ σ, parity_preserving_map σ → (product_over_parity_maps M σ).1 ≠ 0 → ∃ k,
        aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ).1) ∧
      ∃ k₁ k₂, aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k₁) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ₀).1 ∧
        aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k₂) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n₂) := by
  classical
  let option_derivation : Option {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M //
      parity_preserving_map σ ∧ (product_over_parity_maps M σ).1 ≠ 0} → (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have h_parity_preserving_2 : ∀ o σ, option_derivation o σ ≠ 0 → parity_preserving_map σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [option_derivation, hs] at h
  have hte : ∀ σ', weighted_sum_element_gaussian_theta_transformations M (option_derivation (some σ')) = (product_over_parity_maps M σ'.1).1 := by
    intro σ'
    simp [option_derivation, weighted_sum_element_gaussian_theta_transformations]
  have hnz : ∀ o, weighted_sum_element_gaussian_theta_transformations M (option_derivation o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M //
    parity_preserving_map σ ∧ (product_over_parity_maps M σ).1 ≠ 0})
  refine ⟨_, fun k => polynomial_from_integer_function (option_derivation (e.symm k)), fun k => P.polynomial_weighted_homogeneous _,
    fun k => ⟨_, h_parity_preserving_2 _, P.aeval_polynomial_sum _⟩, fun k => ?_, fun σ hσ h_sigma_exists_2 => ⟨e (some ⟨σ, hσ, h_sigma_exists_2⟩), ?_⟩,
    e (some ⟨σ₀, h_convolution, h₀⟩), e none, ?_, ?_⟩
  · rw [P.aeval_polynomial_sum]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_polynomial_sum, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_polynomial_sum, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_polynomial_sum]
    rfl

private theorem ring_hom_preserves_constants {σ S : Type*} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ) :
    f (C n) = f' (C n) :=
  RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n

private theorem constant_multiple_in_ideal {σ : Type*} {J : Ideal (MvPolynomial σ ℤ)} {a N : ℤ} (h : a ∣ N)
    {y : MvPolynomial σ ℤ} (hy : C a * y ∈ J) : C N * y ∈ J := by
  obtain ⟨q, rfl⟩ := h
  rw [C_mul, mul_comm (C a), mul_assoc]
  exact J.mul_mem_left _ hy

private theorem radical_quotient_lift {σ ι : Type*} (I : Ideal (MvPolynomial σ ℤ)) (v : ι → MvPolynomial σ ℤ)
    {x : MvPolynomial σ ℤ} (hx : x ∈ (I ⊔ Ideal.span (Set.range v)).radical) :
    Ideal.Quotient.mk I x ∈ (Ideal.span (Set.range fun i => Ideal.Quotient.mk I (v i))).radical := by
  have h := Ideal.map_radical_le (f := Ideal.Quotient.mk I) (Ideal.mem_map_of_mem _ hx)
  rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp] at h

private theorem localization_away_radical_is_unit {R ι : Type*} [CommRing R] (v : ι → R) {t : R}
    (ht : t ∈ (Ideal.span (Set.range v)).radical) :
    Ideal.span (Set.range fun i => algebraMap R (Localization.Away t) (v i)) = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  have h := Ideal.mem_map_of_mem (algebraMap R (Localization.Away t)) hn
  rw [Ideal.map_span, ← Set.range_comp] at h
  refine Ideal.eq_top_of_isUnit_mem _ h ?_
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit t).pow n

private theorem nonvanishing_from_radical {R ι : Type*} [CommRing R] (φ : R →+* ℂ) (v : ι → R) {x : R}
    (hx : x ∈ (Ideal.span (Set.range v)).radical) (hφ : φ x ≠ 0) : ∃ i, φ (v i) ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range v) ≤ RingHom.ker φ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hφ ((RingHom.ker_isPrime φ).radical_le_iff.2 hle hx)

private theorem etale_base_change_simultaneous_vanishing_lift {R ι : Type} [CommRing R] (t u : R) (x : ι → R)
    (h : (aeval fun i => algebraMap R (Localization.Away u) (x i) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away u).toRingHom.Etale) :
    (aeval fun i => algebraMap (Localization.Away t)
        (Localization.Away (algebraMap R (Localization.Away t) u))
        (algebraMap R (Localization.Away t) (x i)) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away (algebraMap R (Localization.Away t) u)).toRingHom.Etale := by
  have h' := derivation_lift_etale_smooth.etale_aeval_away_localization_transfer (A := ℤ) x (fun _ : Unit => u) (u * t)
    (Ideal.le_radical (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), rfl⟩))) fun _ => h
  have : IsLocalization.Away (u * t) (Localization.Away (algebraMap R (Localization.Away t) u)) :=
    IsLocalization.Away.mul (S := Localization.Away t) _ t u
  let e := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t))
    (Localization.Away (algebraMap R (Localization.Away t) u))
  have he : (e.toAlgHom.toRingHom).Etale := RingHom.Etale.of_bijective e.bijective
  have h'' := RingHom.Etale.stableUnderComposition _ _ h' he
  convert h'' using 1
  refine MvPolynomial.ringHom_ext (fun n => ring_hom_preserves_constants _ _ n) (fun i => ?_)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, aeval_X]
  rw [← IsScalarTower.algebraMap_apply]
  exact (e.commutes (x i)).symm

private theorem smoothness_transfer_simultaneous_vanishing_lift (P : structure_weighted_generators g M) {c : ℕ}
    (W : Frame g M → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hW : ∀ f, aeval P.eval_map_cyclotomic_quotient_ring_construction (W f) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f))
    {Ψ : Type} (U : Ψ → P.scaled_difference) (fr : Ψ → Frame g M)
    (hU : ∀ l, (aeval fun i : extended_domain_as_option g => algebraMap P.scaled_difference (Localization.Away (U l))
      (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X (Sum.inl (fr l i)))) :
        MvPolynomial (extended_domain_as_option g) ℤ →ₐ[ℤ] Localization.Away (U l)).toRingHom.Etale)
    {tower_fixed_subgroup : MvPolynomial P.witt_polynomial_data_index_type ℤ} (h_aeval_ne_zero : tower_fixed_subgroup ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms)
    (ht : Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup ∈ (Ideal.span (Set.range U)).radical)
    [Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup))]
    (f : Frame g M) (hf : W f ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) {unipotent_radical_subgroup : MvPolynomial P.witt_polynomial_data_index_type ℤ} (h_unipotent_radical_subgroup : unipotent_radical_subgroup ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms)
    (hfu : (aeval fun i : extended_domain_as_option g => algebraMap P.scaled_difference (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms unipotent_radical_subgroup))
      (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X (Sum.inl (f i)))) :
        MvPolynomial (extended_domain_as_option g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms unipotent_radical_subgroup)).toRingHom.Etale) :
    Nonempty (descent_data_frobenius_lifting.kaehler_derivation_splitting ℤ
      (fun s => algebraMap P.scaled_difference (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup))
        (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X (Sum.inl (f s)))))
      (algebraMap P.scaled_difference (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (W f)))) := by
  classical
  have bilinear_form_sub_left : Algebra.FormallySmooth ℤ (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) := inferInstance
  let ι : P.scaled_difference →+* fraction_ring_of_integral_domain g := Ideal.Quotient.lift P.homogeneous_vanishing_ideal_matrix_quadratic_forms (aeval P.eval_map_cyclotomic_quotient_ring_construction).toRingHom fun a ha => ha
  have hι : ∀ G, ι (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G) = aeval P.eval_map_cyclotomic_quotient_ring_construction G := fun G => rfl
  have h_injective_8 : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have kernel_nonzero : ∀ G, G ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms → aeval P.eval_map_cyclotomic_quotient_ring_construction G ≠ 0 := fun G hG h => hG ((P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction G).2 h)
  have htu : IsUnit (ι (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) := (kernel_nonzero tower_fixed_subgroup h_aeval_ne_zero).isUnit
  let : Algebra (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) (fraction_ring_of_integral_domain g) :=
    (IsLocalization.Away.lift (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup) htu).toAlgebra
  have : @IsScalarTower ℤ (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) (fraction_ring_of_integral_domain g) Algebra.toSMul
      Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have hlift : ∀ r, algebraMap (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) (fraction_ring_of_integral_domain g)
      (algebraMap P.scaled_difference (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) r) = ι r :=
    fun r => IsLocalization.lift_eq _ r
  have hinj : Function.Injective
      (algebraMap (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) (fraction_ring_of_integral_domain g)) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) b
    have h1 := congrArg (algebraMap (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) (fraction_ring_of_integral_domain g))
      (IsLocalization.mk'_spec (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) r s)
    rw [map_mul, hb, zero_mul, hlift] at h1
    rw [h_injective_8 (h1.symm.trans (map_zero ι).symm)]
    exact IsLocalization.mk'_zero _
  let d : extended_domain_as_option g → @Derivation ℤ (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) (fraction_ring_of_integral_domain g) _ _ _ _
      Algebra.toModule Algebra.toModule :=
    fun a => ((scaled_partial_derivative_gaussian_theta_transformations a).restrictScalars ℤ).compAlgebraMap
      (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup))
  have hd : ∀ a r, d a (algebraMap P.scaled_difference (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) r) =
      scaled_partial_derivative_gaussian_theta_transformations a (ι r) := fun a r => by
    rw [← hlift r]
    rfl
  have det_bound_divisibility : ∀ f' : Frame g M, (Matrix.of fun a j => d a
      (algebraMap P.scaled_difference (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup))
        (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X (Sum.inl (f' j)))))).det =
      algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f') := by
    intro f'
    rw [show frame_polynomial_gaussian_theta_transformations M f' = residue_integral_transform fun s => scaled_matrix_function M (f' s) from rfl, ← derivation_matrix_determinant_identity_gaussian_theta_transformations]
    congr 1
    ext a j
    rw [Matrix.of_apply, Matrix.of_apply, hd, hι, aeval_X]
    rfl
  have h_deformation : Submodule.span (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup))
      (Set.range fun a => KaehlerDifferential.D ℤ (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup))
        (algebraMap P.scaled_difference (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup))
          (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X (Sum.inl a))))) = ⊤ := by
    have h := derivation_lift_etale_smooth.kaehler_differential_span_is_top (A := ℤ)
      (B := Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup) U ht
      (fun l i => Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X (Sum.inl (fr l i)))) hU
    rw [eq_top_iff, ← h]
    exact Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨fr p.1 p.2, rfl⟩)
  have algebra_map_eq_3 : algebraMap P.scaled_difference (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup))
      (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms unipotent_radical_subgroup) ≠ 0 := fun h => kernel_nonzero unipotent_radical_subgroup h_unipotent_radical_subgroup (by rw [← hι, ← hlift, h, map_zero])
  have hframe : algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f) ≠ 0 := fun h =>
    kernel_nonzero _ hf (by rw [hW, h, mul_zero])
  refine bounded_height_framework.ring_localization_derivation.wronskian_nonempty_under_derivations hinj _
    (fun f' => algebraMap P.scaled_difference (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms tower_fixed_subgroup)) (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (W f'))) d (c : fraction_ring_of_integral_domain g) (fun f' => ?_) h_deformation
    (fun ω hω => @derivation_lift_etale_smooth.kaehler_differential_vanishing_etale ℤ _ (fraction_ring_of_integral_domain g) (extended_domain_as_option g) _ _ _ _ _ _ _ _
      bilinear_form_sub_left _ _ hinj _ _ algebra_map_eq_3 (etale_base_change_simultaneous_vanishing_lift _ _ _ hfu) d
      (by have h := det_bound_divisibility f; rw [← h] at hframe; exact hframe) ω hω) f
  rw [hlift, hι, hW, det_bound_divisibility]

private theorem cyclotomic_root_evaluation (hM : 0 < M) :
    Polynomial.aeval (root_of_unity_exponential M) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 := by
  have hn : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hn
  have hl : root_of_unity_exponential M = Complex.exp (2 * Real.pi * Complex.I / ((8 * M ^ 2 : ℕ) : ℂ)) := by
    rw [root_of_unity_exponential, Nat.cast_mul, Nat.cast_pow]
    norm_num
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, hl]
  exact h.isRoot_cyclotomic (by positivity)

theorem structure_weighted_generators.exists_specialization_at_prime_ideal (algebra_map_injective : admissible_family_coefficient_space.smul_regular_spreading) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : finite_generation_property_gaussian_theta_transformations g M) (pred_trace : transcendence_degree_bound_gaussian_theta_transformations_4 g M) (log_height_rational_bound : linear_independence_preservation_gaussian_theta_transformations_3 g M)
    (delta_bound_hypothesis : ideal_radical_nonvanishing g M) (P : structure_weighted_generators g M)
    (σ₀ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) (n₂ : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ)
    (h_convolution : parity_preserving_map σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → parity_preserving_map σ)
    (h₀ : (product_over_parity_maps M σ₀).1 ≠ 0) (h₂ : weighted_sum_element_gaussian_theta_transformations M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : fraction_ring_of_integral_domain g) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ₀).1 →
      (x₂ : fraction_ring_of_integral_domain g) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    ∃ T : ConeData g M, T.cyclotomic_specialization_structure := by
  classical
  obtain ⟨c, hc, W, h_scaled_weight, hW, D, h_derivative_extension, hD⟩ := common_scaling_weighted_homogeneous_lift P (fun f : Frame g M => frame_polynomial_gaussian_theta_transformations M f)
    (fun E : Fin g → derivation_rank_kernel_structure g M => frame_determinant_element M E) (dimension_formula_g g) (g + 2)
    (fun f => ⟨frame_product_in_lattice M f, frame_element_has_degree_bound M f⟩)
    (fun E => ⟨multi_eisenstein_in_lattice M E, degree_of_relation_element M E⟩)
  obtain ⟨r, ch, obtain_cover_2, hch, h_cover_prop_2, h_nonvanishing_cover, k₁, k₂, hk₁, hk₂⟩ := nonvanishing_polynomial_cover P n₂ hn₂ h₂ σ₀ h_convolution h₀
  obtain ⟨a, m, adjoin_subalgebra, eqn, Δ, ha, h_separation_5, h_is_homogeneous_3, h_det_formula, h_deformation, eventually_near_zero, teichmuller_eqn, het⟩ :=
    P.proper_morphism_finite_affine_cover hfin pred_trace delta_bound_hypothesis hc W h_scaled_weight hW D h_derivative_extension hD ch obtain_cover_2 hch
  obtain ⟨N₁, hN₁, h_radical_prop⟩ := P.uniform_integer_multiplication_in_radical delta_bound_hypothesis hc W hW D hD ch hch
  have kernel_nonzero : ∀ G, G ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ↔ aeval P.eval_map_cyclotomic_quotient_ring_construction G ≠ 0 := fun G => (P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction G).not
  have alg_map_injective_3 : Function.Injective (algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g)) := IsFractionRing.injective _ _
  have hch₁ : ch k₁ ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := (kernel_nonzero _).2 (by rw [hk₁]; exact (map_ne_zero_iff _ alg_map_injective_3).2 h₀)
  have h_ideal_membership : ∀ f : MvPolynomial P.witt_polynomial_data_index_type ℤ, ch k₂ * f ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span {ch k₁} →
      ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span {ch k₁} := by
    intro f hf
    obtain ⟨a', ha', b, hb, hab⟩ := Submodule.mem_sup.1 hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    have ha0 : aeval P.eval_map_cyclotomic_quotient_ring_construction a' = 0 := (P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction a').1 ha'
    let x₁ : P.ring := ⟨aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k₁), P.aeval_in_ring _⟩
    let x₂ : P.ring := ⟨aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k₂), P.aeval_in_ring _⟩
    let y : P.ring := ⟨aeval P.eval_map_cyclotomic_quotient_ring_construction f, P.aeval_in_ring _⟩
    let z : P.ring := ⟨aeval P.eval_map_cyclotomic_quotient_ring_construction q, P.aeval_in_ring _⟩
    have hxy : x₂ * y = z * x₁ := by
      apply Subtype.ext
      change aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k₂) * aeval P.eval_map_cyclotomic_quotient_ring_construction f = aeval P.eval_map_cyclotomic_quotient_ring_construction q * aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k₁)
      rw [← map_mul, ← map_mul, ← hab, map_add, ha0, zero_add]
    have hy : Ideal.Quotient.mk (Ideal.span {x₁}) y = 0 := by
      refine hreg x₁ x₂ hk₁ hk₂ ?_
      change Ideal.Quotient.mk _ x₂ * Ideal.Quotient.mk _ y = Ideal.Quotient.mk _ x₂ * 0
      rw [← map_mul, hxy, mul_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x₁)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    obtain ⟨n, hn, G, hG⟩ := P.element_is_rational_multiple_of_aeval w.2
    have hN : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      rw [Nat.cast_pow]
      exact Int.natAbs_sq n
    refine ⟨n.natAbs ^ 2, pow_pos (Int.natAbs_pos.2 hn) 2, ?_⟩
    rw [hN, show C (n ^ 2) * f = (C (n ^ 2) * f - C n * G * ch k₁) + C n * G * ch k₁ by ring]
    refine Submodule.add_mem_sup ((P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction _).2 ?_)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    have hwv : (w : fraction_ring_of_integral_domain g) * aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k₁) = aeval P.eval_map_cyclotomic_quotient_ring_construction f := congrArg Subtype.val hw
    rw [map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_C, ← hG, ← hwv]
    simp only [algebraMap_int_eq, eq_intCast]
    push_cast
    ring
  obtain ⟨Nf, nf_exists, last_component_2⟩ := P.main_approximation_refined algebra_map_injective log_height_rational_bound
    (((Finset.univ.image ch ∪ Finset.univ.image W) ∪ Finset.univ.image D).filter (· ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms))
    (fun G hG => (Finset.mem_filter.1 hG).2) (ch k₁) (ch k₂) hch₁
    (fun x₁ x₂ h₁ h₂ => hreg x₁ x₂ (h₁.trans hk₁) (h₂.trans hk₂))
    ⟨4 ^ g, 4 ^ g, by positivity, by positivity, obtain_cover_2 k₁, obtain_cover_2 k₂⟩
  obtain ⟨value, forall_symmetric_matrix⟩ : ∃ value : P.η → Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ τ, symmetric_positive_definite_imag τ →
      ∀ (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) (F : mv_polynomial_over_mv g), aeval P.eval_map_cyclotomic_quotient_ring_construction G = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) F →
        ∀ x : invertible_matrix_opens g, x.1 none = 1 → matrix_from_extended_function x.1 = τ →
          aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) G = F.1 x :=
    ⟨fun y τ => if h : symmetric_positive_definite_imag τ then (P.bounded_point_existence h).choose y else 0, fun τ hτ => by
      simpa only [hτ, ↓reduceDIte] using (P.bounded_point_existence hτ).choose_spec⟩
  set N₀ := a.natAbs * N₁ * Nf with hN₀
  have product_positive : 0 < N₀ := Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 ha) hN₁) nf_exists
  have haN : ∀ N : ℕ, N₀ ∣ N → a ∣ (N : ℤ) := fun N h =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_mul_right a.natAbs N₁).mul_right Nf).trans h))
  have h_divides : ∀ N : ℕ, N₀ ∣ N → (N₁ : ℤ) ∣ (N : ℤ) := fun N h =>
    Int.natCast_dvd_natCast.2 (((dvd_mul_left N₁ a.natAbs).mul_right Nf).trans h)
  have nf_dvd_product : Nf ∣ N₀ := dvd_mul_left _ _
  have h_divisibility_5 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun f => Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (W f))).radical := fun N hN k =>
    radical_quotient_lift _ _ (constant_multiple_in_ideal (h_divides N hN) (h_radical_prop k).1)
  have h_quotient_mem : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun E => Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (D E))).radical := fun N hN k =>
    radical_quotient_lift _ _ (constant_multiple_in_ideal (h_divides N hN) (h_radical_prop k).2)
  have quotient_cyclo_mem : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun p : Frame g M × (Fin g → derivation_rank_kernel_structure g M) =>
        Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C a * (ch k * D p.2 * W p.1)))).radical := by
    intro N hN k
    have h₁ : Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C a * ch k)}).radical := by
      refine Ideal.le_radical ?_
      obtain ⟨b, hb⟩ := haN N hN
      have range_bdd_above : C (N : ℤ) * ch k = C b * (C a * ch k) := by rw [hb, C_mul]; ring
      rw [range_bdd_above, map_mul (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms) (C b)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C a * ch k)))
    have hmem : Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C a * ch k)} *
          Ideal.span (Set.range fun f => Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (W f)) *
          Ideal.span (Set.range fun E => Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (D E))).radical := by
      rw [Ideal.radical_mul, Ideal.radical_mul]
      exact ⟨⟨h₁, h_divisibility_5 N hN k⟩, h_quotient_mem N hN k⟩
    refine Ideal.radical_mono ?_ hmem
    rw [Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    intro z hz
    obtain ⟨image_of_X_in_quotient, hxy, w, hw, rfl⟩ := Set.mem_mul.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hxy
    obtain ⟨E, rfl⟩ := hw
    obtain ⟨f, rfl⟩ := hy
    rw [Set.mem_singleton_iff.1 hx]
    refine Ideal.subset_span ⟨(f, E), ?_⟩
    simp only [map_mul]
    ring
  have hsmooth : ∀ N : ℕ, N₀ ∣ N → ∀ k,
      Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * ch k))) :=
    fun N hN k => derivation_lift_etale_smooth.smooth_of_away_localizations_cover_pointwise _ _ (quotient_cyclo_mem N hN k) fun p =>
      derivation_lift_etale_smooth.etale_implies_smooth _ (het k p.1 p.2)
  have hint : ∀ y, ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.witt_polynomial_data_index_type ℤ) ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
    intro y
    obtain ⟨q, hq, zero_character_bounded_denominator⟩ := P.integral y
    refine ⟨q, hq, (P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction _).2 ?_⟩
    have hφ : (aeval P.eval_map_cyclotomic_quotient_ring_construction : MvPolynomial P.witt_polynomial_data_index_type ℤ →ₐ[ℤ] fraction_ring_of_integral_domain g).toRingHom.comp
        (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M) :=
      MvPolynomial.ringHom_ext (fun n => ring_hom_preserves_constants _ _ n)
        (fun a => by simp [structure_weighted_generators.eval_map_cyclotomic_quotient_ring_construction])
    have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom
      (aeval P.eval_map_cyclotomic_quotient_ring_construction : MvPolynomial P.witt_polynomial_data_index_type ℤ →ₐ[ℤ] fraction_ring_of_integral_domain g).toRingHom (X (Sum.inr y))
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.trans zero_character_bounded_denominator
  refine ⟨{
      cone :=
        { θ := derivation_rank_kernel_structure g M, η := P.η, Φ := Frame g M, A := Fin m, wt := P.wt, «I» := P.homogeneous_vanishing_ideal_matrix_quadratic_forms,
          cohomology_at_zero := fun G hG n => P.weighted_component_preserves_ideal hG n, integral := hint,
          k₁ := dimension_formula_g g, W := W, is_weighted_homogeneous_2 := h_scaled_weight,
          bound := fun α => (Finset.univ.image fun i => (Sum.inl ((adjoin_subalgebra α).2.1 i) : P.witt_polynomial_data_index_type))ᶜ,
          eqn := eqn, in_ring := h_separation_5, Δ := Δ, weighted_homogeneous := h_is_homogeneous_3, det_divides_delta := h_det_formula, span := h_deformation }
      theta_equiv := Equiv.refl _, phi_equiv_frame := Equiv.refl _, value := value, c := c, quadratic_constant_positive := hc, k₁_eq := rfl,
      existence_of_subalgebra_and_chart_height_bound_conjectures_3 := ?_, ρ := (aeval P.eval_map_cyclotomic_quotient_ring_construction : MvPolynomial P.witt_polynomial_data_index_type ℤ →ₐ[ℤ] fraction_ring_of_integral_domain g).toRingHom,
      ker_eq_i := rfl, rho_inl_eq_theta := fun a => aeval_X _ _, cone_image_eq := hW, D := D, is_weighted_homogeneous := h_derivative_extension, h_rho_eq_scaled_det := hD,
      root := X (Sum.inr P.root), action_homogeneous := ?_, rho_root_eq := (aeval_X _ _).trans P.root_of_unity_bounded_cover,
      r := r, ch := ch, weighted_homog := obtain_cover_2, height_function := ?_,
      h_not_in_cone := fun k => (kernel_nonzero _).2 (h_cover_prop_2 k),
      subalgebra_membership := fun F hF => P.ring_element_is_polynomial_eval hF, minimal_prime_element_annihilator_cramer_derivation_jacobian := ?_,
      h_poly_bound_2 := fun G d hG => P.homogeneous_eval_divisibility hG,
      N₀ := N₀, cone_pos := product_positive, smooth := hsmooth,
      witness_proportional_under_constraints := fun N hN k => localization_away_radical_is_unit _ (h_divisibility_5 N hN k),
      transcendence_basis_spans_kaehler := fun N hN k => localization_away_radical_is_unit _ (h_quotient_mem N hN k), comm_ring_polynomial_derivative_structure := ?_,
      Φ := Polynomial.cyclotomic (8 * M ^ 2) ℤ, monic_2 := Polynomial.cyclotomic.monic _ _,
      aeval_root_in_cone := ?_, map_separable := fun p hp h_prime_contains => (last_component_2 p hp fun h => h_prime_contains (h.trans nf_dvd_product)).1,
      k₁ := k₁, k₂ := k₂, fibre := ?_, cone_div_cond := ?_, orthogonal_complement_in_submodule_mem_iff := ?_ },
    ⟨rfl, fun σ hσ h_sigma_exists_2 => h_nonvanishing_cover σ hσ fun h => h_sigma_exists_2 (Subtype.ext h), h_ideal_membership⟩⟩
  · intro τ hτ
    obtain ⟨x₀, h_inv_matrix, term_ykskus⟩ := extend_invertible_matrix hτ 1
    have boolean_component_weight : ∀ (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) (F : mv_polynomial_over_mv g),
        aeval P.eval_map_cyclotomic_quotient_ring_construction G = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) F →
        aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) G = bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.branch_scalar x₀ F :=
      fun G F h => forall_symmetric_matrix τ hτ G F h x₀ term_ykskus h_inv_matrix
    have left_kernel_of_one_minus_eps : ∀ f, bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.branch_scalar x₀ (frame_polynomial_gaussian_theta_transformations M f) = extended_frame_determinant M τ f := fun f => by
      change (frame_polynomial_gaussian_theta_transformations M f).1 x₀ = _
      rw [eval_of_frame_construction, term_ykskus, h_inv_matrix, one_pow, one_mul]
    have hT : ∀ σ, bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.branch_scalar x₀ (product_over_parity_maps M σ).1 = product_theta_series_over_sigma M τ σ := by
      intro σ
      rw [product_over_parity_maps, SubmonoidClass.coe_finsetProd, map_prod, product_theta_series_over_sigma]
      refine Finset.prod_congr rfl fun s _ => ?_
      change (scaled_matrix_function M (σ s)).1 x₀ = _
      rw [eval_of_single_coefficient, term_ykskus, h_inv_matrix, one_mul]
    have aeval_sum_elim_eq_2 : ∀ f, aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) (W f) =
        c * extended_frame_determinant M τ f := fun f => by
      rw [boolean_component_weight (W f) ((c : mv_polynomial_over_mv g) * frame_polynomial_gaussian_theta_transformations M f) (by rw [map_mul, map_natCast]; exact hW f), map_mul,
        map_natCast, left_kernel_of_one_minus_eps]
    have h_etale_chart : ∀ E, aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) (D E) =
        c * bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.branch_scalar x₀ (frame_determinant_element M E) := fun E => by
      rw [boolean_component_weight (D E) ((c : mv_polynomial_over_mv g) * frame_determinant_element M E) (by rw [map_mul, map_natCast]; exact hD E), map_mul,
        map_natCast]
    have hI : ∀ G ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) G = 0 := fun G hG =>
      (boolean_component_weight G 0 (by rw [map_zero]; exact (P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction G).1 hG)).trans (map_zero _)
    obtain ⟨σ, hσ, hστ⟩ := delta_bound_hypothesis.2 τ hτ
    let φ : generated_subalgebra_closure g M →+* ℂ :=
      (bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.branch_scalar x₀).toRingHom.comp (generated_subalgebra_closure g M).val.toRingHom
    have h_phi_nonzero_2 : φ (product_over_parity_maps M σ) ≠ 0 := by
      change bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.branch_scalar x₀ (product_over_parity_maps M σ).1 ≠ 0
      rw [hT]
      exact hστ
    obtain ⟨f, hf⟩ := nonvanishing_from_radical φ _ (delta_bound_hypothesis.1 σ hσ).1 h_phi_nonzero_2
    obtain ⟨E, hE⟩ := nonvanishing_from_radical φ _ (delta_bound_hypothesis.1 σ hσ).2 h_phi_nonzero_2
    change bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.branch_scalar x₀ (frame_polynomial_gaussian_theta_transformations M f) ≠ 0 at hf
    change bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.branch_scalar x₀ (frame_determinant_element M E) ≠ 0 at hE
    rw [left_kernel_of_one_minus_eps] at hf
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    change (∀ G ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) G = 0) ∧
      (∃ α, aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) (Δ α) ≠ 0) ∧
      (∃ f, aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) (W f) ≠ 0) ∧
      ∀ f, aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) (W f) = c * extended_frame_determinant M τ f
    refine ⟨hI, ?_, ⟨f, by rw [aeval_sum_elim_eq_2]; exact mul_ne_zero hc' hf⟩, aeval_sum_elim_eq_2⟩
    obtain ⟨h_main_hypothesis_4, h_card_bound_15⟩ := h_nonvanishing_cover σ hσ fun h => hστ (by rw [← hT, h, map_zero])
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    let ψ : MvPolynomial P.witt_polynomial_data_index_type ℤ →+* ℂ :=
      (aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) : MvPolynomial P.witt_polynomial_data_index_type ℤ →ₐ[ℤ] ℂ).toRingHom
    have hle : P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker ψ :=
      sup_le (fun G hG => hI G hG) (Ideal.span_le.2 (by rintro _ ⟨α, rfl⟩; exact cubic_diophantine_bound_for_helper_fn α))
    have h0 := (RingHom.ker_isPrime ψ).radical_le_iff.2 hle (teichmuller_eqn h_main_hypothesis_4 f E)
    rw [RingHom.mem_ker] at h0
    change aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) (C a * (ch h_main_hypothesis_4 * D E * W f)) = 0 at h0
    rw [map_mul, map_mul, map_mul, aeval_C, boolean_component_weight _ _ h_card_bound_15, hT, h_etale_chart, aeval_sum_elim_eq_2] at h0
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hστ (mul_ne_zero hc' hE)) (mul_ne_zero hc' hf)) h0
    simpa using ha
  · rw [← P.wt_root_zero]
    exact isWeightedHomogeneous_X ℤ _ (Sum.inr P.root : P.witt_polynomial_data_index_type)
  · intro k
    obtain ⟨n, hn, e⟩ := hch k
    refine ⟨n, hn, e.trans ?_⟩
    simp only [weighted_sum_element_gaussian_theta_transformations, map_sum, map_mul, map_intCast]
  · intro G k
    obtain ⟨n, hn, e⟩ := hch k
    obtain ⟨hx, hxi⟩ := P.aeval_in_set_and_integral G
    obtain ⟨m', hm'⟩ := integral_element_cleared_by_general_denominator hfin pred_trace delta_bound_hypothesis hn hx hxi
    obtain ⟨F, hF, factorization_eq_2⟩ := Subalgebra.mem_map.1 hm'
    refine ⟨m', F, hF, ?_⟩
    change aeval P.eval_map_cyclotomic_quotient_ring_construction G * aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) ^ m' = _
    rw [e, ← factorization_eq_2]
    rfl
  · intro N hN k f hf
    change W f ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms at hf
    by_cases ht : C (N : ℤ) * ch k ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms
    · have h0 : (0 : P.scaled_difference) ∈ Submonoid.powers (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * ch k)) :=
        (Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, Ideal.Quotient.eq_zero_iff_mem.2 ht]⟩
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * ch k))) :=
        IsLocalization.subsingleton h0
      exact ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine Classical.choice ?_
      have h_ne_zero_12 : aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) ≠ 0 := fun h =>
        ht ((P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction _).2 (by rw [map_mul, h, mul_zero]))
      obtain ⟨E, hE⟩ : ∃ E, D E ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
        by_contra cubic_diophantine_bound_for_helper_fn
        push Not at cubic_diophantine_bound_for_helper_fn
        obtain ⟨n, hn⟩ := h_quotient_mem N hN k
        have span_quotient_mk_eq_bot : Ideal.span (Set.range fun E => Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (D E)) = ⊥ :=
          Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (cubic_diophantine_bound_for_helper_fn E))
        rw [span_quotient_mk_eq_bot, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction, map_pow] at hn
        exact ht ((P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction _).2 (pow_eq_zero_iff'.1 hn).1)
      have h_unipotent_radical_subgroup : C a * (ch k * D E * W f) ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
        rw [kernel_nonzero, map_mul, map_mul, map_mul, aeval_C]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero h_ne_zero_12 ((kernel_nonzero _).1 hE)) ((kernel_nonzero _).1 hf))
        rw [algebraMap_int_eq, eq_intCast]
        have : CharZero (fraction_ring_of_integral_domain g) := charZero_of_injective_algebraMap (algebraMap ℚ (fraction_ring_of_integral_domain g)).injective
        exact_mod_cast ha
      have := hsmooth N hN k
      exact smoothness_transfer_simultaneous_vanishing_lift P W hW
        (fun p : Frame g M × (Fin g → derivation_rank_kernel_structure g M) => Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C a * (ch k * D p.2 * W p.1)))
        Prod.fst (fun p => het k p.1 p.2) ht (quotient_cyclo_mem N hN k) f hf h_unipotent_radical_subgroup (het k f E)
  · change Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.witt_polynomial_data_index_type ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      P.homogeneous_vanishing_ideal_matrix_quadratic_forms
    rw [P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (P.gen P.root) _ = 0
    rw [P.root_of_unity_bounded_cover, Polynomial.aeval_algebraMap_apply, cyclotomic_root_evaluation hM, map_zero]
  · intro p hp h_prime_contains ceil_t_pow _ _ ω hω
    obtain ⟨hprime, hnot, ceil_bound_2⟩ := (last_component_2 p hp fun h => h_prime_contains (h.trans nf_dvd_product)).2 ceil_t_pow ω hω
    refine ⟨hprime, fun k' hk' => hnot _ ?_, fun f hf => hnot _ ?_, fun E hE => hnot _ ?_, ceil_bound_2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem ch (Finset.mem_univ k'))), hk'⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem W (Finset.mem_univ f))), hf⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _
        (Finset.mem_image_of_mem D (Finset.mem_univ E)), hE⟩
  · intro α
    exact ⟨(adjoin_subalgebra α).1, (adjoin_subalgebra α).2.1, (adjoin_subalgebra α).2.2, (eventually_near_zero α).1, (eventually_near_zero α).2.1,
      (dvd_mul_left _ _).trans (eventually_near_zero α).2.2⟩
  · intro k f E
    obtain ⟨b, hb⟩ := haN N₀ dvd_rfl
    have h := Ideal.mul_mem_left _ (C b) (teichmuller_eqn k f E)
    convert h using 1
    rw [hb, C_mul]
    ring

theorem structure_weighted_generators.nonempty_special_type (algebra_map_injective : admissible_family_coefficient_space.smul_regular_spreading) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : finite_generation_property_gaussian_theta_transformations g M) (pred_trace : transcendence_degree_bound_gaussian_theta_transformations_4 g M) (log_height_rational_bound : linear_independence_preservation_gaussian_theta_transformations_3 g M)
    (delta_bound_hypothesis : ideal_radical_nonvanishing g M) (P : structure_weighted_generators g M)
    (σ₀ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) (n₂ : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ)
    (h_convolution : parity_preserving_map σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → parity_preserving_map σ)
    (h₀ : (product_over_parity_maps M σ₀).1 ≠ 0) (h₂ : weighted_sum_element_gaussian_theta_transformations M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : fraction_ring_of_integral_domain g) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ₀).1 →
      (x₂ : fraction_ring_of_integral_domain g) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    Nonempty (ConeData g M) :=
  let ⟨T, _⟩ := P.exists_specialization_at_prime_ideal algebra_map_injective hM h4 hfin pred_trace log_height_rational_bound delta_bound_hypothesis σ₀ n₂ h_convolution hn₂ h₀ h₂ hreg
  ⟨T⟩

end bounded_height_framework.gaussian_theta_transformations

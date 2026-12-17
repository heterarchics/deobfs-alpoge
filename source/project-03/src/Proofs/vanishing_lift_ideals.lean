module
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.radical_ideal_nonvanishing

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype

variable {g M : ℕ}

def root_specialization_ideal (P : structure_weighted_generators g M) (k : Type) [Field k] (ω : k) : Ideal (MvPolynomial P.witt_polynomial_data_index_type k) :=
  P.homogeneous_vanishing_ideal_matrix_quadratic_forms.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}

def complement_of_frame_image (P : structure_weighted_generators g M) (f : Frame g M) : Finset P.witt_polynomial_data_index_type :=
  (Finset.univ.image fun i => (Sum.inl (f i) : P.witt_polynomial_data_index_type))ᶜ

structure main_data_structure_simultaneous_vanishing_lift (P : structure_weighted_generators g M) where
  c : ℕ
  quadratic_constant_positive : 0 < c
  W : Frame g M → MvPolynomial P.witt_polynomial_data_index_type ℤ
  is_weighted_homogeneous_2 : ∀ f, (W f).IsWeightedHomogeneous P.action_2 (dimension_formula_g g)
  w_aeval_eq : ∀ f, aeval P.eval_map_cyclotomic_quotient_ring_construction (W f) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f)
  D : (Fin g → derivation_rank_kernel_structure g M) → MvPolynomial P.witt_polynomial_data_index_type ℤ
  is_weighted_homogeneous : ∀ E, (D E).IsWeightedHomogeneous P.action_2 (g + 2)
  aeval_eq_c_mul_det : ∀ E, aeval P.eval_map_cyclotomic_quotient_ring_construction (D E) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_determinant_element M E)
  r : ℕ
  ch : Fin r → MvPolynomial P.witt_polynomial_data_index_type ℤ
  weighted_homog : ∀ k, (ch k).IsWeightedHomogeneous P.action_2 (4 ^ g)
  height_function : ∀ k, ∃ n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ, (∀ σ, n σ ≠ 0 → parity_preserving_map σ) ∧
    aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n)
  h_aeval_nonzero_5 : ∀ k, aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) ≠ 0
  prod_pow_units_mem_subgroup : ∀ σ, parity_preserving_map σ → (product_over_parity_maps M σ).1 ≠ 0 → ∃ k,
    aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ).1
  k₁ : Fin r
  k₂ : Fin r
  a : ℤ
  a_ne_zero : a ≠ 0
  m : ℕ
  adjoin_subalgebra : Fin m → Fin r × Frame g M × (Fin g → derivation_rank_kernel_structure g M)
  eqn : ∀ α, complement_of_frame_image P (adjoin_subalgebra α).2.1 → MvPolynomial P.witt_polynomial_data_index_type ℤ
  Δ : Fin m → MvPolynomial P.witt_polynomial_data_index_type ℤ
  in_ring : ∀ α i, eqn α i ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms
  weighted_homogeneous : ∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.action_2 e
  det_divides_delta : ∀ α, (Matrix.of fun i j : complement_of_frame_image P (adjoin_subalgebra α).2.1 =>
    pderiv (j : P.witt_polynomial_data_index_type) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, Δ α * G ∈ Ideal.span (Set.range (eqn α))
  nonvanishing_cond : ∀ α, W (adjoin_subalgebra α).2.1 ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧ D (adjoin_subalgebra α).2.2 ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧
    C a * (ch (adjoin_subalgebra α).1 * D (adjoin_subalgebra α).2.2 * W (adjoin_subalgebra α).2.1) ∣ Δ α
  radical_membership : ∀ k f E, C a * (ch k * D E * W f) ∈ (P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range Δ)).radical
  etale : ∀ k f E, (aeval fun i : extended_domain_as_option g => algebraMap P.scaled_difference
      (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C a * (ch k * D E * W f))))
      (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X (Sum.inl (f i)))) :
    MvPolynomial (extended_domain_as_option g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C a * (ch k * D E * W f)))).toRingHom.Etale
  N₁ : ℕ
  n1_pos : 0 < N₁
  orthogonal_complement_in_submodule_mem_iff : ∀ k, C (N₁ : ℤ) * ch k ∈ (P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range W)).radical ∧
    C (N₁ : ℤ) * ch k ∈ (P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range D)).radical
  Nf : ℕ
  nf_pos : 0 < Nf
  fibre : ∀ p : ℕ, p.Prime → ¬p ∣ Nf →
    ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
    ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
      (root_specialization_ideal P k ω).IsPrime ∧
      (∀ k', ch k' ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ root_specialization_ideal P k ω) ∧
      (∀ f, W f ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms → MvPolynomial.map (Int.castRingHom k) (W f) ∉ root_specialization_ideal P k ω) ∧
      (∀ E, D E ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms → MvPolynomial.map (Int.castRingHom k) (D E) ∉ root_specialization_ideal P k ω) ∧
      RingTheory.Sequence.IsRegular (MvPolynomial P.witt_polynomial_data_index_type k ⧸ root_specialization_ideal P k ω)
        [Ideal.Quotient.mk (root_specialization_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
          Ideal.Quotient.mk (root_specialization_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))]

structure main_data_structure_simultaneous_vanishing_lift.conditions {P : structure_weighted_generators g M} (d : main_data_structure_simultaneous_vanishing_lift P) (S : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ S
  sized : bounded_sized_family S (Sum.elim (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) (algebra_map_coefficient M))
  weight : ∀ y, P.wt y ≤ S
  lattice_bounds_conjunction : d.c ≤ S ∧ d.r ≤ S ∧ (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ S ∧ d.m ≤ S ∧
    d.a.natAbs * d.N₁ * d.Nf ∣ S.factorial
  triple_from_pair : (∀ f, main_estimates_and_descent S (d.W f)) ∧ (∀ E, main_estimates_and_descent S (d.D E)) ∧ (∀ k, main_estimates_and_descent S (d.ch k)) ∧
    main_estimates_and_descent S (X (Sum.inr P.root) : MvPolynomial P.witt_polynomial_data_index_type ℤ)
  mk_coordinate_ring_data : ∃ f : Fin S → MvPolynomial P.witt_polynomial_data_index_type ℤ,
    (∀ j, f j ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧ main_estimates_and_descent S (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.action_2 e) ∧
    (∀ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, ∃ a : ℕ, S.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℤ), q.Monic ∧ bounded_univariate_poly_of_mv S q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.witt_polynomial_data_index_type ℤ) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, d.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial P.witt_polynomial_data_index_type ℤ),
      (∃ a, n ∣ S.factorial ^ a) ∧ d.Δ α = n • Δ ∧ main_estimates_and_descent S Δ ∧
      (Matrix.of fun i j : complement_of_frame_image P (d.adjoin_subalgebra α).2.1 => pderiv (j : P.witt_polynomial_data_index_type) (d.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (d.eqn α))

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

theorem main_data_structure_simultaneous_vanishing_lift.bounded_data_implies_existence {P : structure_weighted_generators g M} (d : main_data_structure_simultaneous_vanishing_lift P) {S : ℕ} (hd : d.conditions S)
    (cone_satisfaction_2 : valid_params_simultaneous_vanishing_lift g M) : ∃ T : ConeData g M, cone_structure_simultaneous_vanishing_lift T S := by
  classical
  obtain ⟨-, hM, -, hfin, pred_trace, -, -, delta_bound_hypothesis, -⟩ := cone_satisfaction_2
  have kernel_nonzero : ∀ G, G ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ↔ aeval P.eval_map_cyclotomic_quotient_ring_construction G ≠ 0 := fun G => (P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction G).not
  obtain ⟨value, forall_symmetric_matrix⟩ : ∃ value : P.η → Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ τ, symmetric_positive_definite_imag τ →
      ∀ (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) (F : mv_polynomial_over_mv g), aeval P.eval_map_cyclotomic_quotient_ring_construction G = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) F →
        ∀ x : invertible_matrix_opens g, x.1 none = 1 → matrix_from_extended_function x.1 = τ →
          aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) G = F.1 x :=
    ⟨fun y τ => if h : symmetric_positive_definite_imag τ then (P.bounded_point_existence h).choose y else 0, fun τ hτ => by
      simpa only [hτ, ↓reduceDIte] using (P.bounded_point_existence hτ).choose_spec⟩
  have product_positive : 0 < d.a.natAbs * d.N₁ * d.Nf :=
    Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 d.a_ne_zero) d.n1_pos) d.nf_pos
  have haN : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → d.a ∣ (N : ℤ) := fun N h =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_mul_right d.a.natAbs d.N₁).mul_right d.Nf).trans h))
  have h_divides : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → (d.N₁ : ℤ) ∣ (N : ℤ) := fun N h =>
    Int.natCast_dvd_natCast.2 (((dvd_mul_left d.N₁ d.a.natAbs).mul_right d.Nf).trans h)
  have nf_dvd_product : d.Nf ∣ d.a.natAbs * d.N₁ * d.Nf := dvd_mul_left _ _
  have h_divisibility_5 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun f => Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (d.W f))).radical := fun N hN k =>
    radical_quotient_lift _ _ (constant_multiple_in_ideal (h_divides N hN) (d.orthogonal_complement_in_submodule_mem_iff k).1)
  have h_quotient_mem : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun E => Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (d.D E))).radical := fun N hN k =>
    radical_quotient_lift _ _ (constant_multiple_in_ideal (h_divides N hN) (d.orthogonal_complement_in_submodule_mem_iff k).2)
  have quotient_cyclo_mem : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun p : Frame g M × (Fin g → derivation_rank_kernel_structure g M) =>
        Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C d.a * (d.ch k * d.D p.2 * d.W p.1)))).radical := by
    intro N hN k
    have h₁ : Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * d.ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C d.a * d.ch k)}).radical := by
      refine Ideal.le_radical ?_
      obtain ⟨b, hb⟩ := haN N hN
      have range_bdd_above : C (N : ℤ) * d.ch k = C b * (C d.a * d.ch k) := by rw [hb, C_mul]; ring
      rw [range_bdd_above, map_mul (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms) (C b)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C d.a * d.ch k)))
    have hmem : Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * d.ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C d.a * d.ch k)} *
          Ideal.span (Set.range fun f => Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (d.W f)) *
          Ideal.span (Set.range fun E => Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (d.D E))).radical := by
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
  have hsmooth : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k,
      Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * d.ch k))) :=
    fun N hN k => derivation_lift_etale_smooth.smooth_of_away_localizations_cover_pointwise _ _ (quotient_cyclo_mem N hN k) fun p =>
      derivation_lift_etale_smooth.etale_implies_smooth _ (d.etale k p.1 p.2)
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
        { θ := derivation_rank_kernel_structure g M, η := P.η, Φ := Frame g M, A := Fin d.m, wt := P.wt, «I» := P.homogeneous_vanishing_ideal_matrix_quadratic_forms,
          cohomology_at_zero := fun G hG n => P.weighted_component_preserves_ideal hG n, integral := hint,
          k₁ := dimension_formula_g g, W := d.W, is_weighted_homogeneous_2 := d.is_weighted_homogeneous_2,
          bound := fun α => complement_of_frame_image P (d.adjoin_subalgebra α).2.1,
          eqn := d.eqn, in_ring := d.in_ring, Δ := d.Δ, weighted_homogeneous := d.weighted_homogeneous,
          det_divides_delta := d.det_divides_delta, span := d.span }
      theta_equiv := Equiv.refl _, phi_equiv_frame := Equiv.refl _, value := value, c := d.c, quadratic_constant_positive := d.quadratic_constant_positive, k₁_eq := rfl,
      existence_of_subalgebra_and_chart_height_bound_conjectures_3 := ?_, ρ := (aeval P.eval_map_cyclotomic_quotient_ring_construction : MvPolynomial P.witt_polynomial_data_index_type ℤ →ₐ[ℤ] fraction_ring_of_integral_domain g).toRingHom,
      ker_eq_i := rfl, rho_inl_eq_theta := fun a => aeval_X _ _, cone_image_eq := d.w_aeval_eq, D := d.D, is_weighted_homogeneous := d.is_weighted_homogeneous,
      h_rho_eq_scaled_det := d.aeval_eq_c_mul_det, root := X (Sum.inr P.root), action_homogeneous := ?_,
      rho_root_eq := (aeval_X _ _).trans P.root_of_unity_bounded_cover,
      r := d.r, ch := d.ch, weighted_homog := d.weighted_homog, height_function := ?_,
      h_not_in_cone := fun k => (kernel_nonzero _).2 (d.h_aeval_nonzero_5 k),
      subalgebra_membership := fun F hF => P.ring_element_is_polynomial_eval hF, minimal_prime_element_annihilator_cramer_derivation_jacobian := ?_,
      h_poly_bound_2 := fun G d hG => P.homogeneous_eval_divisibility hG,
      N₀ := d.a.natAbs * d.N₁ * d.Nf, cone_pos := product_positive, smooth := hsmooth,
      witness_proportional_under_constraints := fun N hN k => localization_away_radical_is_unit _ (h_divisibility_5 N hN k),
      transcendence_basis_spans_kaehler := fun N hN k => localization_away_radical_is_unit _ (h_quotient_mem N hN k), comm_ring_polynomial_derivative_structure := ?_,
      Φ := Polynomial.cyclotomic (8 * M ^ 2) ℤ, monic_2 := Polynomial.cyclotomic.monic _ _,
      aeval_root_in_cone := ?_, map_separable := fun p hp h_prime_contains => (d.fibre p hp fun h => h_prime_contains (h.trans nf_dvd_product)).1,
      k₁ := d.k₁, k₂ := d.k₂, fibre := ?_, cone_div_cond := ?_, orthogonal_complement_in_submodule_mem_iff := ?_ },
    hd.level, ?_, hd.weight,
    ⟨hd.lattice_bounds_conjunction.1, hd.lattice_bounds_conjunction.2.1, hd.lattice_bounds_conjunction.2.2.1, (Fintype.card_fin d.m).trans_le hd.lattice_bounds_conjunction.2.2.2.1,
      hd.lattice_bounds_conjunction.2.2.2.2⟩, hd.triple_from_pair, hd.mk_coordinate_ring_data⟩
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
    have aeval_sum_elim_eq_2 : ∀ f, aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) (d.W f) =
        d.c * extended_frame_determinant M τ f := fun f => by
      rw [boolean_component_weight (d.W f) ((d.c : mv_polynomial_over_mv g) * frame_polynomial_gaussian_theta_transformations M f) (by rw [map_mul, map_natCast]; exact d.w_aeval_eq f),
        map_mul, map_natCast, left_kernel_of_one_minus_eps]
    have h_etale_chart : ∀ E, aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) (d.D E) =
        d.c * bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.branch_scalar x₀ (frame_determinant_element M E) := fun E => by
      rw [boolean_component_weight (d.D E) ((d.c : mv_polynomial_over_mv g) * frame_determinant_element M E) (by rw [map_mul, map_natCast]; exact d.aeval_eq_c_mul_det E),
        map_mul, map_natCast]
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
    have hc' : (d.c : ℂ) ≠ 0 := by exact_mod_cast d.quadratic_constant_positive.ne'
    change (∀ G ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) G = 0) ∧
      (∃ α, aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) (d.Δ α) ≠ 0) ∧
      (∃ f, aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) (d.W f) ≠ 0) ∧
      ∀ f, aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) (d.W f) = d.c * extended_frame_determinant M τ f
    refine ⟨hI, ?_, ⟨f, by rw [aeval_sum_elim_eq_2]; exact mul_ne_zero hc' hf⟩, aeval_sum_elim_eq_2⟩
    obtain ⟨h_main_hypothesis_4, h_card_bound_15⟩ := d.prod_pow_units_mem_subgroup σ hσ fun h => hστ (by rw [← hT, h, map_zero])
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    let ψ : MvPolynomial P.witt_polynomial_data_index_type ℤ →+* ℂ :=
      (aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) : MvPolynomial P.witt_polynomial_data_index_type ℤ →ₐ[ℤ] ℂ).toRingHom
    have hle : P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range d.Δ) ≤ RingHom.ker ψ :=
      sup_le (fun G hG => hI G hG) (Ideal.span_le.2 (by rintro _ ⟨α, rfl⟩; exact cubic_diophantine_bound_for_helper_fn α))
    have h0 := (RingHom.ker_isPrime ψ).radical_le_iff.2 hle (d.radical_membership h_main_hypothesis_4 f E)
    rw [RingHom.mem_ker] at h0
    change aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y => value y τ) (C d.a * (d.ch h_main_hypothesis_4 * d.D E * d.W f)) = 0 at h0
    rw [map_mul, map_mul, map_mul, aeval_C, boolean_component_weight _ _ h_card_bound_15, hT, h_etale_chart, aeval_sum_elim_eq_2] at h0
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hστ (mul_ne_zero hc' hE)) (mul_ne_zero hc' hf)) h0
    simpa using d.a_ne_zero
  · rw [← P.wt_root_zero]
    exact isWeightedHomogeneous_X ℤ _ (Sum.inr P.root : P.witt_polynomial_data_index_type)
  · intro k
    obtain ⟨n, hn, e⟩ := d.height_function k
    refine ⟨n, hn, e.trans ?_⟩
    simp only [weighted_sum_element_gaussian_theta_transformations, map_sum, map_mul, map_intCast]
  · intro G k
    obtain ⟨n, hn, e⟩ := d.height_function k
    obtain ⟨hx, hxi⟩ := P.aeval_in_set_and_integral G
    obtain ⟨m', hm'⟩ := integral_element_cleared_by_general_denominator hfin pred_trace delta_bound_hypothesis hn hx hxi
    obtain ⟨F, hF, factorization_eq_2⟩ := Subalgebra.mem_map.1 hm'
    refine ⟨m', F, hF, ?_⟩
    change aeval P.eval_map_cyclotomic_quotient_ring_construction G * aeval P.eval_map_cyclotomic_quotient_ring_construction (d.ch k) ^ m' = _
    rw [e, ← factorization_eq_2]
    rfl
  · intro N hN k f hf
    change d.W f ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms at hf
    by_cases ht : C (N : ℤ) * d.ch k ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms
    · have h0 : (0 : P.scaled_difference) ∈ Submonoid.powers (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * d.ch k)) :=
        (Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, Ideal.Quotient.eq_zero_iff_mem.2 ht]⟩
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * d.ch k))) :=
        IsLocalization.subsingleton h0
      exact ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine Classical.choice ?_
      have h_ne_zero_12 : aeval P.eval_map_cyclotomic_quotient_ring_construction (d.ch k) ≠ 0 := fun h =>
        ht ((P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction _).2 (by rw [map_mul, h, mul_zero]))
      obtain ⟨E, hE⟩ : ∃ E, d.D E ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
        by_contra cubic_diophantine_bound_for_helper_fn
        push Not at cubic_diophantine_bound_for_helper_fn
        obtain ⟨n, hn⟩ := h_quotient_mem N hN k
        have span_quotient_mk_eq_bot : Ideal.span (Set.range fun E => Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (d.D E)) = ⊥ :=
          Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (cubic_diophantine_bound_for_helper_fn E))
        rw [span_quotient_mk_eq_bot, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction, map_pow] at hn
        exact ht ((P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction _).2 (pow_eq_zero_iff'.1 hn).1)
      have h_unipotent_radical_subgroup : C d.a * (d.ch k * d.D E * d.W f) ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
        rw [kernel_nonzero, map_mul, map_mul, map_mul, aeval_C]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero h_ne_zero_12 ((kernel_nonzero _).1 hE)) ((kernel_nonzero _).1 hf))
        rw [algebraMap_int_eq, eq_intCast]
        have : CharZero (fraction_ring_of_integral_domain g) := charZero_of_injective_algebraMap (algebraMap ℚ (fraction_ring_of_integral_domain g)).injective
        exact_mod_cast d.a_ne_zero
      have := hsmooth N hN k
      exact smoothness_transfer_simultaneous_vanishing_lift P d.W d.w_aeval_eq
        (fun p : Frame g M × (Fin g → derivation_rank_kernel_structure g M) =>
          Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C d.a * (d.ch k * d.D p.2 * d.W p.1)))
        Prod.fst (fun p => d.etale k p.1 p.2) ht (quotient_cyclo_mem N hN k) f hf h_unipotent_radical_subgroup (d.etale k f E)
  · change Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.witt_polynomial_data_index_type ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      P.homogeneous_vanishing_ideal_matrix_quadratic_forms
    rw [P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (P.gen P.root) _ = 0
    rw [P.root_of_unity_bounded_cover, Polynomial.aeval_algebraMap_apply, cyclotomic_root_evaluation hM, map_zero]
  · intro p hp h_prime_contains ceil_t_pow _ _ ω hω
    exact (d.fibre p hp fun h => h_prime_contains (h.trans nf_dvd_product)).2 ceil_t_pow ω hω
  · intro α
    exact ⟨(d.adjoin_subalgebra α).1, (d.adjoin_subalgebra α).2.1, (d.adjoin_subalgebra α).2.2, (d.nonvanishing_cond α).1, (d.nonvanishing_cond α).2.1,
      (dvd_mul_left _ _).trans (d.nonvanishing_cond α).2.2⟩
  · intro k f E
    obtain ⟨b, hb⟩ := haN _ dvd_rfl
    have h := Ideal.mul_mem_left _ (C b) (d.radical_membership k f E)
    convert h using 1
    rw [hb, C_mul]
    ring
  · refine (congrArg (bounded_sized_family S) (funext fun x => ?_)).mpr hd.sized
    rcases x with l | c
    · exact congrArg (fraction_ring_lift_to_target g) (aeval_X P.eval_map_cyclotomic_quotient_ring_construction l)
    · rfl

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

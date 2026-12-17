module
public import Proofs.shifted_box_lattice_injectivity
import Proofs.gauss_summability_theta_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private theorem eval_poly_differentiable {k : Type} [Field k] (s : k →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (p : MvPolynomial (derivation_rank_kernel_structure g M) k) :
    Differentiable ℂ (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; exact differentiable_const (s a)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p c hp =>
    rw [map_mul, eval₂Hom_X']
    exact hp.mul (gaussian_integral_analysis.differentiability_of_complex_matrix_function hτ.2 c)

private theorem evaluation_ideal_is_prime_gaussian_theta_transformations_4 {k : Type} [Field k] (s : k →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) : (extended_vanishing_ideal k s τ M).IsPrime := by
  refine ⟨fun h => ?_, fun {p q} hpq => ?_⟩
  · have h1 := congrFun (RingHom.mem_ker.mp ((Ideal.eq_top_iff_one _).mp h)) 0
    simp at h1
  · simp only [extended_vanishing_ideal, RingHom.mem_ker, map_mul] at hpq ⊢
    by_contra! h
    obtain ⟨hp, hq⟩ := h
    have ex : ∀ f : (Fin g → ℂ) → ℂ, f ≠ 0 → ∃ z, f z ≠ 0 := fun f hf => by
      by_contra! h'
      exact hf (funext h')
    have h1 := gaussian_integral_analysis.nonvanishing_differentiable_ae
      (eval_poly_differentiable s hτ p) (ex _ hp)
    have h2 := gaussian_integral_analysis.nonvanishing_differentiable_ae
      (eval_poly_differentiable s hτ q) (ex _ hq)
    obtain ⟨z, coordinate_satisfies_H, hz2⟩ := (h1.and h2).exists
    exact mul_ne_zero coordinate_satisfies_H hz2 (congrFun hpq z)

private theorem ideal_comap_commutation {k : Type} [Field k] (s : k →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    extended_vanishing_ideal k s τ M =
      Ideal.comap (MvPolynomial.map s) (extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M) := by
  ext p
  simp only [extended_vanishing_ideal, Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map,
    RingHom.comp_id]

private theorem number_field_extension_property_gaussian_theta_transformations {L L₁ K K₁ : Type} [Field L] [NumberField L]
    [Field L₁] [NumberField L₁] [Field K] [Field K₁] [Algebra L L₁]
    (b : L →+* K) (c : L₁ →+* K₁) (φ : K →+* K₁) (hφ : φ.comp b = c.comp (algebraMap L L₁))
    (halg : ∀ k : K, (letI := b.toAlgebra; IsAlgebraic L k) → k ∈ Set.range b) :
    letI := b.toAlgebra; letI := c.toAlgebra
    ∀ (n : ℕ) (x : Fin n → K), LinearIndependent L x → LinearIndependent L₁ (φ ∘ x) := by
  let := b.toAlgebra
  let := c.toAlgebra
  intro n x hx
  let : Algebra L K₁ := (c.comp (algebraMap L L₁)).toAlgebra
  have : IsScalarTower L L₁ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h_galois_embedding : K →ₐ[L] K₁ := { φ with commutes' := fun a => RingHom.congr_fun hφ a }
  let A : IntermediateField L K₁ := h_galois_embedding.fieldRange
  have : FiniteDimensional L L₁ := Module.Finite.of_restrictScalars_finite ℚ L L₁
  let pb := Field.powerBasisOfFiniteOfSeparable L L₁
  have hint : IsIntegral L (algebraMap L₁ K₁ pb.gen) :=
    (Algebra.IsIntegral.isIntegral pb.gen).map (IsScalarTower.toAlgHom L L₁ K₁)
  have hintA : IsIntegral A (algebraMap L₁ K₁ pb.gen) := hint.tower_top
  have hdvd : minpoly A (algebraMap L₁ K₁ pb.gen) ∣
      (minpoly L pb.gen).map (algebraMap L A) := by
    rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom L L₁ K₁) (algebraMap L₁ K₁).injective pb.gen]
    exact minpoly.dvd_map_of_isScalarTower L A _
  have hcoeff : ∀ j, (minpoly A (algebraMap L₁ K₁ pb.gen)).coeff j ∈
      Set.range (algebraMap L A) := by
    intro j
    have hj := Polynomial.isIntegral_coeff_of_dvd _ _
      (minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen)) (minpoly.monic hintA) hdvd j
    obtain ⟨k, hk⟩ := AlgHom.mem_fieldRange.mp ((minpoly A (algebraMap L₁ K₁ pb.gen)).coeff j).2
    have h_integrable_on_4 : IsIntegral L k := by
      rw [← isIntegral_algHom_iff h_galois_embedding h_galois_embedding.injective, hk]
      exact hj.map A.val
    obtain ⟨a, rfl⟩ := halg k h_integrable_on_4.isAlgebraic
    exact ⟨a, Subtype.ext ((h_galois_embedding.commutes a).symm.trans hk)⟩
  obtain ⟨q₀, hq_monic, lifts_nat_degree, h_nat_degree⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).mpr hcoeff) (minpoly.monic hintA)
  have bounded_integral_power_and_root : Polynomial.aeval pb.gen q₀ = 0 := by
    apply (algebraMap L₁ K₁).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap A,
      hq_monic, minpoly.aeval]
  have total_coeff_degree : pb.dim ≤ (minpoly A (algebraMap L₁ K₁ pb.gen)).natDegree := by
    rw [← lifts_nat_degree, ← pb.natDegree_minpoly]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd L pb.gen bounded_integral_power_and_root) h_nat_degree.ne_zero
  have hli : LinearIndependent A (algebraMap L₁ K₁ ∘ pb.basis) := by
    have := (linearIndependent_pow (K := A) (algebraMap L₁ K₁ pb.gen)).comp (Fin.castLE total_coeff_degree)
      (Fin.castLE_injective total_coeff_degree)
    convert this using 1
    funext i
    simp [pb.coe_basis]
  have H : A.LinearDisjoint L₁ := IntermediateField.LinearDisjoint.of_basis_right' pb.basis hli
  have hxA : LinearIndependent L
      (fun j => (⟨φ (x j), AlgHom.mem_fieldRange.mpr ⟨x j, rfl⟩⟩ : A)) := by
    apply LinearIndependent.of_comp A.val.toLinearMap
    exact hx.map' h_galois_embedding.toLinearMap (LinearMap.ker_eq_bot.mpr h_galois_embedding.injective)
  exact H.linearIndependent_left hxA

theorem main_result_111 : base_change_lift_of_conditions := by
  intro g M hM τ L _ _ i L₁ _ _ _ i₁ F _ _ ρ hτ hi hρ h_ih_result_6 halg
  classical
  have hI₁ := ideal_comap_commutation (M := M) i₁ τ
  have hI := ideal_comap_commutation (M := M) i τ
  have h_map_comp_eq : (MvPolynomial.map i₁).comp (MvPolynomial.map (algebraMap L L₁)) =
      (MvPolynomial.map i : MvPolynomial (derivation_rank_kernel_structure g M) L →+* _) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, MvPolynomial.map_map, hi]
  have h_ball_bound_4 : Ideal.comap (MvPolynomial.map (algebraMap L L₁)) (extended_vanishing_ideal L₁ i₁ τ M) =
      extended_vanishing_ideal L i τ M := by
    rw [hI₁, hI, Ideal.comap_comap, h_map_comp_eq]
  have : (extended_vanishing_ideal L₁ i₁ τ M).IsPrime := evaluation_ideal_is_prime_gaussian_theta_transformations_4 i₁ hτ
  let Q₁ := MvPolynomial (derivation_rank_kernel_structure g M) L₁ ⧸ extended_vanishing_ideal L₁ i₁ τ M
  let F₁ := FractionRing Q₁
  let ρ₁ : MvPolynomial (derivation_rank_kernel_structure g M) L₁ →ₐ[L₁] F₁ :=
    (IsScalarTower.toAlgHom L₁ Q₁ F₁).comp (Ideal.Quotient.mkₐ L₁ _)
  have h_psi_prop_3 : RingHom.ker ρ₁ = extended_vanishing_ideal L₁ i₁ τ M := by
    ext p
    simp [ρ₁, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem
  have h_comp_condition : ideal_base_change_property L₁ i₁ τ M := by
    unfold ideal_base_change_property
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr hI₁.le
    · rw [← h_ih_result_6, ← h_map_comp_eq, ← Ideal.map_map]
      exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr h_ball_bound_4.ge)
  have hC₁ : ∀ a : L₁, ρ₁ (C a) = algebraMap L₁ F₁ a := fun a => ρ₁.commutes a
  have hC : ∀ a : L, ρ (C a) = algebraMap L F a := fun a => ρ.commutes a
  let ψ : MvPolynomial (derivation_rank_kernel_structure g M) L →+* F₁ :=
    (ρ₁ : MvPolynomial (derivation_rank_kernel_structure g M) L₁ →+* F₁).comp (MvPolynomial.map (algebraMap L L₁))
  have h_fixes : ∀ a : L, ψ (C a) = algebraMap L₁ F₁ (algebraMap L L₁ a) := fun a => by
    simp only [ψ, RingHom.comp_apply, MvPolynomial.map_C, RingHom.coe_coe, hC₁]
  have h_embed_prop : ∀ c, ψ (X c) = ρ₁ (X c) := fun c => by
    simp only [ψ, RingHom.comp_apply, MvPolynomial.map_X, RingHom.coe_coe]
  have hψ : ∀ p, ψ p = 0 ↔ p ∈ extended_vanishing_ideal L i τ M := fun p => by
    have h := RingHom.mem_ker (f := ρ₁) (r := MvPolynomial.map (algebraMap L L₁) p)
    rw [h_psi_prop_3] at h
    rw [← h_ball_bound_4, Ideal.mem_comap, h]
    rfl
  have h_vanishing_ideal_iff : ∀ p, ρ p = 0 ↔ p ∈ extended_vanishing_ideal L i τ M := fun p => by
    rw [← hρ, RingHom.mem_ker]
  have : (extended_vanishing_ideal L i τ M).IsPrime := hρ ▸ RingHom.ker_isPrime ρ
  let Q := MvPolynomial (derivation_rank_kernel_structure g M) L ⧸ extended_vanishing_ideal L i τ M
  let quotient_lift_alg : Q →ₐ[L] F := Ideal.Quotient.liftₐ _ ρ fun p hp => (h_vanishing_ideal_iff p).mpr hp
  let psi_cast_compat : Q →+* F₁ := Ideal.Quotient.lift _ ψ fun p hp => (hψ p).mpr hp
  have h_rho_le_q : Function.Injective quotient_lift_alg := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h_vanishing_ideal_iff p).mp hx)
  have h_ideal_5 : Function.Injective psi_cast_compat := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hψ p).mp hx)
  let orbit_closure_filter := FractionRing Q
  let α : orbit_closure_filter →ₐ[L] F := IsFractionRing.liftAlgHom h_rho_le_q
  let β : orbit_closure_filter →+* F₁ := IsFractionRing.lift h_ideal_5
  let π : MvPolynomial (derivation_rank_kernel_structure g M) L →+* orbit_closure_filter :=
    (algebraMap Q orbit_closure_filter).comp (Ideal.Quotient.mk _)
  have h_alpha_pi_eq_rho : ∀ p, α (π p) = ρ p := fun p => by
    simp [α, π, quotient_lift_alg, IsFractionRing.lift_algebraMap]
    rfl
  have h_beta_pi : ∀ p, β (π p) = ψ p := fun p => by
    simp [β, π, psi_cast_compat, IsFractionRing.lift_algebraMap]
    rfl
  have k_subset_s : ∀ x ∈ intermediate_field_from_ratio hM ρ, ∃ y, β y ∈ intermediate_field_from_ratio hM ρ₁ ∧ α y = x := by
    intro x hx
    have hle : (intermediate_field_from_ratio hM ρ).toSubfield ≤
        ((intermediate_field_from_ratio hM ρ₁).toSubfield.comap β).map (α : orbit_closure_filter →+* F) := by
      rw [intermediate_field_from_ratio, IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · refine Subfield.mem_map.mpr ⟨π (C a), ?_, ?_⟩
        · show β (π (C a)) ∈ intermediate_field_from_ratio hM ρ₁
          rw [h_beta_pi, h_fixes]
          exact (intermediate_field_from_ratio hM ρ₁).algebraMap_mem _
        · show α (π (C a)) = _
          rw [h_alpha_pi_eq_rho, hC]
      · refine Subfield.mem_map.mpr ⟨π (X c) / π (X (zero_cocycle hM)), ?_, ?_⟩
        · show β (π (X c) / π (X (zero_cocycle hM))) ∈ intermediate_field_from_ratio hM ρ₁
          rw [map_div₀, h_beta_pi, h_beta_pi, h_embed_prop, h_embed_prop]
          exact IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩
        · show α (π (X c) / π (X (zero_cocycle hM))) = _
          rw [map_div₀, h_alpha_pi_eq_rho, h_alpha_pi_eq_rho]
          rfl
    obtain ⟨y, hy, hxy⟩ := Subfield.mem_map.mp (hle hx)
    exact ⟨y, hy, hxy⟩
  have h_in_alpha_range : ∀ x : intermediate_field_from_ratio hM ρ, (x : F) ∈ α.range := fun x => by
    obtain ⟨y, -, hy⟩ := k_subset_s x x.2
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjectiveField α
  have he : ∀ y (h : α y ∈ α.range), e.symm ⟨α y, h⟩ = y := fun y h => by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  let ι : intermediate_field_from_ratio hM ρ →+* α.range :=
    ((intermediate_field_from_ratio hM ρ).val.toRingHom).codRestrict α.range h_in_alpha_range
  let φ' : intermediate_field_from_ratio hM ρ →+* F₁ := β.comp (e.symm.toAlgHom.toRingHom.comp ι)
  have h_field_ratio_map : ∀ (y : orbit_closure_filter) (x : intermediate_field_from_ratio hM ρ), (x : F) = α y → φ' x = β y := by
    intro y x hxy
    have hι : ι x = ⟨α y, AlgHom.mem_range_self α y⟩ := Subtype.ext hxy
    show β (e.symm (ι x)) = β y
    rw [hι]
    exact congrArg β (he y _)
  have h_phi_in_field : ∀ x, φ' x ∈ intermediate_field_from_ratio hM ρ₁ := fun x => by
    obtain ⟨y, hy, hxy⟩ := k_subset_s x x.2
    rw [h_field_ratio_map y x hxy.symm]
    exact hy
  let φ : intermediate_field_from_ratio hM ρ →+* intermediate_field_from_ratio hM ρ₁ := φ'.codRestrict _ h_phi_in_field
  have phi_eq_aeval : ∀ (y : orbit_closure_filter) (x : intermediate_field_from_ratio hM ρ), (x : F) = α y → (φ x : F₁) = β y :=
    h_field_ratio_map
  have h_orthogonality : φ.comp (algebraMap L (intermediate_field_from_ratio hM ρ)) =
      (algebraMap L₁ (intermediate_field_from_ratio hM ρ₁)).comp (algebraMap L L₁) := by
    ext a
    simp only [RingHom.comp_apply]
    rw [phi_eq_aeval (π (C a)) _ (by rw [h_alpha_pi_eq_rho, hC]; rfl), h_beta_pi, h_fixes]
    rfl
  refine ⟨F₁, inferInstance, inferInstance, ρ₁, φ, h_psi_prop_3, h_comp_condition, h_orthogonality, ?_, ?_⟩
  · have hb : (algebraMap L (intermediate_field_from_ratio hM ρ)).toAlgebra =
        (inferInstance : Algebra L (intermediate_field_from_ratio hM ρ)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    refine number_field_extension_property_gaussian_theta_transformations _ _ φ h_orthogonality fun k hk => halg k ?_
    rw [hb] at hk
    exact hk
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hle : (intermediate_field_from_ratio hM ρ₁).toSubfield ≤
        (Subfield.closure (Set.range (algebraMap L₁ (intermediate_field_from_ratio hM ρ₁)) ∪
          Set.range φ)).map (intermediate_field_from_ratio hM ρ₁).val.toRingHom := by
      have hadj : (intermediate_field_from_ratio hM ρ₁).toSubfield = Subfield.closure
          (Set.range (algebraMap L₁ F₁) ∪ Set.range fun c =>
            ρ₁ (X c) / ρ₁ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩))) :=
        IntermediateField.adjoin_toSubfield _ _
      rw [hadj]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact Subfield.mem_map.mpr
          ⟨algebraMap L₁ _ a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
      · refine Subfield.mem_map.mpr
          ⟨φ (normalized_evaluation hM ρ c), Subfield.subset_closure (Or.inr ⟨_, rfl⟩), ?_⟩
        show (φ (normalized_evaluation hM ρ c) : F₁) = _
        rw [phi_eq_aeval (π (X c) / π (X (zero_cocycle hM))) _
          (by rw [map_div₀, h_alpha_pi_eq_rho, h_alpha_pi_eq_rho]; rfl), map_div₀, h_beta_pi, h_beta_pi, h_embed_prop, h_embed_prop]
        rfl
    obtain ⟨y, hy, hyx⟩ := Subfield.mem_map.mp (hle hx)
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact this ▸ hy

end bounded_height_framework_2.gaussian_theta_transformations

module
public import Proofs.valuation_specialization_derivations
public import Proofs.main_derivation_result
public import Proofs.valuation_specialization
public import Proofs.linear_disjoint_adjoin
public import Proofs.integral_valuation_bound

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_specialization_derivations

open IsDedekindDomain NumberField

section auxiliary_system_monotonicity
variable {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']

private lemma existence_of_dual_derivations_gaussian_theta_transformations [CharZero L'] {n : ℕ} (u : Fin n → K')
    (hu : AlgebraicIndependent L' u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L' (Set.range u)) K') :
    ∃ D : Fin n → Derivation L' K' K', ∀ i k, D i (u k) = if i = k then 1 else 0 := by
  classical
  let P := MvPolynomial (Fin n) L'
  let Q := FractionRing P
  let F := IntermediateField.adjoin L' (Set.range u)
  let : Algebra Q F := (hu.aevalEquivField : Q →+* F).toAlgebra
  let : Algebra Q K' := ((algebraMap F K').comp (hu.aevalEquivField : Q →+* F)).toAlgebra
  let : Algebra P K' := ((algebraMap Q K').comp (algebraMap P Q)).toAlgebra
  have : IsScalarTower P Q K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Q F K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hPK (p : P) : algebraMap P K' p = MvPolynomial.aeval u p :=
    hu.aevalEquivField_algebraMap_apply_coe p
  have : IsScalarTower L' P K' := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hPK, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have : Module.Finite Q F :=
    Module.Finite.of_surjective (Algebra.linearMap Q F) hu.aevalEquivField.surjective
  have : Module.Finite Q K' := Module.Finite.trans F K'
  have : CharZero Q := charZero_of_injective_algebraMap (algebraMap L' Q).injective
  have : Algebra.IsSeparable Q K' := inferInstance
  have : Algebra.FormallyEtale Q K' := Algebra.FormallyEtale.of_isSeparable Q K'
  have : Algebra.FormallyEtale P Q :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P K' := Algebra.FormallyEtale.comp P Q K'
  let f : Fin n → TensorProduct P K' Ω[P⁄L'] →ₗ[K'] K' := fun i =>
    LinearMap.liftBaseChange K'
      ((Algebra.linearMap P K') ∘ₗ (KaehlerDifferential.mvPolynomialBasis L' (Fin n)).coord i)
  refine ⟨fun i => ((f i) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L' P K').symm.toLinearMap).compDer
      (KaehlerDifferential.D L' K'), fun i k => ?_⟩
  have hu' : u k = algebraMap P K' (MvPolynomial.X k) := by rw [hPK, MvPolynomial.aeval_X]
  change f i ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L' P K').symm
    (KaehlerDifferential.D L' K' (u k))) = _
  rw [hu', KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp only [f, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
    Module.Basis.coord_apply, Algebra.linearMap_apply]
  erw [KaehlerDifferential.mvPolynomialBasis_repr_D_X]
  rw [Finsupp.single_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma derivation_unique_on_alg_indep [CharZero L'] {n : ℕ} (u : Fin n → K')
    (hu : AlgebraicIndependent L' u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L' (Set.range u)) K')
    {M : Type} [AddCommGroup M] [Module K' M] [Module L' M] [IsScalarTower L' K' M]
    (D₁ D₂ : Derivation L' K' M) (h : ∀ i, D₁ (u i) = D₂ (u i)) : D₁ = D₂ := by
  classical
  let P := MvPolynomial (Fin n) L'
  let Q := FractionRing P
  let F := IntermediateField.adjoin L' (Set.range u)
  let : Algebra Q F := (hu.aevalEquivField : Q →+* F).toAlgebra
  let : Algebra Q K' := ((algebraMap F K').comp (hu.aevalEquivField : Q →+* F)).toAlgebra
  let : Algebra P K' := ((algebraMap Q K').comp (algebraMap P Q)).toAlgebra
  have : IsScalarTower P Q K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Q F K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hPK (p : P) : algebraMap P K' p = MvPolynomial.aeval u p :=
    hu.aevalEquivField_algebraMap_apply_coe p
  have : Module.Finite Q F :=
    Module.Finite.of_surjective (Algebra.linearMap Q F) hu.aevalEquivField.surjective
  have : Module.Finite Q K' := Module.Finite.trans F K'
  have : CharZero Q := charZero_of_injective_algebraMap (algebraMap L' Q).injective
  have : Algebra.IsSeparable Q K' := inferInstance
  have : Algebra.FormallyEtale Q K' := Algebra.FormallyEtale.of_isSeparable Q K'
  have : Algebra.FormallyEtale P Q :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P K' := Algebra.FormallyEtale.comp P Q K'
  set D := D₁ - D₂ with hD
  have hP : ∀ p : P, D (algebraMap P K' p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [hPK, MvPolynomial.aeval_C]
      exact D.map_algebraMap a
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, Derivation.leibniz, hp, smul_zero, add_zero, hPK (MvPolynomial.X i),
        MvPolynomial.aeval_X]
      rw [hD, Derivation.sub_apply, h, sub_self, smul_zero]
  letI : Module P M := Module.compHom M (algebraMap P K')
  haveI : IsScalarTower P K' M := ⟨fun p x m => mul_smul (algebraMap P K' p) x m⟩
  let D' : Derivation P K' M :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun p x => by
        change D (algebraMap P K' p * x) = algebraMap P K' p • D x
        rw [Derivation.leibniz, hP, smul_zero, add_zero]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  ext x
  have hx : D x = 0 := by
    change D' x = 0
    rw [← Derivation.liftKaehlerDifferential_comp_D D',
      Subsingleton.elim (KaehlerDifferential.D P K' x) 0, map_zero]
  rw [hD, Derivation.sub_apply, sub_eq_zero] at hx
  exact hx

end auxiliary_system_monotonicity

section finite_set_extension_ideal_saturation_main_theorems
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private lemma derivation_preserves_subring_closure_valuation_specialization_derivations {R₀ : Type} [CommRing R₀] [Algebra R₀ K]
    (D : Derivation R₀ K K) {S : Set K} {T : Subring K} (hST : Subring.closure S ≤ T)
    (hS : ∀ s ∈ S, D s ∈ T) : ∀ x ∈ Subring.closure S, D x ∈ T := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => rw [map_zero]; exact T.zero_mem
  | one => rw [Derivation.map_one_eq_zero]; exact T.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact T.neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact T.add_mem (T.mul_mem (hST hx') hy) (T.mul_mem (hST hy') hx)

private lemma aeval_in_over_ring (w : HeightOneSpectrum (𝓞 L)) {g : ℕ} (u : Fin g → K) (T : Subring K)
    (hc : valuation_ring_intersection_valuation_specialization_derivations w ⊆ (T : Set K)) (hu : ∀ i, u i ∈ T) (p : MvPolynomial (Fin g) L)
    (hp : ∀ d, w.valuation L (p.coeff d) ≤ 1) : MvPolynomial.aeval u p ∈ T := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun d _ => mul_mem (hc ⟨_, hp d, rfl⟩) (prod_mem fun i _ => pow_mem (hu i) _)

private lemma fraction_ring_from_denominators (T : Subring K)
    (h : ∀ x : K, ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r) : IsFractionRing T K := by
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, by rw [Subtype.ext hxy]⟩⟩
  · have hy : ((y : T) : K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)
    exact isUnit_iff_ne_zero.2 hy
  · obtain ⟨r, hr, s, hs, hs0, hrs⟩ := h z
    exact ⟨(⟨r, hr⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h0 => hs0 (congrArg Subtype.val h0)⟩),
      hrs⟩

private lemma sum_preserves_denominator_form {T : Subring K} {x y : K} (hx : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r)
    (hy : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ y * s = r) : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ (x + y) * s = r := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', h_derivation_6, unique_derivation_implies_homogeneous_irreducibility⟩ := hy
  refine ⟨r * s' + r' * s, T.add_mem (T.mul_mem hr hs') (T.mul_mem hr' hs), s * s', T.mul_mem hs hs',
    mul_ne_zero hs0 h_derivation_6, ?_⟩
  rw [← hxs, ← unique_derivation_implies_homogeneous_irreducibility]; ring

private lemma product_preserves_denominator_form {T : Subring K} {x y : K} (hx : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r)
    (hy : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ y * s = r) : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ (x * y) * s = r := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', h_derivation_6, unique_derivation_implies_homogeneous_irreducibility⟩ := hy
  refine ⟨r * r', T.mul_mem hr hr', s * s', T.mul_mem hs hs', mul_ne_zero hs0 h_derivation_6, ?_⟩
  rw [← hxs, ← unique_derivation_implies_homogeneous_irreducibility]; ring

end finite_set_extension_ideal_saturation_main_theorems

private lemma valuation_compatible_with_extension {L E : Type} [Field L] [NumberField L] [Field E]
    [NumberField E] [Algebra L E] {w : HeightOneSpectrum (𝓞 L)} {epsilon_fn : HeightOneSpectrum (𝓞 E)}
    (h : compatible_valuations w epsilon_fn) (c : L) :
    epsilon_fn.valuation E (algebraMap L E c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : algebraMap L E c ≠ 0 := (map_ne_zero _).2 hc
  have h' := h c⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 hc'),
    inv_lt_one₀ ((Valuation.pos_iff _).2 hc)] at h'
  rw [← not_lt, ← not_lt, h']

set_option maxHeartbeats 1000000 in
theorem main_result_valuation_specialization_derivations (hS : main_derivation_theorem) (hU : height_one_spectrum_specialization_existence_valuation_specialization_derivations_2) (hC : algebraic_independence_degree_bound_transfer)
    (hP : integral_valuation_bound) : valuation_specialization_derivations := by
  intro hLog intro_hypothesis_3 L K _ _ _ _ g δ l w u hl h_log_height_9 _ halg hu hfin hδ cubic_diophantine_bound_for_helper_fn
  classical
  set e := 2 * padicValNat l δ.factorial + 2 with he
  obtain ⟨D, hD⟩ := existence_of_dual_derivations_gaussian_theta_transformations u hu hfin
  obtain ⟨h, m, b, P, hh, norm_le_one_2, height_bound_with_discriminant_height_and_lattice_definitions, h_degree_bound_18, hfr, hst⟩ := hS hLog L K g δ l w u D hl h_log_height_9 hu hfin hδ
    (fun i j => by rw [hD]; exact if_congr eq_comm rfl rfl)
  obtain ⟨E, _, epsilon_fn, u₀, h_covering_5, h_u0_le_u, h_split_cond, hsplit⟩ :=
    hU L g m w h P (AlgebraicClosure K) hh norm_le_one_2 fun k => (h_degree_bound_18 k).1
  haveI : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite ℚ L E
  obtain ⟨hcomp, h_deformation, u_exists_x, h_claim_8, -⟩ := hC L K (AlgebraicClosure K) E g δ u halg hu hfin hδ
  set h_potential := IntermediateField.adjoin E (Set.range (algebraMap K (AlgebraicClosure K))) with cone_height_bound
  set φ : K →+* h_potential := (algebraMap K (AlgebraicClosure K)).codRestrict h_potential
    (fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩) with hφ
  letI : Algebra K h_potential := φ.toAlgebra
  have h_phi_eq_i : ∀ c : L, φ (algebraMap L K c) = algebraMap E h_potential (algebraMap L E c) :=
    fun c => RingHom.congr_fun hcomp.1 c
  have h_integral_inj_hom : Function.Injective φ := φ.injective
  set h' := h.map (algebraMap L E) with h_map_def
  set P' := fun k => (P k).map (MvPolynomial.map (algebraMap L E)) with h_p_def
  have phi_comp_i_eq_s : φ (MvPolynomial.aeval u h) = MvPolynomial.aeval (φ ∘ u) h' := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, hcomp.1, ← MvPolynomial.eval₂_map,
      ← MvPolynomial.aeval_def]
  have mv_poly_bounded : (MvPolynomial.aeval (φ ∘ u)).toRingHom.comp (MvPolynomial.map (algebraMap L E)) =
      φ.comp (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      exact (h_phi_eq_i c).symm
    · intro i
      simp
  have laurent_bound : ∀ k, ((P' k).map (MvPolynomial.aeval (φ ∘ u)).toRingHom).eval (φ (b k)) = 0 := by
    intro k
    rw [h_p_def, Polynomial.map_map, mv_poly_bounded, Polynomial.eval_map, ← Polynomial.hom_eval₂,
      ← Polynomial.eval_map, (h_degree_bound_18 k).2.2, map_zero]
  have h_valuation_bound_8 : ∀ d, epsilon_fn.valuation E (h'.coeff d) ≤ 1 := fun d => by
    rw [h_map_def, MvPolynomial.coeff_map, valuation_compatible_with_extension h_covering_5]; exact hh d
  set R := generated_subring_valuation_specialization_derivations epsilon_fn (φ ∘ u) (MvPolynomial.aeval (φ ∘ u) h') (φ ∘ b) with hR
  obtain ⟨ev, h_ev_component, evaluation_exists, h_ev⟩ := hP E h_potential g m epsilon_fn (φ ∘ u) h' (φ ∘ b) P' u₀ u_exists_x h_valuation_bound_8 h_u0_le_u h_split_cond
    fun k => ⟨(h_degree_bound_18 k).1.map _, fun i d => by
      rw [h_p_def]
      simp only [Polynomial.coeff_map, MvPolynomial.coeff_map]
      rw [valuation_compatible_with_extension h_covering_5]; exact (h_degree_bound_18 k).2.1 i d, laurent_bound k, hsplit k⟩
  have constant_scaling_membership : ∀ c : E, epsilon_fn.valuation E c ≤ 1 → algebraMap E h_potential c ∈ R := fun c hc =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨c, hc, rfl⟩)))
  have conditional_U_in_kernel : ∀ i, φ (u i) ∈ R := fun i =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have mem_inv : (MvPolynomial.aeval (φ ∘ u) h')⁻¹ ∈ R :=
    Subring.subset_closure (Or.inl (Or.inr rfl))
  have b_maps_D_P_to_pre_P : ∀ k, φ (b k) ∈ R := fun k => Subring.subset_closure (Or.inr ⟨k, rfl⟩)
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : generated_subring_valuation_specialization_derivations w u (MvPolynomial.aeval u h) b ≤ R.comap φ := by
    refine Subring.closure_le.2 ?_
    rintro x (((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | hx) | ⟨k, rfl⟩)
    · change φ (algebraMap L K c) ∈ R
      rw [h_phi_eq_i]
      exact constant_scaling_membership _ ((valuation_compatible_with_extension h_covering_5 c).2 hc)
    · exact conditional_U_in_kernel i
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      change φ (MvPolynomial.aeval u h)⁻¹ ∈ R
      rw [map_inv₀, phi_comp_i_eq_s]; exact mem_inv
    · exact b_maps_D_P_to_pre_P k
  obtain ⟨D₀, h_eventually_4⟩ := existence_of_dual_derivations_gaussian_theta_transformations (L' := E) (φ ∘ u) u_exists_x h_claim_8
  haveI : IsScalarTower L K h_potential := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply L K (AlgebraicClosure K) c
  have h_step : ∀ j x, D₀ j (φ x) = φ (D j x) := by
    intro j x
    have := derivation_unique_on_alg_indep u hu hfin
      (((D₀ j).restrictScalars L).compAlgebraMap K) ((Algebra.linearMap K h_potential).compDer (D j))
      (fun i => by
        change D₀ j (φ (u i)) = φ (D j (u i))
        rw [show φ (u i) = (φ ∘ u) i from rfl, h_eventually_4, hD]
        split_ifs <;> simp)
    exact congrArg (fun d : Derivation L K h_potential => d x) this
  set D' : Fin g → Derivation E h_potential h_potential := fun j => ((l : h_potential) ^ e) • D₀ j with hD'
  have h_orthogonality_6 : ∀ i j, D' j (φ (u i)) = if i = j then (l : h_potential) ^ e else 0 := by
    intro i j
    rw [hD', Derivation.smul_apply, show φ (u i) = (φ ∘ u) i from rfl, h_eventually_4, smul_eq_mul]
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [mul_zero]
  have h_in_ring : ∀ j i, D' j (φ (u i)) ∈ R := by
    intro j i
    rw [h_orthogonality_6]
    split_ifs
    · exact pow_mem (natCast_mem R l) e
    · exact R.zero_mem
  have h_deriv_map_zero : ∀ j (c : E), D' j (algebraMap E h_potential c) = 0 := fun j c => (D' j).map_algebraMap c
  have h_regulator_bound : Subring.closure (valuation_ring_intersection_valuation_specialization_derivations epsilon_fn ∪ Set.range (φ ∘ u)) ≤ R := by
    refine Subring.closure_le.2 ?_
    rintro x (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · exact constant_scaling_membership c hc
    · exact conditional_U_in_kernel i
  have aeval_membership : MvPolynomial.aeval (φ ∘ u) h' ∈
      Subring.closure (valuation_ring_intersection_valuation_specialization_derivations epsilon_fn ∪ Set.range (φ ∘ u)) :=
    aeval_in_over_ring epsilon_fn (φ ∘ u) _ (fun x hx => Subring.subset_closure (Or.inl hx))
      (fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)) h' h_valuation_bound_8
  have h_patch : ∀ j, ∀ r ∈ R, D' j r ∈ R := by
    intro j
    refine derivation_preserves_subring_closure_valuation_specialization_derivations (D' j) le_rfl ?_
    rintro x (((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | hx) | ⟨k, rfl⟩)
    · rw [h_deriv_map_zero]; exact R.zero_mem
    · exact h_in_ring j i
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [Derivation.leibniz_inv, smul_eq_mul]
      refine R.mul_mem (R.neg_mem (pow_mem mem_inv 2)) ?_
      refine derivation_preserves_subring_closure_valuation_specialization_derivations (D' j) h_regulator_bound ?_ _ aeval_membership
      rintro y (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
      · rw [h_deriv_map_zero]; exact R.zero_mem
      · exact h_in_ring j i
    · change D' j (φ (b k)) ∈ R
      rw [hD', Derivation.smul_apply, h_step, smul_eq_mul,
        show ((l : h_potential) ^ e) = φ ((l : K) ^ e) by rw [map_pow, map_natCast], ← map_mul]
      exact map_commutes_homogeneous_component_linear_forms_and_integrality_conditions (hst j k)
  have fraction_surj : ∀ x : h_potential, ∃ r ∈ R, ∃ s ∈ R, s ≠ 0 ∧ x * s = r := by
    intro x
    obtain ⟨n, c, y, rfl⟩ := h_deformation x
    refine Finset.sum_induction _ (fun x : h_potential => ∃ r ∈ R, ∃ s ∈ R, s ≠ 0 ∧ x * s = r)
      (fun _ _ => sum_preserves_denominator_form) ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by rw [zero_mul]⟩ ?_
    intro i _
    refine product_preserves_denominator_form ?_ ?_
    · obtain ⟨a, d, hd, h_div_witness⟩ := IsFractionRing.div_surjective (A := 𝓞 E) (c i)
      have moller_character_formula : algebraMap (𝓞 E) E d ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 (nonZeroDivisors.ne_zero hd)
      refine ⟨algebraMap E h_potential (algebraMap (𝓞 E) E a), constant_scaling_membership _ (epsilon_fn.valuation_le_one a),
        algebraMap E h_potential (algebraMap (𝓞 E) E d), constant_scaling_membership _ (epsilon_fn.valuation_le_one d),
        (map_ne_zero _).2 moller_character_formula, ?_⟩
      rw [← h_div_witness, ← map_mul, div_mul_cancel₀ _ moller_character_formula]
    · obtain ⟨r, hr, s, hs, hs0, hrs⟩ := hfr (y i)
      exact ⟨φ r, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions hr, φ s, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions hs, (map_ne_zero _).2 hs0, by rw [← map_mul, hrs]⟩
  have h_log_bound_3 : (l : 𝓞 E) ∈ epsilon_fn.asIdeal := by
    have h1 : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_log_height_9
    have h2 := (h_covering_5 (l : L)).2 h1
    rw [map_natCast] at h2
    exact (epsilon_fn.valuation_lt_one_iff_mem (K := E) (l : 𝓞 E)).1 (by simpa using h2)
  let u' : Fin g → R := fun i => ⟨φ (u i), conditional_U_in_kernel i⟩
  obtain ⟨O, hO⟩ := intro_hypothesis_3 E h_potential g l e epsilon_fn R u' D' ev hl h_log_bound_3 u_exists_x (fraction_ring_from_denominators R fraction_surj)
    h_claim_8 (fun c hc => ⟨constant_scaling_membership c hc, h_ev_component c hc _⟩) h_ev (fun i j => h_orthogonality_6 i j) h_patch
  refine cubic_diophantine_bound_for_helper_fn E h_potential epsilon_fn hcomp h_covering_5 ⟨fun i => ev (u' i), O, fun i => h_ev _, ?_⟩
  convert hO using 3
  rw [he]
  push_cast
  ring

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_specialization_derivations

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds

public theorem theorem_chain_four_smooth_frame_approximation_height_bounds_3 : valuation_specialization_derivations :=
  valuation_specialization_derivations.main_result_valuation_specialization_derivations valuation_specialization_derivations.main_derivation_result valuation_specialization_derivations.height_one_spectrum_specialization_existence_valuation_specialization_derivations_3
    valuation_specialization_derivations.main_theorem_instance_valuation_specialization_derivations valuation_specialization_derivations.integral_closure_valuation_bundle

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds

import Mathlib
import Proofs.galois_subgroup_conditions
import Proofs.valuation_height_bounds_3

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open NumberField Module
open E (vector_field_and_frame_conditions arc_relation_property)
open Cardinal

theorem alg_closed_field_extension_embedding {R K L : Type} [Field R] [Countable R] [Field K] [Field L] [Algebra R K]
    [IsAlgClosed K] [IsAlgClosed L] (hK : ℵ₀ < #K) (hKL : #K = #L) (f : R →+* L) :
    ∃ σ : K ≃+* L, ∀ x, σ (algebraMap R K x) = f x := by
  let _ : Algebra R L := f.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 (algebraMap R K).injective
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 (algebraMap R L).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have h1 : #K = #s := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 hK
  have h2 : #L = #t := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    Cardinal.mk_le_aleph0 (hKL ▸ hK)
  obtain ⟨e⟩ := Cardinal.eq.1 (h1.symm.trans (hKL.trans h2))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let g : Algebra.adjoin R (Set.range ((↑) : s → K)) ≃ₐ[R] Algebra.adjoin R (Set.range ((↑) : t → L)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K L g.toRingEquiv, fun x => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap K L g.toRingEquiv (algebraMap R _ x)
  rw [← IsScalarTower.algebraMap_apply] at h
  rw [h]
  show algebraMap _ L (g (algebraMap R _ x)) = f x
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  rfl

theorem number_field_is_countable_valuation_integrality_spectral_2 (k : vector_field_and_frame_conditions) [NumberField k] : Countable k :=
  (Module.finBasis ℚ k).equivFun.injective.countable

theorem number_field_index_equals_degree (k : vector_field_and_frame_conditions) [NumberField k] : (bounded_chart_structure k).index = finrank ℚ k := by
  have := number_field_is_countable_valuation_integrality_spectral_2 k
  let F : fixed_weight_structure → (k →ₐ[ℚ] ℂ) := fun σ => ((σ : ℂ →+* ℂ).toRatAlgHom).comp (IsScalarTower.toAlgHom ℚ k ℂ)
  have hF : ∀ a b : fixed_weight_structure, F a = F b ↔ a⁻¹ * b ∈ bounded_chart_structure k := by
    intro a b
    show F a = F b ↔ a⁻¹ * b ∈ fixingSubgroup fixed_weight_structure (k : Set ℂ)
    rw [mem_fixingSubgroup_iff]
    constructor
    · intro h y hy
      have h' : a y = b y := AlgHom.congr_fun h ⟨y, hy⟩
      show a.symm (b y) = y
      rw [← h', a.symm_apply_apply]
    · intro h
      ext y
      have h' : a.symm (b y) = y := h y y.2
      show a y = b y
      exact (congrArg a h').symm.trans (a.apply_symm_apply _)
  have hsurj : Function.Surjective F := by
    intro φ
    obtain ⟨σ, hσ⟩ := alg_closed_field_extension_embedding (R := k) (K := ℂ) (L := ℂ)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl φ.toRingHom
    exact ⟨σ, AlgHom.ext fun y => hσ y⟩
  let e : fixed_weight_structure ⧸ bounded_chart_structure k ≃ (k →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective (Quotient.lift F fun a b h => (hF a b).2 (QuotientGroup.leftRel_apply.1 h))
      ⟨fun x y => Quotient.inductionOn₂ x y fun a b h => QuotientGroup.eq.2 ((hF a b).1 h),
       fun φ => let ⟨σ, h⟩ := hsurj φ; ⟨QuotientGroup.mk σ, h⟩⟩
  rw [Subgroup.index, Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

def galois_group_to_complex_automorphism : fixed_weight_structure →* (ℂ ≃ₐ[ℚ] ℂ) where
  toFun σ := RingEquiv.toRatAlgEquiv σ
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

abbrev normal_closure_in_complex (k : vector_field_and_frame_conditions) : vector_field_and_frame_conditions := IntermediateField.normalClosure ℚ k ℂ

instance normal_closure_is_normal_valuation_integrality_spectral (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] : Normal ℚ (normal_closure_in_complex k) :=
  (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := ℚ) (K := k) (L := ℂ)
    fun _ => IsAlgClosed.splits _).normal

def galois_action_on_normal_closure (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] : fixed_weight_structure →* (normal_closure_in_complex k ≃ₐ[ℚ] normal_closure_in_complex k) :=
  (AlgEquiv.restrictNormalHom (normal_closure_in_complex k)).comp galois_group_to_complex_automorphism

theorem restricted_galois_action_agrees (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] (σ : fixed_weight_structure) (x : normal_closure_in_complex k) :
    ((galois_action_on_normal_closure k σ x : normal_closure_in_complex k) : ℂ) = σ x :=
  AlgEquiv.restrictNormalHom_apply (normal_closure_in_complex k) (galois_group_to_complex_automorphism σ) x

theorem power_growth_bound_valuation_integrality_spectral (c₁ e : ℕ) : ∃ C : ℕ, 5 ≤ C ∧ ∀ A : ℝ, 2 ≤ A → ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ e ≤ A ^ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * c₁ + e + 3 := ⟨_, rfl⟩
  have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have blocks_eq := Nat.mul_le_mul h2 h2
  have hC : (2 * t + 1) * c₁ + e ≤ 4 ^ t := by rw [h4]; nlinarith
  have h_size_bound : 64 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ t by omega))
  have h5 : 5 + 4 ^ t ≤ 2 ^ (2 * t + 1) := by
    have : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
    omega
  refine ⟨4 ^ t, by omega, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ A := by linarith
  calc ((5 + 4 ^ t : ℕ) : ℝ) ^ c₁ * A ^ e ≤ ((2 : ℝ) ^ (2 * t + 1)) ^ c₁ * A ^ e := by
        gcongr; exact_mod_cast h5
    _ ≤ (A ^ (2 * t + 1)) ^ c₁ * A ^ e := by gcongr
    _ = A ^ ((2 * t + 1) * c₁ + e) := by rw [← pow_mul, ← pow_add]
    _ ≤ A ^ (4 ^ t) := pow_le_pow_right₀ hA1 hC

theorem fixed_subgroup_is_number_field (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] (N : Subgroup fixed_weight_structure) :
    ∃ L : vector_field_and_frame_conditions, ∀ x, x ∈ L ↔ x ∈ normal_closure_in_complex k ∧ ∀ σ ∈ N, σ x = x := by
  refine ⟨(IntermediateField.fixedField (N.map (galois_action_on_normal_closure k))).map (normal_closure_in_complex k).val, fun x => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 h
    rw [IntermediateField.mem_fixedField_iff] at hy
    exact ⟨y.2, fun σ hσ => (restricted_galois_action_agrees k σ y).symm.trans (congrArg Subtype.val (hy _ ⟨σ, hσ, rfl⟩))⟩
  · rintro ⟨hx, hfix⟩
    refine (IntermediateField.mem_map _).2 ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    rintro f ⟨σ, hσ, rfl⟩
    exact Subtype.ext ((restricted_galois_action_agrees k σ _).trans (hfix σ hσ))

theorem galois_correspondence_membership (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] (N : Subgroup fixed_weight_structure) (transition_bound : bounded_chart_structure k ≤ N) (ρ : fixed_weight_structure)
    (hρ : ∀ x ∈ normal_closure_in_complex k, (∀ σ ∈ N, σ x = x) → ρ x = x) : ρ ∈ N := by
  have h1 : galois_action_on_normal_closure k ρ ∈ IntermediateField.fixingSubgroup
      (IntermediateField.fixedField (N.map (galois_action_on_normal_closure k))) := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    apply Subtype.ext
    rw [restricted_galois_action_agrees]
    exact hρ x x.2 fun σ hσ => (restricted_galois_action_agrees k σ x).symm.trans (congrArg Subtype.val (hx _ ⟨σ, hσ, rfl⟩))
  rw [IntermediateField.fixingSubgroup_fixedField] at h1
  obtain ⟨n, hn, h_neg_mem⟩ := Subgroup.mem_map.1 h1
  have h2 : n⁻¹ * ρ ∈ N := transition_bound ((mem_fixingSubgroup_iff fixed_weight_structure).2 fun y hy => by
    have is_step_fn : y ∈ normal_closure_in_complex k := IntermediateField.le_normalClosure k hy
    have e1 := restricted_galois_action_agrees k n ⟨y, is_step_fn⟩
    have e2 := restricted_galois_action_agrees k ρ ⟨y, is_step_fn⟩
    rw [h_neg_mem] at e1
    show n.symm (ρ y) = y
    rw [← e2, e1, n.symm_apply_apply])
  simpa using N.mul_mem hn h2

theorem fixed_field_is_galois_valuation_integrality_spectral {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (H : Subgroup (E ≃ₐ[F] E)) : IsGalois (IntermediateField.fixedField H) E := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [← Nat.card_congr (IntermediateField.fixingSubgroupEquiv (IntermediateField.fixedField H)).toEquiv,
    IntermediateField.fixingSubgroup_fixedField, IntermediateField.finrank_fixedField_eq_card]

def automorphism_as_fixed_field_equiv {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) :
    E ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers g)] E :=
  AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun x => by
    have := x.2
    rw [IntermediateField.mem_fixedField_iff] at this
    exact this g (Subgroup.mem_zpowers g)

theorem field_automorphism_apply_simplification {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) (x : E) :
    automorphism_as_fixed_field_equiv g x = g x := rfl

theorem commutative_derivation_property_main_result (h_charpoly_eval : arc_relation_property) (term_uuwffn : diophantine_valuation_approximation.arith_frob_at_existence) (hD : _root_.matrix_quadratic_form_bounds.number_theoretic_transfer.subfield_integral_element) (hR : _root_.matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n) : bounded_conjugate_existence := by
  classical
  obtain ⟨c₁, hc₁⟩ := h_charpoly_eval
  obtain ⟨c₂, hc₂⟩ := hD
  obtain ⟨C, denom_clearing, hCA⟩ := power_growth_bound_valuation_integrality_spectral c₁ ((c₂ + 2) * c₁)
  refine ⟨C, fun N τ r 𝓑 hO hτ hr hU => ?_⟩
  obtain ⟨k, hkf, transition_bound⟩ := hO
  have main_result_q_submodule_and_formal_series : NumberField k := ⟨⟩
  obtain ⟨L, vec_mem_adjoin_range⟩ := fixed_subgroup_is_number_field k N
  have h_shift_integrality : ∀ σ ∈ N, ∀ y ∈ L, σ y = y := fun σ hσ y hy => ((vec_mem_adjoin_range y).1 hy).2 σ hσ
  have h_extend_scalars_2 : L ≤ normal_closure_in_complex k := fun y hy => ((vec_mem_adjoin_range y).1 hy).1
  have spectral_diophantine_witness : FiniteDimensional ℚ L :=
    Module.Finite.of_injective (IntermediateField.inclusion h_extend_scalars_2).toLinearMap
      fun a b h => (IntermediateField.inclusion h_extend_scalars_2).toRingHom.injective h
  have struct_factor_bound_def : NumberField L := ⟨⟩
  have h_intro_24 : N ≤ bounded_chart_structure L := fun σ hσ => (mem_fixingSubgroup_iff fixed_weight_structure).2 fun y hy => h_shift_integrality σ hσ y hy
  have valuation_bound_submodule_2 : N.index ≠ 0 := by
    intro h
    have := Subgroup.index_dvd_of_le transition_bound
    rw [number_field_index_equals_degree k, h] at this
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' (Nat.eq_zero_of_zero_dvd this)
  have hidx : finrank ℚ L ≤ N.index := by
    have := Subgroup.index_dvd_of_le h_intro_24
    rw [number_field_index_equals_degree L] at this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero valuation_bound_submodule_2) this
  have h_eigenspace_inv : ∀ (σ : fixed_weight_structure) (x : ℂ), x ∈ normal_closure_in_complex k → σ x ∈ normal_closure_in_complex k := fun σ x hx =>
    (restricted_galois_action_agrees k σ ⟨x, hx⟩) ▸ (galois_action_on_normal_closure k σ ⟨x, hx⟩).2
  have term_tgmvtv : ∀ x ∈ L, τ⁻¹ x ∈ L := by
    intro x hx
    obtain ⟨h_extra_41, hfix⟩ := (vec_mem_adjoin_range x).1 hx
    refine (vec_mem_adjoin_range _).2 ⟨h_eigenspace_inv _ _ h_extra_41, fun σ hσ => ?_⟩
    have h1 : τ (σ (τ⁻¹ x)) = x := hfix _ (hτ σ hσ)
    calc σ (τ⁻¹ x) = τ⁻¹ (τ (σ (τ⁻¹ x))) := (τ.symm_apply_apply _).symm
      _ = τ⁻¹ x := by rw [h1]
  let range_characterization_of_embedding : L →+* L :=
    { toFun := fun x => ⟨τ⁻¹ x, term_tgmvtv x x.2⟩
      map_one' := Subtype.ext (map_one (τ⁻¹ : fixed_weight_structure))
      map_mul' := fun x y => Subtype.ext (map_mul (τ⁻¹ : fixed_weight_structure) (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (map_zero (τ⁻¹ : fixed_weight_structure))
      map_add' := fun x y => Subtype.ext (map_add (τ⁻¹ : fixed_weight_structure) (x : ℂ) (y : ℂ)) }
  let φ : L →ₐ[ℚ] L := range_characterization_of_embedding.toRatAlgHom
  let u : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ (AlgHom.bijective φ)
  let σ₀ : L ≃ₐ[ℚ] L := u.symm
  have h_convolution : ∀ y : L, ((σ₀ y : L) : ℂ) = τ y := by
    intro y
    have e1 : τ⁻¹ ((σ₀ y : L) : ℂ) = y := congrArg Subtype.val (u.apply_symm_apply y)
    calc ((σ₀ y : L) : ℂ) = τ (τ⁻¹ ((σ₀ y : L) : ℂ)) := (τ.apply_symm_apply _).symm
      _ = τ y := by rw [e1]
  let cyclotomic_field_class := IntermediateField.fixedField (Subgroup.zpowers σ₀)
  have h_number_field_2 : NumberField cyclotomic_field_class := ⟨⟩
  have l_prime_exists : IsGalois cyclotomic_field_class L := fixed_field_is_galois_valuation_integrality_spectral _
  let σ : L ≃ₐ[cyclotomic_field_class] L := automorphism_as_fixed_field_equiv σ₀
  set A : ℝ := (N.index : ℝ) + Real.log r + 𝓑.card + 2 with hA
  set X : ℝ := A ^ C with hX
  obtain ⟨h_frobenius_limit, h_finset_filter⟩ : ∃ s : Finset ℕ, s = 𝓑.filter (fun b : ℕ => 0 < b ∧ (b : ℝ) ≤ X) := ⟨_, rfl⟩
  have mem_iff_bset : ∀ b, b ∈ h_frobenius_limit ↔ b ∈ 𝓑 ∧ 0 < b ∧ (b : ℝ) ≤ X := fun b => by rw [h_finset_filter, Finset.mem_filter]
  obtain ⟨r', hr'⟩ : ∃ m : ℕ, m = r * (discr L).natAbs * ∏ b ∈ h_frobenius_limit, b := ⟨_, rfl⟩
  have moller_character_formula : 0 < (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hP : 0 < ∏ b ∈ h_frobenius_limit, b := Finset.prod_pos fun b hb => ((mem_iff_bset b).1 hb).2.1
  have h_ne_zero_7 : (0 : ℕ) < r' := hr' ▸ Nat.mul_pos (Nat.mul_pos hr moller_character_formula) hP
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, h_coeff_product, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := hc₁ cyclotomic_field_class L σ r' h_ne_zero_7
  have h_discr_dvd : (discr L).natAbs ∣ r' := ⟨r * ∏ b ∈ h_frobenius_limit, b, by rw [hr']; ring⟩
  have hpd : ¬ (p : ℤ) ∣ discr L := fun h => hpr ((Int.natCast_dvd.1 h).trans h_discr_dvd)
  obtain ⟨v, h_aeval_eq_4, boolean_component_weight, -, -⟩ := term_uuwffn cyclotomic_field_class L (algebraMap L ℂ) σ p Q hp hpd hQ hnorm h_coeff_product
  have hρ : τ⁻¹ * v.σ ∈ N := galois_correspondence_membership k N transition_bound _ fun x h_extra_41 hfix => by
    have hxL : x ∈ L := (vec_mem_adjoin_range x).2 ⟨h_extra_41, hfix⟩
    have e' : v.σ x = τ x := (boolean_component_weight ⟨x, hxL⟩).trans (h_convolution ⟨x, hxL⟩)
    change τ.symm (v.σ x) = x
    rw [e', τ.symm_apply_apply]
  have h_diff_det_hyp : ∀ ℓ ∈ (discr L).natAbs.primeFactors, ℓ ∈ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    obtain ⟨mem_prime_factors, h_has_deriv_at_2, -⟩ := hℓ
    refine ⟨mem_prime_factors, ?_, hr.ne'⟩
    by_contra hnd
    obtain ⟨O, σ', h0, hI, a, ha, kernel_nonzero⟩ := hR L ℓ mem_prime_factors (Int.natCast_dvd.2 h_has_deriv_at_2)
    exact kernel_nonzero (h_shift_integrality σ' (hU ℓ O σ' mem_prime_factors hnd h0 hI) a ha)
  have hS : ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ ≤ Real.log r := by
    have lift_exists : ∀ ℓ ∈ r.primeFactors, ℓ ≠ 0 := fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).ne_zero
    calc _ ≤ ∑ ℓ ∈ r.primeFactors, Real.log ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg h_diff_det_hyp fun ℓ _ _ => Real.log_natCast_nonneg ℓ
      _ = Real.log ((∏ ℓ ∈ r.primeFactors, ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro ℓ hℓ
          exact Nat.cast_ne_zero.2 (lift_exists ℓ hℓ)
      _ ≤ Real.log r := Real.log_le_log
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 lift_exists)))
          (Nat.cast_le.2 (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)))
  have hS0 : 0 ≤ ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ :=
    Finset.sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have log_r_nonneg : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have h_index_pos : (0 : ℝ) ≤ N.index := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ 𝓑.card := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have log_r_le_a : Real.log r ≤ A := by linarith
  have hcard : (𝓑.card : ℝ) ≤ A := by linarith
  have hnA : (finrank ℚ L : ℝ) ≤ A := by
    have : (finrank ℚ L : ℝ) ≤ N.index := by exact_mod_cast hidx
    linarith
  have h_ideal_span_log_bound : 0 ≤ Real.log A := Real.log_nonneg hA1
  have height_log_bound_2 : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_log_nonneg_24 : Real.log |(discr L : ℝ)| ≤ A ^ (c₂ + 1) := by
    refine (hc₂ L).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnA _) (hS.trans log_r_le_a) hS0 (by positivity)
  have log_d_plus_two_nonneg : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    exact_mod_cast this
  have h_log_r_eq : Real.log r' = Real.log r + Real.log |(discr L : ℝ)| + ∑ b ∈ h_frobenius_limit, Real.log b := by
    have e1 : ((r' : ℕ) : ℝ) = (r : ℝ) * |(discr L : ℝ)| * ∏ b ∈ h_frobenius_limit, (b : ℝ) := by
      rw [hr']; push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
    have n1 : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have shift_two : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
    have degree_triple : ∀ b ∈ h_frobenius_limit, (b : ℝ) ≠ 0 := fun b hb => Nat.cast_ne_zero.2 ((mem_iff_bset b).1 hb).2.1.ne'
    rw [e1, Real.log_mul (mul_ne_zero n1 shift_two) (Finset.prod_ne_zero_iff.2 degree_triple), Real.log_mul n1 shift_two,
      Real.log_prod degree_triple]
  have h_sum_mult_log : ∑ b ∈ h_frobenius_limit, Real.log b ≤ 𝓑.card * (C * Real.log A) := by
    calc ∑ b ∈ h_frobenius_limit, Real.log b ≤ ∑ b ∈ h_frobenius_limit, Real.log X := Finset.sum_le_sum fun b hb =>
          Real.log_le_log (Nat.cast_pos.2 ((mem_iff_bset b).1 hb).2.1) ((mem_iff_bset b).1 hb).2.2
      _ = h_frobenius_limit.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 𝓑.card * (C * Real.log A) := by
          rw [hX, Real.log_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_finset_filter ▸ Finset.card_filter_le _ _)
            (mul_nonneg (Nat.cast_nonneg _) h_ideal_span_log_bound)
  have h_sigma_3 : A ≤ A ^ (c₂ + 2) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have pow_mono_x : A ^ (c₂ + 1) ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have d_plus_one_sq : A ^ 2 ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSig : (𝓑.card : ℝ) * (C * Real.log A) ≤ C * A ^ (c₂ + 2) := by
    calc (𝓑.card : ℝ) * (C * Real.log A) ≤ A * (C * A) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left height_log_bound_2 (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) h_ideal_span_log_bound) (by linarith)
      _ = C * A ^ 2 := by ring
      _ ≤ C * A ^ (c₂ + 2) := mul_le_mul_of_nonneg_left d_plus_one_sq (Nat.cast_nonneg _)
  have commutator_in_r : (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 ≤
      ((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2) := by
    rw [h_log_r_eq]
    push_cast
    nlinarith
  have b_pos_2 : 0 ≤ (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 := by
    have := Real.log_natCast_nonneg r'
    positivity
  have hpX : (p : ℝ) ≤ X := by
    calc (p : ℝ) ≤ ((finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2) ^ c₁ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure
      _ ≤ (((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2)) ^ c₁ := pow_le_pow_left₀ b_pos_2 commutator_in_r _
      _ = ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ ((c₂ + 2) * c₁) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ C := hCA A hA2
  refine ⟨p, v, h_aeval_eq_4, fun h => hpr (h.trans ⟨(discr L).natAbs * ∏ b ∈ h_frobenius_limit, b, by rw [hr']; ring⟩),
    fun hb => hpr ((Finset.dvd_prod_of_mem (fun b : ℕ => b) ((mem_iff_bset p).2 ⟨hb, hp.pos, hpX⟩)).trans
      ⟨r * (discr L).natAbs, by rw [hr']; ring⟩), hρ, hpX⟩

end almost_complex_lattice_automorphic.valuation_integrality_spectral

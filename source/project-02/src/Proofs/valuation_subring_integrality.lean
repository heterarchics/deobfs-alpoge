import Proofs.hensel_dvr_implications
import Proofs.homogeneous_invariant_map

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.valuation_subring_integrality
open integral_covering_and_lifting IsDedekindDomain HeightOneSpectrum


theorem ring_iff_finite_sum_expansion {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (t : K) :
    t ∈ valuationSubringAtPrime K v.maximalIdeal ↔ v t ≤ 1 := by
  rw [valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
    ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  rw [adicAbv_def]
  simp only [NNReal.coe_le_one]
  exact (WithZeroMulInt.toNNReal_le_one_iff (one_lt_absNorm_nnreal _)).symm

theorem is_unit_subring_iff {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (t : valuationSubringAtPrime K v.maximalIdeal) : IsUnit t ↔ v (t : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (ring_iff_finite_sum_expansion v _).1 u.1.2
    have h2 := (ring_iff_finite_sum_expansion v _).1 u.2.2
    have h3 : v ((u.1 : K)) * v ((u.2 : K)) = 1 := by
      rw [← map_mul]
      have : ((u.1 : K)) * (u.2 : K) = 1 := by
        exact_mod_cast congrArg (fun s : valuationSubringAtPrime K v.maximalIdeal => (s : K)) u.val_inv
      rw [this, map_one]
    have h0 : 0 ≤ v ((u.1 : K)) := by positivity
    have k_nonneg : 0 ≤ v ((u.2 : K)) := by positivity
    nlinarith
  · intro h
    have ht : (t : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    have hinv : (t : K)⁻¹ ∈ valuationSubringAtPrime K v.maximalIdeal := by
      rw [ring_iff_finite_sum_expansion, map_inv₀, h, inv_one]
    refine ⟨⟨t, ⟨_, hinv⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [ht]

theorem mem_maximal_ideal_iff_val_lt_one_valuation_subring_integrality_4 {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (t : valuationSubringAtPrime K v.maximalIdeal) :
    t ∈ IsLocalRing.maximalIdeal (valuationSubringAtPrime K v.maximalIdeal) ↔ v (t : K) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, is_unit_subring_iff]
  have := (ring_iff_finite_sum_expansion v _).1 t.2
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h h'; exact (ne_of_lt h) h'

theorem valuation_subring_is_discrete_valuation_subring_integrality_4 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsDiscreteValuationRing (valuationSubringAtPrime K v.maximalIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) v.maximalIdeal.ne_bot _

theorem residue_field_finite_module {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    Finite (IsLocalRing.ResidueField (valuationSubringAtPrime K v.maximalIdeal)) :=
  Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal v.maximalIdeal.asIdeal
    (valuationSubringAtPrime K v.maximalIdeal)).toEquiv

theorem map_preserves_property_valuation_subring_integrality_4 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : quotient_etale_pderiv_vanishing R) (h : derivation_formally_unramified G) :
    derivation_formally_unramified (map f G) := by
  intro L _ _ x y i hx hy h0 hg hh
  let _ : Algebra R L := ((algebraMap S L).comp f).toAlgebra
  have key : ∀ p : quotient_etale_pderiv_vanishing R, aeval x (map f p) = aeval x p := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    rfl
  refine h L x y i hx hy ?_ ?_ ?_
  · rwa [← key]
  · funext j
    have := congrFun hg j
    simp only [braid_vector, Pi.zero_apply] at this ⊢
    rwa [pderiv_map, key] at this
  · intro j hj
    have := hh j hj
    simpa only [pderiv_map, key] using this

theorem integral_mul_valuation_subring_integrality_4 {K : Type} [Field K] (S : Subring K) {f g : K⸨X⸩} (hf : bounded_support_step (S : Set K) f)
    (hg : bounded_support_step (S : Set K) g) : bounded_support_step (S : Set K) (f * g) := by
  intro n
  rw [HahnSeries.coeff_mul]
  exact S.sum_mem fun nat_log_eval _ => S.mul_mem (hf _) (hg _)

theorem coeff_vanishing_add {K : Type} [Field K] (S : Subring K) {f g : K⸨X⸩} (hf : bounded_support_step (S : Set K) f)
    (hg : bounded_support_step (S : Set K) g) : bounded_support_step (S : Set K) (f + g) := by
  intro n
  rw [HahnSeries.coeff_add]
  exact S.add_mem (hf _) (hg _)

theorem integral_of_constant {K : Type} [Field K] (S : Subring K) {μ : K} (hμ : μ ∈ S) :
    bounded_support_step (S : Set K) (HahnSeries.C μ : K⸨X⸩) := by
  intro n
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs
  · exact hμ
  · exact S.zero_mem

theorem hahn_valuation_scaling_in_adjoin {K : Type} [Field K] (S : Subring K)
    (hS : ∀ r : K, r ∉ S → r⁻¹ ∈ S) {y z : K⸨X⸩} (hy : bounded_support_step (S : Set K) y)
    (hz : bounded_support_step (S : Set K) z) (f : K⸨X⸩) (hf : f ∈ Algebra.adjoin K {y, z}) :
    ∃ μ ∈ S, μ ≠ 0 ∧ bounded_support_step (S : Set K) (HahnSeries.C μ * f) := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    refine ⟨1, S.one_mem, one_ne_zero, ?_⟩
    rw [map_one, one_mul]
    rcases hg with rfl | rfl
    · exact hy
    · exact hz
  | algebraMap r =>
    rw [show algebraMap K K⸨X⸩ r = HahnSeries.C r from LaurentSeries.algebraMap_apply _ _]
    by_cases hr : r ∈ S
    · exact ⟨1, S.one_mem, one_ne_zero, by rw [map_one, one_mul]; exact integral_of_constant S hr⟩
    · have hr0 : r ≠ 0 := fun h => hr (h ▸ S.zero_mem)
      refine ⟨r⁻¹, hS r hr, inv_ne_zero hr0, ?_⟩
      rw [← map_mul, inv_mul_cancel₀ hr0]
      exact integral_of_constant S S.one_mem
  | add f g _ _ hf hg =>
    obtain ⟨μ, hμ, hμ0, hfμ⟩ := hf
    obtain ⟨ν, hν, h_nonneg_7, hgν⟩ := hg
    refine ⟨μ * ν, S.mul_mem hμ hν, mul_ne_zero hμ0 h_nonneg_7, ?_⟩
    have : HahnSeries.C (μ * ν) * (f + g) =
        HahnSeries.C ν * (HahnSeries.C μ * f) + HahnSeries.C μ * (HahnSeries.C ν * g) := by
      rw [map_mul]; ring
    rw [this]
    exact coeff_vanishing_add S (integral_mul_valuation_subring_integrality_4 S (integral_of_constant S hν) hfμ) (integral_mul_valuation_subring_integrality_4 S (integral_of_constant S hμ) hgν)
  | mul f g _ _ hf hg =>
    obtain ⟨μ, hμ, hμ0, hfμ⟩ := hf
    obtain ⟨ν, hν, h_nonneg_7, hgν⟩ := hg
    refine ⟨μ * ν, S.mul_mem hμ hν, mul_ne_zero hμ0 h_nonneg_7, ?_⟩
    have : HahnSeries.C (μ * ν) * (f * g) = (HahnSeries.C μ * f) * (HahnSeries.C ν * g) := by
      rw [map_mul]; ring
    rw [this]
    exact integral_mul_valuation_subring_integrality_4 S hfμ hgν

theorem hahn_relation_scalar_invariance {K : Type} [Field K] {G : quotient_etale_pderiv_vanishing K} {x : Fin 3 → K} {X : Fin 3 → K⸨X⸩} {ρ : K⸨X⸩}
    (h : hensel_lift_data G x X ρ) {b : K} (hb : b ≠ 0) :
    hensel_lift_data (C b * G) x X (HahnSeries.C b⁻¹ * ρ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc : ∀ n, (HahnSeries.C b⁻¹ * ρ).coeff n = b⁻¹ * ρ.coeff n := by
    intro n; rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · rw [map_mul, h1, mul_zero]
  · intro n hn; rw [hc, h3 n hn, mul_zero]
  · rw [hc]; exact (isUnit_iff_ne_zero.2 (inv_ne_zero hb)).mul h4
  · rw [h5]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, braid_vector, pderiv_C_mul, map_mul, aeval_C]
    rw [show algebraMap K K⸨X⸩ b = HahnSeries.C b from LaurentSeries.algebraMap_apply _ _]
    rw [mul_comm (HahnSeries.C b⁻¹) ρ, mul_assoc ρ, ← mul_assoc (HahnSeries.C b⁻¹), ← map_mul,
      inv_mul_cancel₀ hb, map_one, one_mul]

theorem inverse_series_map_injective {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : quotient_etale_pderiv_vanishing R) : φ (gen_element_of_index_schanuel_main_existence Δ G) = gen_element_of_index_schanuel_main_existence Δ (map φ G) := by
  simp only [gen_element_of_index_schanuel_main_existence, coeff_map]
  exact MvPolynomial.comp_aeval_apply _ φ.toIntAlgHom Δ

theorem scaled_homogeneous_property_preserved {K L' : Type} [Field K] [Field L'] (φ : K →+* L') {G : quotient_etale_pderiv_vanishing K}
    (hs : nonzero_solution_implies_nonvanishing_jacobian G) {a : K} (ha : a ≠ 0) : nonzero_solution_implies_nonvanishing_jacobian (map φ (C a * G)) := by
  intro L _ ρ x h1 h2
  have hρ : ρ (φ a) ≠ 0 := by simp [ha]
  apply hs L (ρ.comp φ) x
  · rw [eval₂_map, eval₂_mul, eval₂_C] at h1
    exact (mul_eq_zero.1 h1).resolve_left hρ
  · intro i
    have := h2 i
    rw [pderiv_map, eval₂_map, pderiv_C_mul, eval₂_mul, eval₂_C] at this
    exact (mul_eq_zero.1 this).resolve_left hρ

theorem valuation_integrality_monotone {K : Type} [Field K] {S T : Set K} {f : K⸨X⸩} (hf : bounded_support_step S f) (h : S ⊆ T) : bounded_support_step T f :=
  fun n => h (hf n)

theorem valuation_bound_for_adjoined_hahn_series {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : delta_polynomial_smooth_singularity_equivalence δ Δ)
    (power_series_lift_along_injection : adelic_structure.conductor_properties_conjecture) (fs : integrality_resultants) (charpoly_transfer_corollary : counting_bound_axioms)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) (frame_derivative_formula : v ∈ adelic_structure.gen_set_at_j E {w})
    (G : quotient_etale_pderiv_vanishing F) (hG : G.IsHomogeneous δ) (hs : nonzero_solution_implies_nonvanishing_jacobian G) (a : F) (ha : ∀ m, w (a * G.coeff m) ≤ 1)
    (x : Fin 3 → E) (hx : x ≠ 0) (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩)
    (hb : hensel_lift_data (map (algebraMap F E) G) x X' ρ') (hc : c ≠ 0)
    (c_le_x : ∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) (hy : bounded_support_step {t | v t ≤ 1} y)
    (hz : bounded_support_step {t | v t ≤ 1} z) :
    ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a)) ^ 2 *
        v (algebraMap F E (gen_element_of_index_schanuel_main_existence Δ (C a * G))) ≤ 1 ∧
      ((∀ s t : F, w s < 1 → w t < 1 → gen_element_of_index_schanuel_main_existence Δ (C a * G) ≠ s * t) →
        (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a) ≤ 1) := by
  classical
  by_cases ha0 : a = 0
  · subst ha0
    simp
  have := valuation_subring_is_discrete_valuation_subring_integrality_4 v
  have := valuation_subring_is_discrete_valuation_subring_integrality_4 w
  have := residue_field_finite_module w
  set valuation_subring_def_valuation_subring_approximation_5 := valuationSubringAtPrime F w.maximalIdeal
  set CompatibleResidueMapClass := valuationSubringAtPrime E v.maximalIdeal
  have hle : ∀ t : F, v (algebraMap F E t) ≤ 1 ↔ w t ≤ 1 := fun t => ((power_series_lift_along_injection.2.2.1 F E).2.2 w v frame_derivative_formula t).1
  have heq1 : ∀ t : F, v (algebraMap F E t) = 1 ↔ w t = 1 := fun t => ((power_series_lift_along_injection.2.2.1 F E).2.2 w v frame_derivative_formula t).2
  let ι : valuation_subring_def_valuation_subring_approximation_5 →+* CompatibleResidueMapClass := ((algebraMap F E).comp valuation_subring_def_valuation_subring_approximation_5.subtype).codRestrict CompatibleResidueMapClass
    (fun t => (ring_iff_finite_sum_expansion v _).2 ((hle t).2 ((ring_iff_finite_sum_expansion w _).1 t.2)))
  have hι : ∀ t : valuation_subring_def_valuation_subring_approximation_5, ((ι t : CompatibleResidueMapClass) : E) = algebraMap F E t := fun t => rfl
  have : IsLocalHom ι := ⟨fun t ht => by
    rw [is_unit_subring_iff v, hι] at ht
    rw [is_unit_subring_iff w]
    exact (heq1 _).1 ht⟩
  have h_deg : ∀ m, (C a * G).coeff m ∈ valuation_subring_def_valuation_subring_approximation_5 := fun m => by
    rw [coeff_C_mul, ring_iff_finite_sum_expansion]; exact ha m
  let index_type_a_index_type_construction : quotient_etale_pderiv_vanishing valuation_subring_def_valuation_subring_approximation_5 := ∑ m ∈ (C a * G).support, monomial m (⟨(C a * G).coeff m, h_deg m⟩ : valuation_subring_def_valuation_subring_approximation_5)
  have h_coeff_eq_7 : ∀ m, ((index_type_a_index_type_construction.coeff m : valuation_subring_def_valuation_subring_approximation_5) : F) = (C a * G).coeff m := fun m => by
    simp only [index_type_a_index_type_construction, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff] at h
      simp [h]
  have h_poly_weight_bounded : map (algebraMap valuation_subring_def_valuation_subring_approximation_5 F) index_type_a_index_type_construction = C a * G := by
    ext m; rw [coeff_map]; exact h_coeff_eq_7 m
  have h_obtained_15 : (C a * G).IsHomogeneous δ := by simpa using (isHomogeneous_C (Fin 3) a).mul hG
  have h_is_homogeneous_2 : index_type_a_index_type_construction.IsHomogeneous δ := by
    intro m hm
    exact h_obtained_15 (fun h0 => hm (Subtype.ext (by rw [h_coeff_eq_7, h0]; rfl)))
  have h_map_eq_3 : map (algebraMap CompatibleResidueMapClass E) (map ι index_type_a_index_type_construction) = map (algebraMap F E) (C a * G) := by
    rw [map_map, ← h_poly_weight_bounded, map_map]; rfl
  have complex_sign_to_zmod2 : algebraMap CompatibleResidueMapClass E (gen_element_of_index_schanuel_main_existence Δ (map ι index_type_a_index_type_construction)) = algebraMap F E (gen_element_of_index_schanuel_main_existence Δ (C a * G)) := by
    rw [inverse_series_map_injective, h_map_eq_3, ← inverse_series_map_injective]
  have h_witness_2 : nonzero_solution_implies_nonvanishing_jacobian (map (algebraMap F E) (C a * G)) := scaled_homogeneous_property_preserved _ hs ha0
  have h_valuation_bound_6 : (map (algebraMap F E) (C a * G)).IsHomogeneous δ := h_obtained_15.map _
  have kernel_nonzero : gen_element_of_index_schanuel_main_existence Δ (map ι index_type_a_index_type_construction) ≠ 0 := by
    intro h0
    have h1 := complex_sign_to_zmod2
    rw [h0, map_zero, inverse_series_map_injective] at h1
    exact discriminant_invariant_scaling.v_map_nonzero_homogeneous (by omega) hΔ _ h_valuation_bound_6 h_witness_2 h1.symm
  have h_root_set : algebraMap F E a ≠ 0 := (map_ne_zero _).2 ha0
  have commutator_in_r : hensel_lift_data (map (algebraMap CompatibleResidueMapClass E) (map ι index_type_a_index_type_construction)) x X'
      (HahnSeries.C (algebraMap F E a)⁻¹ * ρ') := by
    rw [h_map_eq_3, map_mul, map_C]; exact hahn_relation_scalar_invariance hb h_root_set
  have h_inv_submult : ∀ r : E, r ∉ CompatibleResidueMapClass.toSubring → r⁻¹ ∈ CompatibleResidueMapClass.toSubring :=
    fun r hr => (CompatibleResidueMapClass.mem_or_inv_mem r).resolve_left hr
  have hsub : {t : E | v t ≤ 1} ⊆ (CompatibleResidueMapClass.toSubring : Set E) := fun t ht => (ring_iff_finite_sum_expansion v t).2 ht
  choose μ hμ hμ0 h_aeval_det using fun j => hahn_valuation_scaling_in_adjoin CompatibleResidueMapClass.toSubring h_inv_submult (valuation_integrality_monotone hy hsub)
    (valuation_integrality_monotone hz hsub) _ (c_le_x j)
  have hrange : (CompatibleResidueMapClass.toSubring : Set E) ⊆ ((algebraMap CompatibleResidueMapClass E).range : Set E) := fun t ht => ⟨⟨t, ht⟩, rfl⟩
  have hW : ∀ j, bounded_support_step ((algebraMap CompatibleResidueMapClass E).range : Set E) (HahnSeries.C (∏ k, μ k) * c * X' j) := by
    intro j
    refine valuation_integrality_monotone ?_ hrange
    have : HahnSeries.C (∏ k, μ k) * c * X' j =
        HahnSeries.C (∏ k ∈ Finset.univ.erase j, μ k) * (HahnSeries.C (μ j) * (c * X' j)) := by
      rw [← Finset.prod_erase_mul Finset.univ μ (Finset.mem_univ j), map_mul]; ring
    rw [this]
    exact integral_mul_valuation_subring_integrality_4 _ (integral_of_constant _ (CompatibleResidueMapClass.toSubring.prod_mem fun k _ => hμ k)) (h_aeval_det j)
  have h_constant_bound : HahnSeries.C (∏ k, μ k) * c ≠ 0 :=
    mul_ne_zero (by simp [Finset.prod_ne_zero_iff, hμ0]) hc
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j => v (x j))
  have key := fs δ Δ hδ hΔ CompatibleResidueMapClass E (map ι index_type_a_index_type_construction) x X' (HahnSeries.C (algebraMap F E a)⁻¹ * ρ')
    (HahnSeries.C (∏ k, μ k) * c) i (h_is_homogeneous_2.map ι) kernel_nonzero hx commutator_in_r h_constant_bound hW
  have hR : ∀ t, t ∈ (algebraMap CompatibleResidueMapClass E).range → v t ≤ 1 := by
    rintro t ⟨s, rfl⟩; exact (ring_iff_finite_sum_expansion v _).1 s.2
  have h_coeff_zero_eq : (HahnSeries.C (algebraMap F E a)⁻¹ * ρ').coeff 0 = (algebraMap F E a)⁻¹ * ρ'.coeff 0 := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have group_convolution_form : v (x i ^ (δ - 3) * (HahnSeries.C (algebraMap F E a)⁻¹ * ρ').coeff 0) =
      (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a) := by
    rw [h_coeff_zero_eq, map_mul, map_pow, map_mul, map_inv₀, ← hi]; ring
  refine ⟨?_, fun h_valuation_prop_3 => ?_⟩
  · have h1 := hR _ key.1
    rwa [complex_sign_to_zmod2, map_mul, map_pow, group_convolution_form] at h1
  · have analytic_at_squared_norm : gen_element_of_index_schanuel_main_existence Δ index_type_a_index_type_construction ∉ IsLocalRing.maximalIdeal valuation_subring_def_valuation_subring_approximation_5 ^ 2 := by
      intro hm
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible valuation_subring_def_valuation_subring_approximation_5
      have h_mem_maximal_ideal : ϖ ∈ IsLocalRing.maximalIdeal valuation_subring_def_valuation_subring_approximation_5 := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hm
      obtain ⟨u, hu⟩ := hm
      have varpi_u_in_maximal : ϖ * u ∈ IsLocalRing.maximalIdeal valuation_subring_def_valuation_subring_approximation_5 := Ideal.mul_mem_right _ _ h_mem_maximal_ideal
      apply h_valuation_prop_3 (ϖ : F) ((ϖ * u : valuation_subring_def_valuation_subring_approximation_5) : F) ((mem_maximal_ideal_iff_val_lt_one_valuation_subring_integrality_4 w _).1 h_mem_maximal_ideal)
        ((mem_maximal_ideal_iff_val_lt_one_valuation_subring_integrality_4 w _).1 varpi_u_in_maximal)
      have h2 : algebraMap valuation_subring_def_valuation_subring_approximation_5 F (gen_element_of_index_schanuel_main_existence Δ index_type_a_index_type_construction) = gen_element_of_index_schanuel_main_existence Δ (C a * G) := by rw [inverse_series_map_injective, h_poly_weight_bounded]
      rw [← h2, ← hu]
      show (algebraMap valuation_subring_def_valuation_subring_approximation_5 F) (u * ϖ ^ 2) = algebraMap valuation_subring_def_valuation_subring_approximation_5 F ϖ * algebraMap valuation_subring_def_valuation_subring_approximation_5 F (ϖ * u)
      rw [map_mul, map_mul, map_pow]
      ring
    have h_formally_unramified := charpoly_transfer_corollary δ Δ hδ hΔ valuation_subring_def_valuation_subring_approximation_5 index_type_a_index_type_construction h_is_homogeneous_2 analytic_at_squared_norm
    have unramified_derivation : derivation_formally_unramified (map (IsLocalRing.residue CompatibleResidueMapClass) (map ι index_type_a_index_type_construction)) := by
      rw [map_map, ← IsLocalRing.ResidueField.map_comp_residue, ← map_map]
      exact map_preserves_property_valuation_subring_integrality_4 _ _ h_formally_unramified
    have h1 := hR _ (key.2 unramified_derivation)
    rwa [group_convolution_form] at h1

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.valuation_subring_integrality

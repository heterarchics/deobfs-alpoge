module
public import Proofs.smooth_adelic_approximation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds

open NumberField IsDedekindDomain

namespace kahler_differential_covering

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def k_hler_differential_exterior_map : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def k_hler_differential_exterior_linear : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (k_hler_differential_exterior_map L K L' K')

private lemma k_hler_differential_exterior_Multi (v : Fin g → Ω[K⁄L]) :
    k_hler_differential_exterior_linear L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [k_hler_differential_exterior_linear, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma k_hler_differential_exterior_smul (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    k_hler_differential_exterior_linear L K L' K' (k • x) = algebraMap K K' k • k_hler_differential_exterior_linear L K L' K' x := by
  rw [map_smul, algebraMap_smul]

end Transport

private lemma clear_denominator_algebraic_element {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {x : K} (hx : IsAlgebraic L x) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem
      (algebraMap L K (algebraMap (𝓞 L) L d) * x) := by
  let _ : Algebra (𝓞 L) K := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).toAlgebra
  have : IsScalarTower (𝓞 L) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors (𝓞 L)) x
      hx.isIntegral
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hint
  exact hint

private lemma clear_denominator_adjoin {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (S : Subring K)
    (hO : ∀ d : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L d) ∈ S) {s : Set K}
    (hs : ∀ x ∈ s, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S)
    {x : K} (hx : x ∈ Algebra.adjoin L s) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) r
    have hq' : algebraMap (𝓞 L) L q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q, nonZeroDivisors.ne_zero hq, ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ hq']
    exact hO p
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x + y) =
        algebraMap L K (algebraMap (𝓞 L) L d₂) * (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) +
          algebraMap L K (algebraMap (𝓞 L) L d₁) *
            (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (hO d₂) m₁) (mul_mem (hO d₁) m₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x * y) =
        (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) *
          (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact mul_mem m₁ m₂

private lemma integral_elem_in_valuation_subring_ext {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : ValuationSubring K) (hO : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) {x : K}
    (hx : ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem x) : x ∈ O := by
  let φ : 𝓞 L →+* O := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).codRestrict O.toSubring hO
  obtain ⟨p, hp, hpx⟩ := hx
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

private lemma k_hler_covering_criterion {L K ι : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : transcendence_basis_data_gaussian_theta_transformations L K g) (c : L) (hc : c ≠ 0) (S : ι → Subring K)
    (hcover : ∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) →
      ∃ k, S k ≤ O.toSubring)
    (h_deformation : ∀ k, differential_form_generated_by L (S k : Set K) (algebraMap L K c • m.canonical_kahler_generator L K)) :
    nonzero_conductor_element m := by
  refine ⟨L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb
  obtain ⟨hsq, -, -⟩ := hb
  have hsq_sum : ∀ x : L, algebraMap K K' (algebraMap L K x) = algebraMap L' K' (b x) :=
    fun x => RingHom.congr_fun hsq x
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => hsq_sum x
  refine ⟨b c, ?_, (map_ne_zero b).2 hc⟩
  simp only [integral_form_conductor_set, Set.mem_setOf_eq]
  intro O hO hR
  let V : ValuationSubring K' := { O.toSubring with mem_or_inv_mem' := hO.1 }
  have hV : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ V.comap (algebraMap K K') := by
    intro a
    rw [ValuationSubring.mem_comap, hsq_sum]
    exact hR (RingOfIntegers.mapRingHom b a)
  obtain ⟨k, hk⟩ := hcover _ hV
  obtain ⟨N, a, f, haf, hω⟩ := h_deformation k
  have h1 : k_hler_differential_exterior_linear L K L' K' (m.canonical_kahler_generator L K) = m.canonical_kahler_generator L' K' := by
    rw [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, k_hler_differential_exterior_smul, k_hler_differential_exterior_Multi]
    simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
  have h2 := congrArg (k_hler_differential_exterior_linear L K L' K') hω
  rw [k_hler_differential_exterior_smul, h1, map_sum, hsq_sum] at h2
  unfold differential_form_generated_by
  refine ⟨N, fun j => algebraMap K K' (a j), fun j i => algebraMap K K' (f j i),
    fun j => ⟨?_, fun i => ?_⟩, ?_⟩
  · exact ValuationSubring.mem_comap.1 (hk (haf j).1)
  · exact ValuationSubring.mem_comap.1 (hk ((haf j).2 i))
  · rw [h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [k_hler_differential_exterior_smul, k_hler_differential_exterior_Multi]
    simp only [KaehlerDifferential.map_D]

private lemma k_hler_multivariate_covering_criterion {M : ℕ} (hM : 0 < M) {L F : Type} [Field L] [NumberField L] [Field F]
    [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g)
    (hcov : ∀ O : ValuationSubring (intermediate_field_from_ratio hM ρ), ∃ b, ∀ c,
      normalized_evaluation hM ρ c / normalized_evaluation hM ρ b ∈ O)
    (h_deformation : ∀ b, ∃ (n : ℕ) (a : Fin n → intermediate_field_from_ratio hM ρ)
      (I : Fin n → Fin g → derivation_rank_kernel_structure g M), (∀ j, a j ∈ adjoin_algebraic_and_ratios hM ρ b) ∧
        m.canonical_kahler_generator L (intermediate_field_from_ratio hM ρ) = ∑ j, a j • exterior_power_from_kahler_derivations hM ρ b (I j)) :
    nonzero_conductor_element m := by
  choose n a I ha group_convolution_form using h_deformation
  have hsub : ∀ b, (Set.range fun c => normalized_evaluation hM ρ c / normalized_evaluation hM ρ b) ⊆
      (integral_closure_with_ratios hM ρ b : Set (intermediate_field_from_ratio hM ρ)) :=
    fun b => Set.subset_union_right.trans Subring.subset_closure
  have hint : ∀ b (d : 𝓞 L), algebraMap L (intermediate_field_from_ratio hM ρ) (algebraMap (𝓞 L) L d) ∈
      integral_closure_with_ratios hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hgen : ∀ b, ∀ x ∈ ({k | IsAlgebraic L k} ∪
      Set.range fun c => normalized_evaluation hM ρ c / normalized_evaluation hM ρ b),
      ∃ d : 𝓞 L, d ≠ 0 ∧
        algebraMap L (intermediate_field_from_ratio hM ρ) (algebraMap (𝓞 L) L d) * x ∈
          integral_closure_with_ratios hM ρ b := by
    rintro b x (hx | hx)
    · obtain ⟨d, hd, hdx⟩ := clear_denominator_algebraic_element hx
      exact ⟨d, hd, Subring.subset_closure (Or.inl hdx)⟩
    · exact ⟨1, one_ne_zero, by simpa using hsub b hx⟩
  choose d moller_character_formula hdmem using fun p : (Σ b, Fin (n b)) =>
    clear_denominator_adjoin (integral_closure_with_ratios hM ρ p.1) (hint p.1) (hgen p.1)
      (ha p.1 p.2)
  have hD : algebraMap (𝓞 L) L (∏ p, d p) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2
      (Finset.prod_ne_zero_iff.2 fun p _ => moller_character_formula p)
  have algebra_map_prod : ∀ b j, algebraMap L (intermediate_field_from_ratio hM ρ) (algebraMap (𝓞 L) L (∏ p, d p)) *
      a b j ∈ integral_closure_with_ratios hM ρ b := by
    intro b j
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ ⟨b, j⟩), map_mul, map_mul,
      mul_comm (algebraMap L _ (algebraMap (𝓞 L) L (d ⟨b, j⟩))), mul_assoc]
    exact mul_mem (hint b _) (hdmem ⟨b, j⟩)
  refine k_hler_covering_criterion m _ hD (integral_closure_with_ratios hM ρ) ?_ ?_
  · intro O hO
    obtain ⟨b, hb⟩ := hcov O
    refine ⟨b, Subring.closure_le.2 (Set.union_subset (fun x hx => integral_elem_in_valuation_subring_ext O hO hx) ?_)⟩
    rintro _ ⟨c, rfl⟩
    exact hb c
  · intro b
    unfold differential_form_generated_by
    refine ⟨n b, fun j => algebraMap L _ (algebraMap (𝓞 L) L (∏ p, d p)) * a b j,
      fun j k => normalized_evaluation hM ρ (I b j k) / normalized_evaluation hM ρ b,
      fun j => ⟨algebra_map_prod b j, fun k => hsub b ⟨I b j k, rfl⟩⟩, ?_⟩
    rw [group_convolution_form b, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [exterior_power_from_kahler_derivations, smul_smul]

end kahler_differential_covering

open kahler_differential_covering in
public theorem kaehler_differential_module_main_holds : kahler_differential_covering := by
  unfold kahler_differential_covering
  intro h_analytic_solution theta_span_submodule_2 h_transfer_7 h_fintype_instance h_exists_base h_intro_vars_4
  unfold conductor_nonzero_for_all_m bounded_dim_predicate
  intro n K _ A hpp S cone_satisfaction_2 m hm
  obtain ⟨σ, Ω, sym_implies, h_card_eq_3⟩ := hpp
  obtain ⟨M₀, h_continuous_bound, m_zero_bound⟩ := theta_span_submodule_2 A.dim
  have hM : 0 < 8 * M₀ := by omega
  have z_sub_x_ne_zero : 8 ∣ 8 * M₀ := dvd_mul_right 8 M₀
  obtain ⟨D, -, hL⟩ := h_transfer_7 (8 * M₀) hM z_sub_x_ne_zero A.dim (Module.finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, -, -, hi, hy, -, bound_helper, -⟩ := hL K A σ Ω S rfl rfl sym_implies h_card_eq_3 cone_satisfaction_2
  obtain ⟨F, _, _, ρ, φ, hcone, hcomp⟩ :=
    h_fintype_instance (8 * M₀) hM z_sub_x_ne_zero K A σ Ω sym_implies h_card_eq_3 L j i y hi hy bound_helper
  obtain ⟨m', hypothesis_name, hcoeff, gauss_theta_result⟩ :=
    h_exists_base A.dim K L A.functionField_abelian_scheme_morphisms (intermediate_field_from_ratio hM ρ) φ hcomp m
  refine (h_intro_vars_4 A.dim K L A.functionField_abelian_scheme_morphisms (intermediate_field_from_ratio hM ρ) φ m m' hcomp hypothesis_name hcoeff
    gauss_theta_result).1.1 ?_
  have hm' : m'.place_good_condition := by
    intro s
    rw [gauss_theta_result s]
    exact hm _
  exact k_hler_multivariate_covering_criterion hM ρ m' (h_analytic_solution A.dim (8 * M₀) hM Ω sym_implies L i F ρ hcone)
    (m_zero_bound (8 * M₀) hM (dvd_mul_left M₀ 8) Ω sym_implies L i y hy F ρ hcone m' hm')

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds

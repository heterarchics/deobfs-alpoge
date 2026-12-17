module
public import Proofs.valuation_ring_lifting

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.formally_smooth_valuation_extension

open NumberField IsDedekindDomain

theorem smooth_frame_extension_property_under_hypotheses (hF : perfect_field_local_artinian_is_field) (hA : alg_ooL_K_prime_2) (hV : dedekind_prime_lifting_formally_smooth_valuation_extension_2)
    (hW : valuation_subring_uniqueness_formally_smooth_valuation_extension) (hI : algebraic_independence_preserved_formally_smooth_valuation_extension) : formally_smooth_valuation_extension := by
  intro L K _ _ _ _ g w O T hO L' K' _ _ _ _ _ _ w' hc hw
  obtain ⟨⟨complex_sign_to_zmod2, h_sign_zmod2, formally_smooth_6⟩, h_covering_5, hmem, hindep, h_deformation⟩ := hO
  set A := Algebra.adjoin (𝓞 L') (algebraMap K K' '' (O : Set K)) with ha_def_2
  obtain ⟨h_witness_74, h_obtained_14, h_result_11⟩ := hA L K L' K' w w' O formally_smooth_6 h_sign_zmod2 h_covering_5 hc hw
  have hinj : Function.Injective (algebraMap (𝓞 L') K') := by
    rw [IsScalarTower.algebraMap_eq (𝓞 L') L' K']
    exact (algebraMap L' K').injective.comp (FaithfulSMul.algebraMap_injective _ _)
  obtain ⟨P, hP, hPQ, cardinality_bound_2⟩ :=
    hV hF (𝓞 L') K' A w'.asIdeal hinj w'.isMaximal w'.ne_bot
      (Ideal.finiteQuotientOfFreeOfNeBot w'.asIdeal w'.ne_bot) h_witness_74 h_obtained_14 h_result_11
  have hunit : ∀ y : P.primeCompl, IsUnit (A.val y) := fun y => by
    refine isUnit_iff_ne_zero.mpr fun h => y.2 ?_
    rw [show (y : A) = 0 from Subtype.ext h]
    exact P.zero_mem
  let ι : Localization.AtPrime P →ₐ[𝓞 L'] K' := IsLocalization.liftAlgHom (M := P.primeCompl) hunit
  have hι : ∀ a : A, ι (algebraMap A _ a) = a := fun a => IsLocalization.lift_eq hunit a
  have h_quotient_eval_eq : ∀ (a : A) (s : P.primeCompl), ι (IsLocalization.mk' _ a s) = (a : K') / (s : K') := by
    intro a s
    have hs : ((s : A) : K') ≠ 0 := (hunit s).ne_zero
    have h := congrArg ι (IsLocalization.mk'_spec (Localization.AtPrime P) a s)
    rw [map_mul, hι, hι] at h
    exact eq_div_of_mul_eq hs h
  have h_injective_11 : Function.Injective ι := by
    rw [injective_iff_map_eq_zero ι]
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    dsimp only at hx ⊢
    rw [h_quotient_eval_eq, div_eq_zero_iff] at hx
    rcases hx with h | h
    · rw [show a = 0 from Subtype.ext h, IsLocalization.mk'_zero]
    · exact absurd h (hunit s).ne_zero
  have h_mem_range : ∀ x ∈ A, x ∈ ι.range := fun x hx => (AlgHom.mem_range ι).mpr ⟨algebraMap A _ ⟨x, hx⟩, hι _⟩
  have hφA : ∀ x ∈ O, algebraMap K K' x ∈ A := fun x hx => Algebra.subset_adjoin ⟨x, hx, rfl⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Subfield.closure (A : Set K') = ⊤ := by
    rw [eq_top_iff, ← hc.2.2, Subfield.closure_le]
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L') l
      rw [map_div₀]
      refine Subfield.div_mem _ (Subfield.subset_closure ?_) (Subfield.subset_closure ?_) <;>
        rw [← IsScalarTower.algebraMap_apply] <;> exact A.algebraMap_mem _
    · rcases complex_sign_to_zmod2 k with hk | hk
      · exact Subfield.subset_closure (hφA k hk)
      · rw [← inv_inv k, map_inv₀]
        exact Subfield.inv_mem _ (Subfield.subset_closure (hφA _ hk))
  have fraction_surj : ∀ x : K', ∃ a ∈ A, ∃ b ∈ A, a / b = x := by
    intro x
    have hx : x ∈ Subfield.closure (A : Set K') := by rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]; exact Subfield.mem_top x
    rw [Subfield.mem_closure_iff] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : Subring.closure (A : Set K') = A.toSubring := Subring.closure_eq A.toSubring
    rw [aeval_homogeneous_scalar_mul_polynomial_kernel_quotient] at ha hb
    exact ⟨a, ha, b, hb, rfl⟩
  have h_range_or_inverse : ∀ x : K', x ∈ ι.range ∨ x⁻¹ ∈ ι.range := by
    intro x
    obtain ⟨a, ha, b, hb, rfl⟩ := fraction_surj x
    obtain ⟨c, hc' | hc'⟩ :=
      ValuationRing.cond (algebraMap A (Localization.AtPrime P) ⟨a, ha⟩) (algebraMap A _ ⟨b, hb⟩)
    · right
      by_cases ha0 : a = 0
      · simp [ha0]
      · have h := congrArg ι hc'
        simp only [map_mul, hι] at h
        exact (AlgHom.mem_range ι).mpr ⟨c, by rw [inv_div, ← h, mul_div_cancel_left₀ _ ha0]⟩
    · left
      by_cases corollary_Q : b = 0
      · simp [corollary_Q]
      · have h := congrArg ι hc'
        simp only [map_mul, hι] at h
        exact (AlgHom.mem_range ι).mpr ⟨c, by rw [← h, mul_div_cancel_left₀ _ corollary_Q]⟩
  let multiplicative_submultiplicative : K' → Prop := fun f => ∃ c : Fin g → K', (∀ i, c i ∈ ι.range) ∧
    KaehlerDifferential.D L' K' f = ∑ i, c i • KaehlerDifferential.D L' K' (algebraMap K K' (T i))
  have h_sum_mul_sub_mul : ∀ f h, multiplicative_submultiplicative f → multiplicative_submultiplicative h → multiplicative_submultiplicative (f + h) := by
    rintro f h ⟨c, hc1, norm_inv_two_complex_le_one⟩ ⟨d, moller_column_decomposition, modular_difference_expression_derivative⟩
    refine ⟨c + d, fun i => add_mem (hc1 i) (moller_column_decomposition i), ?_⟩
    simp only [map_add, norm_inv_two_complex_le_one, modular_difference_expression_derivative, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have h_nonneg_invariance : ∀ f h, f ∈ ι.range → h ∈ ι.range → multiplicative_submultiplicative f → multiplicative_submultiplicative h → multiplicative_submultiplicative (f * h) := by
    rintro f h hf hh ⟨c, hc1, norm_inv_two_complex_le_one⟩ ⟨d, moller_column_decomposition, modular_difference_expression_derivative⟩
    refine ⟨fun i => f * d i + h * c i,
      fun i => add_mem (mul_mem hf (moller_column_decomposition i)) (mul_mem hh (hc1 i)), ?_⟩
    rw [Derivation.leibniz, norm_inv_two_complex_le_one, modular_difference_expression_derivative, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_smul, mul_smul]
  have h_inv_submult : ∀ s, s⁻¹ ∈ ι.range → multiplicative_submultiplicative s → multiplicative_submultiplicative s⁻¹ := by
    rintro s hs ⟨c, hc1, norm_inv_two_complex_le_one⟩
    refine ⟨fun i => -s⁻¹ ^ 2 * c i, fun i => mul_mem (neg_mem (pow_mem hs 2)) (hc1 i), ?_⟩
    rw [Derivation.leibniz_inv, norm_inv_two_complex_le_one, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_smul]
  have h_max_indep : ∀ r : 𝓞 L', multiplicative_submultiplicative (algebraMap (𝓞 L') K' r) := by
    intro r
    refine ⟨0, fun i => zero_mem _, ?_⟩
    rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K', Derivation.map_algebraMap]
    simp
  have comap_witness : ∀ o ∈ O, multiplicative_submultiplicative (algebraMap K K' o) := by
    intro o ho
    obtain ⟨a, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := h_deformation o ho
    letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
    haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun x => rfl
    haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hc.1 x
    haveI : SMulCommClass L' K K' := ⟨fun a b c => by simp only [Algebra.smul_def]; ring⟩
    refine ⟨fun i => algebraMap K K' (a i), fun i => h_mem_range _ (hφA _ (imaginary_part_inequality i)), ?_⟩
    have h := congrArg (KaehlerDifferential.map L L' K K') main_implication_one_holds_number_theoretic_transfer
    rw [KaehlerDifferential.map_D, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, KaehlerDifferential.map_D, algebraMap_smul]
  have hSA : ∀ x ∈ A, multiplicative_submultiplicative x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨o, ho, rfl⟩ := hx
      exact comap_witness o ho
    | algebraMap r => exact h_max_indep r
    | add x y _ _ hx hy => exact h_sum_mul_sub_mul x y hx hy
    | mul x y hx' hy' hx hy => exact h_nonneg_invariance x y (h_mem_range x hx') (h_mem_range y hy') hx hy
  refine ⟨ι.range, ⟨⟨h_range_or_inverse, ?_, ?_⟩, ?_, fun i => h_mem_range _ (hφA _ (hmem i)), hI L K L' K' T hc hindep, ?_⟩,
    fun x hx => h_mem_range _ (hφA x hx)⟩
  · haveI : Algebra.EssFiniteType A (Localization.AtPrime P) :=
      Algebra.EssFiniteType.of_isLocalization _ P.primeCompl
    haveI : Algebra.EssFiniteType (𝓞 L') (Localization.AtPrime P) :=
      Algebra.EssFiniteType.comp (𝓞 L') A _
    exact (Algebra.EssFiniteType.iff_of_algEquiv (AlgEquiv.ofInjective ι h_injective_11)).mp inferInstance
  · haveI : Algebra.FormallySmooth A (Localization.AtPrime P) :=
      Algebra.FormallySmooth.of_isLocalization P.primeCompl
    haveI : Algebra.FormallySmooth (𝓞 L') (Localization.AtPrime P) :=
      Algebra.FormallySmooth.comp (𝓞 L') A _
    exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofInjective ι h_injective_11)
  · intro c
    let V : ValuationSubring L' :=
      { (ι.range.toSubring).comap (algebraMap L' K') with
        mem_or_inv_mem' := fun x => by
          rcases h_range_or_inverse (algebraMap L' K' x) with h | h
          · exact Or.inl h
          · exact Or.inr (show algebraMap L' K' x⁻¹ ∈ ι.range by rw [map_inv₀]; exact h) }
    refine hW L' w' V (fun r => ?_) (fun r hr x hx h1 => ?_) c
    · have h := ι.range.algebraMap_mem r
      rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K'] at h
      exact h
    · have hx' : algebraMap L' K' x ∈ ι.range := hx
      obtain ⟨y, hy⟩ := (AlgHom.mem_range ι).mp hx'
      have h_aeval_in_p_2 : algebraMap (𝓞 L') A r ∈ P := by
        rw [← Ideal.mem_comap, hPQ]
        exact hr
      have h2 : algebraMap (𝓞 L') K' r * algebraMap L' K' x = 1 := by
        rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K', ← map_mul]
        exact (congrArg (algebraMap L' K') h1).trans (map_one _)
      have h_is_unit_6 : IsUnit (algebraMap (𝓞 L') (Localization.AtPrime P) r) := by
        refine isUnit_iff_exists_inv.mpr ⟨y, h_injective_11 ?_⟩
        rw [map_mul, map_one, hy, AlgHom.commutes, h2]
      rw [IsScalarTower.algebraMap_apply (𝓞 L') A (Localization.AtPrime P)] at h_is_unit_6
      exact (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mp h_is_unit_6 h_aeval_in_p_2
  · intro f hf
    obtain ⟨z, rfl⟩ := (AlgHom.mem_range ι).mp hf
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    dsimp only
    have h_inv_in_b : ((s : A) : K')⁻¹ ∈ ι.range :=
      (AlgHom.mem_range ι).mpr ⟨IsLocalization.mk' _ (1 : A) s, by rw [h_quotient_eval_eq]; simp⟩
    rw [h_quotient_eval_eq, div_eq_mul_inv]
    exact h_nonneg_invariance _ _ (h_mem_range _ a.2) h_inv_in_b (hSA _ a.2) (h_inv_submult _ h_inv_in_b (hSA _ s.1.2))

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.formally_smooth_valuation_extension

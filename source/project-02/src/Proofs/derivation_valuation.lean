import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



namespace derivation_extension_valuation_subring
open height_bound_conjectures_2 Module KaehlerDifferential PiTensorProduct IntermediateField
open scoped TensorProduct

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem derivation_nonvanishing_perfect_field [PerfectField k]
    (hfin : ∀ φ : K, Transcendental k φ → FiniteDimensional k⟮φ⟯ K) (t : K)
    (ht : Function.Bijective fun s : K => s • D k K t) (z : K) (hz : D k K z ≠ 0) :
    transcendental_separable_field_extension_valuation k z := by
  have pred_trace : Transcendental k z := by
    intro halg
    have hint := halg.isIntegral
    have hsep : (minpoly k z).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hint)
    have h1 := (D k K).map_aeval (minpoly k z) z
    rw [minpoly.aeval, map_zero] at h1
    exact hz ((smul_eq_zero.mp h1.symm).resolve_left
      (hsep.aeval_derivative_ne_zero (minpoly.aeval k z)))
  refine ⟨pred_trace, ?_⟩
  have := hfin z pred_trace
  obtain ⟨c, hc⟩ := ht.2 (D k K z)
  simp only at hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hz hc.symm
  have hz' : D k⟮z⟯ K z = 0 := by
    exact (D k⟮z⟯ K).map_algebraMap (⟨z, mem_adjoin_simple_self k z⟩ : k⟮z⟯)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ ω : Ω[K⁄k⟮z⟯], ω = 0 := by
    intro ω
    obtain ⟨η, rfl⟩ := KaehlerDifferential.map_surjective k k⟮z⟯ K ω
    obtain ⟨s, rfl⟩ := ht.2 η
    have : s • D k K t = (s * c⁻¹) • D k K z := by
      rw [← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    simp only
    rw [this, LinearMap.map_smul, KaehlerDifferential.map_D, Algebra.algebraMap_self_apply, hz',
      smul_zero]
  have : Subsingleton Ω[K⁄k⟮z⟯] := ⟨fun a b => by rw [house_zero_eq_zero_house_function_and_theta_polynomials a, house_zero_eq_zero_house_function_and_theta_polynomials b]⟩
  have : Algebra.FormallyUnramified k⟮z⟯ K := Algebra.FormallyUnramified.mk inferInstance
  exact Algebra.FormallyUnramified.isSeparable k⟮z⟯ K

theorem derivation_extension_from_generators (A : Subalgebra k K) (W : ValuationSubring K)
    (h_w_bound_2 : (A : Set K) ⊆ W) (ω : Ω[K⁄k]) (s : Set A) (hs : Algebra.adjoin k s = ⊤)
    (hg : ∀ g ∈ s, ∃ a ∈ W, D k K (g : K) = a • ω) (x : A) :
    ∃ a ∈ W, D k K (x : K) = a • ω := by
  have hx : x ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hg x hx
  | algebraMap r => exact ⟨0, W.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    exact ⟨a + b, add_mem ha hb, by rw [Subalgebra.coe_add, map_add, hxa, hyb, add_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨(x : K) * b + (y : K) * a,
      add_mem (mul_mem (h_w_bound_2 x.2) hb) (mul_mem (h_w_bound_2 y.2) ha), ?_⟩
    rw [Subalgebra.coe_mul, Derivation.leibniz, hxa, hyb, smul_smul, smul_smul, add_smul]

theorem derivation_extension_to_valuation_subring (A : Subalgebra k K) (W : ValuationSubring K) (ω : Ω[K⁄k])
    (prime_spec_base_iff : ∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A)
    (hA : ∀ x ∈ A, ∃ a ∈ W, D k K x = a • ω) (u : K) (hu : u ∈ W) :
    ∃ a ∈ W, D k K u = a • ω := by
  obtain ⟨s, hs, frame_derivative_formula, transcendence_basis_implies_intermediate_field_generation⟩ := prime_spec_base_iff u hu
  obtain ⟨a, ha, h1⟩ := hA _ transcendence_basis_implies_intermediate_field_generation
  obtain ⟨b, hb, h2⟩ := hA _ hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at frame_derivative_formula
  have h_inv_in_b : s⁻¹ ∈ W := by
    rw [← W.valuation_le_one_iff, map_inv₀, frame_derivative_formula, inv_one]
  refine ⟨s⁻¹ * (a - u * b), mul_mem h_inv_in_b (sub_mem ha (mul_mem hu hb)), ?_⟩
  rw [Derivation.leibniz, h2] at h1
  have h3 : s • D k K u = (a - u * b) • ω := by
    rw [sub_smul, ← h1, smul_smul]
    abel
  calc D k K u = s⁻¹ • s • D k K u := by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
    _ = _ := by rw [h3, smul_smul]

end derivation_extension_valuation_subring

namespace derivation_extension_valuation_subring
open height_bound_conjectures_2 Module KaehlerDifferential PiTensorProduct IntermediateField
open scoped TensorProduct

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem divisor_equiv_exists (t : K) (ht : Function.Bijective fun s : K => s • D k K t)
    (A : Subalgebra k K) (W : ValuationSubring K) (hA : dedekind_fraction_ring_structure A) (h_w_bound_2 : (A : Set K) ⊆ W)
    (prime_spec_base_iff : ∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A) :
    ∃ z ∈ A, D k K z ≠ 0 ∧ ∀ u ∈ W, ∃ a ∈ W, D k K u = a • D k K z := by
  have h_diff_det : D k K t ≠ 0 := fun h => one_ne_zero (ht.1
    (show (1 : K) • D k K t = (0 : K) • D k K t by rw [h, smul_zero, smul_zero]))
  choose c hc using fun u : K => ht.2 (D k K u)
  simp only at hc
  have := hA.finiteType
  have := hA.fraction
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  by_cases hex : ∃ g ∈ s, c (g : K) ≠ 0
  · obtain ⟨g_at_base, hg0, kernel_nonzero⟩ := hex
    obtain ⟨i, his, hmax⟩ :=
      s.exists_max_image (fun g : A => W.valuation (c (g : K))) ⟨g_at_base, hg0⟩
    have hci : c (i : K) ≠ 0 := by
      intro h0
      have := hmax g_at_base hg0
      simp only [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
      exact kernel_nonzero this
    refine ⟨i, i.2, by rw [← hc]; exact smul_ne_zero hci h_diff_det, ?_⟩
    refine derivation_extension_to_valuation_subring A W _ prime_spec_base_iff (fun x hx => ?_)
    refine derivation_extension_from_generators A W h_w_bound_2 (D k K (i : K)) (s : Set A) hs (fun g hg => ?_) ⟨x, hx⟩
    refine ⟨c g / c i, ?_, ?_⟩
    · rw [← W.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax g hg) zero_le
    · rw [← hc g, ← hc i, smul_smul, div_mul_cancel₀ _ hci]
  · push Not at hex
    have h0 := derivation_extension_from_generators A W h_w_bound_2 0 (s : Set A) hs
      (fun g hg => ⟨0, W.zero_mem, by rw [← hc, hex g hg, zero_smul, smul_zero]⟩)
    exfalso
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := A) t
    have hy0 : (y : K) ≠ 0 := by
      intro h
      exact nonZeroDivisors.ne_zero hy (Subtype.ext h)
    have hx0 : D k K (x : K) = 0 := by
      obtain ⟨a, -, ha⟩ := h0 x
      rw [ha, smul_zero]
    have h_valued_nonzero : D k K (y : K) = 0 := by
      obtain ⟨a, -, ha⟩ := h0 y
      rw [ha, smul_zero]
    have h_intro_20 : t * (y : K) = x := by
      rw [← hxy]
      exact div_mul_cancel₀ _ hy0
    have := congrArg (D k K) h_intro_20
    rw [Derivation.leibniz, h_valued_nonzero, hx0, smul_zero, zero_add] at this
    exact h_diff_det ((smul_eq_zero.mp this).resolve_left hy0)

end derivation_extension_valuation_subring

theorem derivation_extension_valuation_subring : prop_a_f_j := by
  intro G divisibility_constraints_full k K _ _ _ _ hK A W hA h_w_bound_2
  obtain ⟨hfin, ⟨t, ht⟩, hbij⟩ := G.conjecture_main_props k K hK
  have prime_spec_base_iff := ((G.valuation_props K A.toSubring hA.is_dedekind_domain_2 hA.fraction).2.2 W h_w_bound_2).1
  obtain ⟨z, h_z_in_analytic, norm_nonneg_z, hz⟩ := derivation_extension_valuation_subring.divisor_equiv_exists t (hbij t ht) A W hA h_w_bound_2 prime_spec_base_iff
  have hsep := derivation_extension_valuation_subring.derivation_nonvanishing_perfect_field hfin t (hbij t ht) z norm_nonneg_z
  refine ⟨z, h_z_in_analytic, hsep, fun m s => ?_⟩
  obtain ⟨hb, H_product_rule⟩ := divisibility_constraints_full k K hK z m hsep
  constructor
  · intro hmem
    have key : ∀ ω ∈ submodule_span_differential k m (W : Set K),
        ∃ w ∈ W, ω = w • omega_tprod k m (KaehlerDifferential.D k K z) := by
      intro ω hω
      induction hω using Submodule.span_induction with
      | mem ω hω =>
        obtain ⟨c, hc, u, hu, rfl⟩ := hω
        choose a ha hau using fun i => hz (u i) (hu i)
        refine ⟨c * ∏ i, a i, mul_mem hc (prod_mem fun i _ => ha i), ?_⟩
        rw [show (fun i => KaehlerDifferential.D k K (u i)) =
          fun i => a i • KaehlerDifferential.D k K z from funext hau, H_product_rule, smul_smul]
      | zero => exact ⟨0, W.zero_mem, (zero_smul _ _).symm⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb', rfl⟩ := hy
        exact ⟨a + b, add_mem ha hb', (add_smul _ _ _).symm⟩
      | smul r x _ hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        refine ⟨algebraMap k K r * a, mul_mem (h_w_bound_2 (A.algebraMap_mem r)) ha, ?_⟩
        rw [← smul_smul, algebraMap_smul]
    obtain ⟨w, hw, he⟩ := key _ hmem
    have theta_series_eq : s = w := hb.1 he
    exact theta_series_eq ▸ hw
  · intro hs
    exact Submodule.subset_span ⟨s, hs, fun _ => z, fun _ => h_w_bound_2 h_z_in_analytic, rfl⟩

end bounded_height_framework.smooth_proper_integral_curve

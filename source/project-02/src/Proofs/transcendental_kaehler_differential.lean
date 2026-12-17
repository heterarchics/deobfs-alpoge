import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace transcendental_frame_coefficient

variable {E K : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K]

theorem algebraic_element_in_range_transcendental_frame_coefficient {y : K} (hy : IsAlgebraic dual_algebraic_closure_Q y) : y ∈ (algebraMap dual_algebraic_closure_Q K).range := by
  have hi := hy.isIntegral
  rw [← minpoly.natDegree_eq_one_iff]
  have := IsAlgClosed.degree_eq_one_of_irreducible dual_algebraic_closure_Q (minpoly.irreducible hi)
  exact Polynomial.natDegree_eq_of_degree_eq_some this

section
variable (C : smooth_proper_integral_curve E)

theorem transcendental_element_is_separable (hS : Scheme.scheme_data_bundle) {t : C.field} (ht : Transcendental E t) :
    smooth_proper_integral_curve.transcendental_separable_field_extension_valuation E t := by
  have h_le_hi := (hS.feasible_set_def E C).1
  have hsep := hS.separating_polynomial_def E C.field h_le_hi.1
  have := hsep.1 t ht
  exact ⟨ht, inferInstance⟩

theorem bijective_scalar_multiplication (hS : Scheme.scheme_data_bundle) {t : C.field} (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field =>
      s • smooth_proper_integral_curve.omega_tprod E m (KaehlerDifferential.D E C.field t) :=
  (hS.powers E C.field (hS.feasible_set_def E C).1.1 t m (transcendental_element_is_separable C hS ht)).1

theorem kaehler_differential_scalar_mul (hS : Scheme.scheme_data_bundle) {t : C.field} (ht : Transcendental E t) (m : ℕ) (c : C.field) :
    smooth_proper_integral_curve.omega_tprod E m (c • KaehlerDifferential.D E C.field t) =
      c ^ m • smooth_proper_integral_curve.omega_tprod E m (KaehlerDifferential.D E C.field t) := by
  have := (hS.powers E C.field (hS.feasible_set_def E C).1.1 t m (transcendental_element_is_separable C hS ht)).2 (fun _ => c)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem E_is_algebraic_over_Q : Algebra.IsAlgebraic E dual_algebraic_closure_Q := Algebra.IsAlgebraic.tower_top (K := ℚ) E

theorem scalar_tower_lift [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
    [IsScalarTower E dual_algebraic_closure_Q K]
    (hS : Scheme.scheme_data_bundle) (a : dual_algebraic_closure_Q) (h : algebraMap dual_algebraic_closure_Q K a ∈ Set.range (algebraMap C.field K)) :
    ∃ c : E, up c = a := by
  obtain ⟨φ, hφ⟩ := h
  have h1 : IsAlgebraic E (algebraMap dual_algebraic_closure_Q K a) := ((E_is_algebraic_over_Q (E := E)).isAlgebraic a).algebraMap
  rw [← hφ] at h1
  have h2 : IsAlgebraic E φ := (isAlgebraic_algebraMap_iff (algebraMap C.field K).injective).1 h1
  obtain ⟨c, hc⟩ := (hS.feasible_set_def E C).1.2 φ h2
  refine ⟨c, (algebraMap dual_algebraic_closure_Q K).injective ?_⟩
  rw [← hφ, ← hc, ← IsScalarTower.algebraMap_apply E dual_algebraic_closure_Q K,
    ← IsScalarTower.algebraMap_apply E C.field K]

end

section
variable (C : smooth_proper_integral_curve E) [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
  [IsScalarTower E dual_algebraic_closure_Q K]

theorem transcendental_element_from_frame (X : Frame dual_algebraic_closure_Q K) {t : C.field} (ht : algebraMap C.field K t = X.x) :
    Transcendental E t := by
  intro halg
  have h1 : IsAlgebraic E (algebraMap C.field K t) := halg.algebraMap
  have h2 : IsAlgebraic dual_algebraic_closure_Q X.x := ht ▸ h1.tower_top dual_algebraic_closure_Q
  obtain ⟨c, hc⟩ := algebraic_element_in_range_transcendental_frame_coefficient h2
  have := X.hD
  rw [← hc, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem frame_D_transition_rule (X : Frame dual_algebraic_closure_Q K) {t : C.field} (ht : algebraMap C.field K t = X.x)
    (d : Derivation E C.field C.field)
    (hd : ∀ u, KaehlerDifferential.D E C.field u = d u • KaehlerDifferential.D E C.field t)
    (a : C.field) : X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
  let δ : Derivation E C.field K := (X.D.restrictScalars E).compAlgebraMap C.field
  have hδ : ∀ u, δ u = X.D (algebraMap C.field K u) := fun u => rfl
  have key : δ a = d a • δ t := by
    rw [← Derivation.liftKaehlerDifferential_comp_D, hd a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D]
  rw [hδ, hδ, ht, X.hD, Algebra.smul_def, mul_one] at key
  exact key

theorem map_is_span {n : ℕ} (a : Fin n → E) (v : Fin n → C.field) :
    algebraMap C.field K (∑ j, a j • v j) = ∑ j, up (a j) • algebraMap C.field K (v j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply E dual_algebraic_closure_Q K,
    ← Algebra.smul_def]

theorem matrix_image_map_mul {n : ℕ} (v : Fin n → C.field) (φ : C.field)
    (hφ : φ ∈ Submodule.span E (Set.range v)) :
    algebraMap C.field K φ ∈
      Submodule.span dual_algebraic_closure_Q (Set.range fun i => algebraMap C.field K (v i)) := by
  have : Submodule.span E (Set.range v) ≤
      ((Submodule.span dual_algebraic_closure_Q (Set.range fun i => algebraMap C.field K (v i))).restrictScalars
        E).comap
        (IsScalarTower.toAlgHom E C.field K).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  exact this hφ

theorem infinite_place_from_ring_hom (σ : dual_algebraic_closure_Q →+* ℂ) (v : InfinitePlace E) (h : ∀ a : E, ‖σ (up a)‖ = v a) :
    InfinitePlace.mk (σ.comp (algebraMap E dual_algebraic_closure_Q)) = v := by
  ext a
  rw [InfinitePlace.apply]
  exact h a

variable [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]

theorem reversed_filtration (hS : Scheme.scheme_data_bundle) (h_intro_var_34 : Scheme.transcendental_derivation_structure) (l_prime_exists : Scheme.galois_automorphisms_alg_closure) (hr_applied : Scheme.frame_membership_condition)
    (h_subalgebra_le : Scheme.frame_span_and_basis_condition) (combined_height : Scheme.transcendental_derivative_proportionality) (h_one_le_max : evaluation_compatibility_diophantine_approximation_main_8)
    (hL : canonical_submodule_pair C (algebraMap C.field K)) (X : Frame dual_algebraic_closure_Q K) {t₀ : C.field}
    (ht₀ : algebraMap C.field K t₀ = X.x) (m : ℕ) (hm : 0 < m) (h : ℝ) :
    height_bound_property_diophantine_approximation_main_8 E (Set.range (algebraMap C.field K)) X m h → mordell_weil_height_bound C m h := by
  intro hF n t s γ γ' pred_trace hs h_deformation hinf hfin hunit
  have trace_eq_g := transcendental_element_from_frame C X ht₀
  obtain ⟨d, hdt, h_finrank_pos, hreg, -, nonvanishing_log_representation⟩ := h_intro_var_34 E C t₀ trace_eq_g
  have h_le_hi := (hS.feasible_set_def E C).1
  have hXD := frame_D_transition_rule C X ht₀ d h_finrank_pos
  have hadj : adjoin dual_algebraic_closure_Q (Set.range (algebraMap C.field K)) = ⊤ := hL.2
  have hx : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, ht₀⟩
  have hG := l_prime_exists E C.field h_le_hi K X d hadj hx hXD
  have h_sum_inverse := hr_applied E C.field h_le_hi K X d hadj hx hXD
  have h_adjunction_bound := h_subalgebra_le E C.field h_le_hi K X d hadj hx hXD
  obtain ⟨c, hc0, hc⟩ := combined_height E C m t t₀ hm pred_trace trace_eq_g
  have hbij := bijective_scalar_multiplication C hS trace_eq_g m
  have hmem : ∀ φ,
      φ • smooth_proper_integral_curve.omega_tprod E m (KaehlerDifferential.D E C.field t₀) ∈ C.submodule_infimum_outside_set ∅ m ↔
      φ ∈ Submodule.span E (Set.range fun i => s i * c) := by
    intro φ
    rw [← h_deformation, Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, hbij.1 ?_⟩
      show (∑ i, a i • (s i * c)) • _ = φ • _
      rw [← ha, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hc (s i)).1, smul_assoc]
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← ha, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hc (s i)).1, smul_assoc]
  have hsum : ∀ a : Fin n → E, algebraMap C.field K ((∑ j, a j • s j) * c) =
      ∑ j, up (a j) • algebraMap C.field K (s j * c) := by
    intro a
    rw [Finset.sum_mul, ← map_is_span C a (fun j => s j * c)]
    simp only [smul_mul_assoc]
  have hli : LinearIndependent E fun i => s i * c :=
    hs.map' (LinearMap.mulRight E c) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hc0))
  refine hF n (fun i => algebraMap C.field K (s i * c)) γ γ'
    ⟨fun i => ⟨_, rfl⟩, ⟨hG.2.2 n _ hli, ?_⟩, fun v => ⟨(hinf v).1, ?_⟩,
      fun v => ⟨(hfin v).1, ?_⟩, hunit⟩
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (h_sum_inverse m (s i * c)).1
        ((hreg m (s i * c)).1 ((hmem _).2 (Submodule.subset_span ⟨i, rfl⟩)))
    · rw [(h_adjunction_bound m).1, Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      exact matrix_image_map_mul C _ φ ((hmem φ).1 ((hreg m φ).2 hφ))
  · intro i σ hσ
    have h1 := (hinf v).2 i _ (infinite_place_from_ring_hom σ v hσ)
    rw [(hc _).2, ← h_one_le_max E K C (algebraMap C.field K) hL σ m, ht₀, hsum] at h1
    exact h1
  · intro i v' V hv' hV
    have h1 := (hfin v).2 i
    rw [(hc _).1] at h1
    obtain ⟨c', h_in_base_preimage, u, hu⟩ := nonvanishing_log_representation m _ v.1 h1 (V.comap (algebraMap C.field K)) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E dual_algebraic_closure_Q K, hV, hv']
      rfl)
    refine ⟨algebraMap C.field K c', h_in_base_preimage, algebraMap C.field K u, ⟨u, rfl⟩, ?_⟩
    rw [hXD u, ← map_div₀, ← map_pow, ← map_mul, ← hu, hsum]

end

section
variable (C : smooth_proper_integral_curve E) [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
  [IsScalarTower E dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]

theorem coefficient_bound_implies_frame_condition (hS : Scheme.scheme_data_bundle) (h_intro_var_34 : Scheme.transcendental_derivation_structure) (l_prime_exists : Scheme.galois_automorphisms_alg_closure) (hr_applied : Scheme.frame_membership_condition)
    (hypothesis_param_2 : Scheme.valuation_subring_extension_scheme_theoretic_main) (h_one_le_max : evaluation_compatibility_diophantine_approximation_main_8) (hPL : main_hypotheses_bundle_main_approximation_theorem)
    (hL : canonical_submodule_pair C (algebraMap C.field K)) (X : Frame dual_algebraic_closure_Q K) {t₀ : C.field}
    (ht₀ : algebraMap C.field K t₀ = X.x) (m : ℕ) (h : ℝ) :
    mordell_weil_height_bound C m h → height_bound_property_diophantine_approximation_main_8 E (Set.range (algebraMap C.field K)) X m h := by
  intro hV N f γ γ' hF
  have trace_eq_g := transcendental_element_from_frame C X ht₀
  obtain ⟨d, hdt, h_finrank_pos, hreg, -, -⟩ := h_intro_var_34 E C t₀ trace_eq_g
  have h_le_hi := (hS.feasible_set_def E C).1
  have hXD := frame_D_transition_rule C X ht₀ d h_finrank_pos
  have hadj : adjoin dual_algebraic_closure_Q (Set.range (algebraMap C.field K)) = ⊤ := hL.2
  have hx : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, ht₀⟩
  have hG := l_prime_exists E C.field h_le_hi K X d hadj hx hXD
  have h_sum_inverse := hr_applied E C.field h_le_hi K X d hadj hx hXD
  choose s hs using hF.mem
  obtain rfl : f = fun j => algebraMap C.field K (s j) := funext fun j => (hs j).symm
  have hbij := bijective_scalar_multiplication C hS trace_eq_g m
  have hli : LinearIndependent E s := by
    have h1 : LinearIndependent E (fun j => algebraMap C.field K (s j)) :=
      hF.basis.1.restrict_scalars' E
    exact LinearIndependent.of_comp (IsScalarTower.toAlgHom E C.field K).toLinearMap h1
  refine hV N t₀ s γ γ' trace_eq_g hli ?_ (fun v => ⟨(hF.inf v).1, ?_⟩) (fun v => ⟨(hF.fin v).1, ?_⟩)
    hF.unit
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hreg m (s i)).2 ((h_sum_inverse m (s i)).2 (hF.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩))
    · intro ω hω
      obtain ⟨φ, rfl⟩ := hbij.2 ω
      have hφ : algebraMap C.field K φ ∈ X.R m 0 := (h_sum_inverse m φ).1 ((hreg m φ).1 hω)
      have phi_comp_i_eq_s : φ ∈ Submodule.span E (Set.range s) := by
        by_contra hn
        have h2 := hG.2.2 (N + 1) (Fin.cons φ s) (linearIndependent_finCons.2 ⟨hli, hn⟩)
        rw [Fin.comp_cons] at h2
        exact (linearIndependent_finCons.1 h2).2 (hF.basis.2 ▸ hφ)
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 phi_comp_i_eq_s
      show (∑ i, a i • s i) • _ ∈ _
      rw [Finset.sum_smul]
      exact Submodule.sum_mem _ fun i _ => by
        rw [smul_assoc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro i σ hσ
    let _ : Algebra E ℂ := σ.toAlgebra
    have : Algebra.IsAlgebraic E dual_algebraic_closure_Q := E_is_algebraic_over_Q
    let σ' : dual_algebraic_closure_Q →+* ℂ := (IsAlgClosed.lift (R := E) (S := dual_algebraic_closure_Q) (M := ℂ)).toRingHom
    have hσ' : σ'.comp (algebraMap E dual_algebraic_closure_Q) = σ := by
      ext a
      exact (IsAlgClosed.lift (R := E) (S := dual_algebraic_closure_Q) (M := ℂ)).commutes a
    have h1 := (hF.inf v).2 i σ' (fun a => by
      rw [← hσ, InfinitePlace.apply, ← hσ']
      rfl)
    have h2 := h_one_le_max E K C (algebraMap C.field K) hL σ' m (∑ j, γ v i j • s j) t₀
    rw [hσ', ht₀, map_is_span] at h2
    rw [hS.lindelof_match, ← h2]
    exact h1
  · intro i W hW
    obtain ⟨T, hT⟩ := hPL.ext E
    let K' := (algebraMap C.field K).fieldRange
    have hsurj : Function.Surjective (algebraMap C.field K).rangeRestrictField := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.1 hy
      exact ⟨x, rfl⟩
    let e : C.field ≃+* K' := RingEquiv.ofBijective (algebraMap C.field K).rangeRestrictField
      ⟨(algebraMap C.field K).rangeRestrictField.injective, hsurj⟩
    have he : ∀ x, (e x : K) = algebraMap C.field K x := fun x => rfl
    let W' : ValuationSubring K' := W.comap e.symm.toRingHom
    obtain ⟨V, hVl, hVW⟩ := hypothesis_param_2 K K' W' (T.fin v) (by rw [RingHom.coe_fieldRange]; exact hadj)
      (hT.fin v) (fun a ha => by
        obtain ⟨c, rfl⟩ := scalar_tower_lift C hS a (RingHom.mem_fieldRange.1 ha)
        have : e.symm ⟨algebraMap dual_algebraic_closure_Q K (up c), ha⟩ = algebraMap E C.field c := by
          rw [RingEquiv.symm_apply_eq]
          apply Subtype.ext
          show algebraMap dual_algebraic_closure_Q K (up c) = _
          rw [he]
          exact (IsScalarTower.algebraMap_apply E dual_algebraic_closure_Q K c).symm.trans
            (IsScalarTower.algebraMap_apply E C.field K c)
        rw [ValuationSubring.mem_comap]
        change e.symm _ ∈ W ↔ _
        rw [this, hW, T.finite_homogeneous_polynomial_vanishing]
        rfl)
    obtain ⟨c, c_in_span, u, ⟨u₀, rfl⟩, hu⟩ := (hF.fin v).2 i (T.fin v) V (T.finite_homogeneous_polynomial_vanishing v) hVl
    rw [hXD, ← map_div₀, ← map_pow, ← map_is_span] at hu
    have h_module_eq : smooth_proper_integral_curve.omega_tprod E m ((u₀⁻¹) • KaehlerDifferential.D E C.field u₀) =
        (d u₀ / u₀) ^ m • smooth_proper_integral_curve.omega_tprod E m (KaehlerDifferential.D E C.field t₀) := by
      rw [h_finrank_pos, smul_smul, kaehler_differential_scalar_mul C hS trace_eq_g, div_eq_inv_mul]
    by_cases hz : (d u₀ / u₀) ^ m = 0
    · rw [hz, map_zero, mul_zero, map_eq_zero] at hu
      refine ⟨0, W.zero_mem, u₀, ?_⟩
      rw [hu, zero_smul, zero_smul]
    · refine ⟨(∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m, ?_, u₀, ?_⟩
      · have hc : algebraMap C.field K ((∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m) = c := by
          rw [map_div₀, hu, mul_div_assoc, div_self ((_root_.map_ne_zero _).2 hz), mul_one]
        have h3 := (hVW (e ((∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m))).1 (by rw [he, hc]; exact c_in_span)
        rw [ValuationSubring.mem_comap] at h3
        simpa using h3
      · rw [h_module_eq, smul_smul, div_mul_cancel₀ _ hz]

end

end transcendental_frame_coefficient

theorem transcendental_frame_coefficient : prop_scheme_chain_to_diophantine_approximation_main_8_3 := by
  intro h_intro_var_38 hPL hS h_intro_var_34 l_prime_exists hr_applied h_subalgebra_le hypothesis_param_2 combined_height h_one_le_max E K _ _ _ _ _ _ C j hL X m h hx hm
  letI : Algebra C.field K := j.toAlgebra
  letI : Algebra E K := ((algebraMap dual_algebraic_closure_Q K).comp (algebraMap E dual_algebraic_closure_Q)).toAlgebra
  have : IsScalarTower E dual_algebraic_closure_Q K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hL.1 a).symm
  obtain ⟨t₀, ht₀⟩ := hx
  exact ⟨transcendental_frame_coefficient.coefficient_bound_implies_frame_condition C hS h_intro_var_34 l_prime_exists hr_applied hypothesis_param_2 h_one_le_max hPL hL X ht₀ m h,
    transcendental_frame_coefficient.reversed_filtration C hS h_intro_var_34 l_prime_exists hr_applied h_subalgebra_le combined_height h_one_le_max hL X ht₀ m hm h⟩

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

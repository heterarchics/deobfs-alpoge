module
public import Proofs.conditional_transcendence_2
public import Proofs.dual_basis_integrality
public import Proofs.valuation_trdeg_transfer
public import Proofs.transcendental_valuation_trdeg
public import Proofs.uniformizer_existence

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField valuation_height_bounds_4.heights_valuations_kahler bounded_height_framework.valuation_transcendence_main

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem mem_subalgebra_is_integral {S : Subalgebra k K} {z : K} (hz : z ∈ S) : IsIntegral S z :=
  isIntegral_algebraMap (R := S) (x := (⟨z, hz⟩ : S))

theorem valuation_bound_t_times_D (𝓑 : hermite_reduction_conditions k K) {O : ValuationSubring K}
    (hO : ∀ c : k, algebraMap k K c ∈ O) (ht : 𝓑.t ∉ O) {u : K} (hu : u ∈ O) :
    O.valuation (𝓑.t * 𝓑.D u) < 1 := by
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have pred_trace := 𝓑.transcendental
  have height_of_finite_family_nonneg : 𝓑.t ≠ 0 := pred_trace.ne_zero
  obtain ⟨π, hπ⟩ := valuation_subring_uniformizer_main k K 𝓑.t pred_trace hfin O hO ⟨𝓑.t, ht⟩
  have h_transcendental : Transcendental k π := transcendental_degree_one_fundamentals.uniformizer_transcendental_transcendental_degree_one_fundamentals hO hπ
  have h_finite_dim_3 : FiniteDimensional k⟮π⟯ K := uniformizer_divisibility_closure.finite_dimensional_over_transcendental_adjoin pred_trace hfin h_transcendental
  have h_transcendental_2 : Transcendental k 𝓑.t⁻¹ := fun h => pred_trace (IsAlgebraic.inv_iff.1 h)
  have finite_dim_adjoin : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [dual_basis_integrality_trace.adjoin_inv_eq_adjoin_integral_closure_valuation_2]; exact hfin
  have h_key_input : 𝓑.t⁻¹ ∈ O := (O.mem_or_inv_mem 𝓑.t).resolve_left ht
  have hylt : O.valuation 𝓑.t⁻¹ < 1 := by
    have h1 : 1 < O.valuation 𝓑.t := by
      by_contra h
      exact ht ((O.valuation_le_one_iff _).1 (not_lt.1 h))
    exact (Valuation.one_lt_val_iff _ height_of_finite_family_nonneg).1 h1
  have over_field : type_extension_compatible k K 𝓑.t⁻¹ X O := ⟨hO, h_key_input, by rwa [aeval_X]⟩
  have h_diff_det_hyp := (main_result_valuation_transcendence_main_3 main_result_74 k K 𝓑.t⁻¹ X O π h_transcendental_2 finite_dim_adjoin irreducible_X over_field hπ).1
  have h_dual_deriv_2 := irreducible_polynomial_valuation_ratio.kaehler_differential_proportional pred_trace
    (irreducible_polynomial_valuation_ratio.kaehler_differential_generator h_transcendental).1 u
  have h_val_bound_6 := irreducible_polynomial_valuation_ratio.kaehler_differential_proportional pred_trace
    (irreducible_polynomial_valuation_ratio.kaehler_differential_generator h_transcendental_2).1 π
  have hau := main_result_74 k K 𝓑.t pred_trace hfin O π hO hπ u hu
  set a := iterated_pderiv_list k K π u
  set b := iterated_pderiv_list k K 𝓑.t⁻¹ π
  have e1 : 𝓑.D u = a * 𝓑.D π := by
    simpa using congrArg 𝓑.D.liftKaehlerDifferential h_dual_deriv_2
  have e2 : 𝓑.D π = b * 𝓑.D 𝓑.t⁻¹ := by
    simpa using congrArg 𝓑.D.liftKaehlerDifferential h_val_bound_6
  have eval_rename_sum_inr_eq_aeval_map : 𝓑.D 𝓑.t⁻¹ = -(𝓑.t ^ 2)⁻¹ := by
    rw [Derivation.leibniz_inv, 𝓑.det_t_eq_one, smul_eq_mul, mul_one, inv_pow]
  have hw : -(a * (b * aeval 𝓑.t⁻¹ (X : k[X]) / π)) ∈ O := O.neg_mem _ (O.mul_mem _ _ hau h_diff_det_hyp)
  have heq : 𝓑.t * 𝓑.D u = π * -(a * (b * aeval 𝓑.t⁻¹ (X : k[X]) / π)) := by
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, aeval_X]
    field_simp [hπ.2.1]
  have hmem : 𝓑.t * 𝓑.D u ∈ O := heq ▸ O.mul_mem _ _ hπ.1 hw
  exact (hπ.2.2 _ hmem).2 ⟨_, hw, heq⟩

theorem valuation_bound_t_times_s (𝓑 : hermite_reduction_conditions k K) {s : K} (hs : kaehler_differential_condition_heights_valuations_kahler k 𝓑.t s)
    {O : ValuationSubring K} (hO : ∀ c : k, algebraMap k K c ∈ O) (ht : 𝓑.t ∉ O) :
    O.valuation (𝓑.t * s) < 1 := by
  let lam : Ω[K⁄k] →ₗ[K] K := 𝓑.D.liftKaehlerDifferential
  have is_homogeneous_2 : lam (s • KaehlerDifferential.D k K 𝓑.t) = s := by simp [lam, 𝓑.det_t_eq_one]
  suffices h : ∀ w ∈ Submodule.span k
      {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}, O.valuation (𝓑.t * lam w) < 1 by
    have := h _ (dual_basis_integrality_trace.kaehler_differential_in_span hs O hO)
    rwa [is_homogeneous_2] at this
  intro w hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hz
    have e1 : lam (c • KaehlerDifferential.D k K u) = c * 𝓑.D u := by simp [lam]
    rw [e1, mul_left_comm, map_mul]
    have h1 := (O.valuation_le_one_iff _).2 hc
    calc _ ≤ 1 * O.valuation (𝓑.t * 𝓑.D u) := by gcongr
      _ < 1 := by simpa using valuation_bound_t_times_D             𝓑 hO ht hu
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    rw [map_add, mul_add]
    exact Valuation.map_add_lt _ h₁ h₂
  | smul c z _ hz =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, mul_left_comm, map_mul]
    have h1 : O.valuation (algebraMap k K c) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c)
    calc _ ≤ 1 * O.valuation (𝓑.t * lam z) := by gcongr
      _ < 1 := by simpa using hz

theorem linear_independent_gen_omega (𝓑 : hermite_reduction_conditions k K) :
    LinearIndependent k fun p : ℕ × Fin (𝓑.m + 1) => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.ω p.2 :=
  linearIndependent_smul (R := k) (S := k⟮𝓑.t⟯) (A := K)
    (dual_basis_integrality_trace.adjoin_simple_gen_linear_independent 𝓑.transcendental) 𝓑.ω.linearIndependent

theorem unique_nonzero_nonunit_index (𝓑 : hermite_reduction_conditions k K) (hsub : Subsingleton 𝓑.witt_eval2_map_commute) {l l' : Fin (𝓑.m + 1)}
    (hl : l ≠ 0) (hl' : l' ≠ 0) (hd : 𝓑.d l ≠ 1) (hd' : 𝓑.d l' ≠ 1) : l = l' := by
  have h1 := 𝓑.d_pos l hl
  have h2 := 𝓑.d_pos l' hl'
  have := Subsingleton.elim (α := 𝓑.witt_eval2_map_commute) ⟨l, ⟨0, by omega⟩⟩ ⟨l', ⟨0, by omega⟩⟩
  exact congrArg Sigma.fst this

def index_selector (𝓑 : hermite_reduction_conditions k K) (l : Fin (𝓑.m + 1)) : ℕ × Fin (𝓑.m + 1) :=
  if l = 0 then (1, 0) else if 𝓑.d l = 1 then (0, l) else (0, 0)

theorem index_selector_injective (𝓑 : hermite_reduction_conditions k K) (hsub : Subsingleton 𝓑.witt_eval2_map_commute) : Function.Injective (index_selector 𝓑) := by
  intro l l' h
  unfold index_selector at h
  by_cases h0 : l = 0 <;> by_cases k_nonneg : l' = 0 <;> by_cases h1 : 𝓑.d l = 1 <;> by_cases h_coeff_eq_11 : 𝓑.d l' = 1 <;>
    simp_all [Prod.ext_iff]
  all_goals first
    | exact unique_nonzero_nonunit_index 𝓑 hsub h0 k_nonneg h1 h_coeff_eq_11
    | exact (h0 h.symm).elim
    | exact (k_nonneg h).elim
    | skip

theorem existence_integral_power_basis (𝓑 : hermite_reduction_conditions k K) (hsub : Subsingleton 𝓑.witt_eval2_map_commute) :
    ∃ φ : Fin (Module.finrank k⟮𝓑.t⟯ K) → K, LinearIndependent k φ ∧ (∃ i, φ i = 𝓑.t) ∧ ∀ i,
      IsIntegral (Algebra.adjoin k {𝓑.t}) (φ i) ∧ IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) (φ i / 𝓑.t) := by
  have hr : Module.finrank k⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have height_of_finite_family_nonneg : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  let F : ℕ × Fin (𝓑.m + 1) → K := fun p => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.ω p.2
  have complex_sign_to_zmod2 : ∀ l, F (index_selector 𝓑 l) = if l = 0 then 𝓑.t else if 𝓑.d l = 1 then 𝓑.ω l else 1 := by
    intro l
    unfold index_selector
    split_ifs <;> simp [F, Algebra.smul_def, 𝓑.omega_zero_eq_one]
  refine ⟨F ∘ index_selector 𝓑 ∘ Fin.cast hr, ?_, ⟨Fin.cast hr.symm 0, ?_⟩, fun i => ?_⟩
  · exact ((linear_independent_gen_omega 𝓑).comp _ (index_selector_injective 𝓑 hsub)).comp _ (Fin.cast_injective hr)
  · simp [complex_sign_to_zmod2]
  · simp only [Function.comp_apply, complex_sign_to_zmod2]
    set l := Fin.cast hr i
    split_ifs with h0 h1
    · exact ⟨mem_subalgebra_is_integral (Algebra.self_mem_adjoin_singleton k _), by rw [div_self height_of_finite_family_nonneg]; exact isIntegral_one⟩
    · refine ⟨dual_basis_integrality_trace.basis_elements_integral_over_adjoin 𝓑 l, ?_⟩
      have := dual_basis_integrality_trace.scaled_basis_element_integral_over_inverse_adjoin 𝓑 l
      rwa [h1, pow_one] at this
    · exact ⟨isIntegral_one, by rw [one_div]; exact mem_subalgebra_is_integral (Algebra.self_mem_adjoin_singleton k _)⟩

theorem multi_hypothesis_implies_transcendental_integral_basis_or_valuation : multi_hypothesis_implies_transcendental_integral_basis := by
  intro _ hSE rank_bound_inequality formally_smooth_4 k K _ _ _ _ x hx hfin hconst
  obtain ⟨𝓑, rfl, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := hSE k K ⟨⟨x, hx, hfin⟩, hconst⟩ x hx
  by_cases hsub : Subsingleton 𝓑.witt_eval2_map_commute
  · exact Or.inl (existence_integral_power_basis 𝓑 hsub)
  · obtain ⟨a, b, hab⟩ := (not_subsingleton_iff_nontrivial.1 hsub).exists_pair_ne
    have hinj : Function.Injective ![a, b] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    refine Or.inr ⟨𝓑.s ∘ ![a, b], (formally_smooth_4 k K 𝓑).1.comp _ hinj, fun i => ⟨?_, fun O hO ht => ?_⟩⟩
    · exact (rank_bound_inequality k K 𝓑.t _ 𝓑.transcendental hfin).1
        fun O hO _ => dual_basis_integrality_trace.kaehler_differential_in_span (aeval_homogeneous_scaling_span_integrality_transcendence _) O hO
    · exact valuation_bound_t_times_s 𝓑 (aeval_homogeneous_scaling_span_integrality_transcendence _) hO ht

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation

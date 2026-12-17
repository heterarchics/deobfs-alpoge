module

public import Proofs.componentwise_independence_2
public import Proofs.box_lift_integral_sums
public import Proofs.modular_approximation_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.box_component_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.global_zeta_properties spectral_character_approximation.canonical_submodule_pair



section Aux

private theorem integrable_on_positive_reals_sieve_integrability {f : ℝ → ℝ≥0} (hf : Measurable f) (h1 : ∀ μ, f μ ≤ 1) {Lp : ℝ}
    (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < Lp) :
    IntegrableOn (fun μ => (f μ : ℝ)) (Set.Ioi (0 : ℝ)) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 Lp) := integrableOn_const (by simp)
  have hg : Integrable ((Set.Ioo 1 Lp).indicator fun _ : ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioo).2 hI
  refine (hg.mono' (by fun_prop) (Filter.Eventually.of_forall fun μ => ?_)).integrableOn
  by_cases h0 : f μ = 0
  · simp [h0, Set.indicator_nonneg]
  · have hμ := hs μ h0
    rw [Set.indicator_of_mem (Set.mem_Ioo.2 hμ)]
    simpa [abs_of_nonneg (NNReal.coe_nonneg _)] using h1 μ

private theorem main_identity_difference (hW : prime_interval_and_condition_prop) {p : ℕ} [Fact p.Prime] {n : ℕ} {Lp : ℝ} (hLp : Lp ≤ p)
    {a c : ℕ → ℝ → ℝ≥0} (ham : ∀ m, Measurable (a m)) (preservation : ∀ m, Measurable (c m))
    (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1) (hc1 : ∀ m μ, c m μ ≤ 1)
    (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Lp) (hc : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < Lp) :
    integral_correction_term p n a c = sum_of_integrals n a - sum_of_integrals n c := by
  unfold integral_correction_term sum_of_integrals
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hW.1 p, ← integral_indicator measurableSet_Ioo]
  rw [additive_combinatorics_sieve.measure_integral_transform (fun μ hμ => ?_)]
  · rw [← integral_sub (integrable_on_positive_reals_sieve_integrability (ham m) (imaginary_part_inequality m) (ha m))
      (integrable_on_positive_reals_sieve_integrability (preservation m) (hc1 m) (hc m))]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : μ ≠ 0 := ne_of_gt hμ
    by_cases opaque_X_property_from_group_data : μ ∈ Set.Ioo (1 : ℝ) p
    · rw [Set.indicator_of_mem opaque_X_property_from_group_data]
      field_simp
    · rw [Set.indicator_of_notMem opaque_X_property_from_group_data, zero_div]
      have h1 : a m μ = 0 := by
        by_contra h
        obtain ⟨h2, h3⟩ := ha m μ h
        exact opaque_X_property_from_group_data ⟨h2, lt_of_lt_of_le h3 hLp⟩
      have h2 : c m μ = 0 := by
        by_contra h
        obtain ⟨h4, h5⟩ := hc m μ h
        exact opaque_X_property_from_group_data ⟨h4, lt_of_lt_of_le h5 hLp⟩
      simp [h1, h2]
  · by_contra hout
    exact hμ (Set.indicator_of_notMem (show μ ∉ Set.Ioo (1 : ℝ) p from hout) _)

end Aux

section Core

variable {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ]

open Classical in
theorem sieve_main_inequality_box_component_bounds (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (e : root_continuity_and_factorization Pl h_pl_type σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, decreasing_truncated_sequence_prop n (st α)) (h_swap_eq_sum : st_monotone_gap_condition e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (h_card_bound_8 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : uniform_random_variable fun o α => E α o)
    {k : ℕ} (ν : Fin k → ℤ) (hinj : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (h_lo_bound_2 : (σ' : ℝ) ≤ lo)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F)
    (hz : ∀ v, ∃ exists_derivative_operator : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 exists_derivative_operator ∧
      zc ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ exists_derivative_operator)
    (s : ℤ)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (h_total_degree : 8 * √(n : ℝ) * norm_from_origin (fibonacci_map_zmod_p (P : ℕ)
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ)) :
    k * σ' * sum_st_diagonal n st - sum_st_difference_up_lo e n st - 2 * Fintype.card Pl ≤
      inner_product_form (fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) zc
                          (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (span_of_finset_pairwise Finset.univ (Sum.elim
          (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
            (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
          (fun i => mollifier_function_construction (w.sys P h_card_bound_8) n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) := by
  classical
  set N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hN
  have hcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hinj (OnePoint.coe_injective h))]
    simp
  have h_lo_nonneg_2 : 0 ≤ lo := by linarith
  have h_ratio_nonneg : 0 ≤ hi := by linarith
  have h_coe_to_nnreal_2 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_lo_nonneg_2
  have coe_to_nnreal_eq : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_ratio_nonneg
  let f : (σ → ZMod ((P : ℕ) ^ n)) →
      (Pl → ZMod ((P : ℕ) ^ n)) × (Pl → ZMod ((P : ℕ) ^ n)) × (h_pl_type → ZMod ((P : ℕ) ^ n)) :=
    fun x => (fun π => x (e.up π), fun π => x (e.lo π), fun i => x (e (Sum.inr i)))
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy
      simp only [f, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | j
      · fin_cases i
        · exact congrFun h1 π
        · exact congrFun h2 π
      · exact congrFun h3 j
    · rintro ⟨A, B, C⟩
      refine ⟨fun α => match e.symm α with
        | Sum.inl (π, i) => if i = 0 then A π else B π
        | Sum.inr j => C j, ?_⟩
      simp [f, root_continuity_and_factorization.up, root_continuity_and_factorization.lo]
  have lie_adj_intertwining : uniform_random_variable fun o => ((fun π => E (e.up π) o), (fun π => E (e.lo π) o), (fun i => E (e (Sum.inr i)) o)) :=
    hE.comp (equiv_is_valid (Equiv.ofBijective f hfb))
  have key := main_inequality_bound_box_component_bounds_4 (w.sys P h_card_bound_8) w.rational_linear_map_integrality (n := n) (a := fun π => st (e.up π))
    (c := fun π => st (e.lo π)) (d := fun i => st (e (Sum.inr i))) (fun π => hst _) (fun π => hst _)
    (fun i => hst _) (fun π m μ _ => ⟨(h_swap_eq_sum π m μ).1, (h_swap_eq_sum π m μ).2.1⟩) (fun π m μ => (h_swap_eq_sum π m μ).2.2.1)
    (lo := lo.toNNReal) (hi := hi.toNNReal) (by rw [← NNReal.coe_le_coe, h_coe_to_nnreal_2]; simpa using hlo)
    (Real.toNNReal_le_toNNReal hlh) (by rw [h_coe_to_nnreal_2, coe_to_nnreal_eq]; exact hhi)
    (fun π m μ h => by rw [h_coe_to_nnreal_2, coe_to_nnreal_eq]; exact hsupp _ m μ h)
    (fun π => E (e.up π)) (fun π => E (e.lo π)) (fun i => E (e (Sum.inr i))) lie_adj_intertwining N (σ := σ')
    (by rw [← NNReal.coe_le_coe, h_coe_to_nnreal_2]; exact h_lo_bound_2) (by rw [hcard, coe_to_nnreal_eq]; exact_mod_cast hp) zc
    (fun v boolean_component_weight => by
      rw [hN, Finset.mem_image] at boolean_component_weight
      obtain ⟨u, -, rfl⟩ := boolean_component_weight
      exact hz u) _ h_total_degree
  have hg : ∀ α, cross_sum_p_adic (P : ℕ) n (st α) (st α) = weighted_integral_sum_additive_combinatorics_sieve n (st α) (st α) :=
    fun α => cone_eq w.rational_linear_map_integrality hLp (hs1 α) (hs1 α)
  have gram_det_result : ∑ π, combined_energy (P : ℕ) n (st (e.up π)) (st (e.lo π)) +
      ∑ i, cross_sum_p_adic (P : ℕ) n (st (e (Sum.inr i))) (st (e (Sum.inr i))) = sum_st_diagonal n st := by
    unfold sum_st_diagonal combined_energy
    simp only [hg]
    rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, root_continuity_and_factorization.up, root_continuity_and_factorization.lo]
  have main_theorem_assembly_3 : ∑ π, integral_correction_term (P : ℕ) n (st (e.up π)) (st (e.lo π)) = sum_st_difference_up_lo e n st := by
    unfold sum_st_difference_up_lo
    refine Finset.sum_congr rfl fun π _ => ?_
    exact main_identity_difference w.rational_linear_map_integrality hLp (hst _).1 (hst _).1 (hle _) (hle _) (hs1 _) (hs1 _)
  rw [hcard, gram_det_result, main_theorem_assembly_3] at key
  exact key

end Core

end spectral_character_approximation.box_component_bounds

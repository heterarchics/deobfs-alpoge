module
public import Proofs.integral_valuation_decomposition
public import Proofs.adjoin_transfer
public import Proofs.integrality_criterion_decomposition
public import Proofs.integral_valuation_subring_3
public import Proofs.integral_element_criterion

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.integrality_criterion_valuation
open NumberField smooth_frame_approximation_height_bounds Dual

namespace good_hypothesis

variable {K' : Type} [Field K'] {M : Type} [AddCommGroup M] [Module K' M]

theorem exterior_power_span_subring {g : ℕ} (S : Subring K')
    (hM : ∀ (s : S) (x : M), s • x = (s : K') • x) (hE : ∀ (s : S) (e : ⋀[K']^g M), s • e = (s : K') • e)
    (V : Set M) (v : Fin g → M) (boolean_component_weight : ∀ i, v i ∈ Submodule.span S V) :
    exteriorPower.ιMulti K' g v ∈
      Submodule.span S (Set.range fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : M)) := by
  classical
  choose n c u hcu using fun i => Submodule.mem_span_set'.mp (boolean_component_weight i)
  have hv' : v = fun i => ∑ t, ((c i t : S) : K') • ((u i t : V) : M) := by
    funext i
    rw [← hcu i]
    simp only [hM]
  rw [hv']
  have hsum := (exteriorPower.ιMulti K' g (M := M)).toMultilinearMap.map_sum
    (fun i t => ((c i t : S) : K') • ((u i t : V) : M))
  simp only [AlternatingMap.coe_multilinearMap] at hsum
  rw [hsum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have aeval_scaling_homogeneous_norm_and_integral_dependence := (exteriorPower.ιMulti K' g (M := M)).toMultilinearMap.map_smul_univ
    (fun i => ((c i (r i) : S) : K')) (fun i => ((u i (r i) : V) : M))
  simp only [AlternatingMap.coe_multilinearMap] at aeval_scaling_homogeneous_norm_and_integral_dependence
  rw [aeval_scaling_homogeneous_norm_and_integral_dependence]
  have hmem : (∏ i, ((c i (r i) : S) : K')) ∈ S := prod_mem fun i _ => (c i (r i)).2
  rw [show (∏ i, ((c i (r i) : S) : K')) = ((⟨_, hmem⟩ : S) : K') from rfl, ← hE]
  exact Submodule.smul_mem _ (⟨_, hmem⟩ : S) (Submodule.subset_span (Set.mem_range_self
    (f := fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : M)) fun i => u i (r i)))

end good_hypothesis

open good_hypothesis in
theorem coefficient_integrality_conditional (hD : coefficient_decomposition_statement_integrality_criterion_valuation_3) (hI : integral_element_valuation_membership) (hQ : fraction_decomposition_in_valuation) :
    coefficient_integrality_property_integrality_criterion_valuation := by
  classical
  intro hF L K F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m h_valuation_subring_5 hcov hO hc
  let O : ValuationSubring K := { h_valuation_subring_5.toSubring with mem_or_inv_mem' := hO.1 }
  obtain ⟨L', K', _, _, _, _, _, b, O', c, n, A, f, hK, halg, hcomap, hL', hc0, hmem, heq⟩ :=
    hD hF L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m O hcov hc
  set ι := algebraMap K K'
  have h_scaling_property (y : K) : ι y ∈ O' ↔ y ∈ h_valuation_subring_5 := by
    rw [← ValuationSubring.mem_comap, hcomap]
    rfl
  set R := Subring.closure (ι '' O ∪ Set.range (algebraMap L' K')) with hR
  have subring_le : R ≤ O'.toSubring := by
    refine Subring.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨y, hy, rfl⟩
      exact (h_scaling_property y).mpr hy
    · rintro _ ⟨l, rfl⟩
      exact hL' l
  set x : Fin g → K := fun j => (m.coord j : K) with hx
  have hxb : dual_algebraic_independent_finite_adjoin L x := ((hF.dual_module_height_product_formula_statement L K g).1 m).1
  have h_abv_pos : dual_algebraic_independent_finite_adjoin L' (ι ∘ x) := adjoin_map_transfer.linear_independence_preservation_adjoin_map_transfer hK hxb
  obtain ⟨hrep, -, -⟩ := (hF.dual_frame_determinant_characterization_dual_height_bound_instances L K g x).2.2 hxb
  choose J left_kernel_of_one_minus_eps using fun o : Fin g → K => (hrep (eval_2 L 1 o)).exists
  obtain ⟨eventually_nhdd, -, -⟩ := (hF.dual_frame_determinant_characterization_dual_height_bound_instances L' K' g (ι ∘ x)).2.2 h_abv_pos
  set omega_singleton := exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (ι (x j)) with h_extra_50
  have w_ne_zero : omega_singleton ≠ 0 := by
    have := ((hF.dual_frame_determinant_characterization_dual_height_bound_instances L' K' g (ι ∘ x)).2.1).mp h_abv_pos.1
    simpa [eval_2, h_extra_50] using this
  have hJ' (o : Fin g → K) :
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (ι (o i))) = ι (J o) • omega_singleton := by
    have h0 : ∑ j, eval_2 L (![1, -J o] j) (![o, x] j) = 0 := by
      rw [Fin.sum_univ_two]
      show eval_2 L 1 o + eval_2 L (-J o) x = 0
      rw [left_kernel_of_one_minus_eps o]
      simp only [eval_2, neg_smul, add_neg_cancel]
    have h1 := (hF.dual_wronskian_transfer_dual_height_bound_instances L K L' K' b ι g 2 ![1, -J o] ![o, x] hK.1).1 h0
    rw [Fin.sum_univ_two] at h1
    change eval_2 L' (ι 1) (ι ∘ o) + eval_2 L' (ι (-J o)) (ι ∘ x) = 0 at h1
    simp only [eval_2, map_one, one_smul, map_neg, neg_smul, Function.comp_apply, add_neg_eq_zero] at h1
    exact h1
  let S := O'.toSubring
  set V : Set (Ω[K'⁄L']) := (fun y => KaehlerDifferential.D L' K' (ι y)) '' O
  have coproduct_pair_prop (z : K') (hz : z ∈ R) : KaehlerDifferential.D L' K' z ∈ Submodule.span S V := by
    rw [hR] at hz
    induction hz using Subring.closure_induction with
    | mem z hz =>
      rcases hz with ⟨y, hy, rfl⟩ | ⟨l, rfl⟩
      · exact Submodule.subset_span ⟨y, hy, rfl⟩
      · rw [Derivation.map_algebraMap]
        exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | one => rw [Derivation.map_one_eq_zero]; exact Submodule.zero_mem _
    | add z₁ z₂ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | neg z _ h => rw [map_neg]; exact Submodule.neg_mem _ h
    | mul z₁ z₂ hz₁ hz₂ h₁ h₂ =>
      rw [Derivation.leibniz]
      exact Submodule.add_mem _ (Submodule.smul_mem _ (⟨z₁, subring_le (hR ▸ hz₁)⟩ : S) h₂)
        (Submodule.smul_mem _ (⟨z₂, subring_le (hR ▸ hz₂)⟩ : S) h₁)
  have h_kahler_in_span (y : K') (hy : y ∈ O') : KaehlerDifferential.D L' K' y ∈ Submodule.span S V := by
    obtain ⟨r, s, hr, hs, hs0, hsi, unique_derivation_implies_homogeneous_irreducibility⟩ := hQ K K' O O' halg hcomap y hy
    have hlb := (KaehlerDifferential.D L' K').leibniz y s
    rw [unique_derivation_implies_homogeneous_irreducibility] at hlb
    have hy' : KaehlerDifferential.D L' K' y =
        s⁻¹ • (KaehlerDifferential.D L' K' r - y • KaehlerDifferential.D L' K' s) := by
      rw [hlb, add_sub_cancel_left, inv_smul_smul₀ hs0]
    rw [hy']
    exact Submodule.smul_mem _ (⟨s⁻¹, hsi⟩ : S) (Submodule.sub_mem _ (coproduct_pair_prop r (hI L K L' K' b O hK hc r hr))
      (Submodule.smul_mem _ (⟨y, hy⟩ : S) (coproduct_pair_prop s (hI L K L' K' b O hK hc s hs))))
  set coeff_invert_map : Set (⋀[K']^g Ω[K'⁄L']) :=
    Set.range fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : Ω[K'⁄L'])
  have fin_n_property (j : Fin n) :
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (f j i)) ∈ Submodule.span S coeff_invert_map :=
    exterior_power_span_subring S (fun _ _ => rfl) (fun _ _ => rfl) V _ fun i => h_kahler_in_span _ ((hmem j).2 i)
  let good_function_structure_probabilistic_independence_bounds : K' → Prop := fun z => z = 0 ∨ ∃ o : Fin g → K, (∀ i, o i ∈ h_valuation_subring_5) ∧ J o ≠ 0 ∧ z * (ι (J o))⁻¹ ∈ O'
  have h_bounded_3 (e) (he : e ∈ Submodule.span S coeff_invert_map) : ∃ z, e = z • omega_singleton ∧ good_function_structure_probabilistic_independence_bounds z := by
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨u, rfl⟩ := he
      choose o ho height_bounded_of_strict using fun i => (u i).2
      have hu : (fun i => ((u i : V) : Ω[K'⁄L'])) = fun i => KaehlerDifferential.D L' K' (ι (o i)) :=
        funext fun i => (height_bounded_of_strict i).symm
      refine ⟨ι (J o), ?_, ?_⟩
      · show exteriorPower.ιMulti K' g (fun i => ((u i : V) : Ω[K'⁄L'])) = _
        rw [hu, hJ']
      by_cases h0 : J o = 0
      · left
        rw [h0, map_zero]
      · right
        refine ⟨o, ho, h0, ?_⟩
        rw [mul_inv_cancel₀ ((map_ne_zero ι).mpr h0)]
        exact O'.one_mem
    | zero => exact ⟨0, (zero_smul _ _).symm, Or.inl rfl⟩
    | add e₁ e₂ _ _ h₁ h₂ =>
      obtain ⟨z₁, rfl, g₁⟩ := h₁
      obtain ⟨z₂, rfl, g₂⟩ := h₂
      refine ⟨z₁ + z₂, (add_smul _ _ _).symm, ?_⟩
      rcases g₁ with rfl | ⟨o₁, ho₁, hJ₁, hz₁⟩
      · simpa using g₂
      rcases g₂ with rfl | ⟨o₂, ho₂, h_compat_3, hz₂⟩
      · rw [add_zero]
        exact Or.inr ⟨o₁, ho₁, hJ₁, hz₁⟩
      right
      have h_ideal_ne_zero : ι (J o₁) ≠ 0 := (map_ne_zero ι).mpr hJ₁
      have map_ne_zero_2 : ι (J o₂) ≠ 0 := (map_ne_zero ι).mpr h_compat_3
      rcases O.mem_or_inv_mem (J o₂ / J o₁) with h | h
      · refine ⟨o₁, ho₁, hJ₁, ?_⟩
        have hq : ι (J o₂ / J o₁) ∈ O' := (h_scaling_property _).mpr h
        have he : (z₁ + z₂) * (ι (J o₁))⁻¹ = z₁ * (ι (J o₁))⁻¹ + z₂ * (ι (J o₂))⁻¹ * ι (J o₂ / J o₁) := by
          rw [map_div₀]
          field_simp
        rw [he]
        exact add_mem hz₁ (mul_mem hz₂ hq)
      · refine ⟨o₂, ho₂, h_compat_3, ?_⟩
        have hq : ι (J o₁ / J o₂) ∈ O' := (h_scaling_property _).mpr (by rw [inv_div] at h; exact h)
        have he : (z₁ + z₂) * (ι (J o₂))⁻¹ = z₁ * (ι (J o₁))⁻¹ * ι (J o₁ / J o₂) + z₂ * (ι (J o₂))⁻¹ := by
          rw [map_div₀]
          field_simp
        rw [he]
        exact add_mem (mul_mem hz₁ hq) hz₂
    | smul s e _ h =>
      obtain ⟨z, rfl, hz⟩ := h
      refine ⟨(s : K') * z, ?_, ?_⟩
      · show (s : K') • (z • omega_singleton) = _
        rw [smul_smul]
      rcases hz with rfl | ⟨o, ho, filtered_submodule_zero_2, h_cross_block⟩
      · left
        rw [mul_zero]
      · right
        refine ⟨o, ho, filtered_submodule_zero_2, ?_⟩
        rw [mul_assoc]
        exact mul_mem s.2 h_cross_block
  have h_in_span_2 : (∑ j, A j • exteriorPower.ιMulti K' g fun i => KaehlerDifferential.D L' K' (f j i)) ∈
      Submodule.span S coeff_invert_map :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (⟨A j, (hmem j).1⟩ : S) (fin_n_property j)
  obtain ⟨z, hz, h_cond⟩ := h_bounded_3 _ h_in_span_2
  rw [← heq] at hz
  have hφ : algebraMap L' K' c * ι (m.coeff : K) = z := by
    apply smul_left_injective K' w_ne_zero
    simp only
    rw [← hz, transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, smul_smul]
  have hc' : algebraMap L' K' c ≠ 0 := (map_ne_zero _).mpr hc0
  have norm_nonneg_z : z ≠ 0 := by
    rw [← hφ]
    exact mul_ne_zero hc' ((map_ne_zero _).mpr (by exact_mod_cast m.coeff_ne_zero))
  obtain ⟨o, ho, filtered_submodule_zero_2, h_cross_block⟩ := h_cond.resolve_left norm_nonneg_z
  have h_map_ne_zero_7 : ι (J o) ≠ 0 := (map_ne_zero ι).mpr filtered_submodule_zero_2
  have hq : (m.coeff : K) / J o ∈ h_valuation_subring_5 := by
    rw [← h_scaling_property, map_div₀]
    have he : ι (m.coeff : K) / ι (J o) = algebraMap L' K' c⁻¹ * (z * (ι (J o))⁻¹) := by
      rw [← hφ, map_inv₀]
      field_simp
    rw [he]
    exact mul_mem (hL' _) h_cross_block
  refine ⟨1, fun _ => (m.coeff : K) / J o, fun _ => o, fun _ => ⟨hq, ho⟩, ?_⟩
  have h1 := left_kernel_of_one_minus_eps o
  simp only [eval_2, one_smul] at h1
  rw [Fin.sum_univ_one, h1, smul_smul, div_mul_cancel₀ _ filtered_submodule_zero_2, transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator]
  simp [hx]

public theorem coefficient_integrality_unconditional : coefficient_integrality_property_integrality_criterion_valuation :=
  coefficient_integrality_conditional coefficient_decomposition_statement_integrality_criterion_valuation_2 integral_element_in_valuation_subring_public integral_element_criterion_instance

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.integrality_criterion_valuation

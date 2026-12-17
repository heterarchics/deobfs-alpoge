import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

namespace exponential_twist_preservation
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem bounded_coefficient_decomposition_bounded_coefficient_span_lemmas {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {g : Fin r → V} (hg : orthogonal_basis b ν g)
    {v : V} (frame_derivative_formula : v ∈ Submodule.span k (Set.range g)) (h1 : ν v ≤ 1) :
    ∃ a : Fin r → k, (∀ i, b (a i) ≤ 1) ∧ v = ∑ i, a i • g i := by
  obtain ⟨a, rfl⟩ := orthogonal_basis.basis_image_in_span (e := g) v frame_derivative_formula
  exact ⟨a, fun i => (orthonormal_basis_norm_bound hg a i).trans h1, rfl⟩

theorem span_rescale_containment {r : ℕ} {f : Fin r → V} {c : Fin r → k} (hc : ∀ i, c i ≠ 0) :
    Submodule.span k (Set.range f) ≤ Submodule.span k (Set.range fun i => c i • f i) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  have : f i = (c i)⁻¹ • (c i • f i) := by rw [smul_smul, inv_mul_cancel₀ (hc i), one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem nonzero_coefficient_from_valuation {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {f : Fin r → V} {c : Fin r → k}
    (h : orthogonal_basis b ν fun i => c i • f i) (i : Fin r) : c i ≠ 0 := by
  intro h0
  have h1 := valuation_basis_eq_one h i
  simp only [h0, zero_smul] at h1
  rw [filtration_zero_map_is_zero h] at h1
  exact zero_ne_one h1

theorem tensor_product_span_bound_coefficients {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {W : Submodule k V}
    {W' : Submodule k V'} {r r' : ℕ} {g : Fin r → V} {g' : Fin r' → V'} (hg : orthogonal_basis b ν g) (hg' : orthogonal_basis b ν' g')
    (hW : W ≤ Submodule.span k (Set.range g)) (hW' : W' ≤ Submodule.span k (Set.range g'))
    {s : V ⊗[k] V'} (hs : s ∈ tensor_add_subgroup_closure k (bounded_degree_set ν W) (bounded_degree_set ν' W')) :
    ∃ β : Fin r → Fin r' → k, (∀ l l', b (β l l') ≤ 1) ∧ s = ∑ l, ∑ l', β l l' • (g l ⊗ₜ[k] g' l') := by
  refine span_box_induction (p := fun s => ∃ β : Fin r → Fin r' → k, (∀ l l', b (β l l') ≤ 1) ∧
    s = ∑ l, ∑ l', β l l' • (g l ⊗ₜ[k] g' l')) ?_ ?_ ?_ ?_ hs
  · intro u hu q hq
    obtain ⟨a, ha, rfl⟩ := bounded_coefficient_decomposition_bounded_coefficient_span_lemmas hg (hW hu.1) hu.2
    obtain ⟨a', ha', rfl⟩ := bounded_coefficient_decomposition_bounded_coefficient_span_lemmas hg' (hW' hq.1) hq.2
    refine ⟨fun l l' => a l * a' l', fun l l' => ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' (ha l) (ha' l')
    · rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]
  · exact ⟨0, fun _ _ => by simp, by simp⟩
  · rintro s t ⟨β, hβ, rfl⟩ ⟨β', hβ', rfl⟩
    refine ⟨β + β', fun l l' => (Valuation.map_add b _ _).trans (max_le (hβ l l') (hβ' l l')), ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · rintro s ⟨β, hβ, rfl⟩
    refine ⟨-β, fun l l' => by simpa using hβ l l', ?_⟩
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

end exponential_twist_preservation

theorem single_hypothesis_implies_a_lattice_reduction_valuation_main_results_3 : single_hypothesis_implies_a_lattice_reduction_valuation_main_results_2 := by
  intro hA k V V' _ _ _ _ _ b ν μ ν' μ' W W' hν hμ hν' hμ' hle hle' s hs hs0
  obtain ⟨r, f, c, homogeneous_submodule_as_span, hfμ, hgν, -⟩ := (hA.norm k V V' b).common μ ν W hμ hν
  obtain ⟨r', f', c', lin_indep_bound, common_result, common_result_2, -⟩ := (hA.norm k V' V b).common μ' ν' W' hμ' hν'
  have hc := exponential_twist_preservation.nonzero_coefficient_from_valuation hgν
  have hc' := exponential_twist_preservation.nonzero_coefficient_from_valuation common_result_2
  have h_orthogonal_6 : ∀ l, f l ∈ W := fun l => homogeneous_submodule_as_span ▸ Submodule.subset_span ⟨l, rfl⟩
  have f_vanishes_on_w : ∀ l, f' l ∈ W' := fun l => lin_indep_bound ▸ Submodule.subset_span ⟨l, rfl⟩
  have hcb : ∀ l, b (c l) ≤ 1 := fun l => by
    calc b (c l) = μ (c l • f l) := (valuation_scaled_basis_eq_bound hfμ _ _).symm
      _ ≤ ν (c l • f l) := hle _ (W.smul_mem _ (h_orthogonal_6 l))
      _ = 1 := valuation_basis_eq_one hgν l
  have h_coeff_bound_16 : ∀ l, b (c' l) ≤ 1 := fun l => by
    calc b (c' l) = μ' (c' l • f' l) := (valuation_scaled_basis_eq_bound common_result _ _).symm
      _ ≤ ν' (c' l • f' l) := hle' _ (W'.smul_mem _ (f_vanishes_on_w l))
      _ = 1 := valuation_basis_eq_one common_result_2 l
  have hW : W ≤ Submodule.span k (Set.range fun i => c i • f i) := by
    rw [← homogeneous_submodule_as_span]; exact exponential_twist_preservation.span_rescale_containment hc
  have hW' : W' ≤ Submodule.span k (Set.range fun i => c' i • f' i) := by
    rw [← lin_indep_bound]; exact exponential_twist_preservation.span_rescale_containment hc'
  obtain ⟨β, hβ, support_subset_s⟩ := exponential_twist_preservation.tensor_product_span_bound_coefficients hgν common_result_2 hW hW' hs
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin r → Fin r' → k, ∀ l l', δ l l' = β l l' * (c l * c' l') := ⟨_, fun _ _ => rfl⟩
  have hsδ : s = ∑ l, ∑ l', δ l l' • (f l ⊗ₜ[k] f' l') := by
    rw [support_subset_s]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    simp only [hδ, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    congr 1
    ring
  have kernel_nonzero : ∃ l l', δ l l' ≠ 0 := by
    by_contra h
    push Not at h
    apply hs0
    rw [hsδ]
    simp [h]
  obtain ⟨l1, h_one_le_l_2, l_ne_one⟩ := kernel_nonzero
  obtain ⟨p0, -, hp0⟩ := Finset.exists_max_image Finset.univ (fun p : Fin r × Fin r' => b (δ p.1 p.2))
    ⟨(l1, h_one_le_l_2), Finset.mem_univ _⟩
  have hc0 : δ p0.1 p0.2 ≠ 0 := by
    intro h0
    have := hp0 (l1, h_one_le_l_2) (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact l_ne_one ((Valuation.zero_iff b).1 (le_antisymm this zero_le))
  have h_quarter_nonneg : b (δ p0.1 p0.2) ≠ 0 := (Valuation.ne_zero_iff b).2 hc0
  have hνf : ∀ l, ν (f l) = b (c l)⁻¹ := fun l => by
    have := valuation_scaled_basis_eq_bound hgν (c l)⁻¹ l
    simp only [smul_smul, inv_mul_cancel₀ (hc l), one_smul] at this
    exact this
  have nu_f_eq_b_inv : ∀ l, ν' (f' l) = b (c' l)⁻¹ := fun l => by
    have := valuation_scaled_basis_eq_bound common_result_2 (c' l)⁻¹ l
    simp only [smul_smul, inv_mul_cancel₀ (hc' l), one_smul] at this
    exact this
  refine ⟨r, r', f, f', fun l l' => δ l l' / δ p0.1 p0.2, δ p0.1 p0.2, h_orthogonal_6, f_vanishes_on_w, hfμ, common_result, hc0, ?_, ?_,
    ⟨p0.1, p0.2, ?_⟩, ?_⟩
  · rw [hsδ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [← TensorProduct.smul_tmul', smul_smul]
    congr 1
    field_simp
  · intro l l'
    dsimp only
    rw [map_div₀]
    exact div_le_one_of_le₀ (hp0 (l, l') (Finset.mem_univ _)) zero_le
  · dsimp only
    rw [div_self hc0, map_one]
  · intro l l' h1
    dsimp only at h1
    rw [map_div₀, div_eq_one_iff_eq h_quarter_nonneg] at h1
    have hbl : b (c l) ≠ 0 := (Valuation.ne_zero_iff b).2 (hc l)
    have h_normalized_blowup_2 : b (c' l') ≠ 0 := (Valuation.ne_zero_iff b).2 (hc' l')
    constructor
    · rw [← h1, hνf, hδ, map_mul, map_mul, map_inv₀, mul_comm (b (c l)), ← mul_assoc, mul_inv_cancel_right₀ hbl]
      exact mul_le_one' (hβ l l') (h_coeff_bound_16 l')
    · rw [← h1, nu_f_eq_b_inv, hδ, map_mul, map_mul, map_inv₀, ← mul_assoc, mul_inv_cancel_right₀ h_normalized_blowup_2]
      exact mul_le_one' (hβ l l') (hcb l)

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

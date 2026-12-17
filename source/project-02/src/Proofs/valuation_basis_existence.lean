import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace prop_implication_chain_7_holds

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem exists_scalar_in_valuation_submodule {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (hW : has_orthogonal_basis b ν W)
    {p : V} (hp : p ∈ W) (h0 : p ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ ν p = b c := by
  obtain ⟨r, e, hs, he⟩ := hW
  obtain ⟨a, rfl⟩ := orthogonal_basis.basis_image_in_span (e := e) p (hs ▸ hp)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (by simp) h0
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    fun j => b (a j)
  refine ⟨a i, fun hai => h0 ?_, by rw [he, hi]⟩
  have ha : ∀ j, a j = 0 := fun j => by
    have hj := Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)
    rw [hi, hai, map_zero] at hj
    exact (Valuation.zero_iff b).mp (le_antisymm hj (by positivity))
  simp [ha]

theorem galois_equivariance_of_linear_combination {N : finite_intermediate_fields L t} {ν : ring_hom_data L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (hr : number_field_p_adic_transfer N ν e) {g : Matrix (Fin r) (Fin r) Ω} (hg : ∀ i j, g i j ∈ N.1)
    {c : Fin r → Ω} {b b' : ring_hom_data L t} (hb' : orthogonal_basis b'.1 (ν b') fun i => c i • ∑ j, g i j • e j)
    (γ : Ω ≃ₐ[N.1] Ω) (hm : b.row_op_closed_property γ b') :
    orthogonal_basis b.1 (ν b) fun i => γ (c i) • ∑ j, g i j • e j := by
  have key : ∀ x y : Fin r → Ω, ∑ i, x i • (y i • ∑ j, g i j • e j) =
      ∑ j, (∑ i, x i * (y i * g i j)) • e j := by
    intro x y
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hfix : ∀ i j, γ (g i j) = g i j := fun i j => by
    simpa using γ.commutes (⟨g i j, hg i j⟩ : N.1)
  intro a
  have hγ : ∀ j, ∑ i, a i * (γ (c i) * g i j) = γ (∑ i, γ.symm (a i) * (c i * g i j)) := by
    intro j
    simp [map_sum, map_mul, hfix]
  have h2 := hr γ b b' hm fun j => ∑ i, γ.symm (a i) * (c i * g i j)
  have h3 := hb' fun i => γ.symm (a i)
  show ν b (∑ i, a i • (γ (c i) • ∑ j, g i j • e j)) = _
  rw [key a (fun i => γ (c i))]
  simp_rw [hγ]
  rw [← h2, ← key (fun i => γ.symm (a i)) c]
  refine h3.trans ?_
  congr 1
  funext i
  exact (hm _).trans (congrArg b.1 (γ.apply_symm_apply _))

theorem span_range_delta_eq_ideal {W : Submodule Ω V} [FiniteDimensional Ω W] {f : Fin (finrank Ω W) → V}
    (hf : ∀ i, f i ∈ W) (hli : LinearIndependent Ω f) : Submodule.span Ω (Set.range f) = W := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hf)
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

theorem rational_function (hM : integral_valuation_structure L t) (hD : height_function_structure_reduced_basis_valuation L t V V V) (index_three : ring_hom_data L t)
    {ν : ring_hom_data L t → V → ℝ≥0} {W : Submodule Ω V} (hW : admissible_norm ν W) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ℕ) (H : ι → Fin r → V), (∀ m i, H m i ∈ W ∧ H m i ≠ 0) ∧
      ∀ b : ring_hom_data L t, ∃ m, ∃ d : Fin r → Ω, orthogonal_basis b.1 (ν b) (fun i => d i • H m i) ∧
        Submodule.span Ω (Set.range fun i => d i • H m i) = W := by
  have := (hW.1 index_three).power_basis_setup_finite_dim
  obtain ⟨hli, homogeneous_submodule_as_span⟩ := basis_linear_independent_and_spans W
  have hA : admissible_norm ν (Submodule.span Ω (Set.range (lift_to_extended_index W))) := by rw [homogeneous_submodule_as_span]; exact hW
  obtain ⟨-, -, ⟨N, hN⟩, hon⟩ := hD.basis ν _ (lift_to_extended_index W) hA hli
  obtain ⟨s, hs⟩ := hM.finite N _ hon
  have inductive_hyp : ∀ b' : s, ∃ (g : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω)
      (c : Fin (finrank Ω W) → Ω), (∀ i j, g i j ∈ N.1) ∧
        orthogonal_basis b'.1.1 (ν b'.1) fun i => c i • ∑ j, g i j • lift_to_extended_index W j := by
    intro b'
    refine hD.lift_relation_to_base_field N ν _ (lift_to_extended_index W) b'.1 hli hN ?_
    rw [homogeneous_submodule_as_span]; exact hW.1 _
  choose g c hg hc using inductive_hyp
  let H : Option s → Fin (finrank Ω W) → V :=
    fun m => m.elim (lift_to_extended_index W) fun b' i => ∑ j, g b' i j • lift_to_extended_index W j
  have le_of_kernel : ∀ m i, H m i ∈ W := by
    rintro (_ | b') i
    · exact basis_element_in_submodule W i
    · exact W.sum_mem fun j _ => W.smul_mem _ (basis_element_in_submodule W j)
  have h_alg_indep_apply : ∀ m i, H m i ≠ 0 := by
    rintro (_ | b') i h
    · exact hli.ne_zero i h
    · have h1 := (hc b').apply i
      change ∑ j, g b' i j • lift_to_extended_index W j = 0 at h
      rw [h, smul_zero, (hc b').witt_map_zero] at h1
      exact zero_ne_one h1
  refine ⟨Option s, inferInstance, _, H, fun m i => ⟨le_of_kernel m i, h_alg_indep_apply m i⟩, fun b => ?_⟩
  have h_deformation : ∀ m (d : Fin (finrank Ω W) → Ω), orthogonal_basis b.1 (ν b) (fun i => d i • H m i) →
      Submodule.span Ω (Set.range fun i => d i • H m i) = W := fun m d h =>
    span_range_delta_eq_ideal (fun i => W.smul_mem _ (le_of_kernel m i)) h.linear_independent_preserved
  rcases hs b with h | ⟨b', hb', h_c_prime_3⟩
  · have h' : orthogonal_basis b.1 (ν b) fun i => (1 : Fin (finrank Ω W) → Ω) i • H none i := by
      simpa [H] using h
    exact ⟨none, 1, h', h_deformation _ _ h'⟩
  · obtain ⟨γ, hm⟩ := hM.conj N b b' h_c_prime_3
    have h := galois_equivariance_of_linear_combination hN (hg ⟨b', hb'⟩) (hc ⟨b', hb'⟩) γ hm
    exact ⟨some ⟨b', hb'⟩, _, h, h_deformation _ _ h⟩

theorem line_chart (hM : integral_valuation_structure L t) (hD : height_function_structure_reduced_basis_valuation L t V V V)
    (hG : ∀ φ : ring_hom_data L t → ℝ≥0, (∀ b, ∃ c, c ≠ 0 ∧ φ b = b.1 c) → finite_dg_structure (fun b => neg_log (φ b)) →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b, A.sup b.1 = φ b * max 1 (b.1 t) ^ k)
    {ν : ring_hom_data L t → V → ℝ≥0} {W : Submodule Ω V} (hW : admissible_norm ν W) {p : V} (hp : p ∈ W)
    (h0 : p ≠ 0) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω,
      ∀ b : ring_hom_data L t, A.sup b.1 = (ν b p)⁻¹ * max 1 (b.1 t) ^ k := by
  refine hG (fun b => (ν b p)⁻¹) ?_ ?_
  · intro b
    obtain ⟨c, hc, h⟩ := exists_scalar_in_valuation_submodule (hW.1 b) hp h0
    exact ⟨c⁻¹, inv_ne_zero hc, by rw [h, map_inv₀]⟩
  · have h1 := (hD.line ν W p hW hp h0).1
    have h2 := hM.map₂ (fun x _ => -x) _ 0 (by simp) h1 zero_satisfies_reduced_basis_valuation
    simpa [valuation_inv_reduced_basis_valuation] using h2

end prop_implication_chain_7_holds

theorem prop_implication_chain_7_holds : valuation_growth_implies_module_approximation := by
  intro k hG L Ω _ _ _ t h V _ _ ν W hW
  have hM := k.local_existence_main h
  have hD := k.combined_axioms.degree L Ω t h V V V
  obtain ⟨index_three⟩ := k.nonempty_scheme_height_bounds h
  obtain ⟨ι, _, r, H, hH, hcov⟩ := prop_implication_chain_7_holds.rational_function hM hD index_three hW
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ b : ring_hom_data L t, ∀ (c : Ω), ∀ p ∈ W, ν b (c • p) = b.1 c * ν b p := by
    intro b c p hp
    obtain ⟨r', e', hs', coroot_commutes_with_other_e⟩ := hW.1 b
    exact coroot_commutes_with_other_e.smul c (hs' ▸ hp)
  have hl : ∀ x : ι × Fin r, ∃ k₀ : ℕ, ∀ n ≥ k₀, ∃ A : Finset Ω,
      ∀ b : ring_hom_data L t, A.sup b.1 = (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n :=
    fun x => prop_implication_chain_7_holds.line_chart hM hD (hG L Ω t h).2.2 hW (hH x.1 x.2).1 (hH x.1 x.2).2
  choose k₀ hk₀ using hl
  refine ⟨Finset.univ.sup k₀, fun n hn => ?_⟩
  have hA : ∀ x : ι × Fin r, ∃ A : Finset Ω,
      ∀ b : ring_hom_data L t, A.sup b.1 = (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n :=
    fun x => hk₀ x n ((Finset.le_sup (Finset.mem_univ x)).trans hn)
  choose A hA using hA
  refine ⟨Finset.univ.biUnion fun x => (A x).image fun a => a • H x.1 x.2, fun b => ⟨?_, ?_⟩⟩
  · intro q hq
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hq
    obtain ⟨x, a, ha, rfl⟩ := hq
    refine ⟨W.smul_mem a (hH x.1 x.2).1, ?_⟩
    have hle : b.1 a ≤ (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n := by
      rw [← hA x b]; exact Finset.le_sup ha
    obtain ⟨c, hc, hν⟩ := prop_implication_chain_7_holds.exists_scalar_in_valuation_submodule (hW.1 b) (hH x.1 x.2).1 (hH x.1 x.2).2
    have kernel_nonzero : ν b (H x.1 x.2) ≠ 0 := by rw [hν]; exact (Valuation.ne_zero_iff _).mpr hc
    rw [aeval_homogeneous_scaling_span_integrality_transcendence b a _ (hH x.1 x.2).1]
    calc b.1 a * ν b (H x.1 x.2)
        ≤ (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n * ν b (H x.1 x.2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = max 1 (b.1 t) ^ n := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ kernel_nonzero, one_mul]
  · intro v frame_derivative_formula v_none_eq_x
    obtain ⟨m, d, hon, h_deformation⟩ := hcov b
    have hd : ∀ i, b.1 (d i) * ν b (H m i) = 1 := fun i => by
      rw [← aeval_homogeneous_scaling_span_integrality_transcendence b _ _ (hH m i).1]; exact hon.apply i
    obtain ⟨a, rfl⟩ := orthogonal_basis.basis_image_in_span (e := fun i => d i • H m i) v (h_deformation ▸ frame_derivative_formula)
    have hv' : ν b (∑ i, a i • (d i • H m i)) = Finset.univ.sup fun j => b.1 (a j) := hon a
    have m_pos_x : 0 < max 1 (b.1 t) ^ n := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
    have hai : ∀ i, b.1 (a i) ≤ max 1 (b.1 t) ^ n := fun i => by
      rw [hv'] at v_none_eq_x
      exact (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i)).trans v_none_eq_x
    have hsup : ∀ i, (A (m, i)).sup b.1 = b.1 (d i) * max 1 (b.1 t) ^ n := fun i => by
      rw [hA (m, i) b, inv_eq_of_mul_eq_one_left (hd i)]
    have h_det_ne_zero_17 : ∀ i, b.1 (d i) ≠ 0 := fun i h => by simpa [h] using hd i
    have hpos : ∀ i, b.1 (d i) * max 1 (b.1 t) ^ n ≠ 0 := fun i => mul_ne_zero (h_det_ne_zero_17 i) m_pos_x.ne'
    have hα : ∀ i, ∃ α ∈ A (m, i), b.1 α = b.1 (d i) * max 1 (b.1 t) ^ n := fun i => by
      have kernel_nonzero : (A (m, i)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have h' := hsup i
        rw [h, Finset.sup_empty] at h'
        exact hpos i h'.symm
      obtain ⟨α, hα, he⟩ := Finset.exists_mem_eq_sup _ kernel_nonzero b.1
      exact ⟨α, hα, he ▸ hsup i⟩
    choose α norm_bound_3 h_log_bound_13 using hα
    have hα0 : ∀ i, α i ≠ 0 := fun i h => by
      have h' := h_log_bound_13 i
      rw [h, map_zero] at h'
      exact hpos i h'.symm
    refine ⟨fun q => ∑ i, if q = α i • H m i then a i * d i / α i else 0, fun q => ?_, ?_⟩
    · apply Valuation.map_sum_le
      intro i _
      split_ifs
      · rw [map_div₀, map_mul, h_log_bound_13 i, mul_comm (b.1 (a i)), mul_div_mul_left _ _ (h_det_ne_zero_17 i),
          div_le_iff₀ m_pos_x, one_mul]
        exact hai i
      · simp
    · simp only [Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem : α i • H m i ∈ Finset.univ.biUnion fun x => (A x).image fun a => a • H x.1 x.2 :=
        Finset.mem_biUnion.mpr ⟨(m, i), Finset.mem_univ _, Finset.mem_image.mpr ⟨α i, norm_bound_3 i, rfl⟩⟩
      simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
      rw [smul_smul, smul_smul, div_mul_cancel₀ _ (hα0 i)]

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

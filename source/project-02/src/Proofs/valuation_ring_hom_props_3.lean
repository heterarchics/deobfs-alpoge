import Proofs.orthogonal_basis_norm

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField Module
open scoped NNReal

theorem valuation_zero_eq_zero_reduced_basis_valuation : neg_log 0 = 0 := by simp [neg_log]

theorem valuation_one_eq_zero_reduced_basis_valuation : neg_log 1 = 0 := by simp [neg_log]

theorem log_mul_nonneg {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) : neg_log (x * y) = neg_log x + neg_log y := by
  simp only [neg_log, NNReal.coe_mul]
  rw [Real.log_mul (by exact_mod_cast hx) (by exact_mod_cast hy)]
  ring

theorem valuation_inv_reduced_basis_valuation (x : ℝ≥0) : neg_log x⁻¹ = -neg_log x := by
  simp [neg_log, Real.log_inv]

theorem valuation_antitone_reduced_basis_valuation_2 {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : neg_log y ≤ neg_log x := by
  simp only [neg_log, neg_le_neg_iff]
  exact Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

theorem valuation_finset_prod_reduced_basis_valuation {ι : Type} (s : Finset ι) (f : ι → ℝ≥0) (h : ∀ i ∈ s, f i ≠ 0) :
    neg_log (∏ i ∈ s, f i) = ∑ i ∈ s, neg_log (f i) := by
  simp only [neg_log, NNReal.coe_prod]
  rw [Real.log_prod (fun i hi => by exact_mod_cast h i hi), Finset.sum_neg_distrib]

theorem log_pow_nonneg (x : ℝ≥0) (n : ℕ) : neg_log (x ^ n) = n * neg_log x := by
  simp [neg_log, Real.log_pow]

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
  {r : ℕ} {e : Fin r → V}

theorem orthogonal_basis.witt_map_zero (h : orthogonal_basis b ν e) : ν 0 = 0 := by
  have h0 := h 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Valuation.map_zero] at h0
  rw [h0]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (by positivity)

theorem orthogonal_basis.apply (h : orthogonal_basis b ν e) (i : Fin r) : ν (e i) = 1 := by
  have h1 := h (Pi.single i 1)
  have hs : ∑ j, (Pi.single i (1 : Ω) : Fin r → Ω) j • e j = e i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hs] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · have := Finset.le_sup (f := fun j => b ((Pi.single i (1 : Ω) : Fin r → Ω) j)) (Finset.mem_univ i)
    simpa using this

theorem orthogonal_basis.linear_independent_preserved (h : orthogonal_basis b ν e) : LinearIndependent Ω e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := h g
  rw [hg, h.witt_map_zero] at h1
  have hle : b (g i) ≤ Finset.univ.sup fun j => b (g j) :=
    Finset.le_sup (f := fun j => b (g j)) (Finset.mem_univ i)
  rw [← h1] at hle
  exact (Valuation.zero_iff b).mp (le_antisymm hle (by positivity))

theorem orthogonal_basis.basis_image_in_span (v : V) (frame_derivative_formula : v ∈ Submodule.span Ω (Set.range e)) :
    ∃ a : Fin r → Ω, v = ∑ i, a i • e i := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp frame_derivative_formula
  exact ⟨a, ha.symm⟩

theorem orthogonal_basis.smul (h : orthogonal_basis b ν e) (c : Ω) {v : V} (frame_derivative_formula : v ∈ Submodule.span Ω (Set.range e)) :
    ν (c • v) = b c * ν v := by
  obtain ⟨a, rfl⟩ := orthogonal_basis.basis_image_in_span v frame_derivative_formula
  have hc : c • ∑ i, a i • e i = ∑ i, (c * a i) • e i := by
    rw [Finset.smul_sum]; simp [mul_smul]
  rw [hc, h, h]
  simp only [map_mul]
  rw [NNReal.mul_finset_sup]

theorem orthogonal_basis.c_plus_8_le_C (h : orthogonal_basis b ν e) {v w : V} (frame_derivative_formula : v ∈ Submodule.span Ω (Set.range e))
    (hw : w ∈ Submodule.span Ω (Set.range e)) : ν (v + w) ≤ max (ν v) (ν w) := by
  obtain ⟨a, rfl⟩ := orthogonal_basis.basis_image_in_span v frame_derivative_formula
  obtain ⟨a', rfl⟩ := orthogonal_basis.basis_image_in_span w hw
  have hs : ∑ i, a i • e i + ∑ i, a' i • e i = ∑ i, (a i + a' i) • e i := by
    rw [← Finset.sum_add_distrib]; simp [add_smul]
  rw [hs, h, h, h]
  apply Finset.sup_le
  intro i _
  refine (Valuation.map_add b _ _).trans (max_le_max ?_ ?_)
  · exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)
  · exact Finset.le_sup (f := fun j => b (a' j)) (Finset.mem_univ i)

theorem has_orthogonal_basis.power_basis_setup_finite_dim {W : Submodule Ω V} (h : has_orthogonal_basis b ν W) : FiniteDimensional Ω W := by
  obtain ⟨r, e, hs, -⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem has_orthogonal_basis.finrank_eq_span_dim {W : Submodule Ω V} (h : orthogonal_basis b ν e) (hs : Submodule.span Ω (Set.range e) = W) :
    finrank Ω W = r := by
  subst hs
  rw [finrank_span_eq_card h.linear_independent_preserved, Fintype.card_fin]

theorem basis_element_in_submodule (W : Submodule Ω V) (i : Fin (finrank Ω W)) : lift_to_extended_index W i ∈ W := by
  unfold lift_to_extended_index
  split_ifs
  · exact (finBasis Ω W i).2
  · exact W.zero_mem

theorem basis_linear_independent_and_spans (W : Submodule Ω V) [FiniteDimensional Ω W] :
    LinearIndependent Ω (lift_to_extended_index W) ∧ Submodule.span Ω (Set.range (lift_to_extended_index W)) = W := by
  have hb : lift_to_extended_index W = W.subtype ∘ finBasis Ω W := by
    have hf : Module.Finite Ω W := inferInstance
    unfold lift_to_extended_index
    rw [dif_pos hf]
    rfl
  rw [hb]
  refine ⟨(finBasis Ω W).linearIndependent.map' W.subtype (Submodule.ker_subtype W), ?_⟩
  rw [Set.range_comp, Submodule.span_image, (finBasis Ω W).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem orthogonal_basis.congr {ν' : V → ℝ≥0} (h : orthogonal_basis b ν e)
    (hν : ∀ v ∈ Submodule.span Ω (Set.range e), ν v = ν' v) : orthogonal_basis b ν' e := by
  intro a
  rw [← hν _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)), h]

theorem has_orthogonal_basis.congr {ν' : V → ℝ≥0} {W : Submodule Ω V} (h : has_orthogonal_basis b ν W) (hν : ∀ v ∈ W, ν v = ν' v) :
    has_orthogonal_basis b ν' W := by
  obtain ⟨r, e, hs, he⟩ := h
  exact ⟨r, e, hs, he.congr fun v frame_derivative_formula => hν v (hs ▸ frame_derivative_formula)⟩

theorem eval_weight_scaling {ν' : V → ℝ≥0} {W : Submodule Ω V} (hν : ∀ v ∈ W, ν v = ν' v) (he : ∀ i, e i ∈ W) :
    atom_2 Ω ν e = atom_2 Ω ν' e := by
  unfold atom_2
  congr 1
  funext g
  refine Finset.prod_congr rfl fun i _ => hν _ ?_
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he j)

theorem drop_congr_valuation {ν₁ ν₂ val_2 h_val2 : V → ℝ≥0} {W : Submodule Ω V} (h₁ : ∀ v ∈ W, ν₁ v = val_2 v)
    (h₂ : ∀ v ∈ W, ν₂ v = h_val2 v) : drop ν₁ ν₂ W = drop val_2 h_val2 W := by
  unfold drop
  rw [eval_weight_scaling h₁ (basis_element_in_submodule W), eval_weight_scaling h₂ (basis_element_in_submodule W)]

end Local

section uniform_derivation_witness

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem valuation_cong_on_submodule {ν ν' : ring_hom_data L t → V → ℝ≥0} {W : Submodule Ω V} (hν : ∀ b, ∀ v ∈ W, ν b v = ν' b v) :
    volume_of_submodule ν W = volume_of_submodule ν' W := by
  unfold volume_of_submodule
  congr 1
  funext b
  rw [eval_weight_scaling (hν b) (basis_element_in_submodule W)]

theorem admissible_norm.congr {ν ν' : ring_hom_data L t → V → ℝ≥0} {W : Submodule Ω V} (h : admissible_norm ν W)
    (hν : ∀ b, ∀ v ∈ W, ν b v = ν' b v) : admissible_norm ν' W := by
  obtain ⟨hl, N, r, e, hs, hr, ha⟩ := h
  have hm : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ W := fun a =>
    hs ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨fun b => (hl b).congr (hν b), N, r, e, hs, ?_, ?_⟩
  · intro γ b b' alg_hom_result a
    rw [← hν b' _ (hm a), ← hν b _ (hm _), hr γ b b' alg_hom_result a]
  · obtain ⟨c, hc, hp⟩ := ha
    exact ⟨c, hc, fun b hb => (hp b hb).congr fun v frame_derivative_formula => hν b v (hs ▸ frame_derivative_formula)⟩

def finite_intermediate_fields.app_bot : finite_intermediate_fields L t := ⟨⊥, inferInstance⟩

theorem zero_satisfies_reduced_basis_valuation : finite_dg_structure (0 : ring_hom_data L t → ℝ) :=
  ⟨⟨finite_intermediate_fields.app_bot, fun _ _ _ => rfl⟩, ⟨1, one_ne_zero, fun _ _ => rfl⟩⟩

theorem finite_dg_structure.map₂ (hA : ∀ p q : ring_hom_data L t → Prop, generic_valuation_property p → generic_valuation_property q → generic_valuation_property fun b => p b ∧ q b)
    (f : ℝ → ℝ → ℝ) (hf : f 0 0 = 0) {φ ψ : ring_hom_data L t → ℝ} (hφ : finite_dg_structure φ) (hψ : finite_dg_structure ψ) :
    finite_dg_structure fun b => f (φ b) (ψ b) := by
  obtain ⟨⟨N₁, h₁⟩, a₁⟩ := hφ
  obtain ⟨⟨N₂, h₂⟩, a₂⟩ := hψ
  have := N₁.2
  have := N₂.2
  refine ⟨⟨⟨N₁.1 ⊔ N₂.1, inferInstance⟩, fun b b' hs => ?_⟩, ?_⟩
  · show f (φ b) (ψ b) = f (φ b') (ψ b')
    rw [h₁ b b' fun a ha => hs a ((le_sup_left : N₁.1 ≤ N₁.1 ⊔ N₂.1) ha),
      h₂ b b' fun a ha => hs a ((le_sup_right : N₂.1 ≤ N₁.1 ⊔ N₂.1) ha)]
  · obtain ⟨a, ha, hp⟩ := hA _ _ a₁ a₂
    exact ⟨a, ha, fun b hb => by obtain ⟨h1, h2⟩ := hp b hb; simp [h1, h2, hf]⟩

variable {I : (ring_hom_data L t → ℝ) → ℝ}

theorem integral_axioms.zero_2 (hI : integral_axioms I) : I 0 = 0 := by
  have h := hI.smul 0 0 zero_satisfies_reduced_basis_valuation
  simpa using h

theorem integral_axioms.sub_2 (hI : integral_axioms I) (hA : ∀ p q : ring_hom_data L t → Prop, generic_valuation_property p → generic_valuation_property q → generic_valuation_property fun b => p b ∧ q b)
    {φ ψ : ring_hom_data L t → ℝ} (hφ : finite_dg_structure φ) (hψ : finite_dg_structure ψ) : I (φ - ψ) = I φ - I ψ := by
  have hs : finite_dg_structure (φ - ψ) := finite_dg_structure.map₂ hA (fun x y => x - y) (by simp) hφ hψ
  have h := hI.add ψ (φ - ψ) hψ hs
  rw [add_sub_cancel] at h
  linarith

theorem integral_axioms.mono (hI : integral_axioms I) (hA : ∀ p q : ring_hom_data L t → Prop, generic_valuation_property p → generic_valuation_property q → generic_valuation_property fun b => p b ∧ q b)
    {φ ψ : ring_hom_data L t → ℝ} (hφ : finite_dg_structure φ) (hψ : finite_dg_structure ψ) (h : φ ≤ ψ) : I φ ≤ I ψ := by
  have hs : finite_dg_structure (ψ - φ) := finite_dg_structure.map₂ hA (fun x y => x - y) (by simp) hψ hφ
  have h0 := hI.nonneg (ψ - φ) hs fun b => sub_nonneg.mpr (h b)
  rw [hI.sub_2 hA hψ hφ] at h0
  linarith

theorem integral_axioms.growth_bound_finset_sum (hI : integral_axioms I) (hA : ∀ p q : ring_hom_data L t → Prop, generic_valuation_property p → generic_valuation_property q → generic_valuation_property fun b => p b ∧ q b)
    {ι : Type} (s : Finset ι) (φ : ι → ring_hom_data L t → ℝ) (h : ∀ i ∈ s, finite_dg_structure (φ i)) :
    finite_dg_structure (∑ i ∈ s, φ i) ∧ I (∑ i ∈ s, φ i) = ∑ i ∈ s, I (φ i) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) fun a s ha ih h => ?_
  · simp only [Finset.sum_empty]
    exact ⟨zero_satisfies_reduced_basis_valuation, hI.zero_2⟩
  · have h' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨finite_dg_structure.map₂ hA (fun x y => x + y) (by simp) ha' h'.1, by rw [hI.add _ _ ha' h'.1, h'.2]⟩

end uniform_derivation_witness

end bounded_height_framework.reduced_basis_valuation

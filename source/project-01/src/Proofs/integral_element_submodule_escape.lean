import Proofs.witt_vector_filtration_22
import Proofs.lattice_height_chain

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module Matrix
open bounded_height_framework_2.diophantine_approximation_bounds_2.height_and_lattice_definitions (ascending_submodule_chain ascending_chain_full_rank span_equals_ascending_chain)

namespace integral_element_submodule_escape
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem integral_element_weight_bound (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have h := FinitePlace.norm_le_one (K := F) (FinitePlace.maximalIdeal w) (⟨x, hx⟩ : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem exists_c_clearing_valuations (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ (w : FinitePlace F) l j, w ((c : F) * (Φ w * V) l j) ≤ 1 := by
  classical
  let M : Option S → Matrix ι (Fin s) F := fun o => o.elim V fun w => Φ w * V
  obtain ⟨c, hc, hint⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image fun p : Option S × ι × Fin s => M p.1 p.2.1 p.2.2)
  refine ⟨c, hc, fun w l j => ?_⟩
  obtain ⟨o, ho⟩ : ∃ o, Φ w * V = M o := by
    by_cases hw : w ∈ S
    · exact ⟨some ⟨w, hw⟩, rfl⟩
    · exact ⟨none, by simp [M, hΦ w hw]⟩
  rw [ho, ← zsmul_eq_mul]
  exact integral_element_weight_bound w (hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ (o, l, j))))

theorem exists_element_not_in_proper_submodule (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) {W : Submodule F (Fin s → F)}
    (hW : W ≠ ⊤) : ∃ z ∈ range_of_embedding V Φ, z ∉ W := by
  obtain ⟨c, hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := exists_c_clearing_valuations V Φ S hΦ
  have hc' : (c : F) ≠ 0 := Int.cast_ne_zero.mpr hc
  obtain ⟨j, hj⟩ : ∃ j : Fin s, (Pi.single j (1 : F) : Fin s → F) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  refine ⟨Pi.single j (c : F), fun w l => ?_, fun h => hj ?_⟩
  · have h1 : ((Φ w * V) *ᵥ Pi.single j (c : F)) l = (c : F) * (Φ w * V) l j := by
      simp [Matrix.mulVec, dotProduct_single, mul_comm]
    rw [h1]
    exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat w l j
  · have h' : (c : F) • (Pi.single j (1 : F) : Fin s → F) ∈ W := by
      rwa [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Submodule.smul_mem_iff W hc').mp h'

theorem exists_minimal_norm_element_not_in_submodule (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1)
    (hfin : ∀ R : ℝ, {a | a ∈ range_of_embedding V Φ ∧ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V a ≤ R}.Finite)
    {W : Submodule F (Fin s → F)} (hW : W ≠ ⊤) :
    ∃ y ∈ range_of_embedding V Φ, y ∉ W ∧
      ∀ z ∈ range_of_embedding V Φ, z ∉ W → infinite_place_sup_norm_witt_vector_valuation_filtration_3 V y ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V z := by
  obtain ⟨z₀, hz₀, h_not_in⟩ := exists_element_not_in_proper_submodule V Φ S hΦ hW
  have hf : {z | (z ∈ range_of_embedding V Φ ∧ z ∉ W) ∧ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V z ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V z₀}.Finite :=
    (hfin (infinite_place_sup_norm_witt_vector_valuation_filtration_3 V z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, hy_witness⟩, h_inner_pair⟩, exists_orthogonal_nilpotent_element⟩ :=
    Set.exists_min_image _ (infinite_place_sup_norm_witt_vector_valuation_filtration_3 V) hf ⟨z₀, ⟨hz₀, h_not_in⟩, le_rfl⟩
  refine ⟨y, hy, hy_witness, fun z hz h_witness_118 => ?_⟩
  by_cases h : infinite_place_sup_norm_witt_vector_valuation_filtration_3 V z ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V z₀
  · exact exists_orthogonal_nilpotent_element z ⟨⟨hz, h_witness_118⟩, h⟩
  · exact h_inner_pair.trans (not_le.mp h).le

end integral_element_submodule_escape

open integral_element_submodule_escape in
theorem main_theorem_9 : integral_element_submodule_escape := by
  intro hfin F ι _ _ _ _ s V Φ S hst
  have hΦ : ∀ w ∉ S, Φ w = 1 := fun w hw => (hst.2 w).2.2 hw
  have hex : ∀ U : Submodule F (Fin s → F), U ≠ ⊤ → ∃ y ∈ range_of_embedding V Φ, y ∉ U ∧
      ∀ z ∈ range_of_embedding V Φ, z ∉ U → infinite_place_sup_norm_witt_vector_valuation_filtration_3 V y ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V z :=
    fun U hU => exists_minimal_norm_element_not_in_submodule V Φ S hΦ (hfin F ι s V Φ S hst) hU
  choose! g hgl hgU h_delta_bound_11 using hex
  set x : Fin s → Fin s → F := fun i => g (ascending_submodule_chain g i.val)
  have hrank := ascending_chain_full_rank g hgU
  have threshold_le_u := span_equals_ascending_chain g
  have kernel_nonzero : ∀ k < s, ascending_submodule_chain g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  have hli : LinearIndependent F x := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : ascending_submodule_chain g s = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank s le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin s | j.val < s} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← threshold_le_u s le_rfl]
      rfl
    · simp
  refine ⟨(Matrix.of x)ᵀ, ?_, fun k => ?_⟩
  · rw [det_transpose]
    exact ((Matrix.linearIndependent_rows_iff_isUnit.mp hli).map detMonoidHom).ne_zero
  · have hk := kernel_nonzero k.val k.isLt
    refine ⟨hgl _ hk, fun z hz hzf => h_delta_bound_11 _ hk z hz ?_⟩
    rw [← threshold_le_u k.val k.isLt.le]
    exact hzf

end bounded_height_framework_2.witt_vector_valuation_filtration

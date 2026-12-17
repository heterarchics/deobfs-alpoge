import Proofs.submodule_rank_pair_property
import Proofs.sparse_partition_bound
import Proofs.vanishing_submodule_valuation

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module

namespace pair_submodule_rank_partition

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem submodule_rank_bound_pair_submodule_rank_partition (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k F) (U : Submodule k F) (c : ℕ)
    (Γ : Finset (valuation_subring_data_reduced_basis_valuation k F)) (hU : U ≤ X.R 2 0) (hc : 3 * genus_2 k F ≤ finrank k U + c + 3)
    (hg : 100 ≤ genus_2 k F) (hΓ : Γ.card ≤ 4 * genus_2 k F) (hK : ∀ P ∈ Γ, X.K P = 0) :
    ∃ W ≤ U ^ 5, Module.Finite k W ∧ Γ.card ≤ finrank k W + 25 * c ∧ ∀ w ∈ W,
      (∀ P ∈ Γ, P.upper_tail_sup 0 w) ∧ ((∀ P ∈ Γ, P.upper_tail_sup 1 w) → w = 0) := by
  classical
  have : Infinite k := by
    have := (inferInstance : alg_closed_char_zero_with_transcendental_ext k F).h_alg_closed
    infer_instance
  have hreg : U ≤ vanishing_submodule_pair_submodule_rank_partition hL Γ := fun f hf P hP => frame_valuation_vanishing hL X (hK P hP) (hU hf)
  have auxiliary_inequality_main_result : ∀ (P : valuation_subring_data_reduced_basis_valuation k F) {a b : F}, P.upper_tail_sup 0 a → P.upper_tail_sup 0 b →
      P.val (a * b) = P.val a * P.val b :=
    fun P _ _ ha hb => P.valuation_val_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx ha hb
  obtain ⟨part, valuation_bound_estimate_discriminant_solution_decomposition⟩ := balanced_5_partition_exists ↥Γ
  let A : Fin 5 → Finset (valuation_subring_data_reduced_basis_valuation k F) := fun i =>
    (Finset.univ.filter fun x : ↥Γ => part x = i).map (Function.Embedding.subtype _)
  have h_card_eq_3 : ∀ i, (A i).card = (Finset.univ.filter fun x : ↥Γ => part x = i).card :=
    fun i => Finset.card_map _
  have h_mem_iff_5 : ∀ i (x : ↥Γ), x.1 ∈ A i ↔ part x = i := by
    intro i x
    simp [A]
  have h_all_in_gamma : ∀ i, ∀ P ∈ A i, P ∈ Γ := by
    intro i P hP
    simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype] at hP
    obtain ⟨x, -, rfl⟩ := hP
    exact x.2
  have h_card_bound_12 : ∀ i, (A i).card ≤ 4 * genus_2 k F / 5 + 1 := by
    intro i
    have := valuation_bound_estimate_discriminant_solution_decomposition i
    rw [Fintype.card_coe] at this
    rw [h_card_eq_3]
    omega
  have pairwise_disjoint_x : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro P hPi h_coset_prop
    have hP := h_all_in_gamma i P hPi
    exact hij (((h_mem_iff_5 i ⟨P, hP⟩).mp hPi).symm.trans ((h_mem_iff_5 j ⟨P, hP⟩).mp h_coset_prop))
  have hu : ∀ i j : Fin 5, i ≠ j → ∃ u ∈ U, (∀ P ∈ A j, P.val u = 0) ∧
      ((A i).filter fun P => P.val u = 0).card ≤ c := by
    intro i j hij
    obtain ⟨Y, hY, h_det_is_unit⟩ := existence_of_functional_submodule hL X U c hU hc (A j) (A i) (pairwise_disjoint_x j i (Ne.symm hij))
      (fun P hP => hK P (by rcases Finset.mem_union.mp hP with h | h <;> exact h_all_in_gamma _ P h))
      (by have := h_card_bound_12 i; have := h_card_bound_12 j; omega)
    obtain ⟨y, hy, hy0⟩ := sparse_vector_in_submodule Y c (by rw [Fintype.card_coe]; exact hY)
    obtain ⟨u, h_u_exists_3, hu0, h_y_le_u_sq⟩ := h_det_is_unit y hy
    refine ⟨u, h_u_exists_3, hu0, ?_⟩
    simp_rw [h_y_le_u_sq] at hy0
    rwa [filter_coe_finset_card (A i) (fun P => P.val u = 0)] at hy0
  choose! u h_u_exists_3 hu0 hucard using hu
  have h4 : ∀ i : Fin 5, (Finset.univ.erase i).card = 4 := fun i => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  let m : Fin 5 → F := fun i => ∏ j ∈ Finset.univ.erase i, u i j
  have h_mem_power : ∀ i, m i ∈ U ^ 4 := by
    intro i
    have key : ∀ s : Finset (Fin 5), s ⊆ Finset.univ.erase i → ∏ j ∈ s, u i j ∈ U ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.prod_empty, Finset.card_empty, pow_zero]
        exact Submodule.one_le.mp le_rfl
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact Submodule.mul_mem_mul
          (h_u_exists_3 i a (Finset.ne_of_mem_erase (hs (Finset.mem_insert_self a s))).symm)
          (ih fun x hx => hs (Finset.mem_insert_of_mem hx))
    simpa [h4 i] using key _ (Finset.Subset.refl _)
  have h_in_vanishing_submodule : ∀ i, m i ∈ vanishing_submodule_pair_submodule_rank_partition hL Γ := fun i => vanishing_submodule_pow_closed hL hreg 4 (h_mem_power i)
  have h_val_m_product : ∀ i, ∀ P ∈ Γ, P.val (m i) = ∏ j ∈ Finset.univ.erase i, P.val (u i j) :=
    fun i P hP => (val_preserves_finite_product hL P _ _ fun j hj =>
      hreg (h_u_exists_3 i j (Finset.ne_of_mem_erase hj).symm) P hP).1
  let Z : Fin 5 → Finset (valuation_subring_data_reduced_basis_valuation k F) := fun i => (A i).filter fun P => P.val (m i) = 0
  have morphism_evaluation_at_points : ∀ i, (Z i).card ≤ 4 * c := by
    intro i
    have hsub : Z i ⊆ (Finset.univ.erase i).biUnion
        fun j => (A i).filter fun P => P.val (u i j) = 0 := by
      intro P hP
      obtain ⟨shift_span_pair_third, h0⟩ := Finset.mem_filter.mp hP
      rw [h_val_m_product i P (h_all_in_gamma i P shift_span_pair_third)] at h0
      obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp h0
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨shift_span_pair_third, hj0⟩⟩
    calc (Z i).card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.univ.erase i, ((A i).filter fun P => P.val (u i j) = 0).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.univ.erase i, c :=
        Finset.sum_le_sum fun j hj => hucard i j (Finset.ne_of_mem_erase hj).symm
      _ = 4 * c := by rw [Finset.sum_const, h4 i, smul_eq_mul]
  have hY : ∀ i, ∃ Y : Submodule k (↥(A i \ Z i) → k), (A i \ Z i).card ≤ finrank k Y + c ∧
      ∀ y ∈ Y, ∃ v ∈ U, (∀ P ∈ (∅ : Finset (valuation_subring_data_reduced_basis_valuation k F)), P.val v = 0) ∧
        ∀ P : ↥(A i \ Z i), y P = P.1.val v := fun i =>
    existence_of_functional_submodule hL X U c hU hc ∅ (A i \ Z i) (Finset.disjoint_empty_left _)
      (fun P hP => by
        rw [Finset.empty_union] at hP
        exact hK P (h_all_in_gamma i P (Finset.mem_sdiff.mp hP).1))
      (by
        have := h_card_bound_12 i
        have := Finset.card_le_card (Finset.sdiff_subset (s := A i) (t := Z i))
        simp only [Finset.card_empty]
        omega)
  choose Y h_continuous_ext h_det_is_unit using hY
  have h5 : U ^ 5 ≤ vanishing_submodule_pair_submodule_rank_partition hL Γ := vanishing_submodule_pow_closed hL hreg 5
  let φ := valuation_map_to_function hL (U ^ 5) h5
  have hmul : ∀ i, ∀ v ∈ U, v * m i ∈ U ^ 5 := fun i v frame_derivative_formula => by
    rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ']
    exact Submodule.mul_mem_mul frame_derivative_formula (h_mem_power i)
  let T : Fin 5 → Submodule k (↥Γ → k) := fun i =>
    Submodule.span k {f | ∃ v ∈ U, f = fun x : ↥Γ => x.1.val (v * m i)}
  have a_mem_q : ∀ i, T i ≤ LinearMap.range φ := by
    intro i
    rw [Submodule.span_le]
    rintro f ⟨v, frame_derivative_formula, rfl⟩
    exact ⟨⟨v * m i, hmul i v frame_derivative_formula⟩, rfl⟩
  have hT : ∀ i, ∀ f ∈ T i, ∀ x : ↥Γ, part x ≠ i → f x = 0 := by
    intro i f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨v, frame_derivative_formula, rfl⟩ := hf
      intro x hx
      have hxA : x.1 ∈ A (part x) := (h_mem_iff_5 _ x).mpr rfl
      change x.1.val (v * m i) = 0
      rw [auxiliary_inequality_main_result x.1 (hreg frame_derivative_formula x.1 x.2) (h_in_vanishing_submodule i x.1 x.2), h_val_m_product i x.1 x.2,
        Finset.prod_eq_zero (i := part x) (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
          (hu0 i (part x) (Ne.symm hx) x.1 hxA), mul_zero]
    | zero => intro x _; rfl
    | add f g _ _ hf hg => intro x hx; simp [hf x hx, hg x hx]
    | smul a f _ hf => intro x hx; simp [hf x hx]
  have hcard : ∀ i, (Finset.univ.filter fun x : ↥Γ => part x = i).card ≤
      finrank k (T i) + 5 * c := by
    intro i
    rw [← h_card_eq_3]
    have h_mem_gamma : ∀ x : ↥(A i \ Z i), x.1 ∈ Γ := fun x => h_all_in_gamma i x.1 (Finset.mem_sdiff.mp x.2).1
    let ψ : (↥Γ → k) →ₗ[k] (↥(A i \ Z i) → k) :=
      LinearMap.pi fun x => (x.1.val (m i))⁻¹ • LinearMap.proj ⟨x.1, h_mem_gamma x⟩
    have h_covering_6 : Y i ≤ (T i).map ψ := by
      intro y hy
      obtain ⟨v, frame_derivative_formula, -, hyv⟩ := h_det_is_unit i y hy
      refine ⟨fun x : ↥Γ => x.1.val (v * m i), Submodule.subset_span ⟨v, frame_derivative_formula, rfl⟩, ?_⟩
      funext x
      have hm0 : x.1.val (m i) ≠ 0 := fun h =>
        (Finset.mem_sdiff.mp x.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp x.2).1, h⟩)
      simp only [ψ, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [hyv x, auxiliary_inequality_main_result x.1 (hreg frame_derivative_formula x.1 (h_mem_gamma x)) (h_in_vanishing_submodule i x.1 (h_mem_gamma x))]
      field_simp
    have e1 : finrank k (Y i) ≤ finrank k ((T i).map ψ) := Submodule.finrank_mono h_covering_6
    have e2 := Submodule.finrank_map_le ψ (T i)
    have eval_one_neg_three_sum_twelve := h_continuous_ext i
    have eval_one_plus_three_sum_twelve : (A i \ Z i).card + (Z i).card = (A i).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have eval_zero_neg_poly_eq_t_minus_three_sq := morphism_evaluation_at_points i
    omega
  have hQ := partition_card_bound part (LinearMap.range φ) T c a_mem_q hT hcard
  rw [Fintype.card_coe] at hQ
  obtain ⟨W₀, h_min_model⟩ := Submodule.exists_isCompl (LinearMap.ker φ)
  have hinj : Function.Injective (φ.domRestrict W₀) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v frame_derivative_formula => ?_)
    have hmem : (v : ↥(U ^ 5)) ∈ LinearMap.ker φ ⊓ W₀ := ⟨frame_derivative_formula, v.2⟩
    rw [h_min_model.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hrange : LinearMap.range (φ.domRestrict W₀) = LinearMap.range φ := by
    rw [LinearMap.range_domRestrict]
    refine le_antisymm (LinearMap.map_le_range) ?_
    rintro y ⟨v, rfl⟩
    have frame_derivative_formula : v ∈ LinearMap.ker φ ⊔ W₀ := by rw [h_min_model.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp frame_derivative_formula
    exact ⟨b, hb, by rw [map_add, LinearMap.mem_ker.mp ha, zero_add]⟩
  let e := LinearEquiv.ofInjective _ hinj
  have : Module.Finite k W₀ := Module.Finite.equiv e.symm
  refine ⟨W₀.map (U ^ 5).subtype, Submodule.map_subtype_le _ _, inferInstance, ?_, ?_⟩
  · have e1 := (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) W₀).finrank_eq
    have e2 := e.finrank_eq
    rw [hrange] at e2
    omega
  · rintro w ⟨v, frame_derivative_formula, rfl⟩
    refine ⟨fun P hP => h5 v.2 P hP, fun h1 => ?_⟩
    have hφ : φ v = 0 := by
      funext x
      change x.1.val v.1 = 0
      apply x.1.val_one_eq hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx
      rw [map_zero, sub_zero]
      exact h1 x.1 x.2
    have hmem : v ∈ LinearMap.ker φ ⊓ W₀ := ⟨hφ, frame_derivative_formula⟩
    rw [h_min_model.inf_eq_bot, Submodule.mem_bot] at hmem
    simp [hmem]

end pair_submodule_rank_partition

theorem pair_implication_main_result : lattice_axioms_implies_fifth_power_submodule := fun hL _ _ _ _ _ _ X U c Γ => pair_submodule_rank_partition.submodule_rank_bound_pair_submodule_rank_partition hL X U c Γ

end bounded_height_framework.reduced_basis_valuation.Pair

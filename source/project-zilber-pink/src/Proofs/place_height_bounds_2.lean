module
public import Proofs.vandermonde_factorization

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_system.place_height_bound
open Finset NumberField determinant_evaluation_bound vandermonde_factorization

variable (S : System)

theorem abstract_height_bound {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.lie_submodule_congruence_data x v) {lead : S.B → S.σ} (hl : S.lead_is_section lead) (hN : S.is_normalized_x lead x)
    (abv : AbsoluteValue F ℝ) (κ : ℝ) (h_kappa_ge_one : 1 ≤ κ)
    (hκ : ∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) :
    ∃ (reindex_family_via_equiv_structure_transfer_via_reindexing : S.B → S.σ ⊕ S.ν) (I : S.σ → S.σ ⊕ S.ν),
      (∀ t, abv (x (I t)) ≤ abv (x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t))))) ∧ (∀ t, x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t))) ≠ 0) ∧
      (∀ s, abv (x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl s)))) = ⨆ l : {l // S.β l = S.β (.inl s)}, abv (x l)) ∧
      ∀ c : S.σ → Fin 3, (∀ t, S.frame_ratio lead x (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c) t ≠ 0) →
        S.frame_determinant_system_frame lead x v (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c) ≠ 0 ∧ ∀ J, abv (S.tangent_determinant v J) ≤ κ ^ Fintype.card S.σ *
          ((∏ s, abv (x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl s))))) * (∏ t, abv (S.frame_ratio lead x (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c) t)) *
            abv (S.frame_determinant_system_frame lead x v (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c))) := by
  classical
  have hbl : ∀ B, ∃ b : S.σ ⊕ S.ν, (∃ s, S.β (.inl s) = B) →
      S.β b = B ∧ ∀ l, S.β l = B → abv (x l) ≤ abv (x b) := by
    intro B
    by_cases hB : ∃ s, S.β (.inl s) = B
    · obtain ⟨s, hs⟩ := hB
      obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (univ.filter fun l => S.β l = B) (fun l => abv (x l))
        ⟨.inl s, by simp [hs]⟩
      exact ⟨b, fun _ => ⟨(Finset.mem_filter.mp hb).2, fun l hl' => hmax l (by simp [hl'])⟩⟩
    · exact ⟨.inl (lead B), fun h' => absurd h' hB⟩
  choose reindex_family_via_equiv_structure_transfer_via_reindexing hbl using hbl
  have hb : ∀ s, S.β (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl s))) = S.β (.inl s) := fun s => (hbl _ ⟨s, rfl⟩).1
  have hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl s)))) :=
    fun s => (hbl _ ⟨s, rfl⟩).2
  have house_one_le_one_house_function_and_theta_polynomials : ∀ s, 1 ≤ abv (x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl s)))) := by
    intro s
    have h1 := hmax s (.inl (lead (S.β (.inl s)))) (hl s)
    rwa [hN.2 s, map_one] at h1
  have hxb : ∀ s, x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl s))) ≠ 0 := fun s h0 => by
    have := house_one_le_one_house_function_and_theta_polynomials s
    rw [h0, map_zero] at this
    linarith
  obtain ⟨I, hI, hlead, h_max_valuation⟩ := exists_index_with_bounded_sum S (lead := lead) h abv κ h_kappa_ge_one hκ reindex_family_via_equiv_structure_transfer_via_reindexing hb hmax hxb
  refine ⟨reindex_family_via_equiv_structure_transfer_via_reindexing, I, fun t => hmax t (I t) (hI t), hxb, fun s => ?_, fun c hu => ?_⟩
  · apply le_antisymm
    · exact le_ciSup (f := fun l : {l // S.β l = S.β (.inl s)} => abv (x l)) (Finite.bddAbove_range _)
        ⟨reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl s)), hb s⟩
    · exact Real.iSup_le (fun l => hmax s l.1 l.2) (abv.nonneg _)
  have hfac := vandermonde_factorization_identity S h hl hN (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c) hI hlead hxb hu
  have fiber_product_construction : next_lead_determinant S v Sum.inl = 1 := by
    have boolean_component_weight := h.2.2.1
    rw [next_lead_determinant]
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [boolean_component_weight, Matrix.one_apply]
  have hpos : 0 < abv (next_lead_determinant S v I) := by
    have h1 := h_max_valuation Sum.inl (fun _ => rfl)
    rw [fiber_product_construction, map_one] at h1
    by_contra hle
    push_neg at hle
    have h2 : κ ^ Fintype.card S.σ * abv (next_lead_determinant S v I) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  refine ⟨fun j_squared_eq_neg_one => ?_, fun J => ?_⟩
  · have : next_lead_determinant S v I = 0 := by
      show next_lead_determinant S v (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c).2.1 = 0
      rw [hfac, j_squared_eq_neg_one, mul_zero]
    rw [this, map_zero] at hpos
    exact lt_irrefl _ hpos
  · have left_kernel_of_one_minus_eps : ∀ t, S.β (J.1 t) = S.β (.inl t) := fun t => congrFun J.2 t
    have h1 := h_max_valuation J.1 left_kernel_of_one_minus_eps
    have h2 : abv (next_lead_determinant S v I) = (∏ s, abv (x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl s))))) *
        (∏ t, abv (S.frame_ratio lead x (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c) t)) * abv (S.frame_determinant_system_frame lead x v (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c)) := by
      show abv (next_lead_determinant S v (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c).2.1) = _
      rw [hfac, map_mul, map_mul, map_prod, map_prod]
    rw [← h2]
    exact h1

theorem abs_sum_triangle_inequality {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (f : S.σ → F) (m : ℝ) (hm : 0 ≤ m)
    (hf : ∀ i, abv (f i) ≤ m) : abv (∑ i, f i) ≤ ((Fintype.card S.σ : ℝ) + 1) * m := by
  calc abv (∑ i, f i) ≤ ∑ i, abv (f i) := abv.sum_le _ _
    _ ≤ ∑ _i : S.σ, m := Finset.sum_le_sum fun i _ => hf i
    _ = (Fintype.card S.σ : ℝ) * m := by simp [Finset.card_univ]
    _ ≤ ((Fintype.card S.σ : ℝ) + 1) * m := by nlinarith

theorem finite_place_sum_le_bound {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι : Type} (s : Finset ι)
    (f : ι → F) (m : ℝ) (hm : 0 ≤ m) (hf : ∀ i, w (f i) ≤ m) : w (∑ i ∈ s, f i) ≤ m := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le w _ _).trans (max_le (hf a) ih)

theorem infinite_place_height_bound_place_height_bound {F : Type} [Field F] [NumberField F] {x : S.σ ⊕ S.ν → F}
    {v : S.σ → S.σ ⊕ S.ν → F} (h : S.lie_submodule_congruence_data x v) {lead : S.B → S.σ} (hl : S.lead_is_section lead)
    (hN : S.is_normalized_x lead x) (w : InfinitePlace F) :
    ∃ k : S.Frame, (S.frame_determinant_system_frame lead x v k ≠ 0 ∧ ∀ t, S.frame_ratio lead x k t ≠ 0) ∧
      ∀ J, w (S.tangent_determinant v J) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frame_determinant_system_frame lead x v k)) := by
  classical
  have h_kappa_ge_one : (1 : ℝ) ≤ (Fintype.card S.σ : ℝ) + 1 := by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card S.σ)]
  obtain ⟨reindex_family_via_equiv_structure_transfer_via_reindexing, I, hle, hxb, hsup, hfr⟩ := abstract_height_bound S h hl hN w.1 _ h_kappa_ge_one (abs_sum_triangle_inequality S w.1)
  set c : S.σ → Fin 3 := fun t => if x (I t) / x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t))) + 1 = 0 then 2 else 1 with hc
  have h_s_c_ne_zero : ∀ t, (((c t : ℕ)) : F) = if x (I t) / x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t))) + 1 = 0 then 2 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hu : ∀ t, S.frame_ratio lead x (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c) t ≠ 0 := by
    intro t
    simp only [System.frame_ratio, h_s_c_ne_zero]
    split_ifs with h0
    · intro h2
      have : (1 : F) = 0 := by linear_combination h2 - h0
      exact one_ne_zero this
    · exact h0
  have hu3 : ∀ t, w.1 (S.frame_ratio lead x (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c) t) ≤ 3 := by
    intro t
    simp only [System.frame_ratio, h_s_c_ne_zero]
    have hr : w.1 (x (I t) / x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t)))) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
    have h2 : w.1 (2 : F) ≤ 2 := by
      calc w.1 (2 : F) = w.1 (1 + 1) := by norm_num
        _ ≤ w.1 1 + w.1 1 := w.1.add_le _ _
        _ = 2 := by rw [map_one]; norm_num
    split_ifs
    · linarith [w.1.add_le (x (I t) / x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t)))) 2]
    · linarith [w.1.add_le (x (I t) / x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t)))) 1, map_one w.1]
  obtain ⟨j_squared_eq_neg_one, hbound⟩ := hfr c hu
  refine ⟨(reindex_family_via_equiv_structure_transfer_via_reindexing, I, c), ⟨j_squared_eq_neg_one, hu⟩, fun J => ?_⟩
  have H_product_rule : ∏ t, w.1 (S.frame_ratio lead x (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c) t) ≤ 3 ^ Fintype.card S.σ := by
    calc ∏ t, w.1 (S.frame_ratio lead x (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c) t) ≤ ∏ _t : S.independent_pair_structure lead, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun t _ => w.1.nonneg _) (fun t _ => hu3 t)
      _ = 3 ^ Fintype.card (S.independent_pair_structure lead) := by simp
      _ ≤ 3 ^ Fintype.card S.σ := pow_le_pow_right₀ (by norm_num) (Fintype.card_subtype_le _)
  have hP : 0 ≤ ∏ s, w.1 (x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl s)))) := Finset.prod_nonneg fun s _ => w.1.nonneg _
  have hb2 := hbound J
  have h_nonneg_expression : (0 : ℝ) ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ := by positivity
  calc w (S.tangent_determinant v J) = w.1 (S.tangent_determinant v J) := rfl
    _ ≤ _ := hb2
    _ ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ *
        ((∏ s, w.1 (x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl s))))) * 3 ^ Fintype.card S.σ * w.1 (S.frame_determinant_system_frame lead x v (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c))) := by
      gcongr
    _ = _ := by
      simp only [InfinitePlace.coe_apply, hsup]
      ring

theorem finite_place_height_bound_place_height_bound {F : Type} [Field F] [NumberField F] {x : S.σ ⊕ S.ν → F}
    {v : S.σ → S.σ ⊕ S.ν → F} (h : S.lie_submodule_congruence_data x v) {lead : S.B → S.σ} (hl : S.lead_is_section lead)
    (hN : S.is_normalized_x lead x) (w : FinitePlace F) :
    ∃ k : S.Frame, (S.frame_determinant_system_frame lead x v k ≠ 0 ∧ ∀ t, S.frame_ratio lead x k t ≠ 0) ∧
      (∀ t, w (S.frame_ratio lead x k t) = 1) ∧
      ∀ J, w (S.tangent_determinant v J) ≤ (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frame_determinant_system_frame lead x v k) := by
  classical
  obtain ⟨reindex_family_via_equiv_structure_transfer_via_reindexing, I, hle, hxb, hsup, hfr⟩ := abstract_height_bound S h hl hN w.1 1 le_rfl
    (fun f m hm hf => by rw [one_mul]; exact finite_place_sum_le_bound w univ f m hm hf)
  set c : S.σ → Fin 3 := fun t => if w (x (I t) / x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t)))) = 1 then 0 else 1 with hc
  have h_s_c_ne_zero : ∀ t, (((c t : ℕ)) : F) = if w (x (I t) / x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t)))) = 1 then 0 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hu1 : ∀ t, w (S.frame_ratio lead x (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c) t) = 1 := by
    intro t
    simp only [System.frame_ratio, h_s_c_ne_zero]
    have hr : w (x (I t) / x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t)))) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
    split_ifs with h1
    · simpa using h1
    · have hlt : w (x (I t) / x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t)))) < 1 := lt_of_le_of_ne hr h1
      apply le_antisymm
      · exact (FinitePlace.add_le w _ _).trans (max_le hr (by simp))
      · by_contra h_max_lt
        push_neg at h_max_lt
        have h3 : w (1 : F) ≤ max (w (x (I t) / x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t))) + 1)) (w (-(x (I t) / x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t)))))) := by
          have := FinitePlace.add_le w (x (I t) / x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t))) + 1) (-(x (I t) / x (reindex_family_via_equiv_structure_transfer_via_reindexing (S.β (.inl t)))))
          simpa using this
        rw [map_one, map_neg_eq_map] at h3
        have := max_lt h_max_lt hlt
        linarith
  have hu : ∀ t, S.frame_ratio lead x (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c) t ≠ 0 := fun t h0 => by
    have := hu1 t
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨j_squared_eq_neg_one, hbound⟩ := hfr c hu
  refine ⟨(reindex_family_via_equiv_structure_transfer_via_reindexing, I, c), ⟨j_squared_eq_neg_one, hu⟩, hu1, fun J => ?_⟩
  have hb2 := hbound J
  have hU : ∏ t, w.1 (S.frame_ratio lead x (reindex_family_via_equiv_structure_transfer_via_reindexing, I, c) t) = 1 := Finset.prod_eq_one fun t _ => hu1 t
  calc w (S.tangent_determinant v J) = w.1 (S.tangent_determinant v J) := rfl
    _ ≤ _ := hb2
    _ = _ := by
      rw [hU]
      simp only [FinitePlace.coe_apply, hsup, one_pow, one_mul, mul_one]

end bounded_height_framework.V.height_bound_system.place_height_bound

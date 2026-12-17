import Proofs.height_bound_growth
import Proofs.bounded_degree_system

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings
open elimination_height_bounds diophantine_approximation_height_bounds NumberField Height MvPolynomial Module V V.height_bound_system

open Classical in
private theorem system_transfer_bound {S T : System} (sign_eq_eval : S.σ ≃ T.σ) (f_def : S.ν ≃ T.ν)
    (eB : Set.range S.β ≃ T.B) (hβ : ∀ l, T.β (Equiv.sumCongr sign_eq_eval f_def l) = eB ⟨S.β l, Set.mem_range_self l⟩)
    (hρ : ∀ i, T.ρ (f_def i) = rename (Equiv.sumCongr sign_eq_eval f_def) (S.ρ i)) {Λ : Set (S.σ ⊕ S.ν)}
    {Λ' : Set (T.σ ⊕ T.ν)} (hΛ : ∀ l, Equiv.sumCongr sign_eq_eval f_def l ∈ Λ' ↔ l ∈ Λ) {𝒟 : Set ℕ} {a b : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) {e : ℕ} {C : ℕ → ℝ}
    (hT : ∀ (F : Type) [Field F] [NumberField F] (x : T.σ ⊕ T.ν → F) (v : T.σ → T.σ ⊕ T.ν → F),
      finrank ℚ F ∈ 𝒟 → (∀ l ∈ Λ', x l ≠ 0) → T.valid_induction_hypothesis x v → T.has_small_degree_annihilator e x ∨
        log_height_of_weighted_minor T Λ' x v ≤ ∑ s, log_height_by_label T.β x (T.β (.inl s)) + ε * ∑ k, log_height_by_label T.β x k +
          defect_sum_over_finite_places T.β Λ' x + a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|))
    (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (hd : finrank ℚ F ∈ 𝒟) (hx : ∀ l ∈ Λ, x l ≠ 0) (hyp : S.valid_induction_hypothesis x v) : S.has_small_degree_annihilator e x ∨
      log_height_of_weighted_minor S Λ x v ≤ ∑ s, log_height_by_label S.β x (S.β (.inl s)) + ε * ∑ k, log_height_by_label S.β x k +
        defect_sum_over_finite_places S.β Λ x + a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|) := by
  set E := Equiv.sumCongr sign_eq_eval f_def with hE
  have h_applied : ∀ s, E (.inl s) = .inl (sign_eq_eval s) := fun _ => rfl
  have sym_inl_eq : ∀ t, E.symm (.inl t) = .inl (sign_eq_eval.symm t) := fun _ => rfl
  have h_symm_inr : ∀ j, E.symm (.inr j) = .inr (f_def.symm j) := fun _ => rfl
  have h_one_le_rho : ∀ i, T.ρ i = rename E (S.ρ (f_def.symm i)) := fun i => by
    rw [← hρ, Equiv.apply_symm_apply]
  have hβ' : ∀ l, T.β l = eB ⟨S.β (E.symm l), Set.mem_range_self _⟩ := fun l => by
    rw [← hβ, Equiv.apply_symm_apply]
  have h_beta_inl_eq : ∀ s, T.β (.inl (sign_eq_eval s)) = eB ⟨S.β (.inl s), Set.mem_range_self _⟩ := fun s => by
    rw [← h_applied, hβ]
  have h_t : ∀ t, T.β (.inl t) = eB ⟨S.β (.inl (sign_eq_eval.symm t)), Set.mem_range_self _⟩ := fun t => by
    rw [← h_beta_inl_eq, Equiv.apply_symm_apply]
  obtain ⟨h0, det_bound_divisibility, h_matrix_identity_2, htan⟩ := hyp
  obtain ⟨x', hx'⟩ : ∃ x' : T.σ ⊕ T.ν → F, x' = x ∘ E.symm := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : T.σ → T.σ ⊕ T.ν → F, ∀ s l, v' s l = v (sign_eq_eval.symm s) (E.symm l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxE : x' ∘ E = x := by
    rw [hx']
    funext l
    simp
  have hpd : ∀ i l, aeval x' (pderiv l (T.ρ i)) = aeval x (pderiv (E.symm l) (S.ρ (f_def.symm i))) := by
    intro i l
    obtain ⟨l, rfl⟩ := E.surjective l
    rw [h_one_le_rho i, pderiv_rename E.injective, aeval_rename, hxE, E.symm_apply_apply]
  have h_prod_ne_zero : T.valid_induction_hypothesis x' v' := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [h_one_le_rho i, aeval_rename, hxE]
      exact h0 _
    · have hm : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (T.ρ i))) =
          (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).submatrix f_def.symm f_def.symm := by
        ext i j
        simp [hpd, h_symm_inr]
      rw [hm, Matrix.det_submatrix_equiv_self]
      exact det_bound_divisibility
    · rw [hv', sym_inl_eq, h_matrix_identity_2]
      simp
    · calc ∑ l, v' s l * aeval x' (pderiv l (T.ρ i))
          = ∑ l, v (sign_eq_eval.symm s) (E.symm l) * aeval x (pderiv (E.symm l) (S.ρ (f_def.symm i))) := by
            simp only [hv', hpd]
        _ = ∑ l, v (sign_eq_eval.symm s) l * aeval x (pderiv l (S.ρ (f_def.symm i))) :=
            Equiv.sum_comp E.symm (fun l => v (sign_eq_eval.symm s) l * aeval x (pderiv l (S.ρ (f_def.symm i))))
        _ = 0 := htan _ _
  have h_nonzero_6 : ∀ l ∈ Λ', x' l ≠ 0 := by
    intro l hl
    rw [hx', Function.comp_apply]
    exact hx _ ((hΛ _).mp (by rwa [Equiv.apply_symm_apply]))
  rcases hT F x' v' hd h_nonzero_6 h_prod_ne_zero with ⟨H, kernel_nonzero, hs, hz⟩ | hle
  · left
    have hL : ∀ t, range_equiv_extend_add_monoid_hom S.β eB (Pi.single (T.β (.inl t)) 1) =
        Pi.single (S.β (.inl (sign_eq_eval.symm t))) 1 := by
      intro t
      funext b
      rw [range_equiv_extend_add_monoid_hom_apply, h_t]
      by_cases hb : b ∈ Set.range S.β
      · simp only [hb, ↓reduceDIte, Pi.single_apply, eB.apply_eq_iff_eq, Subtype.mk.injEq]
      · have kernel_nonzero : b ≠ S.β (.inl (sign_eq_eval.symm t)) := fun h => hb (h ▸ Set.mem_range_self _)
        simp only [hb, ↓reduceDIte, Pi.single_apply, kernel_nonzero, ↓reduceIte]
    refine ⟨rename sign_eq_eval.symm H, fun h => kernel_nonzero (rename_injective _ sign_eq_eval.symm.injective (by rw [h, map_zero])),
      divisibility_preserved_under_rename sign_eq_eval.symm (range_equiv_extend_add_monoid_hom S.β eB) hL hs, ?_⟩
    have hc : (x ∘ Sum.inl) ∘ sign_eq_eval.symm = x' ∘ Sum.inl := by
      funext t
      simp [hx', sym_inl_eq]
    rw [aeval_rename, hc]
    exact hz
  · right
    have hJ1 : ∀ I : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → T.β ∘ (E ∘ I ∘ sign_eq_eval.symm) = T.β ∘ Sum.inl := by
      intro I hI
      funext t
      have h1 := congrFun hI (sign_eq_eval.symm t)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ, h_t]
      exact congrArg eB (Subtype.ext h1)
    have hJ2 : ∀ I : T.σ → T.σ ⊕ T.ν, T.β ∘ I = T.β ∘ Sum.inl → S.β ∘ (E.symm ∘ I ∘ sign_eq_eval) = S.β ∘ Sum.inl := by
      intro I hI
      funext s
      have h1 := congrFun hI (sign_eq_eval s)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ' (I (sign_eq_eval s)), h_beta_inl_eq] at h1
      have h2 := congrArg Subtype.val (eB.injective h1)
      simpa using h2
    let J : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} ≃
        {p : (T.σ → T.σ ⊕ T.ν) × (T.σ → T.σ ⊕ T.ν) // T.β ∘ p.1 = T.β ∘ .inl ∧ T.β ∘ p.2 = T.β ∘ .inl} :=
      { toFun := fun p => ⟨(E ∘ p.1.1 ∘ sign_eq_eval.symm, E ∘ p.1.2 ∘ sign_eq_eval.symm), hJ1 _ p.2.1, hJ1 _ p.2.2⟩
        invFun := fun p => ⟨(E.symm ∘ p.1.1 ∘ sign_eq_eval, E.symm ∘ p.1.2 ∘ sign_eq_eval), hJ2 _ p.2.1, hJ2 _ p.2.2⟩
        left_inv := fun p => Subtype.ext (Prod.ext (funext fun s => by simp) (funext fun s => by simp))
        right_inv := fun p => Subtype.ext (Prod.ext (funext fun t => by simp) (funext fun t => by simp)) }
    have h_det_formula : (fun p : {p : (T.σ → T.σ ⊕ T.ν) × (T.σ → T.σ ⊕ T.ν) //
        T.β ∘ p.1 = T.β ∘ .inl ∧ T.β ∘ p.2 = T.β ∘ .inl} => weighted_minor_determinant Λ' x' v' p.1.1 p.1.2) ∘ J =
        fun p => weighted_minor_determinant Λ x v p.1.1 p.1.2 := by
      funext p
      simp only [Function.comp_apply, J, Equiv.coe_fn_mk]
      unfold weighted_minor_determinant
      congr 1
      · rw [← Matrix.det_submatrix_equiv_self sign_eq_eval.symm (Matrix.of fun s t => v s (p.1.1 t))]
        congr 1
        ext s t
        simp [hv']
      · refine (Finset.prod_congr rfl fun t _ => ?_).trans (Equiv.prod_comp sign_eq_eval.symm
          fun s => if p.1.1 s ∈ Λ then x (p.1.2 s) / x (p.1.1 s) else 1)
        simp only [Function.comp_apply, hΛ, hx', Equiv.symm_apply_apply]
    have h_house_bound_m : log_height_of_weighted_minor S Λ x v = log_height_of_weighted_minor T Λ' x' v' := by
      unfold log_height_of_weighted_minor
      rw [← h_det_formula, logHeight_comp_equiv]
    have degree_bound_eq_2 : defect_sum_over_finite_places T.β Λ' x' = defect_sum_over_finite_places S.β Λ x := by
      unfold defect_sum_over_finite_places
      refine finsum_congr fun w => ?_
      congr 1
      refine propext ⟨?_, ?_⟩
      · rintro ⟨l, hl, l', hb, hw⟩
        refine ⟨E.symm l, (hΛ _).mp (by rwa [Equiv.apply_symm_apply]), E.symm l', ?_, by simpa [hx'] using hw⟩
        rw [hβ' l', hβ' l] at hb
        simpa using congrArg Subtype.val (eB.injective hb)
      · rintro ⟨l, hl, l', hb, hw⟩
        refine ⟨E l, (hΛ l).mpr hl, E l', ?_, by simpa [hx'] using hw⟩
        rw [hβ, hβ]
        simp only [hb]
    have h_claim : ∀ b (hb : b ∈ Set.range S.β), log_height_by_label T.β x' (eB ⟨b, hb⟩) = log_height_by_label S.β x b := by
      intro b hb
      unfold elimination_height_bounds.log_height_by_label
      let K : {l // S.β l = b} ≃ {l // T.β l = eB ⟨b, hb⟩} :=
        E.subtypeEquiv fun l => by rw [hβ, eB.apply_eq_iff_eq, Subtype.mk.injEq]
      rw [← logHeight_comp_equiv K]
      congr 1
      funext l
      simp [K, hx']
    have h_sum_bound_13 : ∑ t, log_height_by_label T.β x' (T.β (.inl t)) = ∑ s, log_height_by_label S.β x (S.β (.inl s)) := by
      rw [← Equiv.sum_comp sign_eq_eval]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h_beta_inl_eq, h_claim]
    have h_sum_eq : ∑ b, log_height_by_label T.β x' b ≤ ∑ b, log_height_by_label S.β x b := by
      rw [← Equiv.sum_comp eB]
      calc ∑ r : Set.range S.β, log_height_by_label T.β x' (eB r)
          = ∑ r : Set.range S.β, log_height_by_label S.β x r.1 := Finset.sum_congr rfl fun r _ => h_claim r.1 r.2
        _ = ∑ b ∈ Finset.univ.map (Function.Embedding.subtype _), log_height_by_label S.β x b :=
            (Finset.sum_map Finset.univ (Function.Embedding.subtype (· ∈ Set.range S.β))
              (log_height_by_label S.β x)).symm
        _ ≤ ∑ b, log_height_by_label S.β x b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => logHeight_nonneg _
    rw [h_house_bound_m, ← degree_bound_eq_2]
    refine hle.trans ?_
    rw [h_sum_bound_13]
    have h3 := mul_le_mul_of_nonneg_left h_sum_eq hε
    linarith

theorem main_result_20 : trivial_good_implies_height_bound := by
  classical
  intro 𝒟 a b h
  have key : ∀ (n r c m : ℕ) (p : (Fin r ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin r ⊕ Fin c) ℤ))
      (hp : p ∈ bounded_system_set n r c m) (Λ : Finset (Fin r ⊕ Fin c)),
      height_bound_property_height_bound_growth_functions (System.mk_covering_map p hp) (Λ : Set (Fin r ⊕ Fin c)) 𝒟 a b (1 / ((n : ℝ) + 1)) fun _ _ _ => True :=
    fun n r c m p hp Λ => h _ _ _ (by positivity)
  unfold height_bound_property_height_bound_growth_functions at key
  choose E Cb e_le_c using key
  obtain ⟨matrix_dim, h_remainder_12⟩ : ∃ matrix_dim : ℕ → ℕ, ∀ n r c m p hp Λ, r ≤ n → c ≤ n → m ≤ n → E n r c m p hp Λ ≤ matrix_dim n := by
    refine ⟨fun n => ∑ r ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (bounded_system_set_finite n r c m).toFinset.attach, ∑ Λ : Finset (Fin r ⊕ Fin c),
        E n r c m q.1 ((bounded_system_set_finite n r c m).mem_toFinset.mp q.2) Λ, fun n r c m p hp Λ hr hc hm => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun q : (bounded_system_set_finite n r c m).toFinset =>
      ∑ Λ : Finset (Fin r ⊕ Fin c), E n r c m q.1 ((bounded_system_set_finite n r c m).mem_toFinset.mp q.2) Λ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨p, (bounded_system_set_finite n r c m).mem_toFinset.mpr hp⟩))
    exact Finset.single_le_sum (f := fun Λ => E n r c m p hp Λ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Λ)
  obtain ⟨residue_norm_map, hc_le_n⟩ : ∃ residue_norm_map : ℕ → ℕ → ℕ, ∀ n r c m p hp Λ d, r ≤ n → c ≤ n → m ≤ n →
      Cb n r c m p hp Λ d ≤ (residue_norm_map n d : ℝ) := by
    refine ⟨fun n d => ⌈∑ r ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (bounded_system_set_finite n r c m).toFinset.attach, ∑ Λ : Finset (Fin r ⊕ Fin c),
        |Cb n r c m q.1 ((bounded_system_set_finite n r c m).mem_toFinset.mp q.2) Λ d|⌉₊,
      fun n r c m p hp Λ d hr hc hm => ?_⟩
    refine (le_abs_self _).trans (le_trans ?_ (Nat.le_ceil _))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun q : (bounded_system_set_finite n r c m).toFinset =>
      ∑ Λ : Finset (Fin r ⊕ Fin c), |Cb n r c m q.1 ((bounded_system_set_finite n r c m).mem_toFinset.mp q.2) Λ d|)
      (fun _ _ => by positivity) (Finset.mem_attach _ ⟨p, (bounded_system_set_finite n r c m).mem_toFinset.mpr hp⟩))
    exact Finset.single_le_sum (f := fun Λ => |Cb n r c m p hp Λ d|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ Λ)
  refine ⟨matrix_dim, residue_norm_map, ?_⟩
  intro n σ ν L _ _ _ _ _ _ β ρ Λ _ hcard h_j_bound_5 F _ _ x v hd hx h0 det_bound_divisibility h_matrix_identity_2 htan
  let S : System :=
    { σ := σ, ν := ν, B := L, β := β, ρ := ρ
      homogeneous := fun i => by
        have hs := h_j_bound_5 i
        unfold elimination_height_bounds.choice_admissibility at hs
        exact hs.1 }
  obtain ⟨sign_eq_eval⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨f_def⟩ : Nonempty (ν ≃ Fin (Fintype.card ν)) := ⟨Fintype.equivFin ν⟩
  obtain ⟨eB⟩ : Nonempty (Set.range β ≃ Fin (Fintype.card (Set.range β))) := ⟨Fintype.equivFin _⟩
  have hcards : Fintype.card σ + Fintype.card ν ≤ n := by
    rw [← Fintype.card_sum]
    exact hcard
  have hm : Fintype.card (Set.range β) ≤ n := (Fintype.card_range_le β).trans hcard
  obtain ⟨β', hβ'⟩ : ∃ β' : Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν) → Fin (Fintype.card (Set.range β)),
      ∀ l, β' l = eB ⟨β ((Equiv.sumCongr sign_eq_eval f_def).symm l), Set.mem_range_self _⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨ρ', h_one_le_rho⟩ : ∃ ρ' : Fin (Fintype.card ν) → MvPolynomial (Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν)) ℤ,
      ∀ i, ρ' i = rename (Equiv.sumCongr sign_eq_eval f_def) (ρ (f_def.symm i)) := ⟨_, fun _ => rfl⟩
  have hp : (β', ρ') ∈ bounded_system_set n _ _ _ := by
    rw [bounded_system_set, Set.mem_ofPred_eq]
    intro i
    show elimination_height_bounds.choice_admissibility β' n (ρ' i)
    rw [h_one_le_rho i]
    refine divisibility_preserved_under_rename _ (equiv_precomp_add_monoid_hom (Set.range β) eB) (fun l => ?_) (h_j_bound_5 (f_def.symm i))
    have hb : β' (Equiv.sumCongr sign_eq_eval f_def l) = eB ⟨β l, Set.mem_range_self l⟩ := by
      rw [hβ', Equiv.symm_apply_apply]
    rw [hb]
    funext j
    rw [equiv_precomp_add_monoid_hom_apply, Pi.single_apply, Pi.single_apply]
    by_cases hj : j = eB ⟨β l, Set.mem_range_self l⟩
    · subst hj
      simp
    · have hj' : (eB.symm j).1 ≠ β l := fun h1 => hj ((Equiv.symm_apply_eq eB).mp (Subtype.ext h1))
      simp only [hj, hj', ↓reduceIte]
  let finset_union : Finset (Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν)) :=
    Finset.univ.filter fun l => (Equiv.sumCongr sign_eq_eval f_def).symm l ∈ Λ
  have hΛ : ∀ l, Equiv.sumCongr sign_eq_eval f_def l ∈ (finset_union : Set _) ↔ l ∈ Λ := fun l => by
    simp only [finset_union, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  have hS := system_transfer_bound (S := S) (T := System.mk_covering_map (β', ρ') hp) sign_eq_eval f_def eB
    (fun l => (hβ' (Equiv.sumCongr sign_eq_eval f_def l)).trans
      (congrArg eB (Subtype.ext (congrArg β (Equiv.symm_apply_apply _ l)))))
    (fun i => (h_one_le_rho (f_def i)).trans (congrArg (rename _) (congrArg ρ (Equiv.symm_apply_apply f_def i))))
    hΛ (by positivity) (fun F _ _ x v hd hx hyp => (e_le_c n _ _ _ (β', ρ') hp finset_union F x v hd hx hyp trivial))
    F x v hd hx ⟨h0, det_bound_divisibility, h_matrix_identity_2, htan⟩
  rcases hS with ⟨H, kernel_nonzero, hs, hz⟩ | hle
  · exact Or.inl ⟨H, kernel_nonzero, valuation_bound_monotone_in_degree (h_remainder_12 n _ _ _ _ hp finset_union (by omega) (by omega) hm) hs, hz⟩
  · refine Or.inr (hle.trans ?_)
    have hC := hc_le_n n _ _ _ _ hp finset_union (finrank ℚ F) (by omega) (by omega) hm
    have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have h1 := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h1
    have hL := Real.log_nonneg hD
    have k_nonneg : 0 ≤ 1 + (b : ℝ) * Real.log |(discr F : ℝ)| := by positivity
    have h3 := mul_le_mul_of_nonneg_right hC k_nonneg
    push_cast
    dsimp only [S]
    linarith

end bounded_height_framework.decomposition_data_divisor_weight_renamings

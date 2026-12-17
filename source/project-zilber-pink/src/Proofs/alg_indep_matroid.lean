import Proofs.theta_series_transcendence

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.galois_finite_fiber_bound
open Set

theorem is_algebraic_iff_in_algebraic_closure (K : Subfield ℂ) (S : Set ℂ) (t : ℂ) :
    IsAlgebraic ↥(K ⊔ Subfield.closure S) t ↔ IsAlgebraic (Algebra.adjoin K S) t := by
  have e : K ⊔ Subfield.closure S = (IntermediateField.adjoin K S).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union,
      show range (algebraMap K ℂ) = K from Subtype.range_coe, Subfield.closure_eq]
  rw [e]
  exact IntermediateField.isAlgebraic_adjoin_iff

abbrev abs_bound (K : Subfield ℂ) : Matroid ℂ := AlgebraicIndependent.matroid K ℂ

theorem unit_sub_in_family {K : Subfield ℂ} {S : Set ℂ} {t : ℂ} :
    t ∈ (abs_bound K).closure S ↔ IsAlgebraic ↥(K ⊔ Subfield.closure S) t := by
  rw [is_algebraic_iff_in_algebraic_closure, AlgebraicIndependent.matroid_closure_eq]
  rfl

theorem is_algebraic_monotone_subfield {K L : Subfield ℂ} (h : K ≤ L) {t : ℂ} (ht : IsAlgebraic K t) : IsAlgebraic L t :=
  ht.ringHom_of_comp_eq (Subfield.inclusion h) (RingHom.id ℂ) (Subfield.inclusion h).injective rfl

theorem matroid_rank_insert_closure_element (M : Matroid ℂ) {T : Set ℂ} {e : ℂ} (h : e ∈ M.closure T) : M.eRk (insert e T) = M.eRk T := by
  rw [← M.eRk_closure_eq, Matroid.closure_insert_eq_of_mem_closure h, M.eRk_closure_eq]

theorem matroid_rank_union_formula (K : Subfield ℂ) (S : Set ℂ) {T : Set ℂ} (hT : T.Finite) :
    (abs_bound K).eRk (S ∪ T) = (abs_bound K).eRk S + (abs_bound (K ⊔ Subfield.closure S)).eRk T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert e T _ _ ih =>
    have k : e ∈ (abs_bound K).closure (S ∪ T) ↔ e ∈ (abs_bound (K ⊔ Subfield.closure S)).closure T := by
      rw [unit_sub_in_family, unit_sub_in_family, Subfield.closure_union, sup_assoc]
    rw [union_insert]
    by_cases h : e ∈ (abs_bound K).closure (S ∪ T)
    · rw [matroid_rank_insert_closure_element _ h, matroid_rank_insert_closure_element _ (k.1 h), ih]
    · rw [Matroid.eRk_insert_eq_add_one ⟨mem_univ e, h⟩, Matroid.eRk_insert_eq_add_one ⟨mem_univ e, fun c => h (k.2 c)⟩, ih,
        add_assoc]

theorem matroid_rank_anti_mono_subfield {K L : Subfield ℂ} (hL : K ≤ L) {T : Set ℂ} (hT : T.Finite) : (abs_bound L).eRk T ≤ (abs_bound K).eRk T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert e T _ _ ih =>
    by_cases h : e ∈ (abs_bound K).closure T
    · rwa [matroid_rank_insert_closure_element _ h, matroid_rank_insert_closure_element _ (unit_sub_in_family.2 (is_algebraic_monotone_subfield (sup_le_sup_right hL _) (unit_sub_in_family.1 h)))]
    · rw [Matroid.eRk_insert_eq_add_one ⟨mem_univ e, h⟩]
      exact (Matroid.eRk_insert_le_add_one _ e T).trans (add_le_add ih le_rfl)

theorem matroid_rank_zero_iff_all_algebraic {K : Subfield ℂ} {T : Set ℂ} : (abs_bound K).eRk T = 0 ↔ ∀ t ∈ T, IsAlgebraic K t := by
  rw [Matroid.eRk_eq_zero_iff (subset_univ T), ← Matroid.closure_empty]
  refine forall₂_congr fun t _ => ?_
  rw [unit_sub_in_family, Subfield.closure_empty, sup_bot_eq]

theorem matroid_rank_range_iff_alg_independent {κ : Type} (K : Subfield ℂ) (z : κ → ℂ) (n : ℕ) :
    (n : ℕ∞) ≤ (abs_bound K).eRk (range z) ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => z (j i) := by
  rw [Matroid.le_eRk_iff]
  constructor
  · rintro ⟨I, h1, h2, h3⟩
    obtain ⟨m, f, f1, rfl⟩ := (finite_of_encard_eq_coe h3).fin_param
    obtain rfl : m = n := by simpa [f1.encard_range] using h3
    choose j hj using fun i => h1 (mem_range_self i)
    exact ⟨j, by simpa only [hj] using (algebraicIndependent_subtype_range f1).1 h2⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, range_comp_subset_range j z, hj.to_subtype_range, hj.injective.encard_range.trans (by simp)⟩

def scaling_factor_existence {κ : Type} (x : κ → ℂ) : Set ℂ := {t | ∃ c₀ c, t = x c / x c₀}

variable {κ : Type} [Fintype κ] (K : Subfield ℂ) {x : κ → ℂ}

theorem conjugates_finite (x : κ → ℂ) : (scaling_factor_existence x).Finite :=
  (finite_range fun p : κ × κ => x p.2 / x p.1).subset fun _ ⟨a, b, h⟩ => ⟨(a, b), h.symm⟩

omit [Fintype κ] in
theorem complex_interpolation_identity {c₀ : κ} (h : x c₀ ≠ 0) : (abs_bound K).eRk (scaling_factor_existence x) = (abs_bound K).eRk (range fun c => x c / x c₀) := by
  refine le_antisymm (((abs_bound K).eRk_mono ?_).trans_eq ((abs_bound K).eRk_closure_eq _))
    ((abs_bound K).eRk_mono fun _ ⟨c, e⟩ => ⟨c₀, c, e.symm⟩)
  rintro _ ⟨a, b, rfl⟩
  have m : ∀ c, x c / x c₀ ∈ K ⊔ Subfield.closure (range fun c => x c / x c₀) :=
    fun c => (le_sup_right : _ ≤ K ⊔ _) (Subfield.subset_closure ⟨c, rfl⟩)
  rw [unit_sub_in_family, ← div_div_div_cancel_right₀ h]
  exact isAlgebraic_algebraMap (⟨_, div_mem (m b) (m a)⟩ : ↥(K ⊔ Subfield.closure (range fun c => x c / x c₀)))

theorem as_sum_smul (hx : x ≠ 0) : (rank_in_subset K x : ℕ∞) = (abs_bound K).eRk (scaling_factor_existence x) := by
  obtain ⟨c₀, h⟩ := Function.ne_iff.1 hx
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (((abs_bound K).eRk_le_encard _).trans_lt (conjugates_finite x).encard_lt_top).ne
  rw [← hN, Nat.cast_inj]
  refine IsGreatest.csSup_eq ⟨⟨c₀, (matroid_rank_range_iff_alg_independent K (fun c => x c / x c₀) N).1 (hN.trans (complex_interpolation_identity K h)).le⟩, ?_⟩
  rintro n ⟨c, hj⟩
  exact Nat.cast_le.1 ((((matroid_rank_range_iff_alg_independent K (fun a => x a / x c) n).2 hj).trans
    ((abs_bound K).eRk_mono (show _ ⊆ scaling_factor_existence x from fun _ ⟨a, e⟩ => ⟨c, a, e.symm⟩))).trans_eq hN.symm)

theorem jet_homogeneity_and_invariance_holds : vanishing_limit_property := by
  intro κ κ' _ _ K x y hx hy
  refine ⟨fun c₀ h n => ?_, Nat.cast_injective (R := ℕ∞) ?_, ?_, fun L hL => ?_⟩
  · rw [← matroid_rank_range_iff_alg_independent K fun c => x c / x c₀, ← complex_interpolation_identity K h, ← as_sum_smul K hx, Nat.cast_le]
  · simp only [Nat.cast_add, as_sum_smul _ hx, as_sum_smul _ hy]
    exact (matroid_rank_union_formula K _ (conjugates_finite y)).symm.trans (union_comm _ _ ▸ matroid_rank_union_formula K _ (conjugates_finite x))
  · rw [← Nat.cast_eq_zero (R := ℕ∞), as_sum_smul _ hy, matroid_rank_zero_iff_all_algebraic]
    exact ⟨fun h _ ⟨a, b, e⟩ => e ▸ h a b, fun h a b => h _ ⟨a, b, rfl⟩⟩
  · have h1 : rank_in_subset L x ≤ rank_in_subset K x := Nat.cast_le.1 ((as_sum_smul L hx).trans_le ((matroid_rank_anti_mono_subfield hL (conjugates_finite x)).trans_eq (as_sum_smul K hx).symm))
    refine ⟨h1, fun h => le_antisymm h1 (Nat.cast_le.1 ((as_sum_smul K hx).trans_le (le_trans ?_ (as_sum_smul L hx).ge)))⟩
    have e := matroid_rank_union_formula K L (conjugates_finite x)
    rw [matroid_rank_zero_iff_all_algebraic.2 h, zero_add, Subfield.closure_eq, sup_eq_right.2 hL] at e
    exact ((abs_bound K).eRk_mono subset_union_right).trans_eq e

end theta_series_lie_algebra.galois_finite_fiber_bound

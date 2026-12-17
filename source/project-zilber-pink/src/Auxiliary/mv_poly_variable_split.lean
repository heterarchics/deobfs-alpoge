module
public import Auxiliary.mv_poly_weight_bounds

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
namespace resultant_weight_bound_2
open MvPolynomial
open scoped Polynomial

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

def teichmuller_lift_one_teichmuller_lift_aggregation (y : σ) : MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})

def coefficient_true_branch (y : σ) : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom).comp
    (teichmuller_lift_one_teichmuller_lift_aggregation y).toRingEquiv.toRingHom

theorem evalVar_decomposition (y : σ) (P : MvPolynomial σ k) :
    coefficient_true_branch y P = (teichmuller_lift_one_teichmuller_lift_aggregation y P).map (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom := rfl
theorem evalVar_X_self (y : σ) : coefficient_true_branch y (X y : MvPolynomial σ k) = Polynomial.X := by
  simp [evalVar_decomposition, teichmuller_lift_one_teichmuller_lift_aggregation, optionEquivLeft_X_none]
theorem evalVar_X_other {y u : σ} (h : u ≠ y) : coefficient_true_branch y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [evalVar_decomposition, teichmuller_lift_one_teichmuller_lift_aggregation, h, optionEquivLeft_X_some]
theorem evalVar_C (y : σ) (a : k) : coefficient_true_branch y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [evalVar_decomposition, teichmuller_lift_one_teichmuller_lift_aggregation, optionEquivLeft_C]
theorem evalVar_coeff_coeff (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((coefficient_true_branch y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  rw [evalVar_decomposition, Polynomial.coeff_map]
  change (rename Subtype.val ((optionEquivLeft k _
    (rename (Equiv.optionSubtypeNe y).symm P)).coeff i)).coeff b = _
  have hr : y ∉ Set.range (Subtype.val : {u // u ≠ y} → σ) := by simp
  split_ifs with hb
  · let b' : {u // u ≠ y} →₀ ℕ := b.subtypeDomain (· ≠ y)
    have e1 : b = b'.mapDomain Subtype.val := by
      ext v
      by_cases boolean_component_weight : v = y
      · rw [boolean_component_weight, hb, Finsupp.mapDomain_notin_range _ _ hr]
      · exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective b' ⟨v, boolean_component_weight⟩).symm
    have e2 : b'.optionElim i =
        (b + Finsupp.single y i).mapDomain (Equiv.optionSubtypeNe y).symm := by
      ext (_ | u) <;> rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
      · simp [hb]
      · simp [b', Finsupp.single_apply, Ne.symm u.2]
    conv_lhs => rw [e1]
    rw [coeff_rename_mapDomain _ Subtype.val_injective, optionEquivLeft_coeff_coeff, e2,
      coeff_rename_mapDomain _ (Equiv.injective _)]
  · refine coeff_rename_eq_zero _ _ _ fun u hu => absurd ?_ hb
    rw [← hu, Finsupp.mapDomain_notin_range _ _ hr]
theorem evalVar_coeff_support {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((coefficient_true_branch y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [MvPolynomial.mem_support_iff, evalVar_coeff_coeff] at hb
  split_ifs at hb with h
  · exact ⟨h, MvPolynomial.mem_support_iff.2 hb⟩
  · exact absurd rfl hb
omit [DecidableEq σ] in
theorem weight_add_single_resultant_weight_bound (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [Finsupp.weight_apply, Finsupp.sum_add_index', add_mul, Finsupp.sum_single_index]
theorem evalVar_coeff_weight_bound {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : mv_polynomial_weight_bounded w N P) (i : ℕ) :
    mv_polynomial_weight_bounded w (N - i * w y) ((coefficient_true_branch y P).coeff i) := by
  intro b hb
  have := h _ (evalVar_coeff_support hb).2
  rw [weight_add_single_resultant_weight_bound] at this
  omega
theorem evalVar_coeff_total_degree_bound {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : mv_polynomial_weight_lower_bound w s P) (i : ℕ) :
    mv_polynomial_weight_lower_bound w (s - i * w y) ((coefficient_true_branch y P).coeff i) := by
  intro b hb
  have := h _ (evalVar_coeff_support hb).2
  rw [weight_add_single_resultant_weight_bound] at this
  omega
theorem evalVar_natDegree_weight_bound {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : mv_polynomial_weight_bounded w N P) :
    (coefficient_true_branch y P).natDegree * w y ≤ N := by
  by_cases h0 : coefficient_true_branch y P = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := ne_zero_iff.1 (Polynomial.leadingCoeff_ne_zero.2 h0)
  have := h _ (evalVar_coeff_support (i := (coefficient_true_branch y P).natDegree) (MvPolynomial.mem_support_iff.2 hb)).2
  rw [weight_add_single_resultant_weight_bound] at this
  omega
theorem evalVar_coeff_supported_rank {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (coefficient_true_branch y P).coeff i ∈ supported k {v | rk v < l} := by
  rw [mem_supported] at hP ⊢
  intro v boolean_component_weight
  obtain ⟨b, hb, hvb⟩ := (mem_vars_iff_mem_support v).1 boolean_component_weight
  obtain ⟨hby, hbs⟩ := evalVar_coeff_support hb
  have hbv : b v ≠ 0 := Finsupp.mem_support_iff.1 hvb
  have v_eval_ratio_eq : rk v < l + 1 := hP ((mem_vars_iff_mem_support v).2
    ⟨_, hbs, Finsupp.mem_support_iff.2 (by simp [hbv])⟩)
  have : rk v ≠ l := fun e => hbv (hrk (e.trans hy.symm) ▸ hby)
  show rk v < l
  omega
theorem evalVar_of_unrelated {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : coefficient_true_branch y c = Polynomial.C c := by
  have hz : ∀ d : σ →₀ ℕ, d y ≠ 0 → c.coeff d = 0 := fun d hd => by
    by_contra kernel_nonzero
    exact hy (mem_supported.1 hc ((mem_vars_iff_mem_support y).2
      ⟨d, MvPolynomial.mem_support_iff.2 kernel_nonzero, Finsupp.mem_support_iff.2 hd⟩))
  ext n b : 2
  rw [evalVar_coeff_coeff, Polynomial.coeff_C]
  by_cases h : b y = 0 <;> by_cases hn : n = 0 <;> simp [h, hn, hz]
theorem evalVar_natDegree_eq (y : σ) (P : MvPolynomial σ k) :
    (coefficient_true_branch y P).natDegree = (teichmuller_lift_one_teichmuller_lift_aggregation y P).natDegree := by
  rw [evalVar_decomposition]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _
end resultant_weight_bound_2
end valuation_weight_filtration

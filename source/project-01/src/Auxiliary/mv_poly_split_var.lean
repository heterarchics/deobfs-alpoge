module
public import Auxiliary.mv_poly_weight_bounds

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
namespace NullstellensatzCertificate
open MvPolynomial
open scoped Polynomial

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

def mv_polynomial_split_var_equiv (y : σ) : MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})

def coefficient_true_branch (y : σ) : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom).comp
    (mv_polynomial_split_var_equiv y).toRingEquiv.toRingHom

theorem mv_polynomial_split_var_hom_eq_map (y : σ) (P : MvPolynomial σ k) :
    coefficient_true_branch y P = (mv_polynomial_split_var_equiv y P).map (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom := rfl

theorem split_var_maps_X_to_X (y : σ) : coefficient_true_branch y (X y : MvPolynomial σ k) = Polynomial.X := by
  simp [mv_polynomial_split_var_hom_eq_map, mv_polynomial_split_var_equiv]

theorem split_var_maps_other_X_to_C {y u : σ} (h : u ≠ y) : coefficient_true_branch y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [mv_polynomial_split_var_hom_eq_map, mv_polynomial_split_var_equiv, Equiv.optionSubtypeNe_symm_of_ne h]

theorem split_var_maps_C_to_C (y : σ) (a : k) : coefficient_true_branch y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [mv_polynomial_split_var_hom_eq_map, mv_polynomial_split_var_equiv]

theorem coeff_coeff_extractVariable_eq (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((coefficient_true_branch y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  classical
  rw [mv_polynomial_split_var_hom_eq_map, Polynomial.coeff_map]
  split_ifs with hb
  · have hsub : (↑b.support : Set σ) ⊆ Set.range (Subtype.val : {u // u ≠ y} → σ) := by
      intro u hu
      refine ⟨⟨u, ?_⟩, rfl⟩
      rintro rfl; exact (Finsupp.mem_support_iff.mp hu) hb
    set d := Finsupp.comapDomain (Subtype.val : {u // u ≠ y} → σ) b
      Subtype.val_injective.injOn with moller_character_formula
    have hd : Finsupp.mapDomain Subtype.val d = b :=
      Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ hsub
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hd, coeff_rename_mapDomain _ Subtype.val_injective, hd]
    simp only [mv_polynomial_split_var_equiv, AlgEquiv.trans_apply, renameEquiv_apply]
    rw [optionEquivLeft_coeff_coeff]
    have : d.optionElim i =
        Finsupp.mapDomain (Equiv.optionSubtypeNe y).symm (b + Finsupp.single y i) := by
      ext o
      rw [Finsupp.mapDomain_equiv_apply]
      cases o with
      | none => simp [hb]
      | some u => simp [moller_character_formula, Ne.symm u.2]
    rw [this, coeff_rename_mapDomain _ (Equiv.injective _)]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [coeff_rename_eq_zero]
    intro d hd
    exfalso; apply hb
    rw [← hd, Finsupp.mapDomain_of_notMem_range]
    simp

theorem support_coeff_extractVariable_char {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((coefficient_true_branch y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [mem_support_iff, coeff_coeff_extractVariable_eq] at hb
  split_ifs at hb with h
  · exact ⟨h, mem_support_iff.mpr hb⟩
  · exact absurd rfl hb

omit [DecidableEq σ] in
theorem finsupp_weight_add_single (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [map_add, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem natDegree_weighted_preserves_bound {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : mv_polynomial_weight_bounded w N P) (i : ℕ) :
    mv_polynomial_weight_bounded w (N - i * w y) ((coefficient_true_branch y P).coeff i) := by
  intro b hb
  have h1 := h _ (support_coeff_extractVariable_char hb).2
  rw [finsupp_weight_add_single] at h1
  omega

theorem totalDegree_weighted_preserves_bound {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : mv_polynomial_weight_lower_bound w s P) (i : ℕ) :
    mv_polynomial_weight_lower_bound w (s - i * w y) ((coefficient_true_branch y P).coeff i) := by
  intro b hb
  have h1 := h _ (support_coeff_extractVariable_char hb).2
  rw [finsupp_weight_add_single] at h1
  omega

theorem natDegree_extractVariable_weighted_bound {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : mv_polynomial_weight_bounded w N P) :
    (coefficient_true_branch y P).natDegree * w y ≤ N := by
  by_cases h0 : coefficient_true_branch y P = 0
  · simp [h0]
  have hl : (coefficient_true_branch y P).coeff (coefficient_true_branch y P).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
  obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.mp hl
  rw [← mem_support_iff] at hb
  have h1 := h _ (support_coeff_extractVariable_char hb).2
  rw [finsupp_weight_add_single] at h1
  omega

theorem coeff_extractVariable_rank_bound {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (coefficient_true_branch y P).coeff i ∈ supported k {v | rk v < l} := by
  classical
  rw [mem_supported] at hP ⊢
  intro u hu
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu
  obtain ⟨b, hb, select_local_pick_structure⟩ := hu
  obtain ⟨hby, hb2⟩ := support_coeff_extractVariable_char hb
  have huy : u ≠ y := by rintro rfl; exact (Finsupp.mem_support_iff.mp select_local_pick_structure) hby
  have : u ∈ P.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨_, hb2, ?_⟩
    rw [Finsupp.mem_support_iff] at select_local_pick_structure ⊢
    simp [Ne.symm huy, select_local_pick_structure]
  have h2 : rk u < l + 1 := hP this
  have h3 : rk u ≠ l := fun h => huy (hrk (h.trans hy.symm))
  show rk u < l
  omega

theorem extractVariable_of_unsupported_is_constant {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : coefficient_true_branch y c = Polynomial.C c := by
  rw [supported_eq_range_rename] at hc
  obtain ⟨c', rfl⟩ := hc
  have : (coefficient_true_branch y).comp (rename ((↑) : s → σ)).toRingHom =
      (Polynomial.C : MvPolynomial σ k →+* (MvPolynomial σ k)[X]).comp (rename ((↑) : s → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [split_var_maps_C_to_C]
    · intro u
      have hu : (u : σ) ≠ y := fun h => hy (h ▸ u.2)
      simp [split_var_maps_other_X_to_C hu]
  exact congrArg (fun f => f c') this

theorem natDegree_extractVariable_eq (y : σ) (P : MvPolynomial σ k) :
    (coefficient_true_branch y P).natDegree = (mv_polynomial_split_var_equiv y P).natDegree := by
  rw [mv_polynomial_split_var_hom_eq_map]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _

end NullstellensatzCertificate
end valuation_weight_filtration

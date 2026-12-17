import Proofs.weighted_homogeneous_dual

namespace schmidt_evertse_ferretti_toolkit

open elimination_height_bounds MvPolynomial NumberField Height Module Function Set

variable {ι ι' σ B B' Z R F : Type} [DecidableEq B] [DecidableEq B'] [CommRing R] [CommRing F] [Algebra R F]

omit [Algebra R F] in
private theorem eval2_preserves_weighted_homogeneity_schmidt_evertse_ferretti_toolkit_2 {M M' : Type} [AddCommMonoid M] [AddCommMonoid M'] {w : ι → M} {w' : ι' → M'}
    (T : M →+ M') (g : R →+* F) {h : ι → MvPolynomial ι' F} (hh : ∀ l, (h l).IsWeightedHomogeneous w' (T (w l)))
    {G : MvPolynomial ι R} {k : M} (hG : G.IsWeightedHomogeneous w k) :
    (eval₂ (C.comp g) h G).IsWeightedHomogeneous w' (T k) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun l _ => ?_) _
  rw [map_nsmul]
  exact (hh l).pow _

theorem monotone_in_Y_bound {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (h : choice_admissibility β m G) (hn : m ≤ n) : choice_admissibility β n G :=
  ⟨h.1, h.2.1.trans hn, fun α => (h.2.2 α).trans hn⟩

theorem weighted_homogeneous_schmidt_evertse_ferretti_toolkit.rename [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l, β' (φ l) = ψ (β l))
    {G : MvPolynomial ι R} (h : weighted_homogeneous_schmidt_evertse_ferretti_toolkit β G) : weighted_homogeneous_schmidt_evertse_ferretti_toolkit β' (rename φ G) := by
  obtain ⟨k, hk⟩ := h
  let T : (B → ℕ) →ₗ[ℕ] B' → ℕ := Fintype.linearCombination ℕ fun b => Pi.single (ψ b) 1
  refine ⟨T k, ?_⟩
  rw [rename_eq_aeval, aeval_def, algebraMap_eq]
  refine eval2_preserves_weighted_homogeneity_schmidt_evertse_ferretti_toolkit_2 T.toAddMonoidHom (RingHom.id R) (fun l => ?_) hk
  rw [show T.toAddMonoidHom (Pi.single (β l) 1) = Pi.single (β' (φ l)) 1 by simp [T, hφ]]
  exact isWeightedHomogeneous_X R _ (φ l)

omit [Algebra R F] in
theorem weighted_homogeneous_schmidt_evertse_ferretti_toolkit.map {β : ι → B} (φ : R →+* F) {G : MvPolynomial ι R} (h : weighted_homogeneous_schmidt_evertse_ferretti_toolkit β G) : weighted_homogeneous_schmidt_evertse_ferretti_toolkit β (map φ G) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun d hd => hk fun e => hd ?_⟩
  rw [coeff_map, e, map_zero]

theorem degree_bound_trivial_iff_homogeneous {G : MvPolynomial ι R} : weighted_homogeneous_schmidt_evertse_ferretti_toolkit (fun _ => ()) G ↔ ∃ k, G.IsHomogeneous k := by
  have key (d : ι →₀ ℕ) : Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d () = Finsupp.weight 1 d := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun ⟨k, hk⟩ => ⟨k (), fun d hd => ?_⟩, fun ⟨k, hk⟩ => ⟨fun _ => k, fun d hd => funext fun _ => ?_⟩⟩
  · rw [← key, hk hd]
  · exact (key d).trans (hk hd)

theorem derivative_preserved_under_reindexing [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l, β' (φ l) = ψ (β l))
    (hi : Injective φ) {n : ℕ} {G : MvPolynomial ι ℤ} (h : choice_admissibility β n G) : choice_admissibility β' n (rename φ G) := by
  refine ⟨weighted_homogeneous_schmidt_evertse_ferretti_toolkit.rename ψ hφ h.1, (totalDegree_rename_le φ G).trans h.2.1, fun α => ?_⟩
  by_cases e : ∃ u : ι →₀ ℕ, u.mapDomain φ = α
  · obtain ⟨u, rfl⟩ := e
    rw [coeff_rename_mapDomain φ hi]
    exact h.2.2 u
  · rw [coeff_rename_eq_zero φ G α fun u hu => absurd ⟨u, hu⟩ e]
    exact Nat.zero_le n

private theorem derivative_of_constant_is_zero_schmidt_evertse_ferretti_toolkit [Fintype ι] (x w : ι → F) (c : R) : sc_bound_coefficient x w (C c) = 0 := by
  simp [sc_bound_coefficient]

private theorem derivative_is_additive [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    sc_bound_coefficient x w (p + q) = sc_bound_coefficient x w p + sc_bound_coefficient x w q := by
  simp [sc_bound_coefficient, mul_add, Finset.sum_add_distrib]

private theorem derivative_levniz_rule_schmidt_evertse_ferretti_toolkit [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    sc_bound_coefficient x w (p * q) = aeval x p * sc_bound_coefficient x w q + aeval x q * sc_bound_coefficient x w p := by
  simp only [sc_bound_coefficient, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem derivative_of_variable_schmidt_evertse_ferretti_toolkit [Fintype ι] (x w : ι → F) (l : ι) : sc_bound_coefficient x w (X l : MvPolynomial ι R) = w l := by
  classical
  simp [sc_bound_coefficient, pderiv_X, Pi.single_apply, apply_ite (aeval x)]

theorem derivative_commutes_with_rename [Fintype ι] [Fintype ι'] (φ : ι → ι') (x w : ι' → F) (G : MvPolynomial ι R) :
    sc_bound_coefficient x w (rename φ G) = sc_bound_coefficient (x ∘ φ) (w ∘ φ) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [rename_C, derivative_of_constant_is_zero_schmidt_evertse_ferretti_toolkit, derivative_of_constant_is_zero_schmidt_evertse_ferretti_toolkit]
  | add p q hp hq => rw [map_add, derivative_is_additive, derivative_is_additive, hp, hq]
  | mul_X p l hp => simp [derivative_levniz_rule_schmidt_evertse_ferretti_toolkit, derivative_of_variable_schmidt_evertse_ferretti_toolkit, hp, aeval_rename]

theorem aeval_of_substitution_map (z : Z → F) (x : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    aeval x (lead_from_matrix z G) = aeval (Sum.elim z x) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [lead_from_matrix]
  | add p q hp hq => simpa [lead_from_matrix] using congrArg₂ (· + ·) hp hq
  | mul_X p l hp =>
    unfold lead_from_matrix at hp ⊢
    rw [map_mul, map_mul, map_mul, hp]
    cases l <;> simp

theorem derivative_of_substitution_map [Fintype Z] [Fintype ι] (z : Z → F) (x w : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    sc_bound_coefficient x w (lead_from_matrix z G) = sc_bound_coefficient (Sum.elim z x) (Sum.elim 0 w) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [lead_from_matrix, aeval_C, MvPolynomial.algebraMap_apply, derivative_of_constant_is_zero_schmidt_evertse_ferretti_toolkit, derivative_of_constant_is_zero_schmidt_evertse_ferretti_toolkit]
  | add p q hp hq =>
    unfold lead_from_matrix at hp hq ⊢
    rw [map_add, derivative_is_additive, derivative_is_additive, hp, hq]
  | mul_X p l hp =>
    have e := aeval_of_substitution_map z x p
    unfold lead_from_matrix at hp e ⊢
    rw [map_mul, derivative_levniz_rule_schmidt_evertse_ferretti_toolkit, derivative_levniz_rule_schmidt_evertse_ferretti_toolkit, hp, e, derivative_of_variable_schmidt_evertse_ferretti_toolkit, aeval_X]
    cases l <;> simp [derivative_of_constant_is_zero_schmidt_evertse_ferretti_toolkit, derivative_of_variable_schmidt_evertse_ferretti_toolkit]

theorem substitution_does_not_increase_total_degree (z : Z → F) (G : MvPolynomial (Z ⊕ ι) ℤ) : (lead_from_matrix z G).totalDegree ≤ G.totalDegree := by
  rw [lead_from_matrix, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun l _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  cases l with
  | inl i => simp
  | inr i => exact (isHomogeneous_X F i).totalDegree_le

theorem weighted_homogeneous_schmidt_evertse_ferretti_toolkit.lead_from_matrix {r : ℕ} (z : Z → F) {G : MvPolynomial (Z ⊕ Fin r × ι) ℤ} (h : weighted_homogeneous_schmidt_evertse_ferretti_toolkit extract_fin_option G) :
    weighted_homogeneous_schmidt_evertse_ferretti_toolkit Prod.fst (lead_from_matrix z G) := by
  obtain ⟨k, hk⟩ := h
  let T : (Option (Fin r) → ℕ) →+ Fin r → ℕ := (LinearMap.funLeft ℕ ℕ some).toAddMonoidHom
  refine ⟨T k, ?_⟩
  rw [schmidt_evertse_ferretti_toolkit.lead_from_matrix, aeval_def, Subsingleton.elim (algebraMap ℤ _) (C.comp (Int.castRingHom F))]
  refine eval2_preserves_weighted_homogeneity_schmidt_evertse_ferretti_toolkit_2 T (Int.castRingHom F) (fun l => ?_) hk
  cases l with
  | inl i =>
    rw [show T (Pi.single (extract_fin_option (.inl i : Z ⊕ Fin r × ι)) 1) = 0 from
      funext fun j => by simp [T, extract_fin_option, LinearMap.funLeft_apply]]
    exact isWeightedHomogeneous_C _ (z i)
  | inr v =>
    rw [show T (Pi.single (extract_fin_option (.inr v : Z ⊕ Fin r × ι)) 1) = Pi.single v.1 1 from
      funext fun j => by simp [T, extract_fin_option, LinearMap.funLeft_apply, Pi.single_apply]]
    exact isWeightedHomogeneous_X F _ v

end schmidt_evertse_ferretti_toolkit

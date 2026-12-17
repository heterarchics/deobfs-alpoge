module
public import Proofs.height_reduction_transfer
public import Proofs.fast_growing_iterate_bounds
public import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.dual_extension_main_theorem
open diophantine_approximation_height_bounds NumberField MvPolynomial Module
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility multivariate_polynomial_height_axioms_hold mv_polynomial_coefficient_sum_abs mv_polynomial_l1_norm_finset_sum_le mv_polynomial_l1_norm_mul_le mv_polynomial_l1_norm_monomial finsupp_apply_le_sum)

private theorem property_monotone_in_b {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : choice_admissibility 2 a P) (hab : a ≤ b) :
    choice_admissibility 2 b P :=
  (multivariate_polynomial_height_axioms_hold σ 2 a b P 0 le_rfl).1 h hab

private theorem divisibility_preserved_under_repeated_partial_derivatives {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : choice_admissibility 2 b P) (l : List σ) :
    choice_admissibility 2 (2 ^ l.length * b) (l.foldr (fun i Q => pderiv i Q) P) := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    have := (multivariate_polynomial_height_axioms_hold σ 2 0 (2 ^ l.length * b) _ 0 le_rfl).2.2.2.2.1 i ih
    simpa [List.foldr, pow_succ, mul_assoc, mul_comm, mul_left_comm] using this

private theorem rename_injective_height_transfer_and_size_bounds {σ τ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : choice_admissibility 2 b P) {f : σ → τ}
    (hf : Function.Injective f) : choice_admissibility 2 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : mv_polynomial_coefficient_sum_abs (rename f P) = mv_polynomial_coefficient_sum_abs P := by
    unfold mv_polynomial_coefficient_sum_abs
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2

private theorem divisibility_preserved_under_coefficients {α β : Type} {b : ℕ} {P : MvPolynomial (α ⊕ β) ℤ} (hP : choice_admissibility 2 b P)
    (m : α →₀ ℕ) : choice_admissibility 2 b ((sumAlgEquiv ℤ α β P).coeff m) := by
  classical
  have hc : ∀ n, ((sumAlgEquiv ℤ α β P).coeff m).coeff n = P.coeff (m.sumElim n) := fun n =>
    coeff_coeff_sumAlgEquiv_apply_apply_apply ℤ α β P m n
  have hinj : Function.Injective fun n : β →₀ ℕ => m.sumElim n := fun n n' h => by
    ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
  have total_coeff_degree : ∀ n : β →₀ ℕ, (n.sum fun _ e => e) ≤ (m.sumElim n).sum fun _ e => e := fun n => by
    rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_left _ _
  refine ⟨Finset.sup_le fun n hn => ?_, ?_⟩
  · have hn' : m.sumElim n ∈ P.support := by rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn
    exact (total_coeff_degree n).trans ((le_totalDegree hn').trans hP.1)
  · refine le_trans ?_ hP.2
    unfold mv_polynomial_coefficient_sum_abs
    rw [Finset.sum_congr rfl fun n _ => by rw [hc n]]
    rw [← Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun x _ y _ hxy => hinj hxy]
    refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun n hn => ?_)
    rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn

private theorem count_with_offset {G G' : ℕ → ℕ} (hG : Lift G G') {g k b i : ℕ} (hk : k ≤ b) (hb : b ≤ G^[i] g)
    (hi : i ≤ 96) : 2 ^ k * b ≤ G' g := by
  have h1 : 2 ^ k ≤ G^[i + 1] g := (Nat.pow_le_pow_right (by norm_num) hk).trans (hG.1.bound_power_of_two hb)
  have h2 : b ≤ G^[i + 1] g := hG.1.up hb (Nat.le_succ i)
  exact hG.le (hG.1.entropy_subadditive h1 h2) (by omega)

private theorem aeval_commutes_pderiv {α β F : Type} [CommRing F] (c : α → F) (i : β) (P : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) (pderiv (Sum.inr i) P) =
      pderiv i (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with a | b
    · simp [hp]
    · by_cases hb : b = i
      · subst hb; simp [hp]
      · simp [hp, hb]

private theorem aeval_commutes_with_iterated_partial_derivatives {α β F : Type} [CommRing F] (c : α → F) (l : List β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) P) =
      l.foldr (fun i Q => pderiv i Q) (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.foldr]; rw [aeval_commutes_pderiv, ih]

private theorem aeval_rename_sumElim_eq {α α' β β' F : Type} [CommRing F] (c : α' → F) (f : α → α') (g : β → β')
    (Q : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α' ⊕ β' → MvPolynomial β' F) (rename (Sum.map f g) Q) =
      rename g (aeval (Sum.elim (fun a => C (c (f a))) X : α ⊕ β → MvPolynomial β F) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => rcases v with a | b <;> simp [hp]

private theorem iterated_aeval_compose {α β F : Type} [Field F] (c : α → F) (t : β → F) (Q : MvPolynomial (α ⊕ β) ℤ) :
    aeval t (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) Q) = aeval (Sum.elim c t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X]; rcases v with a | b <;> simp

private theorem map_sumAlgEquiv_equals_aeval {α β F : Type} [CommRing F] (c : α → F) (P : MvPolynomial (α ⊕ β) ℤ) :
    map (aeval c : MvPolynomial α ℤ →ₐ[ℤ] F).toRingHom (sumAlgEquiv ℤ β α (rename Sum.swap P)) =
      aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X]; rcases v with a | b <;> simp

private theorem total_degree_bound_under_aeval {α β F : Type} [CommRing F] (f : α → MvPolynomial β F)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial α ℤ) : (aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simp only [mul_one]
  exact le_totalDegree hm

private theorem reduce_transcendental_set (h_k_g_snd : main_sieve_estimate) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [DecidableEq σ] [Field F] [CharZero F] {S : galois_descent_data_galois_descent_heights σ} {c : S.γ → F} {t : σ → F} (hS : S.size_bound_class g)
    (h_extra_17 : S.tale_point_data c t) (H : MvPolynomial (S.U ⊕ S.T) ℤ) (h_second_component_11 : main_estimates_and_descent g H) (h_def_eq : aeval (S.image_of_e_as_finset c t) H = 0)
    (hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H ≠ 0) :
    ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.size_bound_class (G' g) ∧ S'.tale_point_data c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      S'.T.card < S.T.card := by
  set μ := aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H with h_mu_def
  obtain ⟨l, j, hl, hE⟩ := h_k_g_snd σ F F S.T (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) t μ h_extra_17.2
    (by rw [Algebra.algebraMap_self, map_id]; exact hμ) (by rw [h_mu_def, iterated_aeval_compose]; exact h_def_eq)
  have hl' : l.length ≤ g := hl.trans ((total_degree_bound_under_aeval _ (fun i => by
    rcases i with a | b
    · simp
    · simp [totalDegree_X]) H).trans h_second_component_11.1)
  have wronskian_valuation_bounds_2 : g ≤ G^[1] g := hG.1.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g
  refine ⟨galois_descent_data_galois_descent_heights.mk S.γ S.U S.H (S.T.erase j) (Function.update S.R j (rename (Sum.map Subtype.val Subtype.val)
      (l.foldr (fun i Q => pderiv (Sum.inr i) Q) H))), c, ⟨?_, ?_, ?_⟩, ⟨h_extra_17.1, ?_⟩, fun j' => ⟨j', rfl⟩,
    Finset.card_erase_lt_of_mem j.2⟩
  · exact hS.1.trans (hG.le wronskian_valuation_bounds_2 (by norm_num))
  · exact fun i => property_monotone_in_b (hS.2.1 i) (hG.le wronskian_valuation_bounds_2 (by norm_num))
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      have hd := divisibility_preserved_under_repeated_partial_derivatives h_second_component_11 (l.map Sum.inr)
      rw [List.foldr_map, List.length_map] at hd
      refine property_monotone_in_b (rename_injective_height_transfer_and_size_bounds hd ?_) (count_with_offset hG hl' wronskian_valuation_bounds_2 (by norm_num))
      exact Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
    · simp only [Function.update_of_ne hi]
      exact property_monotone_in_b (hS.2.2 i) (hG.le wronskian_valuation_bounds_2 (by norm_num))
  · have h_sum_elim_eq : (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (Function.update S.R j
        (rename (Sum.map Subtype.val Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) H)) i) :
          MvPolynomial σ F)) = Function.update (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) j
            (rename Subtype.val (l.foldr (fun i P => pderiv i P) μ)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        rw [aeval_rename_sumElim_eq, aeval_commutes_with_iterated_partial_derivatives]
      · simp only [Function.update_of_ne hi]
    exact h_sum_elim_eq ▸ hE

private theorem reduce_algebraic_set (h_k_g_snd : main_sieve_estimate) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [Field F] [CharZero F] {S : galois_descent_data_galois_descent_heights σ} {c : S.γ → F} {t : σ → F} (hS : S.size_bound_class g) (h_extra_17 : S.tale_point_data c t)
    (H : MvPolynomial (S.U ⊕ S.T) ℤ) (h_alg_indep_apply : H ≠ 0) (h_second_component_11 : main_estimates_and_descent g H)
    (hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H = 0) :
    ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.size_bound_class (G' g) ∧ S'.tale_point_data c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      S'.T = S.T ∧ S'.U.card < S.U.card := by
  classical
  have h_e_eq_zero : sumAlgEquiv ℤ S.T S.U (rename Sum.swap H) ≠ 0 := by
    have h1 := (rename_injective (R := ℤ) _ Sum.swap_leftInverse.injective).ne h_alg_indep_apply
    rw [map_zero] at h1
    exact fun h => h1 ((sumAlgEquiv ℤ S.T S.U).injective (h.trans (map_zero _).symm))
  obtain ⟨α, hα⟩ := ne_zero_iff.mp h_e_eq_zero
  set h := (sumAlgEquiv ℤ S.T S.U (rename Sum.swap H)).coeff α with h_ih_result_4
  have h_bounded_poly : choice_admissibility 2 g h :=
    divisibility_preserved_under_coefficients (rename_injective_height_transfer_and_size_bounds h_second_component_11 Sum.swap_leftInverse.injective) α
  have complex_sign_to_zmod2 : aeval (fun u : S.U => c u) h = 0 := by
    have := congrArg (fun p => p.coeff α) (map_sumAlgEquiv_equals_aeval (fun u : S.U => c u) H)
    rw [coeff_map, hμ] at this
    simpa using this
  obtain ⟨l, j, hl, hE⟩ := h_k_g_snd S.γ ℤ F S.U S.H c h h_extra_17.1
    (fun h0 => hα ((map_injective _ (RingHom.injective_int (algebraMap ℤ F))) (h0.trans (map_zero _).symm)))
    complex_sign_to_zmod2
  have wronskian_valuation_bounds_2 : g ≤ G^[1] g := hG.1.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g
  refine ⟨galois_descent_data_galois_descent_heights.mk S.γ (S.U.erase j) (Function.update S.H j (rename Subtype.val (l.foldr (fun i P => pderiv i P) h)))
    S.T S.R, c, ⟨?_, ?_, ?_⟩, ⟨hE, h_extra_17.2⟩, fun j' => ⟨j', rfl⟩, rfl, Finset.card_erase_lt_of_mem j.2⟩
  · exact hS.1.trans (hG.le wronskian_valuation_bounds_2 (by norm_num))
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      exact property_monotone_in_b (rename_injective_height_transfer_and_size_bounds (divisibility_preserved_under_repeated_partial_derivatives h_bounded_poly l) Subtype.val_injective)
        (count_with_offset hG (hl.trans h_bounded_poly.1) wronskian_valuation_bounds_2 (by norm_num))
    · simp only [Function.update_of_ne hi]
      exact property_monotone_in_b (hS.2.1 i) (hG.le wronskian_valuation_bounds_2 (by norm_num))
  · exact fun i => property_monotone_in_b (hS.2.2 i) (hG.le wronskian_valuation_bounds_2 (by norm_num))

private theorem disj_sum_preserves_independence {γ E F : Type} [Fintype γ] [Fintype E] [Field F] {U : Finset γ}
    {H : γ → MvPolynomial γ ℤ} {c : γ → F} (h : jacobian_nondegeneracy_algebraic_independence_bounding U H c) (d : E → F) :
    jacobian_nondegeneracy_algebraic_independence_bounding (U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (H j)) 0) (Sum.elim c d) := by
  classical
  refine ⟨fun i hi => ?_, fun v boolean_component_weight hrel => ?_⟩
  · rcases i with j | e
    · simp only [Finset.inl_mem_disjSum] at hi
      simpa [aeval_rename] using h.1 j hi
    · simp at hi
  · have hw : (fun j => v (Sum.inl j)) = 0 := h.2 _ (fun l hl => boolean_component_weight _ (by simpa using hl)) fun j hj => by
      have := hrel (Sum.inl j) (by simpa using hj)
      rw [Fintype.sum_sum_type] at this
      simpa [pderiv_rename Sum.inl_injective, aeval_rename, boolean_component_weight] using this
    funext l
    rcases l with j | e
    · exact congrFun hw j
    · exact boolean_component_weight _ (by simp)

private theorem reduce_with_height_bound (h_k_g_snd : main_sieve_estimate) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [DecidableEq σ] [Field F] [NumberField F] {S : galois_descent_data_galois_descent_heights σ} {c : S.γ → F} {t : σ → F} (hσ : Fintype.card σ ≤ g)
    (hS : S.size_bound_class g) (h_extra_17 : S.tale_point_data c t) (r : ℝ) (P : MvPolynomial S.T F) (hP0 : P ≠ 0) (h_divides : P.totalDegree ≤ g)
    (h_nonvanishing_5 : ∀ α, ht (P.coeff α) ≤ r) (h_bound_34 : eval (fun i : S.T => t i) P = 0) :
    ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.size_bound_class (G' g) ∧ S'.tale_point_data c' t ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧
      S'.T.card < S.T.card := by
  classical
  let E := S.T → Fin (g + 1)
  let dec : E → S.T →₀ ℕ := fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)
  let code : (S.T →₀ ℕ) → E := fun m i => ⟨min (m i) g, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hdc : ∀ m ∈ P.support, dec (code m) = m := fun m hm => by
    ext i
    simp only [dec, code, Finsupp.coe_equivFunOnFinite_symm]
    exact min_eq_left ((finsupp_apply_le_sum m i).trans ((le_totalDegree hm).trans h_divides))
  let d : E → F := fun e => P.coeff (dec e)
  let tree_truncation_data : MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ :=
    ∑ m ∈ P.support, X (Sum.inl (Sum.inr (code m))) * rename Sum.inr (monomial m 1)
  have valuation_eq : aeval (Sum.elim (fun a => C (Sum.elim c d a)) X : (S.γ ⊕ E) ⊕ S.T → MvPolynomial S.T F) tree_truncation_data = P := by
    conv_rhs => rw [P.as_sum]
    simp only [tree_truncation_data, map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [d, hdc m hm]
    simp [monomial_eq]
  have card_le_iterate : Fintype.card E ≤ G^[2] g := by
    have h1 : Fintype.card E = (g + 1) ^ S.T.card := by simp [E]
    rw [h1]
    refine (Nat.pow_le_pow_right (Nat.succ_pos g) ((Finset.card_le_univ _).trans hσ)).trans ?_
    exact hG.1.two_pow_q_le_C (hG.1.iterate_g_sum_bound 1 g) (hG.1.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g)
  have hb₀ : Fintype.card E + (g + 1) ≤ G^[3] g :=
    hG.1.c_plus_8_le_C card_le_iterate (hG.1.up (hG.1.iterate_g_sum_bound 1 g) (by norm_num))
  have choice_admissible : choice_admissibility 2 (Fintype.card E + (g + 1)) tree_truncation_data := by
    constructor
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
      refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_rename_le (Sum.inr : S.T → (S.γ ⊕ E) ⊕ S.T) (monomial m (1 : ℤ))).trans
        ((bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.monomial_totalDegree_le_finsum m 1).trans ((le_totalDegree hm).trans h_divides))
      rw [totalDegree_X]
      omega
    · refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
      have log_height_bound_2 : ∀ m : S.T →₀ ℕ, mv_polynomial_coefficient_sum_abs (X (Sum.inl (Sum.inr (code m))) * rename Sum.inr (monomial m 1) :
          MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ) ≤ 1 := fun m => by
        refine (mv_polynomial_l1_norm_mul_le _ _).trans ?_
        rw [rename_monomial, mv_polynomial_l1_norm_monomial]
        have : mv_polynomial_coefficient_sum_abs (X (Sum.inl (Sum.inr (code m))) : MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ) = 1 :=
          mv_polynomial_l1_norm_monomial _ 1
        rw [this]; rfl
      refine (Finset.sum_le_sum fun m _ => log_height_bound_2 m).trans ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : P.support.card ≤ Fintype.card E := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card_of_injOn code (fun m _ => Finset.mem_univ _)
          fun m hm m' hm' h => by rw [← hdc m hm, ← hdc m' hm']; exact congrArg dec h
      exact hcard.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  obtain ⟨l, j, hl, hE⟩ := h_k_g_snd σ F F S.T (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) t P h_extra_17.2
    (by rw [Algebra.algebraMap_self, map_id]; exact hP0) (by rw [← coe_aeval_eq_eval] at h_bound_34; exact h_bound_34)
  have wronskian_valuation_bounds_2 : g ≤ G^[1] g := hG.1.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g
  refine ⟨galois_descent_data_galois_descent_heights.mk (S.γ ⊕ E) (S.U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (S.H j)) 0) (S.T.erase j)
    (Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
      (rename (Sum.map id Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) tree_truncation_data))), Sum.elim c d,
    ⟨?_, ?_, ?_⟩, ⟨disj_sum_preserves_independence h_extra_17.1 d, ?_⟩, ?_, Finset.card_erase_lt_of_mem j.2⟩
  · rw [Fintype.card_sum]
    exact hG.le (hG.1.c_plus_8_le_C (hS.1.trans (hG.1.iterate_growth_lower_bound_field_lifting_and_implicit_function 2 g)) card_le_iterate) (by norm_num)
  · intro i
    rcases i with i | e
    · exact property_monotone_in_b (rename_injective_height_transfer_and_size_bounds (hS.2.1 i) Sum.inl_injective) (hG.le wronskian_valuation_bounds_2 (by norm_num))
    · simp [main_estimates_and_descent]
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      have hd := divisibility_preserved_under_repeated_partial_derivatives choice_admissible (l.map Sum.inr)
      rw [List.foldr_map, List.length_map] at hd
      refine property_monotone_in_b (rename_injective_height_transfer_and_size_bounds hd (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩))
        (count_with_offset hG (hl.trans (h_divides.trans (by omega))) hb₀ (by norm_num))
    · simp only [Function.update_of_ne hi]
      exact property_monotone_in_b (rename_injective_height_transfer_and_size_bounds (hS.2.2 i) (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩))
        (hG.le wronskian_valuation_bounds_2 (by norm_num))
  · have h_sum_elim_eq : (fun i => (aeval (Sum.elim (fun j => C (Sum.elim c d j)) X) (Function.update
        (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
          (rename (Sum.map id Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) tree_truncation_data)) i) : MvPolynomial σ F)) =
        Function.update (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) j
          (rename Subtype.val (l.foldr (fun i P => pderiv i P) P)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        rw [aeval_rename_sumElim_eq]
        simp only [id_eq]
        rw [aeval_commutes_with_iterated_partial_derivatives, valuation_eq]
      · simp only [Function.update_of_ne hi]
        rw [aeval_rename_sumElim_eq]
        simp
    exact h_sum_elim_eq ▸ hE
  · intro j'
    rcases j' with a | e
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr (h_nonvanishing_5 _)

theorem main_result_54 : prop_as_pderiv_to_main_implication := by
  intro h_k_g_snd G G' hG g σ F _ _ _ S c t hσ hS h_extra_17
  classical
  refine ⟨fun ⟨H, h_alg_indep_apply, h_second_component_11, h_def_eq⟩ => ?_, fun r ⟨P, hP0, h_divides, h_nonvanishing_5, h_bound_34⟩ => reduce_with_height_bound h_k_g_snd hG hσ hS h_extra_17 r P hP0 h_divides h_nonvanishing_5 h_bound_34⟩
  by_cases hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H = 0
  · obtain ⟨S', c', h1, h2, h3, h4, h5⟩ := reduce_algebraic_set h_k_g_snd hG hS h_extra_17 H h_alg_indep_apply h_second_component_11 hμ
    exact ⟨S', c', h1, h2, h3, Or.inr ⟨h4, h5⟩⟩
  · obtain ⟨S', c', h1, h2, h3, h4⟩ := reduce_transcendental_set h_k_g_snd hG hS h_extra_17 H h_second_component_11 h_def_eq hμ
    exact ⟨S', c', h1, h2, h3, Or.inl h4⟩

end bounded_height_framework.V.algebraic_independence_bounding.dual_extension_main_theorem

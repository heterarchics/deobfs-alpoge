module
public import Proofs.height_bound_descent
public import Proofs.fast_growing_iterate_bounds
public import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
open diophantine_approximation_height_bounds NumberField MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility multivariate_polynomial_height_axioms_hold mv_polynomial_coefficient_sum_abs mv_polynomial_l1_norm_finset_sum_le mv_polynomial_l1_norm_mul_le mv_polynomial_l1_norm_monomial finsupp_apply_le_sum)
open Fintype (card)

private theorem degree_bound_monotone_height_bound_system {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : choice_admissibility 2 a P) (hab : a ≤ b) :
    choice_admissibility 2 b P :=
  (multivariate_polynomial_height_axioms_hold σ 2 a b P 0 le_rfl).1 h hab

private theorem divisibility_preserved_under_repeated_partial_derivatives {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : choice_admissibility 2 b P) (l : List σ) :
    choice_admissibility 2 (2 ^ l.length * b) (l.foldr (fun i Q => pderiv i Q) P) := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    have := (multivariate_polynomial_height_axioms_hold σ 2 0 (2 ^ l.length * b) _ 0 le_rfl).2.2.2.2.1 i ih
    simpa [List.foldr, pow_succ, mul_assoc, mul_comm, mul_left_comm] using this

private theorem divisibility_preserved_under_rename {σ τ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : choice_admissibility 2 b P) {f : σ → τ}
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
  have h1 : 2 ^ k ≤ G^[i + 1] g := (Nat.pow_le_pow_right (by norm_num) hk).trans (hG.1.two_pow_le_next_iterate hb)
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

private theorem aeval_rename_commute_height_bound_descent_and_lift {α α' β β' F : Type} [CommRing F] (c : α' → F) (f : α → α') (g : β → β')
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

private theorem aeval_degree_bound_linear_map_algebra {α β F : Type} [CommRing F] (f : α → MvPolynomial β F)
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

private theorem solution_disjSum_preservation {γ E F : Type} [Fintype γ] [Fintype E] [Field F] {U : Finset γ}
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


private def equiv_complement_injective {A V : Type} (f : A → V) (hf : Function.Injective f) : V ≃ {v // v ∉ Set.range f} ⊕ A :=
  haveI := Classical.decPred (· ∈ Set.range f)
  (Equiv.sumCompl (· ∈ Set.range f)).symm.trans ((Equiv.sumComm _ _).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective f hf).symm))

private theorem equiv_complement_injective_maps_to_inr {A V : Type} (f : A → V) (hf : Function.Injective f) (k : A) :
    equiv_complement_injective f hf (f k) = Sum.inr k := by
  simp [equiv_complement_injective, Equiv.sumCompl]

private theorem sumAlgEquiv_eval_commute {A B R F : Type} [CommRing R] [CommRing F] [Algebra R F] (x : A → F)
    (y : B → F) (P : MvPolynomial (B ⊕ A) R) :
    eval y (map (aeval x : MvPolynomial A R →ₐ[R] F).toRingHom (sumAlgEquiv R B A P)) = aeval (Sum.elim y x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X]; rcases v with b | a <;> simp

private theorem rename_coeff_eq {V W R : Type} [CommSemiring R] (e : V ≃ W) (P : MvPolynomial V R)
    (m : W →₀ ℕ) : (rename e P).coeff m = P.coeff (m.mapDomain e.symm) := by
  conv_lhs => rw [show m = (m.mapDomain e.symm).mapDomain e by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]]
  exact coeff_rename_mapDomain e e.injective P _

private theorem split_coeff_total_degree_bound {A B R : Type} [CommSemiring R] (P : MvPolynomial (B ⊕ A) R)
    (β : B →₀ ℕ) : ((sumAlgEquiv R B A P).coeff β).totalDegree ≤ P.totalDegree := by
  classical
  have hc : ∀ n, ((sumAlgEquiv R B A P).coeff β).coeff n = P.coeff (β.sumElim n) := fun n =>
    coeff_coeff_sumAlgEquiv_apply_apply_apply R B A P β n
  have total_coeff_degree : ∀ n : A →₀ ℕ, (n.sum fun _ e => e) ≤ (β.sumElim n).sum fun _ e => e := fun n => by
    rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_left _ _
  refine Finset.sup_le fun n hn => (total_coeff_degree n).trans (le_totalDegree ?_)
  rw [MvPolynomial.mem_support_iff, ← hc]
  exact MvPolynomial.mem_support_iff.mp hn

private theorem rename_sumAlgEquiv_coeff_degree_and_coeff_bound {A V R : Type} [CommSemiring R] (f : A → V) (hf : Function.Injective f)
    (P : MvPolynomial V R) (β : {v // v ∉ Set.range f} →₀ ℕ) :
    ((sumAlgEquiv R _ A (rename (equiv_complement_injective f hf) P)).coeff β).totalDegree ≤ P.totalDegree ∧
      ∀ n, ∃ m, ((sumAlgEquiv R _ A (rename (equiv_complement_injective f hf) P)).coeff β).coeff n = P.coeff m :=
  ⟨(split_coeff_total_degree_bound _ β).trans (totalDegree_rename_le _ _), fun n =>
    ⟨(β.sumElim n).mapDomain (equiv_complement_injective f hf).symm,
      (coeff_coeff_sumAlgEquiv_apply_apply_apply R _ A _ β n).trans (rename_coeff_eq _ P _)⟩⟩

private theorem nonvanishing_dichotomy {A V R F : Type} [CommRing R] [Field F] [Infinite F] [Algebra R F] (f : A → V)
    (hf : Function.Injective f) (P : MvPolynomial V R) (hP : P ≠ 0) (x : A → F) :
    (∃ y : V → F, (∀ k, y (f k) = x k) ∧ aeval y P ≠ 0) ∨
      ∃ β, (sumAlgEquiv R _ A (rename (equiv_complement_injective f hf) P)).coeff β ≠ 0 ∧
        aeval x ((sumAlgEquiv R _ A (rename (equiv_complement_injective f hf) P)).coeff β) = 0 := by
  classical
  set P' := sumAlgEquiv R _ A (rename (equiv_complement_injective f hf) P) with hP'
  by_cases h : ∀ β, aeval x (P'.coeff β) = 0
  · right
    have h0 : P' ≠ 0 := by
      intro h0
      apply hP
      have h1 := (sumAlgEquiv R _ A).injective (h0.trans (map_zero _).symm)
      exact rename_injective _ (equiv_complement_injective f hf).injective (h1.trans (map_zero _).symm)
    obtain ⟨β, hβ⟩ := ne_zero_iff.mp h0
    exact ⟨β, hβ, h β⟩
  · left
    push Not at h
    obtain ⟨β, hβ⟩ := h
    have hM : map (aeval x : MvPolynomial A R →ₐ[R] F).toRingHom P' ≠ 0 := fun h0 => hβ (by
      have := congrArg (fun p => p.coeff β) h0
      simpa [coeff_map] using this)
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    refine hM (MvPolynomial.funext fun y => ?_)
    rw [map_zero, hP', sumAlgEquiv_eval_commute, aeval_rename]
    exact cubic_diophantine_bound_for_helper_fn _ fun k => by simp [equiv_complement_injective_maps_to_inr]

private theorem height_nonneg_height_reduction_main_theorem (x : ℚ) : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_aeval_bound_number_field {G G' : ℕ → ℕ} (hG : Lift G G') (hQ : height_bound_from_witness G) {γ : Type} [Fintype γ]
    {U : Finset γ} (c : γ → ℚ) {g : ℕ} (h : MvPolynomial U ℤ) (hh : main_estimates_and_descent g h) :
    ht (aeval (fun u : U => c u) h) ≤ G' g * (1 + ∑ k, ht (c k)) := by
  have h1 : main_estimates_and_descent g (1 : MvPolynomial γ ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have hq := hQ g ℚ γ c _ ⟨rename Subtype.val h, 1, divisibility_preserved_under_rename hh Subtype.val_injective, h1, by simp,
    by simp [aeval_rename]; rfl⟩
  refine hq.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hG.le (i := 1) (by simp) (by norm_num))) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => height_nonneg_height_reduction_main_theorem _)

private theorem main_descent_step_T (h_k_g_snd : partial_derivative_substitution) {G G' : ℕ → ℕ} (hG : Lift G G') (hQ : height_bound_from_witness G) {W : filtration_data_structure_submodule_filtration_floor_decomposition}
    {g : ℕ} {τ : Type} [Fintype τ] {ω : τ → ℚ} {S : galois_descent_data_galois_descent_heights (Fin W.s ⊕ τ)} {c : S.γ → ℚ} (hS : S.size_bound_class g)
    (hA : rational_pair_above_threshold W ω S c) (H : MvPolynomial (S.U ⊕ S.T) ℤ) (h_second_component_9 : main_estimates_and_descent g H)
    (h_def_eq : aeval (S.combined_evaluation_algebraic_independence_bounding c (Sum.elim (W.z.val ∘ W.T) ω)) H = 0)
    (hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T ℚ) H ≠ 0) :
    W.local_approximation g (G' g * (1 + ∑ k, ht (c k))) ∨ ∃ (S' : galois_descent_data_galois_descent_heights (Fin W.s ⊕ τ)) (c' : S'.γ → ℚ), S'.size_bound_class (G' g) ∧
      rational_pair_above_threshold W ω S' c' ∧ (∀ k', ∃ k, c' k' = c k) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨h_extra_17, hX, e, he⟩ := hA
  set μ := aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T ℚ) H with h_mu_def
  have total_coeff_degree : μ.totalDegree ≤ g := (aeval_degree_bound_linear_map_algebra _ (fun i => by
    rcases i with a | b
    · simp
    · simp [totalDegree_X]) H).trans h_second_component_9.1
  rcases nonvanishing_dichotomy (fun i => (⟨.inl i, hX i⟩ : S.T)) (fun i i' h => Sum.inl_injective (congrArg Subtype.val h))
    μ hμ (W.z.val ∘ W.T) with ⟨y, hy, witness_4⟩ | ⟨β, beta_ne_zero, hβ⟩
  · right
    have h_nilpotent_3 : ∀ u : S.T, (u : Fin W.s ⊕ τ) ∈ Finset.univ.image Sum.inl → y u = Sum.elim (W.z.val ∘ W.T) ω u := by
      intro u hu
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hu
      obtain rfl : u = ⟨.inl i, hX i⟩ := Subtype.ext hi.symm
      exact hy i
    obtain ⟨l, j, hj, hl, hE⟩ := h_k_g_snd (Fin W.s ⊕ τ) ℚ ℚ S.T (Finset.univ.image Sum.inl)
      (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) (Sum.elim (W.z.val ∘ W.T) ω) μ h_extra_17.2
      ⟨y, h_nilpotent_3, witness_4⟩ (by rw [h_mu_def, iterated_aeval_compose]; exact h_def_eq)
    have hl' : l.length ≤ g := hl.trans total_coeff_degree
    have wronskian_valuation_bounds_2 : g ≤ G^[1] g := hG.1.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g
    refine ⟨galois_descent_data_galois_descent_heights.mk S.γ S.U S.H (S.T.erase j) (Function.update S.R j (rename (Sum.map Subtype.val Subtype.val)
        (l.foldr (fun i Q => pderiv (Sum.inr i) Q) H))), c, ⟨?_, ?_, ?_⟩, ⟨⟨h_extra_17.1, ?_⟩, fun i => ?_, e, he⟩,
      fun j' => ⟨j', rfl⟩, Finset.card_erase_lt_of_mem j.2⟩
    · exact hS.1.trans (hG.le wronskian_valuation_bounds_2 (by norm_num))
    · exact fun i => degree_bound_monotone_height_bound_system (hS.2.1 i) (hG.le wronskian_valuation_bounds_2 (by norm_num))
    · intro i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        have hd := divisibility_preserved_under_repeated_partial_derivatives h_second_component_9 (l.map Sum.inr)
        rw [List.foldr_map, List.length_map] at hd
        refine degree_bound_monotone_height_bound_system (divisibility_preserved_under_rename hd ?_) (count_with_offset hG hl' wronskian_valuation_bounds_2 (by norm_num))
        exact Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
      · simp only [Function.update_of_ne hi]
        exact degree_bound_monotone_height_bound_system (hS.2.2 i) (hG.le wronskian_valuation_bounds_2 (by norm_num))
    · have h_sum_elim_eq : (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (Function.update S.R j
          (rename (Sum.map Subtype.val Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) H)) i) :
            MvPolynomial (Fin W.s ⊕ τ) ℚ)) = Function.update (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) j
              (rename Subtype.val (l.foldr (fun i P => pderiv i P) μ)) := by
        funext i
        by_cases hi : i = j
        · subst hi
          simp only [Function.update_self]
          rw [aeval_rename_commute_height_bound_descent_and_lift, aeval_commutes_with_iterated_partial_derivatives]
        · simp only [Function.update_of_ne hi]
      exact h_sum_elim_eq ▸ hE
    · refine Finset.mem_erase.mpr ⟨fun h => hj ?_, hX i⟩
      rw [← h]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · left
    right
    obtain ⟨hd, hc⟩ := rename_sumAlgEquiv_coeff_degree_and_coeff_bound _ (fun i i' h => Sum.inl_injective (congrArg Subtype.val h)) μ β
    refine ⟨_, beta_ne_zero, hd.trans total_coeff_degree, fun α => ?_, by rw [← coe_aeval_eq_eval]; exact hβ⟩
    obtain ⟨m, hm⟩ := hc α
    rw [hm, h_mu_def, ← map_sumAlgEquiv_equals_aeval, coeff_map]
    exact height_aeval_bound_number_field hG hQ c _ (divisibility_preserved_under_coefficients (divisibility_preserved_under_rename h_second_component_9 Sum.swap_leftInverse.injective) m)

private theorem main_descent_step_U (h_k_g_snd : partial_derivative_substitution) {G G' : ℕ → ℕ} (hG : Lift G G') {W : filtration_data_structure_submodule_filtration_floor_decomposition} {g : ℕ} {τ : Type}
    [Fintype τ] {ω : τ → ℚ} {S : galois_descent_data_galois_descent_heights (Fin W.s ⊕ τ)} {c : S.γ → ℚ} (hS : S.size_bound_class g) (hA : rational_pair_above_threshold W ω S c)
    (H : MvPolynomial (S.U ⊕ S.T) ℤ) (h_alg_indep_apply : H ≠ 0) (h_second_component_9 : main_estimates_and_descent g H)
    (hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T ℚ) H = 0) :
    W.local_approximation g (G' g * (1 + ∑ k, ht (c k))) ∨ ∃ (S' : galois_descent_data_galois_descent_heights (Fin W.s ⊕ τ)) (c' : S'.γ → ℚ), S'.size_bound_class (G' g) ∧
      rational_pair_above_threshold W ω S' c' ∧ (∀ k', ∃ k, c' k' = c k) ∧ S'.T = S.T ∧ S'.U.card < S.U.card := by
  classical
  obtain ⟨h_extra_17, hX, e, he⟩ := hA
  have h_e_eq_zero : sumAlgEquiv ℤ S.T S.U (rename Sum.swap H) ≠ 0 := by
    have h1 := (rename_injective (R := ℤ) _ Sum.swap_leftInverse.injective).ne h_alg_indep_apply
    rw [map_zero] at h1
    exact fun h => h1 ((sumAlgEquiv ℤ S.T S.U).injective (h.trans (map_zero _).symm))
  obtain ⟨α, hα⟩ := ne_zero_iff.mp h_e_eq_zero
  set h := (sumAlgEquiv ℤ S.T S.U (rename Sum.swap H)).coeff α with h_ih_result_3
  have h_bounded_poly_2 : choice_admissibility 2 g h :=
    divisibility_preserved_under_coefficients (divisibility_preserved_under_rename h_second_component_9 Sum.swap_leftInverse.injective) α
  have complex_sign_to_zmod2 : aeval (fun u : S.U => c u) h = 0 := by
    have := congrArg (fun p => p.coeff α) (map_sumAlgEquiv_equals_aeval (fun u : S.U => c u) H)
    rw [coeff_map, hμ] at this
    simpa using this
  have hinj : Function.Injective fun k => (⟨e k, (he k).1⟩ : S.U) := fun k k' h =>
    e.injective (congrArg Subtype.val h)
  rcases nonvanishing_dichotomy _ hinj h hα fun k => W.z.val (W.c (W.j k)) with ⟨y, hy, hyh⟩ | ⟨β, beta_ne_zero, hβ⟩
  · right
    have h_nilpotent_3 : ∀ u : S.U, (u : S.γ) ∈ Finset.univ.image e → y u = c u := by
      intro u hu
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hu
      obtain rfl : u = ⟨e k, (he k).1⟩ := Subtype.ext hk.symm
      exact (hy k).trans (he k).2.symm
    obtain ⟨l, j, hj, hl, hE⟩ := h_k_g_snd S.γ ℤ ℚ S.U (Finset.univ.image e) S.H c h h_extra_17.1 ⟨y, h_nilpotent_3, hyh⟩ complex_sign_to_zmod2
    have wronskian_valuation_bounds_2 : g ≤ G^[1] g := hG.1.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g
    refine ⟨galois_descent_data_galois_descent_heights.mk S.γ (S.U.erase j) (Function.update S.H j (rename Subtype.val (l.foldr (fun i P => pderiv i P) h)))
      S.T S.R, c, ⟨?_, ?_, ?_⟩, ⟨⟨hE, h_extra_17.2⟩, hX, e, fun k => ⟨Finset.mem_erase.mpr ⟨fun hk => hj ?_, (he k).1⟩,
        (he k).2⟩⟩, fun j' => ⟨j', rfl⟩, rfl, Finset.card_erase_lt_of_mem j.2⟩
    · exact hS.1.trans (hG.le wronskian_valuation_bounds_2 (by norm_num))
    · intro i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        exact degree_bound_monotone_height_bound_system (divisibility_preserved_under_rename (divisibility_preserved_under_repeated_partial_derivatives h_bounded_poly_2 l) Subtype.val_injective)
          (count_with_offset hG (hl.trans h_bounded_poly_2.1) wronskian_valuation_bounds_2 (by norm_num))
      · simp only [Function.update_of_ne hi]
        exact degree_bound_monotone_height_bound_system (hS.2.1 i) (hG.le wronskian_valuation_bounds_2 (by norm_num))
    · exact fun i => degree_bound_monotone_height_bound_system (hS.2.2 i) (hG.le wronskian_valuation_bounds_2 (by norm_num))
    · rw [← hk]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  · left
    left
    refine ⟨rename Sum.inl _, fun h0 => beta_ne_zero (rename_injective _ Sum.inl_injective (h0.trans (map_zero _).symm)),
      divisibility_preserved_under_rename (divisibility_preserved_under_coefficients (divisibility_preserved_under_rename h_bounded_poly_2 (equiv_complement_injective _ hinj).injective) β) Sum.inl_injective, ?_⟩
    rw [aeval_rename]
    exact hβ

private theorem main_descent_height_bound (h_k_g_snd : partial_derivative_substitution) {G G' : ℕ → ℕ} (hG : Lift G G') {W : filtration_data_structure_submodule_filtration_floor_decomposition} {g : ℕ} {τ : Type}
    [Fintype τ] {ω : τ → ℚ} {S : galois_descent_data_galois_descent_heights (Fin W.s ⊕ τ)} {c : S.γ → ℚ} (hσ : W.s + card τ ≤ g) (hS : S.size_bound_class g)
    (hA : rational_pair_above_threshold W ω S c) (r : ℝ) (P : MvPolynomial S.T ℚ) (hP0 : P ≠ 0) (h_divides : P.totalDegree ≤ g)
    (h_nonvanishing_3 : ∀ α, ht (P.coeff α) ≤ r) (h_bound_32 : eval (fun i : S.T => Sum.elim (W.z.val ∘ W.T) ω i) P = 0) :
    W.local_approximation g r ∨ ∃ (S' : galois_descent_data_galois_descent_heights (Fin W.s ⊕ τ)) (c' : S'.γ → ℚ), S'.size_bound_class (G' g) ∧ rational_pair_above_threshold W ω S' c' ∧
      (∀ k', (∃ k, c' k' = c k) ∨ ht (c' k') ≤ r) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨h_extra_17, hX, e, he⟩ := hA
  rcases nonvanishing_dichotomy (fun i => (⟨.inl i, hX i⟩ : S.T)) (fun i i' h => Sum.inl_injective (congrArg Subtype.val h))
    P hP0 (W.z.val ∘ W.T) with ⟨y, hy, h_y_exists_3⟩ | ⟨β, beta_ne_zero, hβ⟩
  swap
  · left
    right
    obtain ⟨hd, hc⟩ := rename_sumAlgEquiv_coeff_degree_and_coeff_bound _ (fun i i' h => Sum.inl_injective (congrArg Subtype.val h)) P β
    refine ⟨_, beta_ne_zero, hd.trans h_divides, fun α => ?_, by rw [← coe_aeval_eq_eval]; exact hβ⟩
    obtain ⟨m, hm⟩ := hc α
    rw [hm]
    exact h_nonvanishing_3 m
  right
  have h_nilpotent_3 : ∀ u : S.T, (u : Fin W.s ⊕ τ) ∈ Finset.univ.image Sum.inl → y u = Sum.elim (W.z.val ∘ W.T) ω u := by
    intro u hu
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hu
    obtain rfl : u = ⟨.inl i, hX i⟩ := Subtype.ext hi.symm
    exact hy i
  have h_threshold_le_t : S.T.card ≤ g := (Finset.card_le_univ _).trans (by simpa [Fintype.card_sum] using hσ)
  let E := S.T → Fin (g + 1)
  let dec : E → S.T →₀ ℕ := fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)
  let code : (S.T →₀ ℕ) → E := fun m i => ⟨min (m i) g, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hdc : ∀ m ∈ P.support, dec (code m) = m := fun m hm => by
    ext i
    simp only [dec, code, Finsupp.coe_equivFunOnFinite_symm]
    exact min_eq_left ((finsupp_apply_le_sum m i).trans ((le_totalDegree hm).trans h_divides))
  let d : E → ℚ := fun e => P.coeff (dec e)
  let tree_truncation_data : MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ :=
    ∑ m ∈ P.support, X (Sum.inl (Sum.inr (code m))) * rename Sum.inr (monomial m 1)
  have valuation_eq : aeval (Sum.elim (fun a => C (Sum.elim c d a)) X : (S.γ ⊕ E) ⊕ S.T → MvPolynomial S.T ℚ) tree_truncation_data = P := by
    conv_rhs => rw [P.as_sum]
    simp only [tree_truncation_data, map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [d, hdc m hm]
    simp [monomial_eq]
  have card_le_iterate : Fintype.card E ≤ G^[2] g := by
    have h1 : Fintype.card E = (g + 1) ^ S.T.card := by simp [E]
    rw [h1]
    refine (Nat.pow_le_pow_right (Nat.succ_pos g) h_threshold_le_t).trans ?_
    exact hG.1.two_pow_q_le_C (hG.1.sum_le_iterate_bound 1 g) (hG.1.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g)
  have hb₀ : Fintype.card E + (g + 1) ≤ G^[3] g :=
    hG.1.c_plus_8_le_C card_le_iterate (hG.1.up (hG.1.sum_le_iterate_bound 1 g) (by norm_num))
  have choice_admissible : choice_admissibility 2 (Fintype.card E + (g + 1)) tree_truncation_data := by
    constructor
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
      refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_rename_le (Sum.inr : S.T → (S.γ ⊕ E) ⊕ S.T) (monomial m (1 : ℤ))).trans
        ((bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.monomial_totalDegree_le_sum m 1).trans ((le_totalDegree hm).trans h_divides))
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
  obtain ⟨l, j, hj, hl, hE⟩ := h_k_g_snd (Fin W.s ⊕ τ) ℚ ℚ S.T (Finset.univ.image Sum.inl)
    (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) (Sum.elim (W.z.val ∘ W.T) ω) P h_extra_17.2
    ⟨y, h_nilpotent_3, h_y_exists_3⟩ (by rw [← coe_aeval_eq_eval] at h_bound_32; exact h_bound_32)
  have wronskian_valuation_bounds_2 : g ≤ G^[1] g := hG.1.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g
  refine ⟨galois_descent_data_galois_descent_heights.mk (S.γ ⊕ E) (S.U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (S.H j)) 0) (S.T.erase j)
    (Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
      (rename (Sum.map id Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) tree_truncation_data))), Sum.elim c d,
    ⟨?_, ?_, ?_⟩, ⟨⟨solution_disjSum_preservation h_extra_17.1 d, ?_⟩, fun i => ?_, e.trans Function.Embedding.inl,
      fun k => ⟨Finset.inl_mem_disjSum.mpr (he k).1, (he k).2⟩⟩, ?_, Finset.card_erase_lt_of_mem j.2⟩
  · rw [Fintype.card_sum]
    exact hG.le (hG.1.c_plus_8_le_C (hS.1.trans (hG.1.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g)) card_le_iterate) (by norm_num)
  · intro i
    rcases i with i | e
    · exact degree_bound_monotone_height_bound_system (divisibility_preserved_under_rename (hS.2.1 i) Sum.inl_injective) (hG.le wronskian_valuation_bounds_2 (by norm_num))
    · simp [main_estimates_and_descent]
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      have hd := divisibility_preserved_under_repeated_partial_derivatives choice_admissible (l.map Sum.inr)
      rw [List.foldr_map, List.length_map] at hd
      refine degree_bound_monotone_height_bound_system (divisibility_preserved_under_rename hd (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩))
        (count_with_offset hG (hl.trans (h_divides.trans (by omega))) hb₀ (by norm_num))
    · simp only [Function.update_of_ne hi]
      exact degree_bound_monotone_height_bound_system (divisibility_preserved_under_rename (hS.2.2 i) (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩))
        (hG.le wronskian_valuation_bounds_2 (by norm_num))
  · have h_sum_elim_eq : (fun i => (aeval (Sum.elim (fun j => C (Sum.elim c d j)) X) (Function.update
        (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
          (rename (Sum.map id Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) tree_truncation_data)) i) :
            MvPolynomial (Fin W.s ⊕ τ) ℚ)) =
        Function.update (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) j
          (rename Subtype.val (l.foldr (fun i P => pderiv i P) P)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        rw [aeval_rename_commute_height_bound_descent_and_lift]
        simp only [id_eq]
        rw [aeval_commutes_with_iterated_partial_derivatives, valuation_eq]
      · simp only [Function.update_of_ne hi]
        rw [aeval_rename_commute_height_bound_descent_and_lift]
        simp
    exact h_sum_elim_eq ▸ hE
  · refine Finset.mem_erase.mpr ⟨fun h => hj ?_, hX i⟩
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · intro j'
    rcases j' with a | e
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr (h_nonvanishing_3 _)

theorem derivative_implies_descent_height_bound_descent_and_lift_3 : derivative_implies_descent_height_bound_descent_and_lift_2 := by
  intro h_k_g_snd G G' hG hQ W g τ _ ω S c hσ hS hA
  classical
  refine ⟨fun ⟨H, h_alg_indep_apply, h_second_component_9, h_def_eq⟩ => ?_, fun r ⟨P, hP0, h_divides, h_nonvanishing_3, h_bound_32⟩ =>
    main_descent_height_bound h_k_g_snd hG hσ hS hA r P hP0 h_divides h_nonvanishing_3 h_bound_32⟩
  by_cases hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T ℚ) H = 0
  · rcases main_descent_step_U h_k_g_snd hG hS hA H h_alg_indep_apply h_second_component_9 hμ with h | ⟨S', c', h1, h2, h3, h4, h5⟩
    · exact Or.inl h
    · exact Or.inr ⟨S', c', h1, h2, h3, Or.inr ⟨h4, h5⟩⟩
  · rcases main_descent_step_T h_k_g_snd hG hQ hS hA H h_second_component_9 h_def_eq hμ with h | ⟨S', c', h1, h2, h3, h4⟩
    · exact Or.inl h
    · exact Or.inr ⟨S', c', h1, h2, h3, Or.inl h4⟩

end bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain

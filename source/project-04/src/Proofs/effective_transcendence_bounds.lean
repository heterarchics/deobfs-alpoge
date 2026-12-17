import Proofs.empty_module_15
import Proofs.ideal_valuation_degree_bounds
import Proofs.ideal_membership_transfer
set_option autoImplicit false
open MvPolynomial IntermediateField reduction_valuation_roth E291425 bounded_ackermann_dependence_framework
open Fintype (card)
open scoped Classical
noncomputable section

namespace effective_complexity_bounds.K.valuation_and_independence_transfer
variable {K σ κ : Type} [Field K] [Algebra dual_algebraic_closure_Q K] {g : ℕ}
theorem mv_poly_factorization (p q : κ → MvPolynomial σ dual_algebraic_closure_Q) (P : MvPolynomial κ dual_algebraic_closure_Q) : ∃ D Q : MvPolynomial σ dual_algebraic_closure_Q, ∀ (L : Type) [Field L] [Algebra dual_algebraic_closure_Q L]
    (z : σ → L) (w : κ → L), (∀ l, aeval z (q l) ≠ 0 ∧ aeval z (q l) * w l = aeval z (p l)) → aeval z D ≠ 0 ∧ aeval z D * aeval w P = aeval z Q := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨1, MvPolynomial.C c, fun L _ _ z w _ => by simp⟩
  | add P P' a b =>
    obtain ⟨⟨D, Q, a⟩, D', Q', b⟩ := And.intro a b
    refine ⟨D * D', D' * Q + D * Q', fun L _ _ z w h => ?_⟩
    simp only [map_mul, map_add]
    exact ⟨mul_ne_zero (a L z w h).1 (b L z w h).1, by rw [← (a L z w h).2, ← (b L z w h).2]; ring⟩
  | mul_X P l a =>
    obtain ⟨D, Q, a⟩ := a
    refine ⟨D * q l, Q * p l, fun L _ _ z w h => ?_⟩
    simp only [map_mul, aeval_X]
    exact ⟨mul_ne_zero (a L z w h).1 (h l).1, by rw [← (a L z w h).2, ← (h l).2]; ring⟩
variable [Fintype σ]
theorem pair_satisfies (binomial_poly_def : ranking_property) (c : card σ + 2 ≤ g) {P Q : MvPolynomial σ dual_algebraic_closure_Q} (p : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) (q : monomial_product_eval_multilinear_expansion_and_weighted_bounds g Q) :
    monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) (P + Q) ∧ monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) (P * Q) := by
  have := (binomial_poly_def dual_algebraic_closure_Q σ (Fin 2) g (by rwa [Fintype.card_fin])).2.1 ![P, Q] (Fin.forall_fin_two.2 ⟨p, q⟩)
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at this
  exact this
theorem minimal_fg_submodule_with_property (cmp : property_closed_under_supremum) (c : card σ ≤ g) (val_polynomial_sup : ∀ p : Ideal (MvPolynomial σ dual_algebraic_closure_Q), p.IsPrime → ∃ z : σ → K, witt_ideal dual_algebraic_closure_Q z = p)
    {S : Set (σ → K)} (d : set_closed_under_vanishing_equivalence g S) {z : σ → K} (m : z ∈ S) (h : ∀ z' ∈ S, witt_ideal dual_algebraic_closure_Q z' ≤ witt_ideal dual_algebraic_closure_Q z → witt_ideal dual_algebraic_closure_Q z ≤ witt_ideal dual_algebraic_closure_Q z') :
    ideal_generated_by_bounded_degree_elements_effective_complexity_bounds (U 20 g) (witt_ideal dual_algebraic_closure_Q z) := by
  obtain ⟨p, a, b, l, e⟩ := cmp K σ Empty g (by simpa using c) S z d m
  obtain ⟨z', rfl⟩ := val_polynomial_sup p a
  rw [← le_antisymm l (h z' (e z' (independent_over_k.self z')) l)]
  exact b
theorem all (binomial_poly_def : ranking_property) (c : card σ ≤ g) (N : Submonoid (MvPolynomial σ dual_algebraic_closure_Q)) : ∃ P ∈ N, monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 2 g) P ∧ ∀ Q ∈ N, Q ≠ 0 → monomial_product_eval_multilinear_expansion_and_weighted_bounds g Q → Q ∣ P := by
  obtain ⟨F, a, b, d, e⟩ := encard_cover_bound (g := g) (binomial_poly_def dual_algebraic_closure_Q σ Empty g (by simpa using c)).2.2.2.1
    (fun i l => constant_polynomial_valuation (Nat.zero_lt_of_lt l) (Int.cast_natCast (R := dual_algebraic_closure_Q) i ▸ int_natAbs_lt_implies_valuation (q := i) l)) N
  exact ⟨_, d, ((binomial_poly_def dual_algebraic_closure_Q σ F (U 1 g) (by rw [Fintype.card_coe]; omega)).2.1 Subtype.val fun l =>
    monomial_product_eval_multilinear_expansion_and_weighted_bounds.mono (b l.1 l.2) (U_lower_bound 1 g)).2.mono (lie_ideal_dimension_bounds (b := 1) le_rfl), e⟩
variable [Fintype κ]
theorem proj (arbitrary_element_extension : effective_transfer_property) [i : IsAlgClosed K] (c : card κ + card σ ≤ g) (R : (κ → K) → (σ → K) → Prop)
    (h : ∀ w z w' z', cost_structure g (Sum.elim w z) (Sum.elim w' z') → R w z → R w' z') : set_closed_under_vanishing_equivalence (U 9 g) {w | ∃ z, R w z} :=
  fun w w' s ⟨z, r⟩ => ((arbitrary_element_extension K κ σ g c i).1 K w w' z s).imp fun z' e => h w z w' z' e r
theorem mapped_sub (cmp : property_closed_under_supremum) (arbitrary_element_extension : effective_transfer_property) (sigma_tendsto_at_top : height_reduction_statement) (binomial_poly_def : ranking_property) (c : card σ + card κ ≤ g) (a : σ → K) (b : κ → K) (h : bounded_degree_ideal_with_card_condition g a)
    (q : ∀ l, exists_bounded_degree_ratio_representation g a (b l)) : bounded_degree_ideal_with_card_condition (U 35 g) b := by
  obtain ⟨L, _, _, _, _, _, -, val_polynomial_sup⟩ := sigma_tendsto_at_top dual_algebraic_closure_Q K
  choose p q p1 q_bracket_bound n e using q
  let j := IsScalarTower.toAlgHom dual_algebraic_closure_Q K L
  have ev : ∀ {τ : Type} (z : τ → K) (P : MvPolynomial τ dual_algebraic_closure_Q), aeval (j ∘ z) P = j (aeval z P) := fun z P => (comp_aeval_apply z j P).symm
  have nat_log_eval : ∀ {τ : Type} (z : τ → K), witt_ideal dual_algebraic_closure_Q (j ∘ z) = witt_ideal dual_algebraic_closure_Q z := fun z => Ideal.ext fun P =>
    show aeval (j ∘ z) P = 0 ↔ aeval z P = 0 by rw [ev, map_eq_zero]
  have g1 : g + 65536 ≤ U 1 g := U_succ_lower_bound 0 g
  have eta2_over_eta3_cubed := U_lower_bound 3 g
  have ideal_subset_vanishing_set := proj (K := L) (κ := κ) (σ := σ) (g := U 3 g) arbitrary_element_extension (by omega) (fun w z => witt_ideal dual_algebraic_closure_Q a ≤ witt_ideal dual_algebraic_closure_Q z ∧
      ∀ l, aeval z (q l) ≠ 0 ∧ aeval z (q l) * w l = aeval z (p l)) fun w z w' z' s r => by
    have t : ∀ P : MvPolynomial σ dual_algebraic_closure_Q, monomial_product_eval_multilinear_expansion_and_weighted_bounds g P → monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) (rename Sum.inr P : MvPolynomial (κ ⊕ σ) dual_algebraic_closure_Q) := fun P u =>
      (u.mono (U_lower_bound 1 g)).multi_poly_index_map (by omega) Sum.inr_injective
    have u : ∀ P : MvPolynomial σ dual_algebraic_closure_Q, monomial_product_eval_multilinear_expansion_and_weighted_bounds g P → (aeval z P = 0 ↔ aeval z' P = 0) := fun P v => by
      simpa only [aeval_rename, Sum.elim_comp_inr] using s _ ((t P v).mono (U_monotone (by omega) le_rfl))
    refine ⟨h.2.le fun P m v => (u P v).1 (r.1 m), fun l => ⟨mt (u _ (q_bracket_bound l)).2 (r.2 l).1, ?_⟩⟩
    have cc : card (κ ⊕ σ) + 2 ≤ U 1 g := by rw [Fintype.card_sum]; omega
    have := s _ ((pair_satisfies binomial_poly_def (cc.trans (U_lower_bound 1 _)) (pair_satisfies binomial_poly_def cc (t _ (q_bracket_bound l)) (mvpoly_variable_in_norm_set (by omega) (.inl l))).2
      (pair_satisfies binomial_poly_def cc (constant_polynomial_valuation (by omega) (int_natAbs_lt_implies_valuation (q := -1) (by omega))) (t _ (p1 l))).2).1.mono (lie_ideal_dimension_bounds (b := 2) (lie_ideal_dimension_bounds (b := 1) le_rfl)))
    simp only [map_add, map_mul, aeval_rename, Sum.elim_comp_inr, aeval_X, Sum.elim_inl, Int.cast_neg, Int.cast_one, map_neg, map_one,
      neg_one_mul, add_neg_eq_zero] at this
    exact this.1 (r.2 l).2
  have hR : ∀ l, aeval (j ∘ a) (q l) ≠ 0 ∧ aeval (j ∘ a) (q l) * (j ∘ b) l = aeval (j ∘ a) (p l) := fun l => by
    rw [ev, ev]
    exact ⟨(map_ne_zero j).2 (n l), (map_mul j _ _).symm.trans (congrArg j (e l))⟩
  refine ⟨(le_add_self.trans c).trans (U_lower_bound _ _), ?_⟩
  rw [← nat_log_eval b]
  refine (minimal_fg_submodule_with_property cmp (((le_add_self.trans c).trans eta2_over_eta3_cubed).trans (U_lower_bound 9 _)) (val_polynomial_sup κ).1 ideal_subset_vanishing_set (z := j ∘ b) ⟨j ∘ a, (nat_log_eval a).ge, hR⟩
    fun w r _ P m => ?_).mono (lie_ideal_dimension_bounds (b := 12) (lie_ideal_dimension_bounds (b := 3) le_rfl))
  obtain ⟨z, r1, r2⟩ := r
  obtain ⟨D, Q, y⟩ := mv_poly_factorization p q P
  have m' : aeval b P = 0 := (nat_log_eval b).le m
  have v : Q ∈ witt_ideal dual_algebraic_closure_Q a := (y K a b fun l => ⟨n l, e l⟩).2.symm.trans (by rw [m', mul_zero])
  exact (mul_eq_zero.1 ((y L z w r2).2.trans (r1 v))).resolve_left (y L z w r2).1
theorem alg_closed_preservation (vanishing_ideal : effective_vanishing_ideal) (arbitrary_element_extension : effective_transfer_property) (sigma_tendsto_at_top : height_reduction_statement) (binomial_poly_def : ranking_property) (c : card σ + card κ ≤ g) (a : σ → K) (f : κ → σ) (h : ideal_generated_by_total_degree_bounded_elements g (witt_ideal dual_algebraic_closure_Q a)) :
    ideal_generated_by_total_degree_bounded_elements (U 20 g) (witt_ideal dual_algebraic_closure_Q (a ∘ f)) := by
  obtain ⟨L, _, _, cl, _, _, un, -⟩ := sigma_tendsto_at_top dual_algebraic_closure_Q K
  obtain ⟨e, he⟩ := sign_type_from_embedding (K := L) (T := {P ∈ witt_ideal dual_algebraic_closure_Q a | P.totalDegree ≤ g}) fun _ u => u.2
  have h' : witt_ideal dual_algebraic_closure_Q a = Ideal.span {P ∈ witt_ideal dual_algebraic_closure_Q a | P.totalDegree ≤ g} := h
  rw [← h'] at he
  have cs : card σ ≤ g := le_self_add.trans c
  obtain ⟨N, n, b⟩ : ∃ N, card (σ → Fin (g + 1)) ≤ N ∧ N * N + N + ((g + 1) * (g + 1) + (g + 1)) ≤ U 1 g := by
    have a0 : ∀ j, hilbert_function_degree_bounds.Le j (hilbert_function_degree_bounds.T 0 (U 0 g)) g := fun _ => hilbert_function_degree_bounds.Le.le_of_le_R ((U_lower_bound 0 g).trans (hilbert_function_degree_bounds.shifted_iterate_le_self 0 _))
    have a1 : hilbert_function_degree_bounds.Le 1 (hilbert_function_degree_bounds.T 0 (U 0 g)) (g + 1) := (a0 0).add (hilbert_function_degree_bounds.Le.le_of_le_x (by omega))
    have a3 : hilbert_function_degree_bounds.Le 3 (hilbert_function_degree_bounds.T 0 (U 0 g)) ((g + 1) ^ g) := a1.pow (a0 1)
    exact ⟨(g + 1) ^ g, by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_right g.succ_pos cs,
      bounded_le_U_succ 0 6 (((a3.mul a3).add (a3.mono (by omega))).add (((a1.mul a1).add (a1.mono (by omega))).mono (by omega)))⟩
  have nn := Nat.mul_le_mul n n
  have sq : card σ * g + 1 ≤ (g + 1) * (g + 1) := by nlinarith [Nat.mul_le_mul_right g cs]
  have g2 : U 1 g ≤ U 2 g := U_monotone (by omega) le_rfl
  have esymm_small_valuation_identity_gaussian_sum_period_domain := U_lower_bound 9 (U 2 g)
  have cc : card (((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) + card (σ → Fin (g + 1)) + 2 ≤ U 1 g := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]; omega
  have ideal_subset_vanishing_set := proj (K := L) (κ := (σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) (σ := σ) (g := U 2 g) arbitrary_element_extension (by rw [Fintype.card_sum] at cc; omega)
    (fun v z => (∀ i, ∑ m, v (.inl (i, m)) * ∏ s, z s ^ (m s : ℕ) = 0) ∧ ∀ l, v (.inr l) = z (f l)) fun v z v' z' s r => by
    refine ⟨fun i => ?_, fun l => (polynomial_eval_difference_bound (k := dual_algebraic_closure_Q) (Sum.elim v' z') (.inl (.inr l)) (.inr (f l))).1 ((s _ ((pair_satisfies binomial_poly_def (g := U 1 g) (by omega) (mvpoly_variable_in_norm_set (by omega) _)
      (monomial_valuation_bound_effective_complexity_bounds (by omega) (int_natAbs_lt_implies_valuation (q := -1) (by omega)) (by rw [Finsupp.degree_single]; omega))).1.mono (lie_ideal_dimension_bounds (b := 1) le_rfl))).1
        ((polynomial_eval_difference_bound (k := dual_algebraic_closure_Q) (Sum.elim v z) (.inl (.inr l)) (.inr (f l))).2 (r.2 l)))⟩
    have t : ∀ m : σ → Fin (g + 1), monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) (X (.inl (.inl (i, m))) * ∏ s, X (.inr s) ^ (m s : ℕ) :
        MvPolynomial (((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) dual_algebraic_closure_Q) := fun m => by
      obtain ⟨u, y, d⟩ := term (k := dual_algebraic_closure_Q) (Sum.inl (Sum.inl (i, m)) : ((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) Sum.inr m
      rw [y]
      exact monomial_valuation_bound_effective_complexity_bounds (by omega) (one_valuation_bound (by omega)) (by omega)
    have := s _ (((binomial_poly_def dual_algebraic_closure_Q _ (σ → Fin (g + 1)) (U 1 g) (le_self_add.trans cc)).2.1 _ t).1.mono (lie_ideal_dimension_bounds (b := 1) le_rfl))
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr] at this
    exact this.1 (r.1 i)
  have w := (((vanishing_ideal L κ ((σ → Fin (g + 1)) × (σ → Fin (g + 1))) (U 9 (U 2 g)) (by rw [Fintype.card_prod]; omega) cl).1 _
    (fun im => algebraMap dual_algebraic_closure_Q L (e im.1 im.2)) un ideal_subset_vanishing_set).2 _ (Set.mem_insert _ _)).1
  have : (witt_ideal dual_algebraic_closure_Q a).IsPrime := RingHom.ker_isPrime _
  obtain ⟨T, t1, t2⟩ := val_tendsto_inf (witt_ideal dual_algebraic_closure_Q a) f (by exact fun x => exists_congr fun z => and_congr_left' (he z)) w fun _ u => u.2
  exact (ideal_generated_by_total_degree_bounded_elements.of_fintype_sum ((Ideal.ext fun P => show aeval (a ∘ f) P = 0 ↔ aeval a (rename f P) = 0 by rw [aeval_rename]).trans t1) t2).mono
    (lie_ideal_dimension_bounds (b := 11) (lie_ideal_dimension_bounds (b := 2) le_rfl))
end valuation_and_independence_transfer
open valuation_and_independence_transfer
theorem effective_transcendence_bounds_from_cardinality (cmp : property_closed_under_supremum) (vanishing_ideal : effective_vanishing_ideal) (arbitrary_element_extension : effective_transfer_property) (sigma_tendsto_at_top : height_reduction_statement) (binomial_poly_def : ranking_property) : effective_transcendence_bounds := fun K σ κ _ _ _ _ g c => by
  have cs : card σ ≤ g := le_self_add.trans c
  refine ⟨mapped_sub cmp arbitrary_element_extension sigma_tendsto_at_top binomial_poly_def c, fun I h p m => ?_, fun p hp => ⟨?_, ?_⟩, alg_closed_preservation vanishing_ideal arbitrary_element_extension sigma_tendsto_at_top binomial_poly_def c, fun a t h u =>
    ⟨by rw [Fintype.card_option]; omega, ideal_generated_by_bounded_degree_elements_effective_complexity_bounds.of_fintype_sum (s := rename some '' {P ∈ witt_ideal dual_algebraic_closure_Q a | monomial_product_eval_multilinear_expansion_and_weighted_bounds g P})
      ((opt u).trans ((congrArg (Ideal.map (rename some)) h.2).trans (Ideal.map_span _ _)))
      (Set.forall_mem_image.2 fun P v => (v.2.mono g.le_succ).multi_poly_index_map g.succ_pos (Option.some_injective σ))⟩⟩
  · obtain ⟨L, _, _, _, _, _, -, val_polynomial_sup⟩ := sigma_tendsto_at_top dual_algebraic_closure_Q K
    obtain ⟨z, rfl⟩ := (val_polynomial_sup σ).1 p m.1.1
    exact (minimal_fg_submodule_with_property cmp cs (val_polynomial_sup σ).1 h.ideal_subset_vanishing_set m.1.2 fun z' u l => m.2 ⟨RingHom.ker_isPrime _, u⟩ l).mono (U_monotone (by omega) le_rfl)
  · obtain ⟨P, a, b, d⟩ := all binomial_poly_def cs p.primeCompl
    exact ⟨P, a, b, fun Q n => d Q n fun e => n (e ▸ p.zero_mem)⟩
  · obtain ⟨P, a, b, d⟩ := all binomial_poly_def cs
      { carrier := {P | P ∉ p ∧ ∃ e, P.IsHomogeneous e}
        mul_mem' := fun ⟨a, _, b⟩ ⟨c, _, d⟩ => ⟨hp.mul_notMem a c, _, b.mul d⟩
        one_mem' := ⟨(Ideal.ne_top_iff_one p).1 hp.ne_top, 0, isHomogeneous_one _ _⟩ }
    exact ⟨P, a.1, b, a.2, fun Q n u v => d Q ⟨n, v⟩ (fun e => n (e ▸ p.zero_mem)) u⟩
end effective_complexity_bounds.K

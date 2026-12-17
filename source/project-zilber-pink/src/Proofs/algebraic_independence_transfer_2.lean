import Proofs.height_integrality_bound
import Proofs.diophantine_dependence_transfer
import Proofs.homogeneous_integrality_transfer
import Proofs.transcendence_degree_derivations

set_option autoImplicit false
noncomputable section
namespace good_triples_height.K
open MvPolynomial Finset matrix_quadratic_form_bounds matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds transcendence_degree_and_diophantine_approximation.is_bounded_degree_poly_eval
open approximation_growth_bounds (growth_param_conditions E)
open theta_series_lie_algebra (optional_ordered_pair)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (finset_inr_univ)
open roth_type_height_bounds (height_of_evaluation)

variable {κ σ ι L : Type} [Field L] [CharZero L]

theorem non_independence_from_polynomial_relation {v : σ → L} {P : MvPolynomial σ ℤ} (h0 : P ≠ 0) (h : aeval v P = 0) : ¬ AlgebraicIndependent ℚ v :=
  fun u => h0 ((u.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P h)

theorem independence_transfer_via_vanishing {v : σ → L} {w : σ → ℂ} (h : ∀ f : MvPolynomial σ ℤ, aeval v f = 0 → aeval w f = 0)
    (u : AlgebraicIndependent ℚ w) : AlgebraicIndependent ℚ v :=
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  (algebraicIndependent_iff.2 fun f a => by_contra fun b => non_independence_from_polynomial_relation b (h f a) u).extendScalars ℚ

theorem linear_combination_of_evaluations {R : ℕ} (h : 1 ≤ R) (i j : σ) : integer_matrix_properties (X i - X j) R (2 ^ R) :=
  ((integer_matrix_properties.X _).sub_2 (integer_matrix_properties.X _)).mono h (by rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega))

theorem cardinality_bounded_by_transcendence_degree [Fintype σ] {v : σ → L} (h : AlgebraicIndependent ℚ v) : Fintype.card σ ≤ height_of_evaluation ℚ v := independent_subset_lower_bound_trans_degree v id h

theorem ring_hom_agreement_on_vanishing_elements [Algebra ℂ L] [Fintype κ] {S : κ → ℂ} {R : ℕ} (hR : 1 ≤ R) {I : Finset κ}
    (inv_gamma_mul_eq_one : AlgebraicIndependent ℚ fun l : I => S l) {y : κ → L}
    (t : section_retraction_structure R (Sum.elim (fun l : I => S l) S) (Sum.elim (fun l : I => algebraMap ℂ L (S l)) y)) (h : height_of_evaluation ℚ y ≤ I.card)
    (i : κ) : y i = algebraMap ℂ L (S i) := by
  have d : ¬ AlgebraicIndependent ℚ fun o : Option I => o.elim (y i) fun l => algebraMap ℂ L (S l) := fun u => by
    have := (cardinality_bounded_by_transcendence_degree u).trans ((transcendence_approximation_main.R.trans_deg_monotone_in_span (g := y) (by
      rintro (_ | l)
      · exact subset_algebraic_closure_adjoin _ ⟨i, rfl⟩
      · have := t.2 _ (linear_combination_of_evaluations hR (.inr l.1) (.inl l)) (by simp)
        rw [map_sub, aeval_X, aeval_X, sub_eq_zero] at this
        exact subset_algebraic_closure_adjoin _ ⟨l, this⟩)).trans h)
    rw [Fintype.card_option, Fintype.card_coe] at this
    omega
  rw [algebraicIndependent_iff, not_forall] at d
  obtain ⟨G, g⟩ := d
  obtain ⟨g1, g2⟩ := Classical.not_imp.1 g
  have e : (algebraMap ℂ L).comp (aeval fun l : I => S l : _ →ₐ[ℚ] ℂ).toRingHom =
      (aeval fun l : I => algebraMap ℂ L (S l) : _ →ₐ[ℚ] L).toRingHom :=
    ringHom_ext' (Subsingleton.elim _ _) fun l => by simp
  rw [option_eval_split, ← e, ← Polynomial.eval₂_map, ← Polynomial.aeval_def] at g1
  have al : IsAlgebraic ℂ (y i) := ⟨_, (Polynomial.map_ne_zero_iff (algebraicIndependent_iff_injective_aeval.1 inv_gamma_mul_eq_one)).2
    ((map_ne_zero_iff _ (optionEquivLeft ℚ I).injective).2 g2), g1⟩
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ _
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible al.isIntegral))
  have := t.1 (X (.inr i) - C c) (by rw [map_sub, aeval_X, aeval_C, hc, Sum.elim_inr, sub_self])
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at this
  exact hc.symm.trans (congrArg _ this.symm)

theorem finite_defining_set_for_vanishing (cut : approximation_growth_bounds.Q.algebraic_dependence_transfer_algebraic_dependence_transfer_2) [Fintype κ] (S : κ → ℂ) {R : ℕ} (hR : growth_param_conditions R) (hκ : Fintype.card κ ≤ R)
    (h : ∀ (L : Type) [Field L] [CharZero L] [Algebra ℂ L] (y : κ → L), section_retraction_structure R S y → height_of_evaluation ℚ y ≤ height_of_evaluation ℚ S) :
    ∃ 𝓔 : Finset (MvPolynomial κ ℤ), (∀ f ∈ 𝓔, integer_matrix_properties f (E 5 (E 2 R)) (2 ^ E 5 (E 2 R)) ∧ aeval S f = 0) ∧
      ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval x f = 0 := by
  obtain ⟨I, i_two_ge_one, inv_gamma_mul_eq_one, -⟩ := transcendence_approximation_main.R.independent_evaluations_bound (k := ℚ) S
  exact cut κ I S Subtype.val (E 2 R) (hR.E 2) (hκ.trans (approximation_growth_bounds.E_geq_R_monotone_lower_bound 2 R)) inv_gamma_mul_eq_one fun i => by
    obtain ⟨f, f1, f2, k, l_fixes_vector_c⟩ := polynomial_vanishing_with_nonzero_coefficient hR ((Fintype.card_subtype_le _).trans hκ) hκ (a := fun l : I => S l) (b := S)
      (j := i) fun L _ _ y t =>
        have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
        ring_hom_agreement_on_vanishing_elements (le_trans (by norm_num) hR) inv_gamma_mul_eq_one t ((h L y (t.comp le_rfl .inr)).trans i_two_ge_one.ge) i
    refine ⟨f, fun e => l_fixes_vector_c (by rw [e, map_zero, Polynomial.coeff_zero, map_zero]), f1, ?_⟩
    rw [← f2]
    exact congrArg (aeval · f) (_root_.funext fun o => by cases o <;> rfl)

theorem fromBlocks_2 [Fintype ι] {n : ℕ} {u : σ → L} (hu : AlgebraicIndependent ℚ u) (B : ι → L)
    (h : ∀ c : Fin (n + 1) → ι, ¬ AlgebraicIndependent ℚ (Sum.elim (B ∘ c) u)) : ∃ J : Finset ι, J.card ≤ n ∧
      ∀ s : Set L, (∀ i, u i ∈ s) → (∀ c ∈ J, B c ∈ s) → ∀ c, B c ∈ algebraic_closure_adjoin ℚ s := by
  obtain ⟨J, -, delta_x_expansion_sum, delta_eq_difference⟩ := transcendence_approximation_main.R.independent_evaluations_bound (k := IntermediateField.adjoin ℚ (Set.range u)) B
  refine ⟨J, not_lt.1 fun v => h _ (hu.sumElim_of_tower (Set.range_subset_iff.2 fun i =>
    ⟨⟨_, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩) (delta_x_expansion_sum.comp _ (J.equivFin.symm.injective.comp
      (Fin.castLE_injective (Nat.succ_le_of_lt v))))), fun s a b c => monotone_algebraic_closure_adjoin (Set.union_subset
    (Set.range_subset_iff.2 fun i => subset_algebraic_closure_adjoin _ (a i)) (Set.range_subset_iff.2 fun i : J => subset_algebraic_closure_adjoin _ (b i i.2)))
      (mem_algebraic_closure_adjoin_iff.2 ?_)⟩
  rw [← IntermediateField.adjoin_adjoin_left]
  exact delta_eq_difference c

def three_way_shifted_sum {r : ℕ} (p : finset_inr_univ r) : Option (Fin 3 × ι) → Option (optional_ordered_pair r × ι) :=
  Option.map (Prod.map ![none, some ⟨(p.1.1, p.1.1), le_rfl⟩, some ⟨(p.1.2, p.1.2), le_rfl⟩] id)

theorem transcendence_degree_bound_algebraic_independence_heights_2 [Algebra ℂ L] [Fintype ι] [Fintype σ] {g r R d N : ℕ} {S : Option (optional_ordered_pair r × ι) → ℂ} {f : σ → ι}
    (h0 : AlgebraicIndependent ℚ fun i => S (some (none, f i))) (triangular_action_conditions : 0 < N) (height_bound_implications : N ≤ R) (hz : S none ^ N = 1)
    (h1 : ∀ c, ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ integer_matrix_properties P R (2 ^ R) ∧ aeval (fun o => S (some (none, o.elim c f))) P = 0)
    (h2 : ∀ o (c : Fin (g + 2) → ι), ∃ P : MvPolynomial (σ ⊕ Fin (g + 2)) ℤ, P ≠ 0 ∧ integer_matrix_properties P R (2 ^ R) ∧
      aeval (S ∘ Sum.elim (fun i => some (none, f i)) fun j => some (o, c j)) P = 0) (hd : 1 + d + d ≤ R)
    (h3 : ∀ p : finset_inr_univ r, p.1.1 ≠ p.1.2 → (∃ c, S (some (some p, c)) ≠ 0) ∧ ∃ t ≠ 0, ∀ c,
      ∃ A Q : MvPolynomial (Option (Fin 3 × ι)) ℤ, integer_matrix_properties A d (2 ^ d) ∧ integer_matrix_properties Q d (2 ^ d) ∧ aeval (S ∘ three_way_shifted_sum p) A ≠ 0 ∧
        t * (S (some (some p, c)) * aeval (S ∘ three_way_shifted_sum p) A) = aeval (S ∘ three_way_shifted_sum p) Q)
    {y : Option (optional_ordered_pair r × ι) → L} (h : section_retraction_structure R S y) : height_of_evaluation ℚ y ≤ Fintype.card σ + (r * g + Fintype.card (finset_inr_univ r)) := by
  classical
  have hu : AlgebraicIndependent ℚ fun i => y (some (none, f i)) :=
    independence_transfer_via_vanishing (fun _ => (h.comp le_rfl fun i => some (none, f i)).int) h0
  obtain ⟨eisenstein_lambert_series, delta_x_expansion_sum, delta_eq_difference⟩ := fromBlocks_2 (n := 0) hu (fun c => y (some (none, c))) fun c v => by
    obtain ⟨P, p0, p1, p2⟩ := h1 (c 0)
    refine non_independence_from_polynomial_relation p0 ((h.comp le_rfl fun o : Option σ => some (none, o.elim (c 0) f)).2 P p1 p2) ?_
    convert v.comp (fun o : Option σ => o.elim (.inl 0) .inr) (by rintro (_ | a) (_ | b) <;> simp) using 1
    exact _root_.funext fun o => by cases o <;> rfl
  choose J matrix_right_inverse matrix_left_inverse unit_shift_lemma using fun p : finset_inr_univ r => show ∃ J : Finset ι, J.card ≤ (if p.1.1 = p.1.2 then g else 0) + 1 ∧
      (p.1.1 = p.1.2 → ∀ s : Set L, (∀ i, y (some (none, f i)) ∈ s) → (∀ c ∈ J, y (some (some p, c)) ∈ s) →
        ∀ c, y (some (some p, c)) ∈ algebraic_closure_adjoin ℚ s) ∧ (p.1.1 ≠ p.1.2 → ∃ c ∈ J, S (some (some p, c)) ≠ 0) by
    split_ifs with e
    · refine (fromBlocks_2 hu (fun c => y (some (some p, c))) fun c v => ?_).imp fun J a => ⟨a.1, fun _ => a.2, fun v => absurd e v⟩
      obtain ⟨P, p0, p1, p2⟩ := h2 (some p) c
      refine non_independence_from_polynomial_relation p0 ((h.comp le_rfl _).2 P p1 p2) ?_
      convert v.comp _ (Equiv.sumComm _ _).injective using 1
      exact _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)
    · exact (h3 p e).1.elim fun c a => ⟨{c}, le_rfl, fun v => absurd v e, fun _ => ⟨c, mem_singleton_self c, a⟩⟩
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ : ∃ w : σ ⊕ (Σ p : finset_inr_univ r, J p) → L, (∀ i, y (some (none, f i)) ∈ Set.range w) ∧
      ∀ p, ∀ c ∈ J p, y (some (some p, c)) ∈ Set.range w := ⟨Sum.elim (fun i => y (some (none, f i)))
    fun q => y (some (some q.1, q.2)), fun i => ⟨.inl i, rfl⟩, fun p c v => ⟨.inr ⟨p, c, v⟩, rfl⟩⟩
  have a0 : y none ∈ algebraic_closure_adjoin ℚ (Set.range w) := by
    have := h.2 (X none ^ N - 1) ((((integer_matrix_properties.X _).pow _).sub_2 (integer_matrix_properties.one_2.mono (Nat.zero_le _) le_rfl)).mono (by omega) (by
      rw [one_pow, one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega))) (by simp [hz])
    rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at this
    exact mem_algebraic_closure_adjoin_iff.2 (.of_pow triangular_action_conditions (this ▸ isAlgebraic_one))
  have a1 := delta_eq_difference _ w_of_EE_identity fun c v => absurd (card_pos.2 ⟨c, v⟩) (by omega)
  refine (trans_degree_bound_by_spanning y w ?_).trans ?_
  · rintro (_ | ⟨_ | p, c⟩)
    · exact a0
    · exact a1 c
    by_cases e : p.1.1 = p.1.2
    · exact matrix_left_inverse p e _ w_of_EE_identity (w_of_WEx_identity p) c
    obtain ⟨c', c1, c2⟩ := unit_shift_lemma p e
    obtain ⟨t, t0, t1⟩ := (h3 p e).2
    obtain ⟨A, Q, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := t1 c
    obtain ⟨A', Q', d1, d2, d3, D4_vec_mul_injective⟩ := t1 c'
    have m : ∀ P : MvPolynomial (Option (Fin 3 × ι)) ℤ, aeval (y ∘ three_way_shifted_sum p) P ∈ algebraic_closure_adjoin ℚ (Set.range w) := aeval_in_subfield _ (by
      rintro (_ | ⟨i, c⟩)
      · exact a0
      · fin_cases i
        exacts [a1 c, matrix_left_inverse _ rfl _ w_of_EE_identity (w_of_WEx_identity _) c, matrix_left_inverse _ rfl _ w_of_EE_identity (w_of_WEx_identity _) c])
    have fin_n_vector : ∀ {P : MvPolynomial (Option (Fin 3 × ι)) ℤ}, integer_matrix_properties P d (2 ^ d) → integer_matrix_properties (rename (three_way_shifted_sum p) P) d (2 ^ d) :=
      fun v t ρ a b => by rw [aeval_rename]; exact v _ ρ a fun i => b _
    have := h.2 _ (monotone_in_parameters_valuation_subring_separation_2 (((((integer_matrix_properties.X (some (some p, c))).mul (fin_n_vector bound_iterated)).mul (fin_n_vector d2)).sub_2 (((integer_matrix_properties.X (some (some p, c'))).mul
      (fin_n_vector d1)).mul (fin_n_vector k_leq_R_bound))).mono le_rfl (le_of_eq (by ring))) hd) (by
        simp only [map_sub, map_mul, aeval_X, aeval_rename]
        rw [← block_matrix_assembly, ← D4_vec_mul_injective]; ring)
    simp only [map_sub, map_mul, aeval_X, aeval_rename] at this
    rw [sub_eq_zero, mul_assoc, ← eq_div_iff (mul_ne_zero (mt (h.comp le_rfl _).int card_le_two_pow_T)
      (mt (h.comp le_rfl _).int (D4_vec_mul_injective.symm.trans_ne (mul_ne_zero t0 (mul_ne_zero c2 d3)))))] at this
    rw [this]
    exact div_mem (mul_mem (mul_mem (subset_algebraic_closure_adjoin _ (w_of_WEx_identity p c' c1)) (m _)) (m _)) (mul_mem (m _) (m _))
  · rw [Fintype.card_sum, Fintype.card_sigma]
    refine Nat.add_le_add_left ((sum_le_sum fun p _ => (Fintype.card_coe _).trans_le (matrix_right_inverse p)).trans ?_) _
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    refine Nat.add_le_add_right (Nat.mul_le_mul_right _ ((card_le_card_of_injOn (fun p => p.1.1) (fun _ _ => mem_univ _)
      fun p a q b e => Subtype.ext (Prod.ext e ?_)).trans_eq (card_fin r))) _
    exact (mem_filter.1 a).2.symm.trans (e.trans (mem_filter.1 b).2)

theorem transpose_2 (K : Type) [Field K] [Algebra K ℂ] [Countable K] : ∃ s : ℂ, Transcendental K s :=
  not_forall.1 fun h => not_countable_complex ((Algebraic.countable K ℂ).mono fun s _ => h s)

theorem scale_algebraic_independence [Fintype σ] {ρ : σ → ℂ} (h : AlgebraicIndependent ℚ ρ) :
    ∃ s : ℂ, AlgebraicIndependent ℚ fun o : Option σ => s * o.elim 1 ρ := by
  have := transcendence_approximation_main.R.countable_adjoin (k := ℚ) (Set.countable_range ρ)
  obtain ⟨s, hs⟩ := transpose_2 (IntermediateField.adjoin ℚ (Set.range ρ))
  have s0 : s ≠ 0 := fun e => hs (e ▸ isAlgebraic_zero)
  have s1 : s ∈ algebraic_closure_adjoin ℚ (Set.range fun o : Option σ => s * o.elim 1 ρ) := subset_algebraic_closure_adjoin _ ⟨none, mul_one s⟩
  refine ⟨s, transcendence_approximation_main.R.alg_indep_of_card_le_trans_deg (le_trans (by simp [add_comm]) ((independent_subset_lower_bound_trans_degree _ id (h.sumElim_of_tower
    (Set.range_subset_iff.2 fun i => ⟨⟨_, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩)
    ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => s)).2 hs))).trans (transcendence_approximation_main.R.trans_deg_monotone_in_span
      (Sum.rec (fun _ => s1) fun i => ?_))))⟩
  rw [Sum.elim_inr, ← mul_div_cancel_left₀ (ρ i) s0]
  exact div_mem (subset_algebraic_closure_adjoin _ ⟨some i, rfl⟩) s1

theorem eigenvalue_int_matrix_iff_charpoly_aeval {k : Type} [Field k] [Algebra k ℂ] (z : k) (x : κ → ℂ) (f : MvPolynomial (Option κ) ℤ) :
    aeval x (aeval (fun o : Option κ => (o.elim (C z) X : MvPolynomial κ k)) f) =
      aeval (fun o : Option κ => o.elim (algebraMap k ℂ z) x) f :=
  (comp_aeval_apply _ (aeval x : MvPolynomial κ k →ₐ[k] ℂ).toRingHom.toIntAlgHom f).trans
    (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp))

theorem specialization_vanishing_transfer [Finite κ] {A : Type} {Y : Set A} {θ : A → κ → ℂ} {p : A} (gen : Y ⊆ F.unit_avoidance_subset Y θ F.algebraic_closure_Q_in_C p) {ζ : ℂ}
    (hz : ζ ∈ F.algebraic_closure_Q_in_C) : ∃ s ≠ 0, ∀ f : MvPolynomial (Option κ) ℤ, aeval (fun o => o.elim ζ fun k => s * θ p k) f = 0 →
      ∀ T ∈ Y, ∀ t, aeval (fun o => o.elim ζ fun k => t * θ T k) f = 0 := by
  classical
  have : Countable F.algebraic_closure_Q_in_C := ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype
  have := transcendence_approximation_main.R.countable_adjoin (k := F.algebraic_closure_Q_in_C) (Set.countable_range (θ p))
  have hm := fun k => IntermediateField.subset_adjoin F.algebraic_closure_Q_in_C _ (Set.mem_range_self (f := θ p) k)
  generalize IntermediateField.adjoin F.algebraic_closure_Q_in_C (Set.range (θ p)) = K at *
  obtain ⟨s, hs⟩ := transpose_2 K
  refine ⟨s, fun e => hs (e ▸ isAlgebraic_zero), fun f h T hT t => (eigenvalue_int_matrix_iff_charpoly_aeval (⟨ζ, hz⟩ : F.algebraic_closure_Q_in_C) _ f).symm.trans ?_⟩
  replace h := (eigenvalue_int_matrix_iff_charpoly_aeval (⟨ζ, hz⟩ : F.algebraic_closure_Q_in_C) _ f).trans h
  generalize aeval (fun o : Option κ => (o.elim (C ⟨ζ, hz⟩) X : MvPolynomial κ F.algebraic_closure_Q_in_C)) f = Q at h ⊢
  have h0 := comp_aeval_apply (fun k => Polynomial.X * Polynomial.C (⟨_, hm k⟩ : K))
    ((Polynomial.aeval s).restrictScalars F.algebraic_closure_Q_in_C) Q
  simp only [AlgHom.coe_restrictScalars', map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0
  have h1 := approximation_growth_bounds.X.eval_weighted_homogeneous_substitution (transcendental_iff.1 hs _ (h0.trans h))
  rw [← sum_homogeneousComponent Q, map_sum]
  refine sum_eq_zero fun n _ => ?_
  have h2 := homogeneousComponent_isHomogeneous n Q
  rw [approximation_growth_bounds.X.aeval_homogeneous_scaling_rank_dimension_growth h2]
  refine mul_eq_zero_of_right _ ((gen hT).2 (fun τ => aeval (θ τ) (homogeneousComponent n Q)) ⟨n, _,
    h2.map (algebraMap F.algebraic_closure_Q_in_C ℂ), fun m => by rw [coeff_map]; exact Subtype.prop _,
    _root_.funext fun τ => (eval_map _ _ _).symm⟩ ?_)
  exact (comp_aeval_apply (fun k => (⟨_, hm k⟩ : K)) K.val _).symm.trans (by rw [h1 n, map_zero])

theorem hensel_lemma_style {ζ : ℂ} {Q : MvPolynomial κ ℂ} (h : ∀ m, Q.coeff m ∈ Subfield.closure {ζ}) :
    ∃ b ≠ 0, ∃ f : MvPolynomial (Option κ) ℤ, ∀ x, aeval (fun o : Option κ => o.elim ζ x) f = b * eval x Q := by
  let φ : MvPolynomial (Option κ) ℤ →+* MvPolynomial κ ℂ := (aeval fun o => o.elim (C ζ) X : _ →ₐ[ℤ] _).toRingHom
  have combined_left_adjustment : ∀ c, X c ∈ φ.range := fun c => ⟨X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap C)).2
    (Set.singleton_subset_iff.2 ⟨X none, by simp [φ]⟩)
  have mono : ∀ m, ∃ b ≠ 0, C b ∈ φ.range ∧ C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
    obtain ⟨u, hu, v, boolean_component_weight, w⟩ := Subfield.mem_closure_iff.1 (h m)
    obtain rfl | v0 := eq_or_ne v 0
    · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
    refine ⟨v, v0, xC v boolean_component_weight, ?_⟩
    rw [monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
    exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (combined_left_adjustment i) _)
  obtain ⟨b, index_three, -, f, bound_iterated⟩ := sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
    (fun F => ∃ b ≠ 0, C b ∈ φ.range ∧ C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ =>
      ⟨a * b, mul_ne_zero a0 index_three, by
        rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (C a) (C b), mul_assoc]
        exact ⟨mul_mem bound_iterated a1, add_mem (mul_mem bound_iterated a2) (mul_mem a1 k_leq_R_bound)⟩⟩)
    ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
  rw [← Q.as_sum] at bound_iterated
  exact ⟨b, index_three, f, fun x => (eigenvalue_int_matrix_iff_charpoly_aeval ζ x f).symm.trans ((congrArg (eval x) bound_iterated).trans (by rw [map_mul, eval_C]))⟩

end good_triples_height.K

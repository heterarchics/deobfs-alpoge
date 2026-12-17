import Proofs.galois_descent_vanishing
import Proofs.alg_independence_and_alg_hom_bounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.K
open MvPolynomial Module
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open reduction_valuation_roth.D reduction_valuation_roth.zeta_theta_valuation_subring Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω]
theorem le_cubic_bound (Φ : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (η : Fin N → Ω) (O : ValuationSubring Ω) (hO : Over dual_algebraic_closure_Q O) (r : Ω) (B : O.ValueGroup)
    (h : ∀ i, O.valuation (r * Φ.primrec_fst_of_tuple (cons_one_prefix η) i) ≤ B) (s : Fin N) {j : ℕ} (hj : j ≤ Φ.d) : O.valuation (r * η s ^ j) ≤ B := by
  obtain ⟨m, q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := E291425.nullstellensatz_homogeneous Φ.F Φ.d Φ.hom Φ.factorial_from_nonvanishing
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (cons_one_prefix η i)
  change value_group_of_family O (cons_one_prefix η) = _ at e
  have exp_half_product : 1 ≤ value_group_of_family O (cons_one_prefix η) := (map_one O.valuation).ge.trans (valuation_le_sup_weight O (cons_one_prefix η) 0)
  have k : O.valuation (r * aeval (cons_one_prefix η) (∑ l, q i l * Φ.F l)) ≤ value_group_of_family O (cons_one_prefix η) ^ m * B := by
    rw [map_sum, Finset.mul_sum]
    refine O.valuation.map_sum_le fun l _ => ?_
    rw [map_mul (aeval _), mul_left_comm, map_mul]
    exact mul_le_mul' ((bounded_degree_aeval _ (field_extension_valuation_closure i l).totalDegree_le O hO).trans_eq (by rw [max_eq_right exp_half_product])) (h l)
  rw [existence_of_t_and_pi, map_pow, aeval_X, map_mul, map_pow, ← e, pow_add, mul_left_comm] at k
  rw [map_mul, map_pow]
  exact (mul_le_mul' le_rfl ((pow_le_pow_left' (valuation_le_sup_weight O (cons_one_prefix η) s.succ) j).trans (pow_le_pow_right' exp_half_product hj))).trans
    (le_of_mul_le_mul_left k (pow_pos (zero_lt_one.trans_le exp_half_product) m))
theorem transcendental_relative_finite_rank_bound {κ : Type} [Field κ] [Algebra κ Ω] {x y u : Ω} (hx : Transcendental κ x) (hy : y ≠ 0) {d : ℕ}
    (h : ∀ O : ValuationSubring Ω, Over κ O → ∀ j ≤ d, O.valuation (y * x ^ j) ≤ max 1 (O.valuation u)) :
    d ≤ (adjoin κ (range ![u])).relfinrank (adjoin κ (range ![u] ∪ range fun j : Fin (d + 1) => y * x ^ (j : ℕ))) := by
  obtain ⟨c, hc⟩ := semilinear_map_rank_bound (k := κ) ![u] (fun j : Fin (d + 1) => y * x ^ (j : ℕ)) fun O hO =>
    Finset.sup_le fun j _ => (h O hO j j.is_le).trans (max_le_max le_rfl (valuation_le_sup_weight O ![u] 0))
  generalize (adjoin κ (range ![u])).relfinrank (adjoin κ (range ![u] ∪ range fun j : Fin (d + 1) => y * x ^ (j : ℕ))) = Δ at hc ⊢
  have li : LinearIndependent κ fun n : ℕ => x ^ n := by
    simpa [Function.comp_def] using (Polynomial.basisMonomials κ).linearIndependent.map' (Polynomial.aeval x).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hx))
  have key : ∀ a, (a + 1) * d ≤ Δ * (a + 1 + c + 1) := fun a => by
    have sum_type_cardinality_bound := (li.comp (fun p : Fin (a + 1) × Fin d => (finProdFinEquiv p : ℕ))
      (Fin.val_injective.comp finProdFinEquiv.injective)).map' (LinearMap.mulLeft κ (y ^ (a + 1)))
        (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (pow_ne_zero _ hy)))
    have := (rank_span sum_type_cardinality_bound).ge.trans ((Submodule.rank_mono (Submodule.span_mono (by
      rintro _ ⟨⟨p, j⟩, rfl⟩
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.is_le
      refine ⟨X j.castSucc * X (Fin.last d) ^ (p : ℕ) * X 0 ^ e, ((totalDegree_mul _ _).trans (add_le_add
        (totalDegree_mul _ _) le_rfl)).trans (by simp only [totalDegree_X, totalDegree_X_pow]; omega), ?_⟩
      simp only [Function.comp, LinearMap.mulLeft_apply, map_mul, map_pow, aeval_X, finProdFinEquiv_apply_val,
        Fin.val_castSucc, Fin.val_last, Fin.val_zero]
      rw [show y ^ (a + 1) = y ^ (p + e + 1) by rw [← he]]; ring))).trans (hc (a + 1)))
    rw [Cardinal.mk_range_eq _ sum_type_cardinality_bound.injective, Cardinal.mk_fintype, Nat.cast_le, Nat.choose_one_right] at this
    simpa using this
  have := key (Δ * (c + 1))
  by_contra! n
  nlinarith [Nat.mul_le_mul_left (Δ * (c + 1) + 1) n]
theorem cocycle_vanishing_hypotheses (int : zilber_pink_proof) : cocycle_vanishing := fun N => by
  classical
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N ⊕ Fin N)
  refine ⟨(c + 1) * Fintype.card (Fin N ⊕ Fin N), fun T S Φ Ω _ _ _ ξ η E h d n t m al membership_predicate_from_set_family ⟨l₀, h₀⟩ => ?_⟩
  have fr : ∀ i, Φ.primrec_fst_of_tuple (cons_one_prefix η) i = cons_one_prefix (H_det_one Φ η) i * den Φ η := fun i => by
    cases i using Fin.cases
    exacts [(one_mul _).symm, (div_mul_cancel₀ _ n).symm]
  have substitution_preserves_property : range (H_det_one Φ η) ⊆ epsilon_closure (range η) := range_subset_iff.2 fun l => adjoin_subset_integral_closure
    (coefficient_mem_intermediate_field (a := η) (fun s => subset_adjoin _ _ (mem_range_self s)) (fun _ => Φ) 0 1 l)
  generalize H_det_one Φ η = ζ at t membership_predicate_from_set_family h₀ fr substitution_preserves_property
  obtain ⟨A, -, hA⟩ := (toFinite {A : Set (Fin N) | ¬ range ζ ⊆ epsilon_closure (range ξ ∪ ζ '' A)}).exists_le_maximal (a := ∅)
    fun k => h₀ (mem_closure_iff_algebraic.1 (by simpa using k (mem_range_self l₀)))
  obtain ⟨l, hl⟩ := not_forall.1 (mt range_subset_iff.2 hA.1)
  have h1 : range ζ ⊆ epsilon_closure (range ξ ∪ ζ '' insert l A) := by_contra fun k =>
    hl (subset_alg_indep_closure _ (.inr ⟨l, hA.2 k (subset_insert _ _) (mem_insert _ _), rfl⟩))
  obtain ⟨s, hs⟩ : ∃ s, η s ∉ epsilon_closure (E ∪ ζ '' A) := not_forall.1 fun k => hl (closure_monotone_via_subset (union_subset
    (fun x hx => val_mono_of_divides subset_union_left (mem_closure_iff_algebraic.2 (al x hx))) (subset_union_right.trans (subset_alg_indep_closure _)))
      (closure_monotone_via_subset (range_subset_iff.2 k) (substitution_preserves_property (mem_range_self l))))
  have hx : Transcendental (adjoin dual_algebraic_closure_Q (E ∪ ζ '' A)) (η s) := fun k =>
    hs (mem_closure_iff_algebraic.2 (IntermediateField.isAlgebraic_adjoin_iff.1 k))
  have E_in_algebra : E ≤ adjoin dual_algebraic_closure_Q (E ∪ ζ '' A) := fun x hx => subset_adjoin _ _ (.inl hx)
  obtain ⟨e, e1, e2⟩ : ∃ e : Fin N ⊕ Fin N → Fin N ⊕ Fin N, range (Sum.elim ξ ζ) ⊆ epsilon_closure (range (Sum.elim ξ ζ ∘ e)) ∧
      ∀ i, Sum.elim ξ ζ (e i) ∈ adjoin dual_algebraic_closure_Q (E ∪ ζ '' A) ∨ Sum.elim ξ ζ (e i) = ζ l := by
    refine ⟨Sum.map id fun i => if i ∈ A then i else l, ?_, ?_⟩
    · rw [Sum.elim_comp_map, Sum.elim_range, Sum.elim_range]
      refine union_subset (subset_union_left.trans (subset_alg_indep_closure _)) (h1.trans (val_mono_of_divides (union_subset_union_right _ ?_)))
      rintro _ ⟨i, rfl | hi, rfl⟩
      · exact ⟨i, by simp⟩
      · exact ⟨i, by simp [hi]⟩
    · rintro (i | i)
      · exact .inl (E_in_algebra (m i))
      · by_cases k : i ∈ A
        · exact .inl (subset_adjoin _ _ (.inr ⟨i, k, by simp [k]⟩))
        · exact .inr (by simp [k])
  generalize adjoin dual_algebraic_closure_Q (E ∪ ζ '' A) = κ at hx E_in_algebra e2
  obtain ⟨r, -, r2, real_inequality_convexity, zmod4_eval_ring_hom⟩ := int T S Ω _ e 1 h d t (fun i => mem_closure_iff_algebraic.1 (e1 ⟨i, rfl⟩)) (by simp) (by simp)
  have norm_quotient_bound : 0 < T ^ (c + 1) := by positivity
  have D1 : T ^ c ≤ T ^ (c + 1) := pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega)
  have D2 : T ≤ T ^ (c + 1) := Nat.le_self_pow (by omega) T
  rw [pow_mul]
  generalize T ^ (c + 1) = D at norm_quotient_bound D1 D2
  haveI : IsScalarTower dual_algebraic_closure_Q (adjoin κ (range ![ζ l ^ D])) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨f1, f2⟩ := finite_dimensional_bound_over_subfield norm_quotient_bound (fun q a => (d q a).trans D2) (fun i => X (e i) ^ D) (fun i => (totalDegree_X_pow _ _).le) t
    (fun i => mem_closure_iff_algebraic.1 (closure_monotone_via_subset (range_subset_iff.2 fun a => mem_closure_iff_algebraic.2 (IsAlgebraic.of_pow norm_quotient_bound (mem_closure_iff_algebraic.1
      (subset_alg_indep_closure _ (mem_range.2 ⟨a, by simp⟩))))) (e1 ⟨i, rfl⟩))) (adjoin κ (range ![ζ l ^ D])) fun a => by
      rw [map_pow, aeval_X]
      rcases e2 a with k | k
      · exact ⟨⟨_, IntermediateField.algebraMap_mem _ (⟨_, pow_mem k D⟩ : κ)⟩, rfl⟩
      · exact ⟨⟨_, subset_adjoin _ _ (mem_range_self (f := ![ζ l ^ D]) 0)⟩, by rw [k]; rfl⟩
  refine (transcendental_relative_finite_rank_bound (u := ζ l ^ D) hx (div_ne_zero r2 n) fun O hO j hj => ?_).trans (le_trans ?_ f2)
  · have o : Over dual_algebraic_closure_Q O := fun a => hO (algebraMap dual_algebraic_closure_Q κ a)
    have v1 : max 1 (value_group_of_family O (Sum.elim ξ ζ ∘ e)) ^ T ^ c ≤ max 1 (O.valuation (ζ l ^ D)) := by
      refine (pow_le_pow_left' (b := max 1 (O.valuation (ζ l))) (max_le (le_max_left _ _) (Finset.sup_le fun a _ => ?_)) _).trans
        ((pow_le_pow_right' (le_max_left _ _) D1).trans ?_)
      · rcases e2 a with k | k
        · exact le_max_of_le_left ((O.valuation_le_one_iff _).2 (hO ⟨_, k⟩))
        · exact le_max_of_le_right (congrArg O.valuation k).le
      · rcases le_total 1 (O.valuation (ζ l)) with k | k <;> simp [k]
    refine le_cubic_bound Φ η O o _ _ (fun i => le_trans ?_ v1) s hj
    rw [fr, mul_comm (cons_one_prefix ζ i), ← mul_assoc, div_mul_cancel₀ _ n]
    cases i using Fin.cases
    · simpa [cons_one_prefix] using zmod4_eval_ring_hom O o
    · exact real_inequality_convexity (.inr _) O o
  · rw [IntermediateField.relfinrank_eq_finrank_of_le (IntermediateField.adjoin.mono _ _ _ subset_union_left)]
    refine IntermediateField.finrank_le_of_le_right ?_
    have substitution_preserves_property : ∀ i, Sum.elim ξ ζ i ∈ ((adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ))).restrictScalars
      κ).restrictScalars dual_algebraic_closure_Q := fun i => (IntermediateField.mem_restrictScalars dual_algebraic_closure_Q).2
        ((IntermediateField.mem_restrictScalars κ).2 (subset_adjoin _ _ (mem_range_self i)))
    generalize adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ)) = G at substitution_preserves_property
    have h_eta_in_o : ∀ i, η i ∈ (G.restrictScalars κ).restrictScalars dual_algebraic_closure_Q := fun i => sup_le (fun x hx =>
      (G.restrictScalars κ).algebraMap_mem ⟨x, E_in_algebra hx⟩) (IntermediateField.adjoin_le_iff.2
        (range_subset_iff.2 fun a => substitution_preserves_property (.inr a))) (membership_predicate_from_set_family i)
    exact fun x hx => (IntermediateField.adjoin_le_iff (T := G.restrictScalars κ)).2 (union_subset
      (fun y hy => G.algebraMap_mem ⟨y, subset_adjoin _ _ hy⟩) (range_subset_iff.2 fun j => mul_mem (S := IntermediateField dual_algebraic_closure_Q Ω)
        (div_mem (aeval_in_subring_valuation_bounds_and_evaluation (fun a => substitution_preserves_property (e a)) r) (by rw [den, ← eval_as_cons]; exact aeval_in_subring_valuation_bounds_and_evaluation h_eta_in_o _)) (pow_mem (h_eta_in_o s) _))) hx

end height_chain_conjectures.K

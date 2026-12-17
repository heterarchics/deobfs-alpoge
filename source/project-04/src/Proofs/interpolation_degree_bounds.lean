import Proofs.iterated_ackermann_bounds
import Proofs.bounded_degree_varieties
import Proofs.algebraic_dependence_degree
import Proofs.ideal_valuation_degree_bounds
import Proofs.ackermann_growth_bounds
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.valuation_approximation_interpolation.W
open MvPolynomial Set transcendence_main_conjectures.W
variable {k : Type} [Field k] {N σ : ℕ}

theorem basis_enum {A : MvPolynomial (Fin N) k} (h : A.totalDegree ≤ σ) : ∃ c : (Fin N → Fin (σ + 1)) → k, ∀ x, eval x A = ∑ w, c w * ∏ j, x j ^ (w j : ℕ) := by
  classical
  let e : (Fin N → Fin (σ + 1)) → Fin N →₀ ℕ := fun w => Finsupp.equivFunOnFinite.symm fun j => (w j : ℕ)
  have i : Function.Injective e := fun v w z => _root_.funext fun j => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨fun w => A.coeff (e w), fun x => ?_⟩
  rw [eval_eq', Finset.sum_subset (s₂ := Finset.univ.image e) (fun d m => Finset.mem_image.2 ⟨fun j => ⟨d j, Nat.lt_succ_of_le
    ((monomial_le_degreeOf j m).trans ((degreeOf_le_totalDegree A j).trans h))⟩, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩)
    (fun d _ n => by rw [notMem_support_iff.1 n, zero_mul]), Finset.sum_image i.injOn]
  rfl

def teichm_ller_lift (N σ : ℕ) {ι : Type} (i : ι) : MvPolynomial (ι × (Fin N → Fin (σ + 1)) ⊕ Fin N) ℤ :=
  ∑ w : Fin N → Fin (σ + 1), monomial (Finsupp.single (.inl (i, w)) 1 + ∑ j, Finsupp.single (.inr j) (w j : ℕ)) 1
theorem phi_eq_card_pow_g {ι : Type} (i : ι) : teichm_ller_lift N σ i = ∑ w : Fin N → Fin (σ + 1), X (.inl (i, w)) * ∏ j, X (.inr j) ^ (w j : ℕ) :=
  Finset.sum_congr rfl fun w _ => by
    rw [monomial_single_add, pow_one, monomial_sum_one]
    simp only [X_pow_eq_monomial]
theorem interpolation_polynomial_degree_bound_valuation_approximation_and_interpolation {ι : Type} (i : ι) : (teichm_ller_lift N σ i).totalDegree ≤ 1 + N * σ := by
  rw [phi_eq_card_pow_g]
  refine totalDegree_finsetSum_le fun w _ => (totalDegree_mul _ _).trans (add_le_add (totalDegree_X _).le ((totalDegree_finset_prod _ _).trans ?_))
  exact (Finset.sum_le_card_nsmul _ _ σ fun j _ => (totalDegree_X_pow _ _).trans_le (w j).is_le).trans (by simp)
theorem interpolation_polynomial_coeff_bound {ι : Type} (i : ι) (m) : ((teichm_ller_lift N σ i).coeff m).natAbs ≤ (σ + 1) ^ N := by
  classical
  rw [teichm_ller_lift, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun w _ => ?_).trans (by simp))
  rw [coeff_monomial]
  split_ifs <;> simp

theorem comp [IsAlgClosed k] {T : Set (MvPolynomial (Fin N) k)} {X : Set (Fin N → k)} (hX : X = {x | ∀ A ∈ T, eval x A = 0}) {B : ℕ}
    (h1 : (vanishingIdeal k X).minimalPrimes.ncard ≤ B) (h2 : ∀ q ∈ (vanishingIdeal k X).minimalPrimes, q = Ideal.span {P ∈ q | P.totalDegree ≤ B}) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, special_subvariety_dynamical_conjectures.is_prime_variety X Z ∧ derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate B Z := by
  have f := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal k X)
  have s : ∀ q ∈ (vanishingIdeal k X).minimalPrimes, zeroLocus k q ⊆ X := fun q m x p => hX.ge fun A a => p A (m.1.2 fun y r => hX.le r A a)
  refine ⟨zeroLocus k '' (vanishingIdeal k X).minimalPrimes, (encard_image_le _ _).trans (f.cast_ncard_eq.ge.trans (Nat.cast_le.2 h1)),
    (sUnion_subset (forall_mem_image.2 s)).antisymm fun x m => ?_, forall_mem_image.2 fun q m => ?_⟩
  · obtain ⟨q, a, b⟩ := Ideal.exists_minimalPrimes_le (vanishingIdeal_anti_mono (k := k) (singleton_subset_iff.2 m))
    exact ⟨_, ⟨q, a, rfl⟩, fun p r => b r x rfl⟩
  have p := m.1.1
  have e := IsPrime.vanishingIdeal_zeroLocus (K := k) q
  refine ⟨⟨⟨q, Set.ext fun x => ⟨fun r => ⟨s q m r, r⟩, fun r => r.2⟩⟩, nonempty_iff_ne_empty.2 fun z => p.ne_top ?_, fun A A' r =>
    (p.mem_or_mem (e.le r)).imp (fun a x r => r A a) fun a x r => r A' a⟩, {P ∈ q | P.totalDegree ≤ B}, fun _ r => r.2, ?_⟩
  · rw [← e, z, vanishingIdeal_empty]
  · exact (congrArg (zeroLocus k) (h2 q m)).trans (zeroLocus_span _)

def S_bound (σ : ℕ) : ℕ := (σ + 1) ^ σ * (σ + 1) ^ σ + σ * σ + σ + 1
theorem a_le_t_minus_invR_times_J_general (y : ℕ) : bounded_ackermann_dependence_framework.A 3 y ≤ iterated_ack 7 (20 + 1) y :=
  ((bounded_ackermann_dependence_framework.ackermann_growth_bounds.rank_bound_induction 3 y).trans (ack_mono_right 7 (((bounded_ackermann_dependence_framework.ackermann_growth_bounds.linear_map_preserves_reduction y).trans_eq (iterated_ack_unfold (k := 3) (j := 20)).symm).trans (iterated_ack_monotone (by omega) le_rfl le_rfl)))).trans_eq iterated_ack_succ.symm
theorem U_bound_by (i g : ℕ) : effective_complexity_bounds.U i g ≤ iterated_ack 7 ((20 + 1) * i) g := by
  unfold effective_complexity_bounds.U
  exact bounded_by_m.circle_map_with_pole (fun i => (bounded_ackermann_dependence_framework.A 3)^[i] g) (fun i => (Function.iterate_succ_apply' _ i g).trans_le (a_le_t_minus_invR_times_J_general _)) i
theorem c_bound (σ : ℕ) : effective_complexity_bounds.U 9 (S_bound σ) ≤ E (100 ^ 2) σ := by
  have m : bounded_by_m 7 2 σ ((σ + 1) ^ σ) := .pow (.step_succ .le_of_le_R) .le_of_le_R
  have g : bounded_by_m 7 6 σ (S_bound σ) := .step_succ (.add (.add (.mul m m) (.mul .le_of_le_R .le_of_le_R)) .le_of_le_R)
  exact (bounded_by_m.ack_le_add_iter (U_bound_by 9 _) g).mono

theorem variety_decomposition_main (vanishing_ideal : effective_complexity_bounds.effective_vanishing_ideal) [IsAlgClosed k] [CharZero k] (u : Uncountable k) (l : N ≤ σ) {X : Set (Fin N → k)} (c : derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate σ X) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ effective_complexity_bounds.U 9 (S_bound σ) ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, special_subvariety_dynamical_conjectures.is_prime_variety X Z ∧ derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate (effective_complexity_bounds.U 9 (S_bound σ)) Z := by
  obtain ⟨T, d, hX⟩ := c
  obtain ⟨n, hn, g, seq_q_param_toM, hg⟩ := transcendence_main_conjectures.degree_bound_algebraic_dependence.adjoin_trdeg_dependence T d
  choose a ha using fun i => basis_enum (d _ (seq_q_param_toM i))
  have : Algebra.IsAlgebraic ℚ E291425.dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra E291425.dual_algebraic_closure_Q k := (IsAlgClosed.lift (R := ℚ) (S := E291425.dual_algebraic_closure_Q) (M := k)).toRingHom.toAlgebra
  have p : (σ + 1) ^ N ≤ (σ + 1) ^ σ := Nat.pow_le_pow_right σ.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have two_pow_le_ack_three := Nat.le_mul_self ((σ + 1) ^ σ)
  have pow_four_le_two_pow := Nat.mul_le_mul_right σ l
  have substitution_hom : ∀ i : Fin n, effective_complexity_bounds.monomial_product_eval_multilinear_expansion_and_weighted_bounds (S_bound σ) (map (Int.castRingHom E291425.dual_algebraic_closure_Q) (teichm_ller_lift N σ i)) := fun i =>
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((interpolation_polynomial_degree_bound_valuation_approximation_and_interpolation i).trans (by unfold S_bound; omega)), fun m => by
      rw [coeff_map]
      exact effective_complexity_bounds.int_natAbs_lt_implies_valuation ((interpolation_polynomial_coeff_bound i m).trans_lt (by unfold S_bound; omega))⟩
  have ev : ∀ i x, aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x) (map (Int.castRingHom E291425.dual_algebraic_closure_Q) (teichm_ller_lift N σ i)) = eval x (g i) := fun i x => by
    rw [ha, phi_eq_card_pow_g]
    simp
  have h := (vanishing_ideal k (Fin N) (Fin n × (Fin N → Fin (σ + 1))) (S_bound σ) (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold S_bound
    omega) inferInstance).1 {z | ∀ i, aeval z (map (Int.castRingHom E291425.dual_algebraic_closure_Q) (teichm_ller_lift N σ i)) = 0} (fun q => a q.1 q.2) u fun z z' s h i => (s _ (substitution_hom i)).1 (h i)
  have e : {x | Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x ∈ {z | ∀ i, aeval z (map (Int.castRingHom E291425.dual_algebraic_closure_Q) (teichm_ller_lift N σ i)) = 0}} = X :=
    Set.ext fun x => ⟨fun r => hX.ge (hg x fun i => (ev i x).symm.trans (r i)), fun r i => (ev i x).trans (hX.le r _ (seq_q_param_toM i))⟩
  rw [e] at h
  exact comp hX h.1 fun q m => (h.2 q (.inr m)).1

end transcendence_main_conjectures.valuation_approximation_interpolation.W

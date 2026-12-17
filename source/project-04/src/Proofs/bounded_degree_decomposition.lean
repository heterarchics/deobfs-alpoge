import Proofs.valuation_covering_conditions
import Proofs.bounded_degree_family_3
set_option autoImplicit false

namespace transcendence_main_conjectures.congruence_degree_decomposition.W
open MvPolynomial transcendence_main_conjectures.congruence_degree_decomposition.valuation_adic_condition
open Fintype (card)

theorem prime_factor_vanishing (lin : transcendence_main_conjectures.effective_linear_relations) : transcendence_main_conjectures.W.prime_divisor_transfer := by
  refine ⟨fun n => 9 * ((n + 1) ^ (n + 1) * (n + 1) ^ (n + 1)), fun n => transcendence_main_conjectures.W.bounded_by_m.mono (j := 4)
    (.mul .le_of_le_default (.mul (.pow (.step_succ .le_of_le_R) (.step_succ .le_of_le_R)) (.pow (.step_succ .le_of_le_R) (.step_succ .le_of_le_R)))), fun n k _ _ _ τ ι ν _ _ _ N hc hN δ => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (n + 1) ^ (n + 1) := ⟨_, rfl⟩
  simp only [← hY]
  have y_is_nonzero : n + 1 ≤ Y := hY ▸ Nat.le_self_pow n.succ_ne_zero _
  have parameter_y_at_least_one : ∀ d e, d ≤ n → e ≤ n → (d + 1) ^ e ≤ Y := fun d e a b =>
    hY ▸ (Nat.pow_le_pow_left (Nat.succ_le_succ a) e).trans (Nat.pow_le_pow_right n.succ_pos (b.trans n.le_succ))
  have build_step_result : ∀ t, (eval_sum_poly t N).totalDegree ≤ n ∧ ∀ α, ((eval_sum_poly t N).coeff α).totalDegree ≤ n := fun t => iterated_coeff_degree_bound_is_bounded_family.aeval_commute_algHom (by
    rintro (i | i | i)
    exacts [variable_in_iterated_poly_has_degree_one i, constant_map_preserves_degree_bound _ (totalDegree_X i).le, constant_map_preserves_degree_bound _ ((totalDegree_C _).trans_le zero_le_one)]) hN
  have ev : ∀ t a z, eval₂ (eval z) a (eval_sum_poly t N) = eval (Sum.elim a (Sum.elim z t)) N := fun t a z => (eval_snd_map a z _ N).trans
    (congrArg (eval · N) (funext (by rintro (i | i | i) <;> simp)))
  have dg : ∀ t (c : MvPolynomial ι k) P, c ≠ 0 → eval_sum_poly t N = C c * P → ∀ α ∈ P.support,
      ∑ i ∈ α.support, α i ≤ n ∧ c.totalDegree + (P.coeff α).totalDegree ≤ n := fun t c P c0 e α m => by
    have u : (eval_sum_poly t N).coeff α = c * P.coeff α := by rw [e, coeff_C_mul]
    refine ⟨(le_totalDegree (mem_support_iff.2 (u.trans_ne (mul_ne_zero c0 (mem_support_iff.1 m))))).trans (build_step_result t).1, ?_⟩
    rw [← totalDegree_mul_of_isDomain c0 (mem_support_iff.1 m), ← u]
    exact (build_step_result t).2 α
  by_cases hδ : δ ≤ n
  swap
  · obtain ⟨M, l, T, e, h1, h2⟩ := step_indicator_diff_orthogonal_pair_lattice_steps (k := k) (ν := ν) (V := Empty) (B := 9 * (Y * Y)) (by
      have := Nat.le_mul_self Y
      simp only [Fintype.card_sum, Fintype.card_eq_zero]
      omega) (fun _ : Unit => 1) fun _ => by simp
    refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ⟨fun ⟨w, h⟩ => absurd (h ()) (by simp), fun ⟨c, c0, P, p, u⟩ => absurd ?_ hδ⟩)⟩
    exact p.2 ▸ Finset.sup_le fun α m => (Nat.le_add_left _ _).trans (dg t c P c0 u α m).2
  obtain ⟨F, f1, f2⟩ := box ι n
  obtain ⟨F', q_factor, h_witness_24⟩ := box ι δ
  obtain ⟨G, g1, g2⟩ := box τ n
  obtain ⟨box_power, box_scalar_multiple⟩ := le_of_le_default y_is_nonzero (a := card ν) (b := card ι) (by omega) (by omega) (f1.trans (parameter_y_at_least_one _ _ le_rfl (by omega)))
    (q_factor.trans (parameter_y_at_least_one _ _ hδ (by omega))) (g1.trans (parameter_y_at_least_one _ _ le_rfl (by omega))) hδ
  obtain ⟨M, l, T, e, h1, h2⟩ := variable_elimination_with_bezout N F F' G hN (fun β => (f2 β).1) (fun β m => ((h_witness_24 β).1 m).trans hδ) (fun β => (g2 β).1) box_power box_scalar_multiple
  refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ?_)⟩
  have e1 : ∀ (c : F → k) (P : G → F' → k), eval_sum_poly t N = C (perm_four_tuple F c) * perm_four_tuple G (fun α => perm_four_tuple F' (P α)) ↔
      ∀ a z, eval (Sum.elim a (Sum.elim z t)) N = upper_tail_sup F c z * upper_tail_sup G (fun α => upper_tail_sup F' (P α) z) a := fun c P => by
    have u : ∀ a z, eval₂ (eval z) a (C (perm_four_tuple F c) * perm_four_tuple G fun α => perm_four_tuple F' (P α)) = upper_tail_sup F c z * upper_tail_sup G (fun α => upper_tail_sup F' (P α) z) a := fun a z => by
      rw [eval₂_mul, eval₂_C, eval2_of_finset_monomial_sum]
      exact congrArg₂ (· * upper_tail_sup G · a) (eval2_of_finset_monomial_sum (RingHom.id k) c z) (funext fun α => eval2_of_finset_monomial_sum (RingHom.id k) (P α) z)
    exact ⟨fun h a z => by rw [← ev, h, u], fun h => mv_mv_eval_injective fun a z => by rw [ev, h, u]⟩
  have e2 : ∀ P : G → F' → k, condition_P δ (perm_four_tuple G fun α => perm_four_tuple F' (P α)) ↔ ∃ (p q : ι → k) (A : G → Fin (δ + 1) → k) (w : G → k) (ρ : Fin δ → k),
      (∀ s, ∑ α, w α * upper_tail_sup F' (P α) (fun i => p i + q i * s) = s ^ δ + ∑ j, ρ j * s ^ j.1) ∧
        ∀ s, ∑ α, (∑ j, A α j * s ^ j.1) * upper_tail_sup F' (P α) (fun i => p i + q i * s) = 1 := fun P => by
    have d : ∀ α, ((perm_four_tuple G fun α => perm_four_tuple F' (P α)).coeff α).totalDegree ≤ δ := fun α => by
      by_cases m : α ∈ G
      · exact (congrArg totalDegree (coeff_in_ring_if_nonzero _ ⟨α, m⟩)).trans_le (totalDegree_of_finset_monomial_sum _ fun β => (h_witness_24 β).1)
      · simp [coeff_of_finset_monomial_sum_outside _ m]
    refine (lin k ι τ δ _).trans ((and_iff_right d).trans (exists₂_congr fun p q => (leaf_2 (G := G)
      (fun α m => by_contra fun u => mem_support_iff.1 m (coeff_of_finset_monomial_sum_outside _ u)) (fun α m => by rw [notMem_support_iff.1 m, map_zero]) fun α =>
        (aeval_natDegree_le _ (d α) _ (n := 1) fun i => by
          rw [add_comm]
          exact Polynomial.natDegree_linear_le).trans_eq (mul_one δ)).trans ?_))
    simp only [approx_eq_base_case, coeff_in_ring_if_nonzero, eval2_of_finset_monomial_sum, RingHom.id_apply]
  constructor
  · rintro ⟨c, u, P, p, q, A, w, ρ, a, b, h⟩
    refine ⟨perm_four_tuple F c, fun z => one_ne_zero (b.symm.trans (Finset.sum_eq_zero fun β _ => ?_)), _, (e2 P).2 ⟨p, q, A, w, ρ, h⟩, (e1 c P).2 a⟩
    rw [← coeff_in_ring_if_nonzero c β, z]
    simp
  · rintro ⟨c, c0, P, pr, u⟩
    have P0 : P ≠ 0 := fun z => not_isUnit_zero (pr.1 0 fun α => by simp [z])
    obtain ⟨α, m⟩ := support_nonempty.2 P0
    have s1 : c.support ⊆ F := fun β b => (f2 β).2 ((le_totalDegree b).trans ((Nat.le_add_right _ _).trans (dg t c P c0 u α m).2))
    have s2 : (perm_four_tuple G fun α => perm_four_tuple F' fun β => (P.coeff α).coeff β) = P :=
      (congrArg (perm_four_tuple G) (funext fun α => reconstruct_from_coefficients_bounded_degree_family_monomials fun β b => (h_witness_24 β).2 ((le_totalDegree b).trans (((lin k ι τ δ P).1 pr).1 α)))).trans
        (reconstruct_from_coefficients_bounded_degree_family_monomials fun α m => (g2 α).2 (dg t c P c0 u α m).1)
    obtain ⟨β, b⟩ := support_nonempty.2 c0
    obtain ⟨p, q, A, w, ρ, h⟩ := (e2 fun α β => (P.coeff α).coeff β).1 (s2.symm ▸ pr)
    classical
    refine ⟨fun β => c.coeff β, Pi.single ⟨β, s1 b⟩ (c.coeff β)⁻¹, _, p, q, A, w, ρ, (e1 _ _).1 (by rw [s2, reconstruct_from_coefficients_bounded_degree_family_monomials s1, u]), ?_, h⟩
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact inv_mul_cancel₀ (mem_support_iff.1 b)

end transcendence_main_conjectures.congruence_degree_decomposition.W

import Proofs.valuation_ring_homomorphism
import Proofs.galois_descent_valuation
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.galois_descent_valuation
open MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.cell_lifting_data.T
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext

variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem generic_point_transfer (h : holds_for_all_large_primes_def P) (k : ∀ p V, P p V → Q p V) : holds_for_all_large_primes_def Q := h.imp fun _ h => ⟨h.1, fun p a b V c => k p V (h.2 p a b V c)⟩
theorem universal_implies_generic (k : ∀ p V, P p V) : holds_for_all_large_primes_def P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem finite_intersection_generic {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, holds_for_all_large_primes_def (P i)) : holds_for_all_large_primes_def fun p V => ∀ i, P i p V := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p u v V l i =>
    b i p u (fun d => v (d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) V l⟩
theorem conjunction_generic (h : holds_for_all_large_primes_def P) (k : holds_for_all_large_primes_def Q) : holds_for_all_large_primes_def fun p V => P p V ∧ Q p V :=
  let ⟨N, a, b⟩ := h
  let ⟨M, c, d⟩ := k
  ⟨N * M, mul_pos a c, fun p u v V l => ⟨b p u (fun e => v (e.mul_right _)) V l, d p u (fun e => v (e.mul_left _)) V l⟩⟩
variable {T T₁ : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) {f : T.R}
theorem truncated_a_prime (S : ValuationSubring ℂ → Subring T.R) (c : ∀ c : algebraic_closure_Q_in_C, holds_for_all_large_primes_def fun _ V => algebraMap algebraic_closure_Q_in_C T.R c ∈ S V) (z : ∀ V i, m.z i ∈ S V)
    (h : f ∈ T.span_implies m.Γ) : holds_for_all_large_primes_def fun _ V => f ∈ S V := by
  refine Algebra.adjoin_induction (p := fun f _ => holds_for_all_large_primes_def fun _ V => f ∈ S V) ?_ c (fun _ _ _ _ a b => generic_point_transfer (conjunction_generic a b) fun _ _ k =>
    add_mem k.1 k.2) (fun _ _ _ _ a b => generic_point_transfer (conjunction_generic a b) fun _ _ k => mul_mem k.1 k.2) ((m.full f).1 h)
  rintro _ ⟨i, rfl⟩
  exact universal_implies_generic fun _ V => z V i
theorem mem_bot_filter (f : T.R) : holds_for_all_large_primes_def fun _ V => f ∈ m.B V ⊥ := by
  obtain ⟨P, a, b, c⟩ := m.exists_nonindep_polynomial f
  refine generic_point_transfer (finite_intersection_generic fun n : P.support => truncated_a_prime m (m.A · ⊤) (fun c => generic_point_transfer (den (mem_algebraicClosure_iff.1 c.2)) fun _ _ => m.coeq_mem_span)
    (fun V => m.z_in_A_V_K V) (c n).1) fun _ V k => m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, monic_root_in_subring_is_integral _ a (fun n => ?_) b⟩
  by_cases e : n ∈ P.support
  · exact k ⟨n, e⟩
  · rw [Polynomial.notMem_support_iff.1 e]; exact zero_mem _
theorem eval_lam_scalar_eq (L : lifting_condition_integrality_embedding_bounded T T₁) {a y} {t : ℂˣ} (h : t.1 = L.s a y) (f : T.R) : T₁.ev y (L.lam a f) = T.ev (t • L.l y) f := by
  obtain ⟨N, g, d, rfl⟩ := T.to_onnf_abbrev f
  simp only [map_sum]
  exact Finset.sum_congr rfl fun j _ => ((L.ev.2 a j _ (d j)).2 y).trans (h ▸ (d j t _).symm)

theorem M_of (block_extract_lower_right : rank_preserving_integrality) : step_2_commutator_property := by
  refine fun T T₁ m m₁ L => ⟨?_, fun V p x I τ a y t τ₁ G k h e c0 f c => ?_⟩
  swap
  · obtain ⟨d, hd, u⟩ := k.2.1
    have c1 : ∀ f, constantCoeff ((τ₁.comp (L.lam a)) f) = T.ev x f := fun f => (c0 _).trans (e ▸ eval_lam_scalar_eq L h f)
    refine (congrArg _ (block_extract_lower_right T m V p G d hd x I τ (fun e => by simp [e] at u) k.2.2 _ _ c1 f)).trans ?_
    rw [single_variable_coefficient_subst fun b => by rw [map_sub, c1, constantCoeff_C, sub_self]]
    simp only [map_sub, frobenius_map_C, sub_zero]; rfl
  let u (i : Fin L.N × m.χ) := L.lam i.1 (m.monomial_two_var i.2)
  obtain ⟨A, l, fx⟩ := m₁.congruence_subset u
  choose N r e using fun c : m₁.χ => show ∃ N : ℕ, ∃ r : _ → T₁.R, ∑ i, r i * u i = (m₁.monomial_two_var c * 1) ^ N from
    (m₁.max_distance l.op (.range u) (Set.range_subset_iff.2 fx) (fun _ _ => map_one _) (fun y h => by
      obtain ⟨a, n⟩ := L.block_to_move_alt y
      obtain ⟨c, k, z⟩ := ((m.special_mu_set _).1 ⟨Units.mk0 _ n • L.l y, rfl⟩).1
      exact absurd ((eval_lam_scalar_eq L rfl _).symm.trans (h _ ⟨(a, ⟨c, k⟩), rfl⟩))
        ((m.monomial_nonvanishing_analytic (T.ev (Units.mk0 _ n • L.l y) : T.R →+* ℂ)).2 z)) c.2).imp fun _ => Ideal.mem_span_range_iff_exists_fun.1
  refine generic_point_transfer (conjunction_generic (finite_intersection_generic fun i : _ × m.κ => mem_bot_filter m₁ (L.lam i.1 (m.z i.2))) (finite_intersection_generic fun i : _ × _ => mem_bot_filter m₁ (r i.1 i.2))) fun _ V ⟨a, b⟩ => ?_
  have k : ∀ j, ∀ f ∈ m.A V ⊤, L.lam j f ∈ m₁.B V ⊥ := fun j => m.infl_bound_via_A (S := (m₁.B V ⊥).comap (L.lam j : T.R →+* T₁.R))
    (fun c h => show L.lam j _ ∈ m₁.B V ⊥ from (L.lam j).commutes c ▸ m₁.integral_closure_top_le_B bot_le (m₁.coeq_mem_span h)) fun i => a (j, i)
  refine ⟨fun j f h => m₁.mem_B_iff_mem_Galois_and_integral.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegral_trans (A := integralClosure (m₁.A V ⊤) T₁.R) _
    ((m.mem_B_iff_mem_Galois_and_integral.1 h).2.map_of_comp_eq (((L.lam j : T.R →+* T₁.R).comp (m.A V ⊤).subtype).codRestrict _ fun b => (m₁.mem_B_iff_mem_Galois_and_integral.1 (k j _ b.2)).2)
      (L.lam j : T.R →+* T₁.R) rfl)⟩, fun y h => ?_⟩
  obtain ⟨c, hc, v⟩ := h.2
  obtain ⟨i, w⟩ : ∃ i, V.valuation (T₁.ev y (u i)) = 1 := by
    by_contra! n
    have := V.valuation.map_sum_lt one_ne_zero fun i (_ : i ∈ Finset.univ) => valuation_mul_lt_one_of_mem_galois_descent_valuation V (ev_maps_into_valuation h (b (⟨c, hc⟩, i)))
      (not_not.1 (mt (unit_mul_mem_iff V (ev_maps_into_valuation h (k _ _ (m.aeval_monomial_in_V V _)))).2 (n i)))
    simp only [← map_mul (T₁.ev y), ← map_sum (T₁.ev y)] at this
    rw [e ⟨c, hc⟩, mul_one, map_pow, map_pow, v, one_pow] at this
    exact this.false
  have n : L.s i.1 y ≠ 0 := fun z => by
    rw [(L.ev.2 _ _ _ (m.degree_valuation_property _)).2, z, m.degree_eq_e.2 _ i.2.2, zero_pow m.degree_eq_e.1.ne', zero_mul, map_zero] at w
    exact zero_ne_one w
  exact ⟨i.1, .mk0 _ n, rfl, fun j => eval_lam_scalar_eq L (t := .mk0 _ n) rfl _ ▸ ev_maps_into_valuation h (a (_, j)), _, i.2.2, eval_lam_scalar_eq L (t := .mk0 _ n) rfl _ ▸ w⟩

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.galois_descent_valuation

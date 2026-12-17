import Proofs.degree_finrank_bounds
import Proofs.ultraproduct_transcendence_basis
import Proofs.transcendence_basis_valuation
import Proofs.algebraic_independence
set_option autoImplicit false
namespace transcendence_main_conjectures.dvr_valuation_independence.S
open MvPolynomial Set
theorem aeval_zero_iff_under_algebraic_independence {k L W σ : Type} [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {w : Option σ → W} {r : Option σ → L} {R : MvPolynomial (Option σ) k}
    (h : ∀ P, aeval w P = 0 ↔ R ∣ P) (p : Prime R) (i : AlgebraicIndependent k fun s => r (some s)) (y : aeval r R = 0) (P : MvPolynomial (Option σ) k) : aeval r P = 0 ↔ aeval w P = 0 := by
  obtain ⟨Q, -, -, q_bracket_bound, pm_identity⟩ := derivation_approximation_framework.ultraproduct_transcendence_basis_valuation_bound.minimal_polynomial_exists_ultraproduct_transcendence_basis_valuation_bound r i R p.ne_zero y
  refine ⟨fun u => (h P).2 (((p.irreducible.dvd_iff.1 (pm_identity R y)).resolve_left fun v => (v.map (aeval r)).ne_zero q_bracket_bound).dvd.trans (pm_identity P u)), fun u => ?_⟩
  obtain ⟨S, rfl⟩ := (h P).1 u
  rw [map_mul, y, zero_mul]
theorem witt_vector_twist (S_isomorphism_implies_property : transcendence_main_conjectures.S.variety_cover_bound) (S_implies : transcendence_main_conjectures.S.principal_ideal_degree_bound) (opaque_result : transcendence_main_conjectures.S.transcendence_basis_embedding_bound) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) : transcendence_main_conjectures.S.TM := by
  intro va mp main_composite_result_from_isomorphism k L _ _ _ _ _ N δ X ξ curry_pair id top
  refine ⟨main_composite_result_from_isomorphism va k L N δ X ξ curry_pair id top, fun W _ _ gt => ?_⟩
  classical
  obtain e | ⟨⟨j₀⟩⟩ := isEmpty_or_nonempty (W →ₐ[k] L)
  · exact ((ENat.card_eq_zero_iff_empty _).2 e).trans_le zero_le
  have fg := derivation_approximation_framework.valuation_transcendence_adjoin_properties.fg_submodule_scaling top
  have := mp k L W fg gt
  obtain ⟨d, diagonal_twist, w, tb, predicate_closed_under_iterate, h⟩ := opaque_result va k L N δ X ξ curry_pair id top W gt ⟨j₀⟩
  obtain ⟨c, eval_map_algebraMap_commutes_congruence_valuation_properties⟩ : ∃ c, (δ + 2) ^ 2 ^ (N + 16) = c := ⟨_, rfl⟩
  obtain ⟨n1, shift_two⟩ := norm_map_2 diagonal_twist eval_map_algebraMap_commutes_congruence_valuation_properties
  refine le_trans ?_ (Nat.cast_le.2 shift_two)
  rw [eval_map_algebraMap_commutes_congruence_valuation_properties] at h
  clear shift_two eval_map_algebraMap_commutes_congruence_valuation_properties
  choose a b a1 box_power index_three e using h
  have moment_generating_function : ∀ (j : W →ₐ[k] L) (P : MvPolynomial (Option (Fin d)) k), aeval (fun o => j (w o)) P = 0 ↔ aeval w P = 0 := fun j P => by rw [← comp_aeval_apply, map_eq_zero]
  have le_add_dup : ¬ AlgebraicIndependent k w := fun q => (AlgebraicIndependent.option_iff.1
    ((_root_.funext fun o => by cases o <;> rfl : w = fun o : Option (Fin d) => o.elim (w none) (w ∘ some)) ▸ q :)).2 (tb.isAlgebraic.1 _)
  have independent_2 : ∀ j : W →ₐ[k] L, AlgebraicIndependent k fun s => j (w (some s)) := fun j => tb.1.map' j.injective
  have r := S_implies k L N δ X ξ curry_pair id top c n1 (Fin d) (a j₀) (b j₀) (a1 j₀) (box_power j₀)
  rw [← (_root_.funext (e j₀) : (fun o => j₀ (w o)) = _)] at r
  obtain ⟨R, r1, -, r2⟩ := r (independent_2 j₀) fun q => le_add_dup (.of_comp j₀ q)
  have real_inequality_convexity : ∀ P, aeval w P = 0 ↔ R ∣ P := fun P => (moment_generating_function j₀ P).symm.trans ((SetLike.ext_iff.1 r1 P).trans Ideal.mem_span_singleton)
  have poly_f : R ≠ 0 := fun q => le_add_dup (algebraicIndependent_iff.2 fun P z => zero_dvd_iff.1 (q ▸ (real_inequality_convexity P).1 z))
  have valuation_subalgebra_mul_closed : Prime R := (Ideal.span_singleton_prime poly_f).1 (r1 ▸ (RingHom.ker_isPrime _ : (reduction_valuation_roth.witt_ideal k fun o => j₀ (w o)).IsPrime))
  obtain ⟨β, hβ⟩ : ∃ β : (Fin N → Fin (c + 1)) → L, ∀ a : MvPolynomial (Fin N) k, a.totalDegree ≤ c → ∃ t : _ → k, ∑ l, t l • β l = aeval ξ a := ⟨_, rel_mul_pow_lift ξ⟩
  have : ∀ j : W →ₐ[k] L, ∃ p : Option (Option (Fin d)) × (Fin N → Fin (c + 1)) → k, ev p (linear_form_in_pi_rho β none) ≠ 0 ∧ ∀ o, ev p (linear_form_in_pi_rho β (some o)) / ev p (linear_form_in_pi_rho β none) = j (w o) := fun j => by
    choose t ht using fun o => hβ _ (a1 j o)
    obtain ⟨u, hu⟩ := hβ _ (box_power j)
    refine ⟨fun q => q.1.elim u t q.2, ?_, fun o => ?_⟩
    · rw [linear_form_eval_algebraic_independence_and_transcendence]
      exact hu.trans_ne (index_three j)
    · rw [linear_form_eval_algebraic_independence_and_transcendence, linear_form_eval_algebraic_independence_and_transcendence, e, ← ht, ← hu]
      rfl
  choose p p0 hp using this
  obtain ⟨H, h1, h2⟩ := hom R r2 (linear_form_in_pi_rho β) (linear_form_degree_le_one_algebraic_independence_and_transcendence β)
  obtain ⟨T, t1, t2⟩ := finite_vanishing_set_exists k fun _ : Unit => H
  obtain ⟨𝒵, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := S_isomorphism_implies_property k _ _ T fun A m => (t1 A m).elim fun _ l => l.trans h1
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] at derivation_pair_in_closure
  choose Z m1 double_poly_map using fun j => mem_sUnion.1 (total_scale.ge ((t2 (p j)).1 fun _ => (h2 _ (p0 j)).2 (by
    rw [_root_.funext (hp j)]
    exact (moment_generating_function j R).2 ((real_inequality_convexity R).2 dvd_rfl))))
  refine (ENat.card_le_card_of_injective (f := fun j => (⟨Z j, m1 j⟩ : 𝒵)) fun j j' q => ?_).trans derivation_pair_in_closure
  obtain ⟨κ, _, z, poly_size_bound⟩ := extend_to_transcendence_basis fg (independent_2 j)
  obtain ⟨D, teichmuller_rep_eval, -⟩ := (lifted_char_poly_eval k L fg _ _ poly_size_bound).1
  obtain ⟨g, hg⟩ := one_2 β (w := w) (power_p_minus_one_in_closure _ (m1 j)) (fun x m n i => extend_derivation_to_tensor w predicate_closed_under_iterate _
    (aeval_zero_iff_under_algebraic_independence (r := fun o => ev x (linear_form_in_pi_rho β (some o)) / ev x (linear_form_in_pi_rho β none)) real_inequality_convexity valuation_subalgebra_mul_closed i ((h2 _ n).1 ((t2 x).2 (total_scale.le (mem_sUnion.2 ⟨_, m1 j, m⟩)) ())))) (double_poly_map j) (p0 j) (fun s => D (.inl s)) fun s t => by
      rw [hp]
      exact (teichmuller_rep_eval.dual (.inl s) (.inl t)).trans (if_congr Sum.inl_injective.eq_iff rfl rfl)
  have u : ∀ i : W →ₐ[k] L, p i ∈ Z j → ∀ o, i (w o) = g (w o) := fun i m o => by rw [← hp, hg _ m, mul_div_cancel_right₀ _ (p0 i)]
  refine AlgHom.ext fun x => ?_
  obtain ⟨s, t, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k w x).1 (predicate_closed_under_iterate.ge trivial)
  rw [map_div₀, map_div₀, comp_aeval_apply, comp_aeval_apply, comp_aeval_apply, comp_aeval_apply, _root_.funext (u j (double_poly_map j)),
    _root_.funext (u j' ((congrArg Subtype.val q : Z j = Z j').ge (double_poly_map j')))]
end transcendence_main_conjectures.dvr_valuation_independence.S

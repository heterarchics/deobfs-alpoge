import Proofs.valuation_covering_conditions
import Proofs.transcendence_degree_bounds_3
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.diophantine_power_bounds.W
open MvPolynomial IntermediateField Set transcendence_main_conjectures.integral_element_degree_bounds
open derivation_approximation_framework (ht)
open reduction_valuation_roth (value_group_of_family)
open transcendence_main_conjectures.W (bounded_by_m E)
theorem diophantine_bound_lemma {b c : ℕ → ℕ} {p q s a : ℕ} (tuple_x : ∀ s, b s ≤ E p s) (cc : ∀ s, c s ≤ E q s) (e : a = s + s + (s + 2) * s ^ s) :
    bounded_by_m 7 (q + (p + (1 + 1 + 1 + 1)) + 1 + 1) s ((a + 1) * c (b a) + 1) := by
  have h : bounded_by_m 7 (0 + 1 + 1 + 1) s a := e ▸ bounded_by_m.add (bounded_by_m.add bounded_by_m.le_of_le_R bounded_by_m.le_of_le_R) (bounded_by_m.mul (bounded_by_m.step_succ bounded_by_m.le_of_le_R) (bounded_by_m.pow bounded_by_m.le_of_le_R bounded_by_m.le_of_le_R))
  exact bounded_by_m.step_succ (bounded_by_m.mul (bounded_by_m.mono (bounded_by_m.step_succ h) (by omega)) (bounded_by_m.ack_le_add_iter (cc _) (bounded_by_m.ack_le_add_iter (tuple_x _) (bounded_by_m.mono h (by omega)))))
theorem basis_2 (prime_factor_vanishing : transcendence_main_conjectures.W.prime_divisor_transfer) (con : transcendence_main_conjectures.W.finite_net_property) (implies_Y : transcendence_main_conjectures.approximation_by_bounded_points) (main_result_implication_coefficient_valuation_bound : transcendence_main_conjectures.linear_form_degree_bound_transcendence_main_conjectures) (main_result_78 : transcendence_main_conjectures.linear_combination_height_bound_transcendence_main_conjectures) (lie : transcendence_main_conjectures.transcendence_basis_height_transfer) (reduction_map_adjoin_preserved : transcendence_main_conjectures.height_multiplicative_transcendence_main_conjectures) (eval_zero_iff_dvd_coefficients_valuation_integral_closure_2 : transcendence_main_conjectures.norm_coefficient_and_degree_property) : transcendence_main_conjectures.W.vector_dominance_inequality := by
  obtain ⟨c₁, k₁, prime_factor_vanishing⟩ := prime_factor_vanishing
  obtain ⟨c₂, k₂, con⟩ := con
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ s, f s = s + s + (s + 2) * s ^ s := ⟨_, fun _ => rfl⟩
  refine ⟨fun s => (f s + 1) * c₂ (c₁ (f s)) + 1, fun s => bounded_by_m.mono (diophantine_bound_lemma k₁ k₂ (hf s)) (by norm_num), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ ac un M hM x x1 top rel U hU
  obtain ⟨n, hn, y, independent_2, Y_sum_component, hh, int⟩ := implies_Y k K (Fin M) x
  have tb := exists_alg_ind_ep_finite_dim independent_2 top int
  rw [Fintype.card_fin] at hn
  rcases isEmpty_or_nonempty (Fin n) with em | ne
  · refine ⟨0, Fin.last _, Fin.last_pos, 0, fun J => ⟨1, one_ne_zero, fun O b p => ?_⟩⟩
    obtain ⟨-, -, u, i, d, -⟩ := p
    exact ((d.1.isEmpty_iff_isAlgebraic.2 (tb.isEmpty_iff_isAlgebraic.1 em)).false i).elim
  have s0 : 0 < s := (Fin.pos_iff_nonempty.2 ne).trans_le (hn.trans hM)
  have fr := (restrict_total_degree_finrank_bound tb top Y_sum_component hn rel).trans (Nat.pow_le_pow_right s0 hM)
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin s → Fin M) × Fin s → MvPolynomial (Fin s) K, μ = fun j => C (∏ a, x (j.1 a)) * X j.2 := ⟨_, rfl⟩
  obtain ⟨N, state_type_bounded_approximation_arrays, hN⟩ := main_result_implication_coefficient_valuation_bound k K fg (Fin n) ac ne (Fin s) y tb _ μ s fun j => by
    rw [hμ]
    refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]), fun O o => val_polynomial_le_gal fun α => (monomial_coeff_val_bound _ _ _).trans ?_⟩
    rw [map_prod, ← hh O o]
    exact (Finset.prod_le_pow_card _ _ _ fun a _ => derivation_approximation_framework.valuation_le_height x O _).trans_eq (by simp)
  replace state_type_bounded_approximation_arrays : N.totalDegree ≤ f s := state_type_bounded_approximation_arrays.trans ((Nat.mul_le_mul_left _ fr).trans (hf s ▸ Nat.le_add_left _ _))
  have cd : Fintype.card (Fin s) + Fintype.card (Fin n) + Fintype.card ((Fin s → Fin M) × Fin s) ≤ f s := by
    have := Nat.pow_le_pow_left hM s
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, hf]
    nlinarith
  choose m hm X e cut im using prime_factor_vanishing (f s) k _ _ _ N cd state_type_bounded_approximation_arrays
  choose S Sc hS using fun δ => con (c₁ (f s)) k un (m δ) (hm δ) (X δ) (cut δ)
  choose b hb using fun δ => encard_le_fintype_cover (Sc δ)
  have alg_indep_hyp : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y) :=
    independent_2.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K _).injective
  have key : ∀ i, ∃ p : Fin (f s + 1) × Fin (c₂ (c₁ (f s))), respects_quadratic_scaling k y (∑ l, C (U i l) * MvPolynomial.X l) (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) ∧
      respects_quadratic_scaling k y (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) (∑ l, C (U i l) * MvPolynomial.X l) := fun i => by
    obtain ⟨t, lift_upper_half_plane⟩ := linear_comb_expansion (hU i).2
    rw [← hμ] at lift_upper_half_plane
    obtain ⟨δ, dg⟩ := (eval_zero_iff_dvd_coefficients_valuation_integral_closure_2 k K fg _ ac ne _ y tb _).2.1 (linear_poly_ne_zero (hU i).1)
    rw [← lift_upper_half_plane] at dg ⊢
    obtain ⟨δ', le, h⟩ := exists_factor_nonzero_map alg_indep_hyp (hN t) dg
    obtain ⟨z, hz, rfl⟩ := (im δ').ge h
    obtain ⟨z', hz', l⟩ := hS _ z hz
    obtain ⟨r, rfl⟩ := hb _ hz'
    exact ⟨(⟨δ', Nat.lt_succ_of_le (le.trans state_type_bounded_approximation_arrays)⟩, r), equivariant_ineq_embedding alg_indep_hyp hN (im δ').le
      (fun x x' => main_result_78 k K fg _ ac ne _ y tb _ _ _ δ' x x') l⟩
  choose p hp using key
  obtain ⟨i, j, nat_log_eval, e⟩ : ∃ i j, i < j ∧ p i = p j := by
    obtain ⟨i, j, nat_log_eval, e⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    exact nat_log_eval.lt_or_gt.elim (⟨i, j, ·, e⟩) (⟨j, i, ·, e.symm⟩)
  obtain ⟨g, hg⟩ := (hp j).1.trans (e ▸ (hp i).2)
  refine ⟨i, j, nat_log_eval, g, fun J => ?_⟩
  obtain ⟨φ, phi_is_nonzero, h⟩ := hg J
  refine ⟨φ, phi_is_nonzero, fun O b pd => ?_⟩
  have valuation_span_power_height_bound := lie k K fg σ _ _ x y x1 tb hh O b pd
  have := h O valuation_span_power_height_bound
  rwa [gauss_val_pow reduction_map_adjoin_preserved, gauss_val_pow reduction_map_adjoin_preserved, gauss_val_linear_eq_sup, gauss_val_linear_eq_sup, ← hh O valuation_span_power_height_bound.1] at this
end transcendence_main_conjectures.diophantine_power_bounds.W

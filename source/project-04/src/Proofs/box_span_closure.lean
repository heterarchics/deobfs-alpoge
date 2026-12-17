import Proofs.derivations_tau_algebraicity
import Proofs.minimal_weight_series

set_option autoImplicit false
namespace derivation_approximation_framework.minimal_weight_series
open MvPowerSeries Set
section
variable {k F K σ ι : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Fintype ι] (τ : F →ₐ[k] MvPowerSeries σ F) {U U' W : Set K} {s s' : MvPowerSeries σ K}
theorem coeff_map_membership (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : linear_combination_tau τ u c ∈ poly_degree_bound_structure τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem co (u : ι → K) (c : ι → F) (α : σ →₀ ℕ) : coeff α (linear_combination_tau τ u c) = ∑ i, u i * algebraMap F K (coeff α (τ (c i))) := by
  simp only [linear_combination_tau, map_sum, coeff_C_mul, coeff_map]
theorem constant_in_span {u : K} (h : u ∈ U) : C u ∈ poly_degree_bound_structure τ U := by
  have := coeff_map_membership τ (fun _ : Unit => u) (fun _ => 1) fun _ => h
  rwa [linear_combination_tau, Fintype.sum_unique, map_one, map_one, mul_one] at this
variable {τ}
theorem product_in_span_minimal_weight_series (a : s ∈ poly_degree_bound_structure τ U) (b : s' ∈ poly_degree_bound_structure τ U') (h : ∀ u ∈ U, ∀ u' ∈ U', u * u' ∈ W) : s * s' ∈ poly_degree_bound_structure τ W := by
  obtain ⟨n, u, c, p, rfl⟩ := a
  obtain ⟨n', u', c', q, rfl⟩ := b
  refine (congrArg (· ∈ poly_degree_bound_structure τ W) ?_).mp (coeff_map_membership τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) (fun p => c p.1 * c' p.2) fun i => h _ (p ⟨_, rfl⟩) _ (q ⟨_, rfl⟩))
  simp only [linear_combination_tau, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
end

variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] {U : Submodule k K} {N : ℕ}
theorem index_three (n : U ≠ ⊥) : Box k k (U : Set K) N := by
  obtain ⟨u, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  have l : unique_min_weight_coeff (Empty.elim : Empty → ℕ) (C u) 0 := constant_is_minimal_weight n
  exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, Algebra.ofId k _, Empty.elim, 0, ⟨⟨fg_top_has_transcendence_basis.2, fg_top_has_transcendence_basis.1, fun i => i.elim⟩, constant_coeff_of_id, fun _ i => i.elim⟩, fun i => i.elim,
    C u, constant_in_span _ m, l⟩
theorem box_power [CharZero K] (b : Box k F (U : Set K) N) (j N' : ℕ) (h : N' ≤ j * N) : Box k F ((U ^ j :) : Set K) N' := by
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  replace l : unique_min_weight_coeff ω s γ := l
  obtain ⟨δ, d1, d2⟩ := card_le_pow_self (fun i => (w i).2) h
  have a : ∀ j, ∃ s ∈ poly_degree_bound_structure τ ((U ^ j :) : Set K), unique_min_weight_coeff ω s (j • γ) := fun j => by
    induction j with
    | zero => rw [zero_nsmul]; exact ⟨C 1, constant_in_span τ (Submodule.one_le.1 (pow_zero U).ge), constant_is_minimal_weight one_ne_zero⟩
    | succ j ih =>
      obtain ⟨s', m', l'⟩ := ih
      rw [succ_nsmul, pow_succ]
      exact ⟨s' * s, product_in_span_minimal_weight_series m' m fun _ a _ b => Submodule.mul_mem_mul a b, l'.mul l⟩
  obtain ⟨s', m', l'⟩ := low (S := poly_degree_bound_structure τ ((U ^ j :) : Set K)) (by
    rintro _ ⟨n, u, c, p, rfl⟩ i
    refine ⟨linear_combination_tau τ u fun a => D i (c a), ⟨n, u, fun a => D i (c a), p, rfl⟩, fun α => ?_⟩
    rw [co, co, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [T.shift_deriv, map_mul, map_add, map_natCast, map_one, mul_left_comm]) d2 (a j)
  exact ⟨σ, inferInstance, inferInstance, t, D, τ, ω, δ, T, fun i => ⟨(w i).1, d1 i⟩, s', m', l'⟩
theorem box_scalar_multiple (b : Box k F (U : Set K) N) (c : K) (n : c ≠ 0) (U' : Set K) (h : ∀ u ∈ U, c * u ∈ U') : Box k F U' N := by
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  have l' := (constant_is_minimal_weight (ω := ω) n).mul (s' := s) (γ' := γ) l
  rw [zero_add] at l'
  exact ⟨σ, inferInstance, inferInstance, t, D, τ, ω, γ, T, w, C c * s, product_in_span_minimal_weight_series (constant_in_span τ (mem_singleton c)) m fun _ e u q => by rw [mem_singleton_iff.1 e]; exact h u q, l'⟩

theorem valuation_membership_combination (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (rel : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) (binomial_matrix_filtration_bounds_and_binomial_weights : derivation_approximation_framework.main_conjecture_derivation_approximation_framework) : derivation_approximation_framework.box_closure_properties := by
  intro k F K _ _ _ _ _ _ _ _ U N
  have := char_zero_extension k K
  refine ⟨index_three, fun b => ⟨box_power b, box_scalar_multiple b, ?_⟩⟩
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  replace l : unique_min_weight_coeff ω s γ := l
  rintro F' _ _ _ _ _ _ U' ⟨σ', _, _, t', D', τ', ω', γ', T', w', _, ⟨n', u', c', p', rfl⟩, l'⟩
  obtain ⟨M, hM⟩ := exists_gt (Finsupp.weight ω' γ')
  have M0 : 0 < M := (Nat.zero_le _).trans_lt hM
  replace l' : unique_min_weight_coeff ω' (linear_combination_tau τ' u' c') γ' := l'
  obtain ⟨n, u, c, p, rfl⟩ := m
  have := char_zero_extension k F'
  have fg : field_extension_finitely_generated k F' := field_extension_finitely_generated.trans T.fg T'.fg
  obtain ⟨E, teichmuller_rep_eval, -⟩ := (lifted_char_poly_eval k F' fg (σ ⊕ σ') _ (transcendence_basis_glue T.tb T'.tb)).1
  obtain ⟨θ, Θ⟩ := (binomial_matrix_filtration_bounds_and_binomial_weights.1 k F' fg _ _ E teichmuller_rep_eval).1
  have r := (rel k F F' _ σ' _ E D' .inr teichmuller_rep_eval T'.totangent_space_structure (by
    rintro (i | i) h
    exacts [⟨t i, rfl⟩, (h ⟨i, rfl⟩).elim])).1
  have e1 := swap_sum_components .inl (algebraMap F F') (τ := τ) (τ' := θ) (D := fun i => D i) (D' := fun i => E i) T.const Θ.const T.shift_deriv Θ.shift_deriv fun i => decode_integer_from_nat T.tb (D i) (E (.inl i)) fun j =>
    (teichmuller_rep_eval.dual (.inl i) (.inl j)).trans (by
      rw [T.dual, apply_ite (algebraMap F F'), map_one, map_zero]
      exact if_congr Sum.inl_injective.eq_iff rfl rfl)
  have e2 : ∀ α f, coeff (Finsupp.embDomain .inr α) (θ f) = coeff α (τ' f) := swap_sum_components .inr (RingHom.id F') (τ := τ') (τ' := θ) (D := fun i => D' i) (D' := fun i => E i) T'.const Θ.const T'.shift_deriv Θ.shift_deriv r
  choose q a x hx using fun i => Submodule.mem_span_set'.1 (p' ⟨i, rfl⟩)
  have L1 := l.pair_shift .inl (ω' := Sum.elim (fun i => M * ω i) ω') (t := linear_combination_tau θ u fun i => algebraMap F F' (c i)) M0 (fun _ => rfl)
    (fun α => by
      rw [co, co]
      exact Finset.sum_congr rfl fun i _ => by rw [e1, ← IsScalarTower.algebraMap_apply]) (by
      rintro β (i | i) h z y
      · exact (h ⟨i, rfl⟩).elim
      refine (y ((co _ _ _ _).trans (Finset.sum_eq_zero fun b _ => ?_))).elim
      rw [existence_nonzero_denominator (i := .inr i) (fun α => ?_) z, map_zero, mul_zero]
      rw [← Θ.shift_deriv, show E (.inr i) _ = 0 from (r i _).trans ((D' i).map_algebraMap (c b)), map_zero θ])
  have L2 := l'.pair_shift .inr (ω' := Sum.elim (fun i => M * ω i) ω') (t := linear_combination_tau θ (fun b : Σ i, Fin (q i) => (x b.1 b.2 : K)) fun b => algebraMap F F' (a b.1 b.2) * c' b.1) one_pos
    (fun i => (one_mul (ω' i)).symm) (fun α => by
      rw [co, co, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hx i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e2, map_mul τ', τ'.commutes, MvPowerSeries.algebraMap_apply, coeff_C_mul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_left_comm, mul_assoc]) (by
      rintro β (i | i) h - -
      · exact (one_mul _).trans_lt (hM.trans_le (Nat.le_mul_of_pos_right M (w i).1))
      · exact (h ⟨i, rfl⟩).elim)
  refine ⟨σ ⊕ σ', inferInstance, inferInstance, _, E, θ, Sum.elim (fun i => M * ω i) ω', Finsupp.embDomain .inl γ + Finsupp.embDomain .inr γ', Θ, ?_, _,
    product_in_span_minimal_weight_series (U := U) (U' := U') (coeff_map_membership θ u (fun i => algebraMap F F' (c i)) fun i => p ⟨i, rfl⟩)
      (coeff_map_membership θ (fun b : Σ i, Fin (q i) => (x b.1 b.2 : K)) (fun b => algebraMap F F' (a b.1 b.2) * c' b.1) fun b => (x b.1 b.2).2) fun _ a _ b => Submodule.mul_mem_mul a b, L1.mul L2⟩
  rintro (i | i)
  · exact ⟨Nat.mul_pos M0 (w i).1, ((joint_filter γ γ').1 i).trans (w i).2⟩
  · exact ⟨(w' i).1, ((joint_filter γ γ').2 i).trans (w' i).2⟩
end derivation_approximation_framework.minimal_weight_series

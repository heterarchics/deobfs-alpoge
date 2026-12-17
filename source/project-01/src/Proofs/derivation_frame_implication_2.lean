import Proofs.bounded_integral_coefficients
import Proofs.bounded_growth_bilinear
set_option autoImplicit false

open derivation_frame_existence.approximation_hypotheses_valuation_definitions MvPolynomial in
theorem derivation_frame_existence.main_implication_chain_4 : derivation_frame_existence.nullstellensatz_certificates_exist → derivation_frame_existence.subst_operational_identities → derivation_frame_existence.valuation_theoretic_facts → derivation_frame_existence.scaling_to_integral_coefficients := by
  intro el pointwise_subset_of_family_eq interleave_sequences_arithmetical_definability n d r d2
  obtain ⟨e⟩ := el n d
  obtain ⟨c₁, h₁⟩ := teichm_ller_lift fun l => modular_product_norm_decay_bound (Fin n) (e.φ l)
  obtain ⟨c₂, h₂⟩ := teichm_ller_lift fun p : Fin e.s × Fin n × Fin n => complex_norm_inequality_upper_half_plane (e.G p.1 p.2.1 p.2.2)
  obtain ⟨c, c0, l₁, l₂⟩ : ∃ c, 1 ≤ c ∧ c₁ ≤ c ∧ c₂ ≤ c := ⟨c₁ + c₂ + 1, by omega, by omega, by omega⟩
  refine ⟨(n + 1) * c ^ (r + 1) + ((bounded_multi_indices n d).card * d + 1) * c * (r + 1), fun L _ _ F H hr H1 hom sum_is_type_fn sz => ?_⟩
  obtain ⟨b, index_three, box_power, box_scalar_multiple⟩ := den (by omega) hom fun α => (sz α).1
  obtain ⟨M, hM⟩ : ∃ M, M = H ^ ((bounded_multi_indices n d).card * d + 1) := ⟨_, rfl⟩
  have exp_half_product : 1 ≤ M := hM ▸ one_le_pow₀ H1
  have base_implies_main_prop : M ≤ c * M ^ c := by simpa using mono exp_half_product c0 c0
  have symmetry_condition := exp_half_product.trans base_implies_main_prop
  have h_pow_le_mul : (c * M ^ c) ^ (r + 1) ≤ (n + 1) * (c * M ^ c) ^ (r + 1) := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
  have T := mono H1 (Nat.le_add_right ((n + 1) * c ^ (r + 1)) (((bounded_multi_indices n d).card * d + 1) * c * (r + 1))) (Nat.le_add_left _ _)
  rw [pow_mul H, pow_mul H, ← hM, Nat.cast_mul, Nat.cast_succ n, Nat.cast_pow, mul_assoc, ← mul_pow] at T
  have u0 : (b : L) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 index_three.ne')
  have co : ∀ (ι : L →+* ℂ) α, ‖(map ι (C ((b : L) ^ d) * F)).coeff α‖ ≤ M := fun ι α => by
    rw [coeff_map, coeff_C_mul, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, hM, pow_succ, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ b.cast_nonneg box_power d) ((sz α).2 ι) (norm_nonneg _) (by positivity)
  have subspace_rank_closure : nondegenerate_polynomial (C ((b : L) ^ d) * F) := fun k _ φ x a g => by
    have z := (_root_.map_ne_zero φ).2 u0
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, mul_eq_zero, z, false_or] at a g
    exact sum_is_type_fn k φ x a g
  have it : ∀ α, IsIntegral ℤ ((C ((b : L) ^ d) * F).coeff α) := fun α => by rw [coeff_C_mul]; exact box_scalar_multiple α
  have hom' := hom.C_mul ((b : L) ^ d)
  refine ⟨b, ?_⟩
  generalize C ((b : L) ^ d) * F = F' at co subspace_rank_closure it hom' ⊢
  obtain ⟨l, kronecker_delta_index⟩ := e.ne L F' (Nat.cast_ne_zero.2 (by omega)) hom' subspace_rank_closure
  have coeffs_in_subring_eventually_holds : ∀ ψ, IsIntegral ℤ (val F' ψ) := fun ψ =>
    show eval₂ (Int.castRingHom L) (fun α => F'.coeff α) ψ ∈ integralClosure ℤ L from eval₂_mem (fun _ _ => intCast_mem _ _) it
  have value_group_invariant_under_reindexing := fun ι : L →+* ℂ => ((pointwise_subset_of_family_eq n L F').2.2.2.2.2.1 ℂ ι).2.2.2.1
  have bound_n_H : ∀ ι : L →+* ℂ, ‖ι (val F' (e.φ l))‖ ≤ c * M ^ c := fun ι => by
    rw [← value_group_invariant_under_reindexing ι]
    exact (h₁ l).le l₁ _ 0 M exp_half_product (co ι) (by simp)
  obtain ⟨D, norm_quotient_bound, ⟨z, integer_iterate, hz⟩, hD⟩ := hermitian_norm hr (coeffs_in_subring_eventually_holds _) kronecker_delta_index symmetry_condition bound_n_H
  refine ⟨D, index_three, norm_quotient_bound, ?_, it, fun O x mem_valuation_subring ⟨i, hi⟩ => ?_, fun ι => ⟨fun α => (co ι α).trans (base_implies_main_prop.trans ((le_self_pow₀ symmetry_condition r.succ_ne_zero).trans (h_pow_le_mul.trans T))),
    braid_vector (fun j => (hom'.map ι).pderiv) (by omega) (by positivity) fun x i x1 exists_measurable => ?_⟩⟩
  · obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
    refine (hD ι).trans (le_trans ?_ (h_pow_le_mul.trans T))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (bound_n_H ι) (by positivity)
  · have io : ∀ y : L, IsIntegral ℤ y → y ∈ O := fun y h => (interleave_sequences_arithmetical_definability.1 L 1 y one_pos).2 ⟨0, by rwa [pow_zero, one_mul]⟩ O (by rw [Nat.cast_one, map_one])
    have q := congrArg (fun P => O.valuation (eval x P)) (e.cert L F' hom' l i)
    simp only [map_mul, map_pow, eval_C, eval_X, hi, one_pow, mul_one, map_sum] at q
    by_contra g
    have s := O.valuation.map_sum_lt (s := Finset.univ) (f := fun j => eval x (map (val F') (e.G l i j)) * eval x (pderiv j F'))
      ((_root_.map_ne_zero O.valuation).2 (Nat.cast_ne_zero.2 norm_quotient_bound.ne' : (D : L) ≠ 0)) fun j _ => by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (eval_mem (fun a _ => by rw [coeff_map]; exact io _ (coeffs_in_subring_eventually_holds _)) mem_valuation_subring))).trans_lt
          (not_le.1 fun a => g ⟨j, a⟩)
    rw [← q, hz, map_mul] at s
    exact s.not_ge (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (io z integer_iterate)))
  · have q := congrArg (eval x) (e.cert ℂ (map ι F') (hom'.map ι) l i)
    simp only [map_mul, map_pow, eval_C, eval_X, exists_measurable, one_pow, mul_one, map_sum, value_group_invariant_under_reindexing] at q
    have s : ‖ι (val F' (e.φ l))‖ ≤ ∑ _j : Fin n, c * M ^ c * ‖fun j => eval x (pderiv j (map ι F'))‖ := by
      rw [q]
      refine norm_sum_le_of_le _ fun j _ => (norm_mul_le _ _).trans (mul_le_mul ((h₂ (l, i, j)).le l₂ _ x M exp_half_product (co ι) x1) ?_ (norm_nonneg _) (by positivity))
      exact norm_le_pi_norm (fun j => eval x (pderiv j (map ι F'))) j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    refine le_trans ?_ (mul_le_mul_of_nonneg_right T (norm_nonneg _))
    refine (((Nat.one_le_cast (α := ℝ)).2 norm_quotient_bound).trans (hD ι)).trans ((mul_le_mul_of_nonneg_right s (by positivity)).trans ?_)
    have t0 := mul_nonneg (pow_nonneg (zero_le_one.trans symmetry_condition) (r + 1)) (norm_nonneg fun j => eval x (pderiv j (map ι F')))
    generalize (c : ℝ) * M ^ c = B at t0 ⊢
    rw [pow_succ] at t0 ⊢
    linarith

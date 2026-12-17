import Proofs.hilbert_irreducibility_bound
import Proofs.homogeneous_poly_height_bound

set_option autoImplicit false
namespace parametrization_bound_main_framework.structured_decomposition_partition
open MvPolynomial reduction_valuation_roth E291425 Matrix transcendence_bounded_freeness hilbert_function_degree_bounds hilbert_function_degree_bounds.C.approximation_maps_construction bounded_height_framework_2.V.primcodable_structure NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness

theorem tower_bound_170 (g : ℕ) : T 170 (T (50 * T 8 g) (T 8 g)) ≤ W g := (tower_le_monotone le_rfl).trans ((tower_function_upper_bound _ _).trans (iterate_monotone_approximation_growth_bounds (by
  have a := sq_le_two_pow_approximation_growth_bounds (shifted_iterate_satisfies_predicate 8 g)
  have b := Nat.mul_le_mul_right (T 8 g) (show 65536 ≤ T 8 g from shifted_iterate_satisfies_predicate 8 g)
  have c : 65536 ≤ T 8 g := shifted_iterate_satisfies_predicate 8 g
  exact le_trans (by omega) (a.trans_eq (tower_succ_recurrence 8 _).symm)) 1))
theorem main_result_6_2 (al : master_axioms) (main_bounded_result : zero_set_volume_bound) (lo : hypothesis_b_height_bound_dynamical_systems) {L κ Λ I : Type} [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype I] {n g : ℕ}
    {D} {w : κ → L} {S : Fin (n + 1) → κ} (lam : Λ → ℚ) (a : I → L) (c : dual_transcendence_basis_transcendence_bounded_freeness ℚ D (w ∘ S)) (h : B.smooth_nonvanishing_theta_structure g (w ∘ S) w) (k : card I ≤ g + g)
    (t : ∀ i, constructed_bound ℚ (T 8 g) (w ∘ S) (a i)) : ∃ (U Λ' : Type) (_ : Fintype U) (_ : Fintype Λ') (mu : Λ' → ℚ)
      (u : Option U → Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Λ ⊕ Λ') ℤ) (j : Option U → L),
      card (Option U) + card Λ' ≤ T 6 (T (50 * T 8 g) (T 8 g)) ∧ (∀ β i, bounded_height_number_field_conditions (T 6 (T (50 * T 8 g) (T 8 g))) (u β i)) ∧
      (∀ i, u none i = X (inl i)) ∧ (∀ β, j β ≠ 0 ∧ j β = ev (w ∘ S) (fun l => ((Sum.elim lam mu l : ℚ) : L))
        (of fun a i => pderiv (inl a) (u β i)).det / ev (w ∘ S) (fun l => ((Sum.elim lam mu l : ℚ) : L)) (∏ i, u β i)) ∧
      ∀ (γ : I) (e l : ℕ) (s : Fin l → I), 0 < e → a γ ≠ 0 → is_regular_at_valuation_homogeneous_polynomials_3 D (a γ) e (value_group_of_family · fun k => a (s k)) → ∃ k₀, ∀ O, Over ℚ O →
        (∀ β k, j β ^ e * a (s k) / a γ ^ e ∈ O) → O.valuation (j none ^ e * a (s k₀) / a γ ^ e) = 1 ∧ ∀ i, O.valuation (w (S i)) = 1 := by
  classical
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  have residual_vector : ∀ i, w (S i) ≠ 0 := fun i => h.1.ne_zero i
  have a0 : ∀ j, Le j (T 0 g) g := fun j => Le.le_of_le_R (shifted_iterate_le_self 0 g)
  have analytic_zeta_polynomial_dependence_result : g + g + (g + g) ≤ T 8 g := T_inequality_via_sum_indices 2 0 (((a0 0).add (a0 0)).add ((a0 0).add (a0 0)))
  have ty : ∀ i, constructed_bound ℚ (T 8 g) (w ∘ S) (w (S i)) := fun i => by
    simpa only [ev_X_inl, map_one, div_one] using ratio_of_evaluations_is_algebraic al h (by omega) lam (monotone_in_degree_ball_containment_valuation_properties (by omega) (X_degree_one (inl (S i)))) (monotone_in_degree_ball_containment_valuation_properties g.zero_le valuation_one_ball_containment_valuation_properties) (by simp)
  obtain ⟨U, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := lo ℚ L n D _ c (T 8 g) (Finset.univ.image (Sum.elim a (w ∘ S))) ⟨h.1, by
    have := Finset.card_image_le (s := Finset.univ) (f := Sum.elim a (w ∘ S))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    rw [Fintype.card_fin, Fintype.card_coe]; omega, fun b => by
      obtain ⟨_ | _, -, e⟩ := Finset.mem_image.1 b.2
      exacts [(congrArg (constructed_bound ℚ _ _) e).mp (t _), (congrArg (constructed_bound ℚ _ _) e).mp (ty _)]⟩
  have gt_implies_trivial_gt : g ≤ T (50 * T 8 g) (T 8 g) := (shifted_iterate_le_self 8 g).trans (shifted_iterate_le_self _ _)
  generalize T (50 * T 8 g) (T 8 g) = d at u1 primrec_snd_unpair gt_implies_trivial_gt ⊢
  choose m hm using fun (u : U) i => rational_poly_as_monomial_sum ((primrec_snd_unpair u u.2).2 i) (w ∘ S)
  have d0 : ∀ j, Le j (T 0 d) (d + 1) := fun j => Le.le_of_le_R ((Nat.add_le_add_left (show 1 ≤ 65536 by norm_num) d).trans (iterate_ge_self_approximation_growth_bounds 0 _))
  have d1 : ∀ j, Le j (T 0 d) (n + 1) := fun j => (d0 j).Le_antitone (by omega)
  have d2 : ∀ j, Le j (T 0 d) (U.card + 1) := fun j => (d0 j).Le_antitone (by omega)
  have pattern_combine_with_sequence : normalized_jacobian_ratio D (w ∘ S) = (∏ i, w (S i))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← det_diagonal]
    exact congrArg det (Matrix.ext fun a i => by rw [of_apply, c.dual, diagonal_apply]; split_ifs with e <;> simp [e])
  have j_sigma_mul_epsilon_sigma : ∀ {Λ : Type} (lam : Λ → ℚ) (u : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Λ) ℤ) v,
      (∀ i, ev (w ∘ S) (fun l => (lam l : L)) (u i) = v i) → normalized_jacobian_ratio D v = ev (w ∘ S) (fun l => (lam l : L))
        (of fun a i => pderiv (inl a) (u i)).det / ev (w ∘ S) (fun l => (lam l : L)) (∏ i, u i) := fun lam u v e => by
    rw [← det_of_div_ring_hom, ← _root_.funext e]
    exact congrArg det (Matrix.ext fun a i => congrArg (· / _) (shift_deriv (D a) (c.dual a) lam _))
  refine ⟨U, U × Fin (n + 1) × (Fin (n + 1) → Fin (d + 1)), inferInstance, inferInstance, fun i => m i.1 i.2.1 i.2.2,
    fun β i => β.elim (X (inl i)) fun u => log2_color_count (fun μ => X (inr (inr (u, i, μ)))) fun l => X (inl l),
    fun β => β.elim (normalized_jacobian_ratio D (w ∘ S)) fun u => normalized_jacobian_ratio D fun i => aeval (w ∘ S) (u.1 i), ?_, ?_, fun _ => rfl, ?_, fun γ e l s e0 z r => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ]
    exact T_inequality_via_sum_indices 5 0 ((d2 _).add (((d2 _).Le_antitone (Nat.le_succ _)).mul ((d1 _).mul ((d0 0).pow (d1 0)))))
  · rintro (_ | u) i <;> simp only [Option.elim, log2_color_count]
    · exact monotone_in_degree_ball_containment_valuation_properties (le_trans (by norm_num) (shifted_iterate_satisfies_predicate 6 d)) (X_degree_one _)
    refine monotone_in_degree_ball_containment_valuation_properties ?_ (valuation_finsum_finprod fun μ => valuation_mul_ball_containment_valuation_properties (X_degree_one _) (valuation_finsum_finprod fun l => monotone_in_degree_ball_containment_valuation_properties ((mul_one _).trans_le (μ l).2.le) (valuation_pow_ball_containment_valuation_properties (X_degree_one _) _)).2).1
    simp only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    exact T_inequality_via_sum_indices 3 0 ((Le.add Le.le_of_le_default ((d1 0).mul (d0 0))).add ((d0 0).pow (d1 0)))
  · rintro (_ | u) <;> simp only [Option.elim]
    · exact ⟨pattern_combine_with_sequence.trans_ne (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => residual_vector i)), j_sigma_mul_epsilon_sigma _ _ _ (ev_X_inl _ _)⟩
    exact ⟨(primrec_snd_unpair u u.2).1, j_sigma_mul_epsilon_sigma _ _ _ fun i => (weighted_monomial_sum_ring_hom _ _ _).trans (by simp only [ev_X_inl, ev_X_inr]; exact hm u i)⟩
  have un : ∀ O, Over ℚ O → (∀ (u : U) k, (normalized_jacobian_ratio D fun i => aeval (w ∘ S) (u.1 i)) ^ e * a (s k) / a γ ^ e ∈ O) →
      ∀ i, Sum.elim a (w ∘ S) i ≠ 0 → O.valuation (Sum.elim a (w ∘ S) i) = 1 := fun O o p i q => by_contra fun v => by
    have f := fun i => Finset.mem_image_of_mem (Sum.elim a (w ∘ S)) (Finset.mem_univ i)
    obtain ⟨u, b, x⟩ := witt_vector_generator_root_height_bounds_3_2 O o ⟨_, f i, q, v⟩
    have J := pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 (primrec_snd_unpair u b).1)) e
    refine (x _ (f (inl γ)) e l _ e0 (fun k => f (inl (s k))) r).not_ge ((le_div_iff₀' J).1 (Finset.sup_le fun k _ =>
      (le_div_iff₀' J).2 ?_))
    have := (O.valuation_le_one_iff _).2 (p ⟨u, b⟩ k)
    rwa [map_div₀, map_mul, map_pow, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 z)) e)] at this
  obtain ⟨k₀, var_index_eq⟩ : ∃ k, a (s k) ≠ 0 := by_contra fun q => by
    obtain ⟨Q, -, p⟩ := main_bounded_result ℚ L _ _ (T 8 g) _ (w ∘ S) ⟨h.1, by rw [Fintype.card_fin]; omega, ty⟩ {0} fun O o _ =>
      ⟨0, Finset.mem_singleton_self _, un O o (fun u k => by
        rw [not_not.1 (not_exists.1 q k), mul_zero, zero_div]; exact zero_mem _) (inr 0) (residual_vector 0)⟩
    simpa using congrArg constantCoeff (h.1 (show aeval (w ∘ S) (X 0 * Q 0) = aeval (w ∘ S) (1 : MvPolynomial _ ℚ) by simpa using p))
  refine ⟨k₀, fun O o p => ?_⟩
  have v := un O o fun u => p (some u)
  have y : ∀ i, O.valuation (w (S i)) = 1 := fun i => v (inr i) (residual_vector i)
  exact ⟨by simp [pattern_combine_with_sequence, map_prod, y, show O.valuation (a γ) = 1 from v (inl γ) z, show O.valuation (a (s k₀)) = 1 from v (inl _) var_index_eq], y⟩

end
end parametrization_bound_main_framework.structured_decomposition_partition

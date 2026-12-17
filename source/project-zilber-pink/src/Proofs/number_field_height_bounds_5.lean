import Proofs.automorphic_transfer_hypotheses_3
import Proofs.galois_stable_family_valuation
import Proofs.sequence_convergence
import Proofs.height_bound_estimates_2
import Proofs.normalized_height_bounds
import Proofs.cyclotomic_height_bounds_2
import Proofs.deformation_positive_definite

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.is_compatible_galois_descent_and_valuation_bounds
open Filter MvPolynomial Height almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z.OpSubgroupStructure almost_complex_lattice_automorphic.Z.spectral_gap_data
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions scaling_factor_existence ht inner_derivation_mod quotient_ker_one_minus_sigma_mod_range conj_implies_same_norm same_norm_implies_conj frobenius_twist_norm ht_nonneg_height_degree_bounds_3)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport (recursive_sequence_def normalized_log_height_nonneg_ultrametric_germ_davenport normalized_height_embedding_invariant component_height_bounded_by_tuple_height)
variable {κ : Type} [Fintype κ]

section
variable {k : vector_field_and_frame_conditions} [NumberField k] (x y : k)
theorem zero_linear_map : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
theorem preserves_form_mul : recursive_sequence_def (x * y) ≤ recursive_sequence_def x + recursive_sequence_def y := (div_le_div_of_nonneg_right (logHeight₁_mul_le x y) zero_linear_map.le).trans_eq (add_div _ _ _)
theorem height_div_le_add_height_bound_number_field : recursive_sequence_def (x / y) ≤ recursive_sequence_def x + recursive_sequence_def y := by
  rw [div_eq_mul_inv]
  exact (preserves_form_mul _ _).trans_eq (by simp only [recursive_sequence_def, logHeight₁_inv])
theorem height_add_le_log2_add_height_bound_number_field : recursive_sequence_def (x + y) ≤ Real.log 2 + recursive_sequence_def x + recursive_sequence_def y := (div_le_div_of_nonneg_right (logHeight₁_add_le x y) zero_linear_map.le).trans_eq (by
  rw [NumberField.totalWeight_eq_finrank, add_div, add_div, mul_div_cancel_left₀ _ zero_linear_map.ne']; rfl)
end
theorem height_aeval_bounded (h0 : quotient_ker_one_minus_sigma_mod_range) (P : MvPolynomial κ ℚ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : vector_field_and_frame_conditions) [NumberField k] (w : κ → k),
    recursive_sequence_def (aeval w P) ≤ c * (ht w + 1) := by
  have l := Real.log_nonneg one_le_two
  induction P using MvPolynomial.induction_on with
  | C q =>
    haveI : NumberField (⊥ : vector_field_and_frame_conditions) := {}
    refine ⟨recursive_sequence_def (q : (⊥ : vector_field_and_frame_conditions)), normalized_log_height_nonneg_ultrametric_germ_davenport _, fun k _ w => (normalized_height_embedding_invariant h0 (by simp)).trans_le (le_mul_of_one_le_right (normalized_log_height_nonneg_ultrametric_germ_davenport _) ?_)⟩
    linarith [ht_nonneg_height_degree_bounds_3 w]
  | add p q hp hq =>
    obtain ⟨⟨c, c0, hp⟩, c', c1, hq⟩ := And.intro hp hq
    refine ⟨Real.log 2 + c + c', by linarith, fun k _ w => ?_⟩
    rw [map_add]
    nlinarith [height_add_le_log2_add_height_bound_number_field (aeval w p) (aeval w q), hp k w, hq k w, ht_nonneg_height_degree_bounds_3 w]
  | mul_X p i hp =>
    obtain ⟨c, c0, hp⟩ := hp
    refine ⟨c + 1, by linarith, fun k _ w => ?_⟩
    rw [map_mul, aeval_X]
    linarith [preserves_form_mul (aeval w p) (w i), hp k w, component_height_bounded_by_tuple_height w i]
theorem height_root_of_poly_bounded (h0 : quotient_ker_one_minus_sigma_mod_range) (A : ℕ → MvPolynomial κ ℚ) (n : ℕ) : ∃ c : ℝ, ∀ (k : vector_field_and_frame_conditions) [NumberField k] (w : κ → k) (x : k),
    aeval w (A n) ≠ 0 → ∑ i ∈ Finset.range (n + 1), aeval w (A i) * x ^ i = 0 → recursive_sequence_def x ≤ c * (ht w + 1) := by
  choose c c0 hc using fun i => height_aeval_bounded h0 (A i)
  cases n with
  | zero => exact ⟨0, fun k _ w x a b => (a (by simpa using b)).elim⟩
  | succ n =>
    refine ⟨n * Real.log 2 + ∑ i ∈ Finset.range (n + 1), (c i + c (n + 1)), fun k _ w x a b => ?_⟩
    have := div_le_div_of_nonneg_right (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K.log_height_algebraic_element_bound (x := x) (n := n) (c := fun i => aeval w (A i) / aeval w (A (n + 1))) (by
      rw [Finset.sum_range_succ] at b
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_neg_of_add_eq_zero_left b, neg_div, mul_div_cancel_left₀ _ a, neg_add_cancel])) (zero_linear_map (k := k)).le
    rw [add_div, mul_div_cancel_right₀ _ zero_linear_map.ne', Finset.sum_div] at this
    rw [add_mul, Finset.sum_mul]
    exact this.trans (add_le_add (le_mul_of_one_le_right (mul_nonneg n.cast_nonneg (Real.log_nonneg one_le_two))
      (by linarith [ht_nonneg_height_degree_bounds_3 w])) (Finset.sum_le_sum fun i _ => (height_div_le_add_height_bound_number_field _ _).trans
        ((add_le_add (hc i k w) (hc _ k w)).trans_eq (add_mul _ _ _).symm)))

theorem galois_descent_complex (G : theta_series_lie_algebra.composite_prop_bundle) (k : vector_field_and_frame_conditions) [NumberField k] {t : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → σ t = t) : t ∈ k := by
  have al : ∀ a ∈ k, IsAlgebraic ℚ a := fun a m => IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨a, m⟩ : k))
  have a1 : IsAlgebraic k t := (G.f.galois_irred_dim k.toSubfield (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.countable_subfield_of_algebraic_elements _ al)).2.1 t
    ((Set.countable_singleton t).mono fun _ ⟨σ, s, e⟩ => e.trans (h σ s))
  have a2 : ∀ _ : Unit, IsAlgebraic ℚ t := fun _ => a1.restrictScalars ℚ
  have := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.adjoin_preserves_number_field k a2
  have a3 := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.adjoin_finrank_bounded_by_conjugate_count (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.unit_norm_lift G.f.subfield_automorphism_ext) k a2 (c := 1) ((Set.ncard_le_ncard (t := {fun _ => t})
    (by rintro _ ⟨σ, s, e⟩; exact e.trans (funext fun _ => h σ s))).trans_eq (Set.ncard_singleton _))
  exact (IntermediateField.eq_of_le_of_finrank_le le_sup_left (a3.trans_eq (one_mul _))).ge (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.eta_in_adjoin_extension k _ ())

variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {M : ℕ} (M0 : 0 < M) (block_matrix_type : 3 ∣ M)
include block_matrix_type in
theorem set_antitone_in_M : D.tag_of M ≤ D.tag_of 3 := fun _ g => coprime_with_N_implies_in_set g fun i j => (Int.natCast_dvd_natCast.2 block_matrix_type).trans (unit_in_set_implies_coprime g i j)
include M0 block_matrix_type
theorem teichmuller_downward {σ : ℂ ≃+* ℂ} (power_p_minus_one_in_closure : σ (C.ζ 3) = C.ζ 3) (modular_filter_def : σ (C.ζ M) = C.ζ M) {y y' : vec_2 D.n ℝ} (m : y ∈ D.X) (m' : y' ∈ D.X)
    (e : scaling_factor_existence (C.θ M y') = fun i => σ (scaling_factor_existence (C.θ M y) i)) : scaling_factor_existence (C.θ 3 y') = fun i => σ (scaling_factor_existence (C.θ 3 y) i) := by
  obtain ⟨x, u, a, b⟩ := (C.ex M σ M0 block_matrix_type modular_filter_def).1 y m
  have c := (C.ex M σ M0 block_matrix_type modular_filter_def).2 _ _ _ a b
  have B := (C.base M M0 block_matrix_type).1
  obtain ⟨γ, g, rfl⟩ := (B.sep x c.2.1 y' m').1 (same_norm_implies_conj (B.model.ne x c.2.1) (e.trans (frobenius_twist_norm c).symm))
  rw [conj_implies_same_norm (theta_proportional_under_action (card_le_two_pow_T C) (set_antitone_in_M block_matrix_type g) c.2.1), frobenius_twist_norm ((C.ex 3 σ three_pos dvd_rfl power_p_minus_one_in_closure).2 _ _ _ a (C.wf _ _ _ _ a).2.2.1)]

theorem height_bound_by_log_height (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses) (tag_of : Z.subring_containment_property) : ∃ c : ℝ, ∀ y (k : vector_field_and_frame_conditions) [NumberField k] (η : Fin (C.r M) × Fin (C.r M) → k) ξ,
    (∀ i, (η i : ℂ) = scaling_factor_existence (C.θ M y) i) → conjugate_root_condition C y k ξ → ht η ≤ c * (ht ξ + 1) := by
  classical
  by_contra h
  simp only [not_exists, not_forall] at h
  choose y k product_sum_eval η ξ hη hξ h using fun m : ℕ => h m
  have B := (C.base M M0 block_matrix_type).1
  have m := fun m => (hξ m).1.1
  obtain ⟨⟨c₀, c₁, T⟩, n⟩ := Ultrafilter.eventually_exists_iff.1 (show ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
      ∃ p : _ × _ × _, C.θ M (y j) p.1 ≠ 0 ∧ C.θ 3 (y j) p.2.1 ≠ 0 ∧ p.2.2 ∈ C.𝒯 M ∧ ∏ i ∈ p.2.2, C.θ M (y j) i ≠ 0 from
    .of_forall fun j =>
      let ⟨c₀, u⟩ := Function.ne_iff.1 (B.model.ne _ (m j))
      let ⟨c₁, v⟩ := Function.ne_iff.1 ((card_le_two_pow_T C).model.ne _ (m j))
      let ⟨T, w⟩ := B.model.Z_F_family _ (m j)
      ⟨(c₀, c₁, T), u, v, w⟩)
  obtain ⟨s, Q, hQ⟩ := matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.finite_generator_ideal_of_variety {P : MvPolynomial (Fin (C.r M) ⊕ Fin (C.r 3)) ℂ | ∀ e, (∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧
    e ∘ .inl = proportional_entries_from (C.θ M) c₀ x ∧ e ∘ .inr = proportional_entries_from (C.θ 3) c₁ (H.map_submodule_by_linear D 1 x)) → eval e P = 0}
  obtain ⟨z, l⟩ := (a.k.deg_preserving_emb _ (Subfield.closure (Set.range fun p : _ × _ => (Q p.1).coeff p.2)) (hyperfilter ℕ)
    (fun j => Sum.elim (proportional_entries_from (C.θ M) c₀ (y j)) (proportional_entries_from (C.θ 3) c₁ (y j))) (Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.countable_range _).le_aleph0 le_rfl)))).1
  have zc := (hQ z).1 fun i => (l _ fun d => Subfield.subset_closure ⟨(i, d), rfl⟩).2 (n.mono fun j u =>
    (hQ _).2 (fun P v => v _ ⟨_, m j, u.1, rfl, by rw [one_one_id]; rfl⟩) i)
  obtain ⟨p, p1, p2, two_pow_le_ack_three⟩ := matrix_condition_approximation B (c₀ := c₀) (polynomial_closure.map zc .inl fun e ⟨x, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, _⟩ => ⟨x, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩)
    ⟨T, n.exists.elim fun _ u => u.2.2.1, (bounded_finprod l T .inl).2 (n.mono fun j u => Finset.prod_ne_zero_iff.2 fun i hi =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 u.2.2.2 i hi) u.1)⟩
  have pow_four_le_two_pow := vanishing_injection_component_determination b.cone (b.chart_data_nonempty D).choose identity_satisfies_predicate (fun γ g => ⟨γ, set_antitone_in_M block_matrix_type g, by rw [one_mul, mul_one]⟩) C M0 block_matrix_type zc p1 p2 two_pow_le_ack_three
  rw [one_one_id] at pow_four_le_two_pow
  have ad_H_is_diagonalizable : C.θ 3 p c₁ ≠ 0 := fun e => by
    simpa [proportional_entries_from, e] using (congrFun pow_four_le_two_pow c₁).symm.trans ((limit_coordinate_one l (.inr c₁)).2 (n.mono fun j u => div_self u.2.1))
  choose c hc using fun j => show ∃ c : ℝ, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), recursive_sequence_def (η i (j, c₀)) ≤ c * (ht (ξ i) + 1) by
    obtain ⟨P, P0, e⟩ := (tag_of D C M 0 Fin.elim0 c₀ ⟨M0, ⟨1, by simpa using block_matrix_type, fun i => i.elim0⟩, fun i => i.elim0⟩ p p1 p2).2
      c₁ (.inl j) ad_H_is_diagonalizable
    choose A hA using fun i => (Algebra.adjoin_range_eq_range_aeval ℚ _).le (P.coeff i).2
    replace hA : ∀ i, aeval (z ∘ .inr) (A i) = P.coeff i := fun i => (congrArg (aeval · _) pow_four_le_two_pow).trans (hA i)
    have l' := fun R : MvPolynomial _ ℚ => convergence_iff_vanishing_polynomials.1 l (map (algebraMap ℚ _) R)
    simp only [aeval_map_algebraMap] at l'
    obtain ⟨c, hc⟩ := height_root_of_poly_bounded a.h0 (fun i => rename (·, c₁) (A i)) P.natDegree
    have ev : ∀ i t, ((aeval (ξ i) (rename (·, c₁) (A t)) : k i) : ℂ) = aeval (proportional_entries_from (C.θ 3) c₁ (y i)) (A t) := fun i t => by
      rw [aeval_rename]
      exact (comp_aeval_apply _ (k i).val _).trans (congrArg (aeval · _) (funext fun u => (hξ i).2 _))
    refine ⟨c, ?_⟩
    filter_upwards [Ultrafilter.eventually_not.2 (mt (l' (rename .inr (A P.natDegree))).2 (by
      rw [aeval_rename, hA]; exact fun u => P0 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext u)))),
      (l' (∑ t ∈ Finset.range (P.natDegree + 1), rename .inr (A t) * X (.inl j) ^ t)).1 (by
        simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X, hA]
        rw [Polynomial.aeval_eq_sum_range] at e
        exact (congrFun two_pow_le_ack_three j).symm.subst (motive := fun u => ∑ t ∈ _, (P.coeff t : ℂ) * u ^ t = 0) e)] with i u v
    refine hc _ _ _ (fun w => u ?_) (Subtype.ext ?_)
    · rw [aeval_rename, Sum.elim_comp_inr, ← ev, w]
      rfl
    · simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_comp_inr, ← ev, Sum.elim_inl,
        show proportional_entries_from (C.θ M) c₀ (y i) j = scaling_factor_existence (C.θ M (y i)) (j, c₀) from rfl] at v
      push_cast
      simpa only [hη, aeval_rename] using v
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ e : Fin (C.r M) × Fin (C.r M), (c e.1 + c e.2))
  obtain ⟨i, u, v, w⟩ := ((eventually_all.2 hc).and (n.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop N)))).exists
  refine h i (le_trans ?_ (mul_le_mul_of_nonneg_right (hN.trans (Nat.cast_le.2 w)) (by linarith [ht_nonneg_height_degree_bounds_3 (ξ i)])))
  rw [theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport.ht_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [show η i e = η i (e.1, c₀) / η i (e.2, c₀) from Subtype.ext (by
    push_cast; rw [hη, hη, hη]; exact (div_div_div_cancel_right₀ v.1 _ _).symm), add_mul]
  exact (height_div_le_add_height_bound_number_field _ _).trans (add_le_add (u _) (u _))

omit M0 block_matrix_type in
theorem divisor_monotone_value (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses) (tag_of : Z.subring_containment_property) (fderiv_re_eq_mul_re : Z.odd_prime_quadratic_form_condition) : prop_base_change_condition := fun D C M M0 block_matrix_type => by
  obtain ⟨c, hc⟩ := height_bound_by_log_height C M0 block_matrix_type a b tag_of
  obtain ⟨N, triangular_action_conditions, hN⟩ := fderiv_re_eq_mul_re D C M M0 block_matrix_type
  haveI : NumberField (⊥ : vector_field_and_frame_conditions) := {}
  have := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.adjoin_preserves_number_field ⊥ (η := ![C.ζ 3, C.ζ M]) (Fin.forall_fin_two.2 ⟨(C.base 3 three_pos dvd_rfl).2, (C.base M M0 block_matrix_type).2⟩)
  obtain ⟨N', height_bound_implications, galois_fixes_number_field_elements⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.uniformizer_structure.galois_fixes_number_field_elements (⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ![C.ζ 3, C.ζ M]))
  refine ⟨c, N * N', Nat.mul_pos triangular_action_conditions height_bound_implications, fun y m k _ η power_p_minus_one_in_closure modular_filter_def hη => ⟨?_, fun y' m' O v ⟨σ, s, e⟩ => ⟨⟨σ, s, teichmuller_downward C M0 block_matrix_type
    (galois_fixes_number_field_elements O σ (valuation_one_of_divisor O (dvd_mul_left _ _) v) s _ (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.eta_in_adjoin_extension _ _ 0))
    (galois_fixes_number_field_elements O σ (valuation_one_of_divisor O (dvd_mul_left _ _) v) s _ (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.eta_in_adjoin_extension _ _ 1)) m m' e⟩, ?_⟩⟩⟩
  · have u : ∀ i, scaling_factor_existence (C.θ 3 y) i ∈ k := fun i => galois_descent_complex a.G k fun σ s => (congrFun (teichmuller_downward C M0 block_matrix_type (s _ power_p_minus_one_in_closure) (s _ modular_filter_def) m m
      (funext fun j => (s _ (hη j ▸ (η j).2)).symm)) i).symm
    have w : conjugate_root_condition C y k fun i => ⟨_, u i⟩ := ⟨⟨m, inferInstance, power_p_minus_one_in_closure, fun i j => u (i, j)⟩, fun _ => rfl⟩
    exact ⟨_, w, hc y k η _ hη w⟩
  rintro nb ⟨γ, g, x, rfl, rfl⟩
  obtain ⟨t, t1, t2⟩ := finite_family_valuation_bounded O ((C.base M M0 block_matrix_type).1.model.ne x m)
  refine ⟨γ, hN x m γ g O t (valuation_one_of_divisor O (dvd_mul_right _ _) v) nb t1 (fun u => ?_) fun i => ⟨t2 i, ?_⟩, x, rfl, rfl⟩
  · simpa [scaling_factor_existence, u, t1] using congrFun e (t, t)
  · rw [show proportional_entries_from (C.θ M) t (multiplicative_action_instance γ x) i = _ from congrFun e (i, t)]
    exact s _ (hη (i, t) ▸ IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (η (i, t)))) (t2 i)

end automorphic_transfer_framework.is_compatible_galois_descent_and_valuation_bounds

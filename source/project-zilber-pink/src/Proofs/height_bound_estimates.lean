import Proofs.diophantine_height_bounds_4
import Proofs.number_field_height_bounds_5
import Proofs.diophantine_approx_transfer
import Proofs.algebraic_independence_tower
import Proofs.ackermann_growth_bounds
import Proofs.ackermann_growth_bounds_5

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.is_compatible_galois_descent_and_valuation_bounds
open MvPolynomial Height almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z.OpSubgroupStructure almost_complex_lattice_automorphic.Z.spectral_gap_data IntermediateField
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions scaling_factor_existence ht inner_derivation_mod quotient_ker_one_minus_sigma_mod_range ht_nonneg_height_degree_bounds_3)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport (recursive_sequence_def normalized_log_height_nonneg_ultrametric_germ_davenport normalized_height_embedding_invariant component_height_bounded_by_tuple_height)
open fast_growing_bounds_algebraic (A vanishing_ideal_cone_geometry analytic_path_structure triangular_group_structure derivation_basis_structure growth_param_conditions fast_growing_structure iterate_99 bounded_integral_element_bounded_integrality OpSubgroupStructure)
open fast_growing_bounds_algebraic.gl_scaling_invariance (base_three_property_automorphism_valuation_transfer ring_hom_agreement_on_vanishing_elements ad filter_mul_step nat_poly_bound_growth_bound_predicates)
section
variable {k : vector_field_and_frame_conditions} [NumberField k] {ι : Type} {s : Finset ι} {H : ℝ} {b : ℕ} {x : k}
theorem sum_height_bound_height_bound_number_field {f : ι → k} (h : ∀ i ∈ s, recursive_sequence_def (f i) ≤ H) : recursive_sequence_def (∑ i ∈ s, f i) ≤ s.card * (1 + H) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [recursive_sequence_def]
  | insert a s n ih =>
    rw [Finset.sum_insert n, Finset.card_insert_of_notMem n, Nat.cast_succ]
    linarith [height_add_le_log2_add_height_bound_number_field (f a) (∑ i ∈ s, f i), h a (Finset.mem_insert_self _ _), ih fun i m => h i (Finset.mem_insert_of_mem m),
      Real.log_two_lt_d9]
theorem height_prod_le_sum_ultrametric_germ_davenport {w : ι → k} (e : ι → ℕ) (h : ∀ i, recursive_sequence_def (w i) ≤ H) : recursive_sequence_def (∏ i ∈ s, w i ^ e i) ≤ (∑ i ∈ s, e i : ℕ) * H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [recursive_sequence_def]
  | insert a s n ih =>
    rw [Finset.prod_insert n, Finset.sum_insert n, Nat.cast_add, add_mul]
    refine (preserves_form_mul _ _).trans (add_le_add ?_ ih)
    rw [recursive_sequence_def, logHeight₁_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h a) (Nat.cast_nonneg _)
theorem root_bound_from_coefficient_inequalities {f : Polynomial k} (f_i_nonzero : f ≠ 0) (e : f.eval x = 0) (d : f.natDegree ≤ b) (h : ∀ i, recursive_sequence_def (f.coeff i) ≤ H) :
    recursive_sequence_def x ≤ b * (1 + 2 * H) := by
  have H0 := (normalized_log_height_nonneg_ultrametric_germ_davenport _).trans (h 0)
  have a : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 f_i_nonzero
  rw [Polynomial.eval_eq_sum_range] at e
  generalize f.natDegree = n at a e d
  cases n with
  | zero => exact (a (by simpa using e)).elim
  | succ n =>
    have := div_le_div_of_nonneg_right (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K.log_height_algebraic_element_bound (x := x) (n := n) (c := fun i => f.coeff i / f.coeff (n + 1)) (by
      rw [Finset.sum_range_succ] at e
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_neg_of_add_eq_zero_left e, neg_div, mul_div_cancel_left₀ _ a, neg_add_cancel])) (zero_linear_map (k := k)).le
    rw [add_div, mul_div_cancel_right₀ _ zero_linear_map.ne', Finset.sum_div] at this
    refine (this.trans (add_le_add (mul_le_of_le_one_right n.cast_nonneg (by linarith [Real.log_two_lt_d9]))
      (Finset.sum_le_card_nsmul _ _ (H + H) fun i _ => (height_div_le_add_height_bound_number_field _ _).trans (add_le_add (h _) (h _))))).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 d) (by linarith)))
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    linarith
theorem recursive_sequence_bounded_by_abs {n : ℤ} (h : |n| ≤ b) : recursive_sequence_def (n : k) ≤ b := by
  have a : ∀ m : ℕ, recursive_sequence_def (m : k) ≤ m := fun m => by
    simpa using sum_height_bound_height_bound_number_field (k := k) (s := Finset.range m) (f := fun _ => 1) (H := 0) fun _ _ => by simp [recursive_sequence_def]
  refine le_trans ?_ ((a n.natAbs).trans (Nat.cast_le.2 (Nat.cast_le.1 ((Int.natCast_natAbs n).trans_le h))))
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [recursive_sequence_def, logHeight₁_neg]
theorem height_complex_algebraic_bound (h : vanishing_ideal_cone_geometry b (x : ℂ)) : recursive_sequence_def x ≤ b * (1 + 2 * b) := by
  obtain ⟨P, p, d, c, e⟩ := h
  exact root_bound_from_coefficient_inequalities ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ k) Int.cast_injective).2 p) ((Polynomial.eval_map_algebraMap _ _).trans
    ((map_eq_zero (algebraMap k ℂ)).1 ((Polynomial.aeval_algebraMap_apply ℂ x P).symm.trans e))) (Polynomial.natDegree_map_le.trans d)
    fun i => by rw [Polynomial.coeff_map]; exact recursive_sequence_bounded_by_abs (c i)
theorem height_linear_combination_bound_height_bound_number_field [Fintype ι] (submatrix_2 : ∀ z : ℂ, vanishing_ideal_cone_geometry b z → z ∈ k) {w : ι → k} (c : Fintype.card ι ≤ b) (H0 : 0 ≤ H) (hw : ∀ i, recursive_sequence_def (w i) ≤ H)
    (h : triangular_group_structure ℂ b (fun i => (w i : ℂ)) (x : ℂ)) : recursive_sequence_def x ≤ (b * (1 + 2 * ((b + 1) ^ (b + 1) * (1 + (b * (1 + 2 * b) + b)))) : ℕ) * (H + 1) := by
  classical
  have q : ∀ t : ℂ, derivation_basis_structure.e (K := ℂ) ((fun i => (w i : ℂ)), t) = Sum.elim (fun i : ι × Unit => (w i.1 : ℂ)) fun _ : Unit => t := fun t =>
    funext (by rintro (i | ⟨⟩) <;> rfl)
  obtain ⟨P, ⟨d, p⟩, e, t, n⟩ : ∃ P : MvPolynomial (ι × Unit ⊕ Unit) ℂ, analytic_path_structure b P ∧ eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => x) P = 0 ∧
      ∃ t, eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => t) P ≠ 0 := (h ()).imp fun P u =>
    ⟨u.1, (congrArg (eval · P) (q x)).symm.trans u.2.1, u.2.2.imp fun t v => (congrArg (eval · P) (q t)).symm.trans_ne v⟩
  have dg : ∀ m ∈ P.support, ∑ i, m (.inl i) + m (.inr ()) ≤ b := fun m u => by
    have := (le_totalDegree u).trans d
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique fun a : Unit => m (.inr a)] at this
  obtain ⟨f, hf⟩ : ∃ f : Polynomial k, f = ∑ m ∈ P.support,
    Polynomial.monomial (m (.inr ())) (⟨P.coeff m, submatrix_2 _ (p m)⟩ * ∏ i, w i.1 ^ m (.inl i)) := ⟨_, rfl⟩
  have ev : ∀ t : ℂ, Polynomial.aeval t f = eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => t) P := fun t => by
    rw [hf, map_sum, eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Polynomial.aeval_monomial, Fintype.prod_sum_type, Fintype.prod_unique, map_mul, map_prod, map_pow, mul_assoc]
    rfl
  have N : (P.support.card : ℝ) ≤ (b + 1) ^ (b + 1) := by
    exact_mod_cast (fast_growing_bounds_algebraic.arithmetical_definability.support_card_bound_total_degree_valuation_eval_degree_root_set d).trans (Nat.pow_le_pow_right b.succ_pos (by simpa using c))
  refine (root_bound_from_coefficient_inequalities (f := f) (b := b) (H := (b + 1) ^ (b + 1) * (1 + (b * (1 + 2 * b) + b * H))) (fun z => n (by rw [← ev, z, map_zero]))
    ((map_eq_zero (algebraMap k ℂ)).1 ((Polynomial.aeval_algebraMap_apply ℂ x f).symm.trans ((ev x).trans e)))
    (hf ▸ Polynomial.natDegree_sum_le_of_forall_le _ _ fun m u => (Polynomial.natDegree_monomial_le _).trans (le_add_self.trans (dg m u)))
    fun i => ?_).trans ?_
  · rw [hf, Polynomial.finset_sum_coeff]
    refine (sum_height_bound_height_bound_number_field fun m u => ?_).trans (mul_le_mul_of_nonneg_right N (by positivity))
    rw [Polynomial.coeff_monomial]
    split_ifs
    · exact (preserves_form_mul _ _).trans (add_le_add (height_complex_algebraic_bound (p m)) ((height_prod_le_sum_ultrametric_germ_davenport _ fun i => hw _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_self_add.trans (dg m u))) H0)))
    · exact le_of_eq_of_le (by simp [recursive_sequence_def]) (by positivity : (0 : ℝ) ≤ _)
  push_cast
  have : (0 : ℝ) ≤ b * (H + 2 * ((b + 1) ^ (b + 1) * ((1 + b * (1 + 2 * b)) * H + b))) := by positivity
  generalize ((b : ℝ) + 1) ^ (b + 1) = N at this ⊢
  linarith
end
theorem val_phi_one {O : ValuationSubring ℂ} (h : ¬ ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) {N : ℕ} (n : 0 < N) : O.valuation (N : ℂ) = 1 := by
  induction N using induction_on_primes with
  | zero => exact n.false.elim
  | one => rw [Nat.cast_one, map_one]
  | prime_mul p a q ih => rw [Nat.cast_mul, map_mul, ih (Nat.pos_of_mul_pos_left n), mul_one,
      ((O.valuation_le_one_iff _).2 (natCast_mem O p)).eq_of_not_lt fun u => h ⟨p, q, u⟩]
attribute [local irreducible] A
open fast_growing_bounds_algebraic.Z fast_growing_bounds_algebraic.Z.diophantine_coboundary_action in
theorem iterated_map_finiteness {F : ℕ → ℕ} {S : zeta_measure_structure} (g : fast_growing_structure F) (nm : fast_growing_bounds_algebraic.uniform_filtration_lift_structure F S) (red : fast_growing_bounds_algebraic.self_referential_property F) {D : data_bundle_almost_complex_lattice_automorphic} {M R : ℕ} (sd : bounded_integral_element_bounded_integrality D R) (l : OpSubgroupStructure M R) :
    algebraic_independence_data_independence_tower (S.C D) (F (F R)) M fun _ : Fin (0 + 1) => 1 := by
  have le : ∀ R, R ≤ F R := fun R => (base_three_property_automorphism_valuation_transfer le_rfl).trans (g.le R)
  have s2 := contracted_sum_monotone_in_ring sd (le R)
  have l' : OpSubgroupStructure M (F R) := ⟨l.1, l.2.1, l.2.2.trans (le _)⟩
  have m_divisible_by_three : OpSubgroupStructure 3 R := ⟨three_pos, dvd_rfl, fast_growing_bounds_algebraic.K.P.iterate_R_ge_two sd.1⟩
  have z0 : ∀ {R}, bounded_integral_element_bounded_integrality D R → fast_growing_bounds_algebraic.coordinate_integrality ℝ R (0 : vec_2 D.n ℝ) := fun s _ => fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two s.1)
  have valuation_of_prime_power_times_element := nm.nm D M _ sd l
  have degree_triple := nm.nm D 3 _ sd m_divisible_by_three
  obtain ⟨k', -, -, -, h_tangent_struct, -⟩ := valuation_of_prime_power_times_element.bs
  have dq : H.character_span_and_polynomial_separation D 1 1 := ⟨identity_satisfies_predicate, fun i j => by rw [Matrix.one_apply]; split_ifs <;> rfl⟩
  refine ⟨⟨⟨l.1, ⟨1, l.2.1, fun _ => ⟨dq, by rwa [inv_one]⟩⟩, fun _ γ u => ⟨γ, set_antitone_in_M l.2.1 u, by rw [one_mul, mul_one]⟩⟩, rfl⟩,
    ⟨(fast_growing_bounds_algebraic.gl_scaling_invariance.up (ad (j := 2) s2.1 (ad (j := 1) s2.1 (ad (j := 0) s2.1 (base_three_property_automorphism_valuation_transfer l'.2.2) (base_three_property_automorphism_valuation_transfer valuation_of_prime_power_times_element.r)) (base_three_property_automorphism_valuation_transfer degree_triple.r)) (base_three_property_automorphism_valuation_transfer s2.2.1.1))).trans (g.le _),
      elem_pred_monotone valuation_of_prime_power_times_element.ζ (le _), elem_pred_monotone degree_triple.ζ (le _)⟩, fun i => ?_, fun γ hγ => ?_⟩
  · rw [coboundary_transfer_identity]
    exact tower_pred_monotone (nm.to_onnf_abbrev D D _ 0 M 3 _ sd sd l m_divisible_by_three (fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      exacts [fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.alpha_k_is_integer (c := 1) (by exact_mod_cast l.1.trans_le l.2.2) (l.1.trans_le l.2.2), fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (l.1.trans_le l.2.2)])
      (z0 sd) (base_case_zero_index identity_satisfies_predicate)) (le _)
  · obtain ⟨t, st, t1, hδ⟩ := ((red D _ sd).2.2 M l.1 l.2.2).2 γ (coprime_with_N_implies_in_set hγ fun _ _ => one_dvd _)
    have e : theta_pair_proportional_vectors (S.C D) M M (int_vec_to_rat γ) = theta_pair_proportional_vectors (S.C D) M M (int_vec_to_rat t) := funext fun u => propext
      ⟨fun p => by simpa using coprimality_of_Z_up h_tangent_struct (inv_mem hδ) p, fun p => by simpa using coprimality_of_Z_up h_tangent_struct hδ p⟩
    rw [e, coboundary_transfer_identity]
    exact nm.to_onnf_abbrev D D _ 0 M M _ s2 s2 l' l' (fun i j => fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.alpha_k_is_integer (st i j).1 (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two s2.1)) (z0 s2) (base_case_zero_index (group_element_gives_hom t1))
theorem structural_property_transfer (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (fderiv_re_eq_mul_re : Z.odd_prime_quadratic_form_condition) (r2 : Z.ramified_prime_divides_discriminant) (fl : fast_growing_bounds_algebraic.K.bounded_set_finiteness) (group_property_G : fast_growing_bounds_algebraic.Z.bounded_le_260_statement) (char_p_lifting : fast_growing_bounds_algebraic.Z.valuation_transfer_property_independence_tower) {F : ℕ → ℕ} {S : zeta_measure_structure} (g : fast_growing_structure F)
    (nm : fast_growing_bounds_algebraic.uniform_filtration_lift_structure F S) (red : fast_growing_bounds_algebraic.self_referential_property F) : diophantine_approximation_bounds_7.diophantine_approximation_prop_diophantine_approximation_bounds_8 (iterate_99 F) S := fun D M R sd l y m k _ η power_p_minus_one_in_closure modular_filter_def hη => by
  have structure_factorization_bound := iterated_map_finiteness g nm red sd l
  obtain ⟨M0, block_matrix_type, -⟩ := l
  have B : growth_param_conditions (F (F R)) := le_trans sd.1 (fast_growing_bounds_algebraic.Z.iterate_monotone_in_steps g (j := 0) (k := 2) (by omega) R)
  have N : A 30 (F (F R)) ≤ iterate_99 F R := (fast_growing_bounds_algebraic.Z.a_k_r_le_f_r_small_k g 4 2 R (by omega)).trans (fast_growing_bounds_algebraic.Z.iterate_monotone_in_steps g (by omega) R)
  generalize iterate_99 F R = Z at N ⊢
  generalize F (F R) = b at structure_factorization_bound B N
  generalize S.C D = C at η power_p_minus_one_in_closure modular_filter_def hη structure_factorization_bound ⊢
  have sz := structure_factorization_bound.sz.1
  obtain ⟨-, -, ζ, -, int_seq_to_bounded_denom, e, -, W⟩ := fl (A 7 b) {z | vanishing_ideal_cone_geometry (A 7 b) z} (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound B) fun _ => id
  rw [← e] at W
  haveI := adjoin.finiteDimensional (int_seq_to_bounded_denom.tower_top (A := ℚ))
  haveI : NumberField ℚ⟮ζ⟯ := {}
  replace e : ∀ z : ℂ, vanishing_ideal_cone_geometry (A 7 b) z → z ∈ ℚ⟮ζ⟯ := fun z h => e.ge (subset_adjoin _ _ h)
  refine ⟨?_, fun y' m' O v ⟨σ, s, twisted_eval_hom⟩ => ?_⟩
  · have u : ∀ i, scaling_factor_existence (C.θ 3 y) i ∈ k := fun i => galois_descent_complex a.G k fun σ s => (congrFun (teichmuller_downward C M0 block_matrix_type (s _ power_p_minus_one_in_closure) (s _ modular_filter_def) m m
      (funext fun j => (s _ (hη j ▸ (η j).2)).symm)) i).symm
    obtain ⟨ξ, hξ⟩ : ∃ ξ : _ → k, ∀ i, (ξ i : ℂ) = scaling_factor_existence (C.θ 3 y) i := ⟨fun i => ⟨_, u i⟩, fun _ => rfl⟩
    refine ⟨ξ, ⟨⟨m, inferInstance, power_p_minus_one_in_closure, fun i j => u (i, j)⟩, hξ⟩, ?_⟩
    obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((card_le_two_pow_T C).model.ne y m)
    obtain ⟨k', _, le, z⟩ : ∃ (k' : vector_field_and_frame_conditions) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' := ⟨_, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.adjoin_preserves_number_field k (η := fun _ : Unit => ζ)
      fun _ => (int_seq_to_bounded_denom.tower_top (A := ℚ)).isAlgebraic, le_sup_left, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.eta_in_adjoin_extension k (fun _ : Unit => ζ) ()⟩
    have h0 := ht_nonneg_height_degree_bounds_3 ξ
    have p_adic_quotient_completion := fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound (j := 7) B
    have o : ∀ {j}, 1 ≤ A j (A 7 b) := ring_hom_agreement_on_vanishing_elements p_adic_quotient_completion (by decide)
    have t : ∀ {j}, 2 ≤ A j (A 7 b) := ring_hom_agreement_on_vanishing_elements p_adic_quotient_completion (by decide)
    have i : ∀ {j}, A 7 b ≤ A j (A 7 b) := base_three_property_automorphism_valuation_transfer le_rfl
    have r : ∀ {j}, C.r M ≤ A j (A 7 b) := base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (by omega))
    have n := (filter_mul_step (j := 9) p_adic_quotient_completion (filter_mul_step (j := 8) p_adic_quotient_completion r r) (filter_mul_step (j := 8) p_adic_quotient_completion i (ad (j := 7) p_adic_quotient_completion o (filter_mul_step (j := 6) p_adic_quotient_completion t (filter_mul_step (j := 5) p_adic_quotient_completion
      (nat_poly_bound_growth_bound_predicates (j := 4) p_adic_quotient_completion (ad (j := 3) p_adic_quotient_completion i o) (ad (j := 3) p_adic_quotient_completion i o)) (ad (j := 4) p_adic_quotient_completion o (ad (j := 3) p_adic_quotient_completion (filter_mul_step (j := 2) p_adic_quotient_completion i (ad (j := 1) p_adic_quotient_completion o
        (filter_mul_step (j := 0) p_adic_quotient_completion t i))) i))))))).trans (fast_growing_bounds_algebraic.gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le.trans ((fast_growing_bounds_algebraic.gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)).trans N))
    have hw : ∀ i, recursive_sequence_def (⟨_, le (ξ (i, c₁)).2⟩ : k') ≤ ht ξ := fun i =>
      (normalized_height_embedding_invariant a.h0 (x := (⟨_, le (ξ (i, c₁)).2⟩ : k')) (x' := ξ (i, c₁)) rfl).trans_le (component_height_bounded_by_tuple_height ξ (i, c₁))
    have rr : ∀ j, triangular_group_structure ℂ (A 7 b) (fun i => (ξ (i, c₁) : ℂ)) (η j : ℂ) := fun j => by
      simp only [hη, hξ]
      exact (group_property_G D C b M _ _ B structure_factorization_bound c₁).2 y m n₁ j.2 (.inl j.1)
    have := fun j => (normalized_height_embedding_invariant a.h0 (x := η j) (x' := (⟨_, le (η j).2⟩ : k')) rfl).trans_le (height_linear_combination_bound_height_bound_number_field
      (fun t h => adjoin_simple_le_iff.2 z (e t h)) ((Fintype.card_fin _).trans_le (base_three_property_automorphism_valuation_transfer (by omega))) h0 hw (rr j))
    refine (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport.ht_eq_sum η).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun j _ => this j).trans ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 n) (by linarith)
  have tower_one_lower_bound : ∀ p : ℕ, p.Prime → O.valuation (p : ℂ) < 1 → A 30 b < p := fun p q u =>
    not_le.1 fun l => u.ne (valuation_one_of_divisor O (Nat.dvd_factorial q.pos (l.trans N)) v)
  have fx : ∀ z ∈ ℚ⟮ζ⟯, σ z = z := by
    by_cases h : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
    · obtain ⟨p, q, u⟩ := h
      exact fun z w => by_contra fun n => (tower_one_lower_bound p q u).not_ge ((Nat.cast_le.1 ((Int.le_of_dvd (abs_pos.2 (NumberField.discr_ne_zero _))
        ((dvd_abs _ _).2 (r2 _ p O σ q u s ⟨z, w, n⟩))).trans W.2)).trans (fast_growing_bounds_algebraic.gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le.trans (fast_growing_bounds_algebraic.gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))))
    · obtain ⟨N', height_bound_implications, galois_fixes_number_field_elements⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.uniformizer_structure.galois_fixes_number_field_elements ℚ⟮ζ⟯
      exact galois_fixes_number_field_elements O σ (val_phi_one h height_bound_implications) s
  refine ⟨⟨σ, s, teichmuller_downward C M0 block_matrix_type (fx _ (e _ (fast_growing_bounds_algebraic.Z.elem_pred_monotone structure_factorization_bound.sz.2.2 (base_three_property_automorphism_valuation_transfer le_rfl)))) (fx _ (e _ (fast_growing_bounds_algebraic.Z.elem_pred_monotone structure_factorization_bound.sz.2.1 (base_three_property_automorphism_valuation_transfer le_rfl)))) m m' twisted_eval_hom⟩, ?_⟩
  rintro nb ⟨γ, hγ, x, rfl, rfl⟩
  obtain ⟨t, t1, t2⟩ := finite_family_valuation_bounded O ((C.base M M0 block_matrix_type).1.model.ne x m)
  have sum_bounded_by_next_growth : C.θ M (multiplicative_action_instance γ x) t ≠ 0 := fun u => by simpa [scaling_factor_existence, u, t1] using congrFun twisted_eval_hom (t, t)
  have opaque_implication_3 : ∀ i, proportional_entries_from (C.θ M) t x i ∈ O ∧ O.valuation (proportional_entries_from (C.θ M) t (multiplicative_action_instance γ x) i - proportional_entries_from (C.θ M) t x i) < 1 := fun i => ⟨t2 i, by
    rw [show proportional_entries_from (C.θ M) t (multiplicative_action_instance γ x) i = _ from congrFun twisted_eval_hom (i, t)]
    exact s _ (hη (i, t) ▸ isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (η (i, t)))) (t2 i)⟩
  refine ⟨γ, ?_, x, rfl, rfl⟩
  by_cases h : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
  · obtain ⟨p, q, u⟩ := h
    exact char_p_lifting D C b M _ _ B structure_factorization_bound p q (tower_one_lower_bound p q u) O u x m γ hγ t nb t1 sum_bounded_by_next_growth opaque_implication_3
  · obtain ⟨N', height_bound_implications, hN⟩ := fderiv_re_eq_mul_re D C M M0 block_matrix_type
    exact hN x m γ hγ O t (val_phi_one h height_bound_implications) nb t1 sum_bounded_by_next_growth opaque_implication_3
end automorphic_transfer_framework.is_compatible_galois_descent_and_valuation_bounds

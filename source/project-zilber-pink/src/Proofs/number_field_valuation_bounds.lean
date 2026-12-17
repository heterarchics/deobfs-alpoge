import Proofs.automorphic_transfer_hypotheses_3
import Proofs.valuation_ratio_galois
import Proofs.log_height_diophantine_bounds
import Proofs.preimage_height_convergence

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.R.pushforward_x
open Matrix Filter Topology almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.Z.OpSubgroupStructure almost_complex_lattice_automorphic.Z.spectral_gap_data IntermediateField NumberField
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C proportional_entries_from)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation normalized_log_discriminant_height_bounds_and_theta_series_approximation ht scaling_factor_existence p_adic_condition flat_instance_indexed_norm_entropy_fiber inner_derivation_mod valuation_ring_contraction compatible_data)
open Module (finrank)

section
variable {k : vector_field_and_frame_conditions} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {s t : ℝ}
theorem big_o_degree_bound (k : vector_field_and_frame_conditions) [NumberField k] : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
theorem valuation_bound_nonneg_number_field_bounds_and_valuation_estimates (h : p_adic_condition k P t) : 0 ≤ t :=
  nonneg_of_mul_nonneg_left (Finset.sum_empty.ge.trans (h ∅ (by simp))) (one_pos.trans_le (big_o_degree_bound k))
theorem wt_monotone (wt : flat_instance_indexed_norm_entropy_fiber) (h : p_adic_condition k P t) (e : ∀ O (p : ℕ), p.Prime → O.valuation (p : ℂ) < 1 → Q O → P O) : p_adic_condition k Q t := by
  simpa using (wt k).1 Unit Finset.univ (fun _ => P) (fun _ => t) Q (fun _ _ => h)
    fun O ⟨p, a, b⟩ q => ⟨(), Finset.mem_univ _, e O p a b q⟩
theorem valuation_subring_additive (wt : flat_instance_indexed_norm_entropy_fiber) (h : p_adic_condition k P s) (h' : p_adic_condition k Q t) : p_adic_condition k (fun O => P O ∨ Q O) (s + t) := by
  simpa using (wt k).1 Bool Finset.univ (fun b => cond b P Q) (fun b => cond b s t) (fun O => P O ∨ Q O)
    (fun b _ => by cases b; exacts [h', h]) fun O _ q => q.elim (fun a => ⟨true, Finset.mem_univ _, a⟩) fun a => ⟨false, Finset.mem_univ _, a⟩
end

theorem approximate_function (col_dot_symm : global_height_bound_automorphic_transfer_framework) (wt : flat_instance_indexed_norm_entropy_fiber) (f1 : bilinear_form_shift_operator.solve_linear_system) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (K : vector_field_and_frame_conditions) [NumberField K] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
    (S : Finset (κ → ℂ)) (n : ℕ) (Q : ValuationSubring ℂ → Prop) (l : ℝ), S.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (fun i => σ (ξ i)) ∈ S) → p_adic_condition K Q l →
    (∀ (O : ValuationSubring ℂ) (p : ℕ) (σ τ : ℂ ≃+* ℂ), p.Prime → O.valuation (p : ℂ) < 1 → valuation_ring_contraction O σ → (∀ i, IsAlgebraic ℚ (ξ i)) →
      (∀ a ∈ K, τ a = a) → (∀ i, τ (ξ i) = σ (ξ i)) → (¬ ∀ i, τ (ξ i) = ξ i) → Q O) →
    ∃ (k : vector_field_and_frame_conditions) (_ : NumberField k), K ≤ k ∧ (∀ i, ξ i ∈ k) ∧ (finrank ℚ k : ℝ) ≤ finrank ℚ K * n ∧
      normalized_log_discriminant_height_bounds_and_theta_series_approximation k ≤ normalized_log_discriminant_height_bounds_and_theta_series_approximation K + c * (finrank ℚ k : ℝ) ^ 2 + n * l := by
  obtain ⟨c, hc⟩ := col_dot_symm
  refine ⟨|c|, abs_nonneg c, fun K _ κ _ ξ S n Q l hn hS hQ h => ?_⟩
  classical
  obtain ⟨K', _, K0, K1, K2⟩ := f1 K κ ξ S hS
  have le : K ⊔ adjoin ℚ (Set.range ξ) ≤ K' := sup_le K0 (adjoin_le_iff.2 (Set.range_subset_iff.2 K2))
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI product_sum_eval : NumberField ↥(K ⊔ adjoin ℚ (Set.range ξ)) := {}
  have key := hc K _ κ ξ (S.filter (· ∈ compatible_data K ξ \ {ξ})) (fun _ => l) rfl
    (Set.ext fun v => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨And.right, fun a => ⟨by obtain ⟨⟨σ, s, rfl⟩, -⟩ := a; exact hS σ s, a⟩⟩)
    fun v m k' _ le' _ => wt_monotone wt (((wt K).2.2.2 k' Q l 0 (le_sup_left.trans le')).1 hQ) fun O p a b ⟨σ, i, e⟩ => by
      obtain ⟨⟨τ, s, rfl⟩, ne⟩ := (Finset.mem_filter.1 m).2
      exact h O p σ τ a b i (fun j => isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, K2 j⟩ : K'))) s (congrFun e)
        fun z => ne (funext z)
  refine ⟨_, product_sum_eval, le_sup_left, fun i => le_sup_right (a := K) (subset_adjoin _ _ ⟨i, rfl⟩), ?_, key.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _))) ?_)⟩
  · exact_mod_cast (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
      (K1.trans (Nat.mul_le_mul_left _ hn))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans hn)) (valuation_bound_nonneg_number_field_bounds_and_valuation_estimates hQ)

theorem linear_combination_of_evaluations {c e w f n L L₁ L₂ t d d₁ d₂ : ℝ} (c0 : 0 ≤ c) (e0 : 0 ≤ e) (w_is_grade_zero : 0 ≤ w) (f_i_nonzero : 0 ≤ f) (n0 : 0 ≤ n) (h_zero_smul : 0 ≤ L) (t0 : 0 ≤ t)
    (d0 : 1 ≤ d) (a0 : 0 ≤ d₁) (index_three : 0 ≤ d₂) (a : d₁ ≤ d * e) (b : d₂ ≤ d₁ * f) (h₁ : L₁ ≤ L + c * d₁ ^ 2 + e * w)
    (h₂ : L₂ ≤ L₁ + c * d₂ ^ 2 + f * (t + n)) :
    L₂ + d₂ ≤ (1 + c * e ^ 2 + e * w + c * (e * f) ^ 2 + f + f * n + e * f) * (L + t + d ^ 2) := by
  have b' : d₂ ≤ d * (e * f) := b.trans ((mul_le_mul_of_nonneg_right a f_i_nonzero).trans (mul_assoc _ _ _).le)
  have indicator_vec : d ≤ d ^ 2 := le_self_pow₀ d0 two_ne_zero
  obtain ⟨R, hR⟩ : ∃ R, R = L + t + d ^ 2 := ⟨_, rfl⟩
  have r2 : d ^ 2 ≤ R := by linarith
  have sq : ∀ {x u : ℝ}, 0 ≤ x → x ≤ d * u → c * x ^ 2 ≤ c * (R * u ^ 2) := fun x0 h => mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ x0 h 2).trans ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right r2 (sq_nonneg _)))) c0
  have s1 := sq a0 a
  have s2 := sq index_three b'
  have cancellation_mod_three := le_mul_of_one_le_right (mul_nonneg e0 w_is_grade_zero) (show 1 ≤ R by linarith)
  have existence_bound_nat_param := le_mul_of_one_le_right (mul_nonneg f_i_nonzero n0) (show 1 ≤ R by linarith)
  have iterated_ack_right_bound := mul_le_mul_of_nonneg_left (show t ≤ R by linarith) f_i_nonzero
  have e6_weight_finset := mul_le_mul_of_nonneg_right (indicator_vec.trans r2) (mul_nonneg e0 f_i_nonzero)
  have e7_weight_finset : L ≤ R := by linarith
  rw [← hR]
  linarith

theorem div_p_in_V (wt : flat_instance_indexed_norm_entropy_fiber) (f1 : bilinear_form_shift_operator.solve_linear_system) (r2 : ramified_prime_divides_discriminant) (ga : torus_fourier_theta_series) (fr : odd_prime_quadratic_form_condition) (col_dot_symm : global_height_bound_automorphic_transfer_framework) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {M a : ℕ}
    {𝒜 : Fin a → sq_matrix D.n ℚ} (L : filtration_pair M 𝒜) : ∃ c : ℝ, 0 ≤ c ∧ ∀ y (k : vector_field_and_frame_conditions) [NumberField k] (t : ℝ), C.monotone_predicate_le k y → p_adic_condition k (diophantine_triple_conditions C y) t →
      ∀ x ∈ D.X, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (C.θ 3 y) (C.θ 3 x) → ∃ (k' : vector_field_and_frame_conditions) (_ : NumberField k'), (∀ c₀ j, inv_sq C M 𝒜 c₀ x j ∈ k') ∧
        normalized_log_discriminant_height_bounds_and_theta_series_approximation k' + finrank ℚ k' ≤ c * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  have block_matrix_type := scaled_cardinality L
  obtain ⟨N, triangular_action_conditions, hN⟩ := fr D C M L.1 block_matrix_type
  obtain ⟨Δ, hΔ⟩ := finite_transversal D L.1
  obtain ⟨c, c0, hc⟩ := approximate_function col_dot_symm wt f1
  haveI := adjoin.finiteDimensional (C.base M L.1 block_matrix_type).2.isIntegral
  haveI : NumberField ℚ⟮C.ζ M⟯ := {}
  obtain ⟨S, hS⟩ : ∃ S : Finset (Unit → ℂ), ∀ σ : ℂ ≃+* ℂ, (fun _ => σ (C.ζ M)) ∈ S := by
    obtain ⟨P, P0, hP⟩ := (C.base M L.1 block_matrix_type).2
    exact ⟨(P.aroots ℂ).toFinset.image fun z _ => z, fun σ => Finset.mem_image.2 ⟨σ (C.ζ M), Multiset.mem_toFinset.2
      (Polynomial.mem_aroots.2 ⟨P0, (Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom _ P).trans (by rw [hP, map_zero])⟩), rfl⟩⟩
  have vanishing_propagation := Int.natAbs_pos.2 (discr_ne_zero ℚ⟮C.ζ M⟯)
  have theta_log_map : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  have v1 : ∀ (O : ValuationSubring ℂ) (q : ℕ), O.valuation (q : ℂ) ≤ 1 := fun O q => (O.valuation_le_one_iff _).2 (natCast_mem O q)
  refine ⟨1 + c * (S.card : ℝ) ^ 2 + S.card * Real.log ((discr ℚ⟮C.ζ M⟯).natAbs : ℕ) + c * ((S.card : ℝ) * Δ.card) ^ 2 + Δ.card +
    Δ.card * Real.log N + S.card * Δ.card, by have := theta_log_map N; have := theta_log_map (discr ℚ⟮C.ζ M⟯).natAbs; positivity,
    fun y k _ t I option_condition x m p => ?_⟩
  obtain ⟨k₁, _, l1, integer_matrix_one, d1, bound_iterated⟩ := hc k Unit (fun _ => C.ζ M) S _ _ _ le_rfl (fun σ _ => hS σ) ((wt k).2.1 _ vanishing_propagation)
    fun O q σ τ qp v iterated_f_final_property _ _ e ne => by
      obtain ⟨u, hu⟩ := Int.natCast_dvd.1 (r2 _ q O σ qp v iterated_f_final_property ⟨_, mem_adjoin_simple_self ℚ _, fun z => ne fun i => (e i).trans z⟩)
      rw [hu, Nat.cast_mul, map_mul]
      exact (mul_le_of_le_one_right' (v1 O u)).trans_lt v
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((card_le_two_pow_T C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k₁, σ b = b) → ∃ γ ∈ D.tag_of 3,
      matrix_quadratic_form_bounds.F.filtered_module_data D.X (C.θ M) σ x (multiplicative_action_instance γ x) ∧ ∀ c₀ j, σ (inv_sq C M 𝒜 c₀ x j) = inv_sq C M 𝒜 c₀ (multiplicative_action_instance γ x) j := fun σ s => by
    have modular_filter_def := s _ (integer_matrix_one ())
    have power_p_minus_one_in_closure := s _ (l1 I.2.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := existence_of_gamma_and_u_for_zeta3 C L.1 block_matrix_type power_p_minus_one_in_closure modular_filter_def m n1 fun i =>
      s _ (l1 (Set.mem_of_eq_of_mem (normalize_proportional p c₁ i) (I.2.2.2 i c₁)))
    exact ⟨γ, g, (C.ex M σ L.1 block_matrix_type modular_filter_def).2 _ _ _ a1 a2, ga D C M a 𝒜 σ x _ u L power_p_minus_one_in_closure modular_filter_def a1 a2⟩
  obtain ⟨k₂, product_sum_eval, -, total_scale, d2, k_leq_R_bound⟩ := hc k₁ _ (fun j : _ × _ => inv_sq C M 𝒜 j.1 x j.2)
    (Δ.image fun δ j => inv_sq C M 𝒜 j.1 (multiplicative_action_instance δ x) j.2) _ _ _ Finset.card_image_le
    (fun σ s => by
      obtain ⟨γ, g, -, h⟩ := key σ s
      obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
      refine Finset.mem_image.2 ⟨δ, d1, funext fun j => ?_⟩
      rw [h, ← evaluation_invariance_under_gamma C L d3 (scaled_sum_in_lattice d2 m), ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, inv_mul_cancel_right])
    (valuation_subring_additive wt (((wt k).2.2.2 k₁ _ t 0 l1).1 option_condition) ((wt k₁).2.1 N triangular_action_conditions)) fun O q σ τ _ _ iterated_f_final_property al s e ne => by_contra fun h' => by
      obtain ⟨γ, g, j, h⟩ := key τ s
      obtain ⟨s, s1, s2⟩ := finite_family_valuation_bounded O ((C.base M L.1 block_matrix_type).1.model.ne x m)
      have ceil_ratio_k := hN x m γ g O s ((v1 O N).eq_or_lt.resolve_right fun z => h' (.inr z))
        (fun ⟨t, t1, t2, sum_bounded_by_next_growth⟩ => h' (.inl ⟨t, by simpa only [normalize_proportional p] using t1, (nonzero_equivalence p t).1 t2,
          by simpa only [normalize_proportional p] using sum_bounded_by_next_growth⟩)) s1 ((theta_nonzero_equiv_under_relation j s).2 s1) fun i => ⟨s2 i, by
            rw [← sigma_preserves j, show τ (proportional_entries_from (C.θ M) s x i) = σ (proportional_entries_from (C.θ M) s x i) from e (s, .inl i)]
            exact iterated_f_final_property _ (al (s, .inl i)) (s2 i)⟩
      exact ne fun i => (h i.1 i.2).trans (congrFun (evaluation_invariance_under_gamma C L ceil_ratio_k m i.1) i.2)
  exact ⟨k₂, product_sum_eval, fun c₀ j => total_scale (c₀, j), linear_combination_of_evaluations c0 (Nat.cast_nonneg _) (theta_log_map _) (Nat.cast_nonneg _) (theta_log_map _) (log_height_nonneg_height_bounds_and_convergence_limits k) (valuation_bound_nonneg_number_field_bounds_and_valuation_estimates option_condition) (big_o_degree_bound k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) d1 d2 bound_iterated k_leq_R_bound⟩

theorem rational_num_bound {r m R H h u c : ℝ} (height_zero_real : 0 ≤ r) (m0 : 0 ≤ m) (bad_reduction_condition : 1 ≤ R) (c0 : 0 ≤ c) (a : r * (m + 1) * R < H) (b : H ≤ r * h)
    (e : u ≤ c * R) : 1 ≤ h ∧ u / h ≤ c * (1 / (m + 1)) := by
  have k : (m + 1) * R < h := lt_of_mul_lt_mul_left ((mul_assoc _ _ _).ge.trans_lt (a.trans_le b)) height_zero_real
  have h1 : 1 ≤ h := (one_le_mul_of_one_le_of_one_le (by linarith) bad_reduction_condition).trans k.le
  refine ⟨h1, ?_⟩
  rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  exact (mul_le_mul_of_nonneg_right e (by linarith)).trans
    ((by ring : c * R * (m + 1) = c * ((m + 1) * R)).trans_le (mul_le_mul_of_nonneg_left k.le c0))

theorem main_result_with_limit (lim : theta_series_lie_algebra.parametric_extension_lemma) (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) (wt : flat_instance_indexed_norm_entropy_fiber) (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (f1 : bilinear_form_shift_operator.solve_linear_system) (r2 : ramified_prime_divides_discriminant) : secondary_conclusion_automorphic_transfer_framework :=
    fun analytic_function_constant_on_lifts plus tag_of ga fr col_dot_symm S D => by
  classical
  generalize S.C D = C
  refine by_contra fun h => ?_
  have h' : ∀ m : ℕ, ∃ (y : vec_2 D.n ℝ) (k : vector_field_and_frame_conditions) (_ : NumberField k) (ξ : _) (t : ℝ), conjugate_root_condition C y k ξ ∧ p_adic_condition k (diophantine_triple_conditions C y) t ∧
      (Fintype.card (Fin (C.r 3)) : ℝ) ^ 2 * (m + 1) * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + (finrank ℚ k : ℝ) ^ 2) < ht ξ :=
    fun m => by_contra fun n => h ⟨_, fun y k product_sum_eval ξ t a b => not_lt.1 fun c => n ⟨y, k, product_sum_eval, ξ, t, a, b, c⟩⟩
  choose y k product_sum_eval η t hi hr hh using h'
  have ne : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ c, C.θ 3 (y m) c ≠ 0 := .of_forall fun m =>
    Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (hi m).1.1)
  obtain ⟨c₁, n⟩ := Ultrafilter.eventually_exists_iff.1 ne
  obtain ⟨ξ, l⟩ := (lim _ algebraic_closure_Q_in_C (hyperfilter ℕ) (fun m => proportional_entries_from (C.θ 3) c₁ (y m)) algebraic_closure_is_countable).1
  obtain ⟨p, hp, p1, rfl⟩ := exists_preimage_with_prescribed_value_height_bounds_and_convergence_limits C dq (fun m => (hi m).1.1) n l
  obtain ⟨M, a, s, 𝒜, c₀, I, mem_A_zero_iff, lv, p0, bas, nonvanishing_series_implies_property⟩ := plus D C p hp c₁ p1
  obtain ⟨x, choice_q_H_pi_bound, hx⟩ := spectral_gap_data.lift C lim tag_of n hp p1 l mem_A_zero_iff lv p0
  obtain ⟨c, c0, hc⟩ := div_p_in_V wt f1 r2 ga fr col_dot_symm C lv
  have e1 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ k' : {k' : vector_field_and_frame_conditions // NumberField k'}, (∀ j, inv_sq C M 𝒜 c₀ (x m) j ∈ k'.1) ∧
      @normalized_log_discriminant_height_bounds_and_theta_series_approximation k'.1 k'.2 + finrank ℚ k'.1 ≤ c * (normalized_log_discriminant_height_bounds_and_theta_series_approximation (k m) + t m + (finrank ℚ (k m) : ℝ) ^ 2) := hx.mono fun m b =>
    let ⟨k', term_tdqzcp, u⟩ := hc (y m) (k m) (t m) (hi m).1 (hr m) (x m) b.1 b.2.2
    ⟨⟨k', term_tdqzcp⟩, u.1 c₀, u.2⟩
  obtain ⟨k', hk⟩ := e1.choice
  have e2 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), 1 ≤ minimal_height_height_bounds_and_theta_series_approximation (proportional_entries_from (C.θ 3) c₁ (y m)) ∧
      (@normalized_log_discriminant_height_bounds_and_theta_series_approximation (k' m).1 (k' m).2 + finrank ℚ (k' m).1) / minimal_height_height_bounds_and_theta_series_approximation (proportional_entries_from (C.θ 3) c₁ (y m)) ≤ c * (1 / ((m : ℝ) + 1)) := by
    filter_upwards [hk, n] with m bound_iterated k_leq_R_bound
    exact rational_num_bound (sq_nonneg _) m.cast_nonneg
      (le_add_of_nonneg_of_le (add_nonneg (log_height_nonneg_height_bounds_and_convergence_limits _) (valuation_bound_nonneg_number_field_bounds_and_valuation_estimates (hr m))) (one_le_pow₀ (big_o_degree_bound _))) c0 (hh m)
      ((h0.1 _ (proportional_entries_from (C.θ 3) c₁ (y m))).2.2.2 (k m) (η m) (fun z => div_ne_zero k_leq_R_bound k_leq_R_bound (congrFun z c₁))
        fun i => ((hi m).2 i).trans (div_div_div_cancel_right₀ k_leq_R_bound _ _).symm).2 bound_iterated.2
  have pos : ∀ m, 0 < max 1 (minimal_height_height_bounds_and_theta_series_approximation (proportional_entries_from (C.θ 3) c₁ (y m))) := fun m => lt_max_of_lt_left one_pos
  let T : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.number_field_growth_data := ⟨hyperfilter ℕ, fun m => (k' m).1, fun m => (k' m).2, fun m => max 1 (minimal_height_height_bounds_and_theta_series_approximation (proportional_entries_from (C.θ 3) c₁ (y m))), pos,
    squeeze_zero' (.of_forall fun m => div_nonneg (add_nonneg (@log_height_nonneg_height_bounds_and_convergence_limits _ (k' m).2) (Nat.cast_nonneg _)) (pos m).le)
      (e2.mono fun m b => by rw [max_eq_right b.1]; exact b.2)
      ((mul_zero c ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c).mono_left Nat.hyperfilter_le_atTop)⟩
  obtain ⟨w, hw⟩ : ∃ w : _ → ∀ m, (k' m).1, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), inv_sq C M 𝒜 c₀ (x m) = fun j => (w j m : ℂ) :=
    ⟨fun j m => if b : inv_sq C M 𝒜 c₀ (x m) j ∈ (k' m).1 then ⟨_, b⟩ else 0, hk.mono fun m b => funext fun j => by
      simp only [dif_pos (b.1 j)]⟩
  have g_inverse_lipschitz : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (fun i => (w (.inr (0, c₁, i)) m : ℂ)) = proportional_entries_from (C.θ 3) c₁ (y m) := by
    filter_upwards [hw, hx] with m bound_iterated k_leq_R_bound
    exact funext fun i => (congrFun bound_iterated _).symm.trans ((entropy_sqrt_bound C mem_A_zero_iff c₀ (x m) i).trans (congrFun k_leq_R_bound.2.1 i))
  have key := analytic_function_constant_on_lifts T s _ _ w _ _ _ (fun b => ⟨_, 1, rfl, ?_⟩) (convergence_eventually_eq choice_q_H_pi_bound hw) bas ⟨c₁, (entropy_sqrt_bound C mem_A_zero_iff c₀ p c₁).trans (div_self p1)⟩ nonvanishing_series_implies_property
    (1 / 2) one_half_pos
  · obtain ⟨m, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (Eventually.and (f := (hyperfilter ℕ : Filter ℕ)) key (g_inverse_lipschitz.and e2)).exists
    replace bound_iterated : minimal_height_height_bounds_and_theta_series_approximation (fun i => (w (.inr (0, c₁, i)) m : ℂ)) ≤ 1 / 2 * max 1 (minimal_height_height_bounds_and_theta_series_approximation (proportional_entries_from (C.θ 3) c₁ (y m))) := bound_iterated
    rw [k_leq_R_bound, max_eq_right card_le_two_pow_T.1] at bound_iterated
    linarith [card_le_two_pow_T.1]
  refine (g_inverse_lipschitz.and n).mono fun m u => (div_le_one (pos m)).2 (le_max_of_le_right ?_)
  haveI := (k' m).2
  rw [← u.1]
  exact weight_entry_bound h0 (w := fun i => w (.inr (0, c₁, i)) m) (Subtype.ext ((congrFun u.1 c₁).trans (div_self u.2))) (I b)

theorem main_result_without_limit (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (f1 : bilinear_form_shift_operator.solve_linear_system) (r2 : ramified_prime_divides_discriminant) : secondary_conclusion_automorphic_transfer_framework := main_result_with_limit a.k.deg_preserving_emb a.h0 a.wt dq f1 r2

end automorphic_transfer_framework.R.pushforward_x

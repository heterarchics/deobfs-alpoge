import Proofs.bounded_growth_family
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial Module Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open reduction_valuation_roth (weighted_sum_sieve_parameters_and_approximation number_field_data value_group_of_family Over)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield reducible_to_good_system term_app)
noncomputable section
variable {ι τ : Type}

theorem lift_spec_x {k : Type} [Field k] {k₀ : Subfield k} {P : MvPolynomial τ k} (h : closure_under_ops_analytic_closure_operations k₀ P) :
    ∃ P₀ : MvPolynomial τ k₀, map k₀.subtype P₀ = P :=
  ⟨∑ α ∈ P.support, monomial α ⟨_, h α⟩, by rw [map_sum]; simp only [map_monomial]; exact P.as_sum.symm⟩
theorem subfield_of_alg_closed_field_is_alg_closed {k : Type} [Field k] [IsAlgClosed k] {k₀ : Subfield k} (h : algebraically_closed_in_subfield k₀) : IsAlgClosed k₀ :=
  .of_exists_root _ fun p m i => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero k p (Polynomial.degree_pos_of_irreducible i).ne'
    exact ⟨⟨x, h x ⟨p, m.ne_zero, hx⟩⟩, (algebraMap k₀ k).injective
      ((Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ _).symm.trans (hx.trans (map_zero _).symm))⟩
theorem valuation_eval_homogeneous_bound {R Ω : Type} [CommRing R] [Field Ω] (O : ValuationSubring Ω) (ρ : R →+* Ω) {A : MvPolynomial τ R} {M : ℕ}
    (h : A.IsHomogeneous M) {y : τ → Ω} {a b : O.ValueGroup} (ha : ∀ α ∈ A.support, O.valuation (ρ (A.coeff α)) ≤ a)
    (hb : ∀ i, O.valuation (y i) ≤ b) : O.valuation (eval₂ ρ y A) ≤ a * b ^ M := by
  rw [eval₂_eq]
  refine O.valuation.map_sum_le fun α s => ?_
  rw [map_mul, map_prod, ← h (mem_support_iff.1 s), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul' (ha α s) (Finset.prod_le_prod' fun i _ => by simpa using pow_le_pow_left' (hb i) (α i))
theorem germ_sum_representative {K : Type} [Field K] (s : Finset τ) (a : τ → Germ germ_filter K) :
    ∀ᶠ n in germ_filter, germ_rep (∑ i ∈ s, a i) n = ∑ i ∈ s, germ_rep (a i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using germ_zero_eventually_zero
  | insert i s h ih =>
    simp only [Finset.sum_insert h]
    filter_upwards [ih, germ_add_eventually_add (a i) (∑ i ∈ s, a i)] with n x y using y.trans (congrArg _ x)
variable [Fintype ι]
theorem germ_matrix_vector_mult {K : Type} [Field K] (g : Matrix ι ι (Germ germ_filter K)) (z : ι → Germ germ_filter K) :
    ∀ᶠ n in germ_filter, to_int_finsupp n (g *ᵥ z) = g.map (germ_rep · n) *ᵥ to_int_finsupp n z := by
  filter_upwards [eventually_all.2 fun i => germ_sum_representative Finset.univ fun j => g i j * z j,
    eventually_all.2 fun i => eventually_all.2 fun j => germ_mul_eventually_mul (g i j) (z j)] with n x y
  exact _root_.funext fun i => (x i).trans (Finset.sum_congr rfl fun j _ => y i j)
theorem aeval_matrix_det {K : Type} [Field K] [DecidableEq ι] {g : Matrix ι ι (Germ germ_filter K)} (h : g.det ≠ 0) :
    ∀ᶠ n in germ_filter, (g.map (germ_rep · n)).det ≠ 0 := by
  refine (germ_finite_forall_swap (p := fun n x => x ≠ 0 → g.map (germ_rep · n) *ᵥ x ≠ 0) fun y => ?_).mono fun n a b =>
    (exists_mulVec_eq_zero_iff.2 b).elim fun x c => a x c.1 c.2
  rcases eq_or_ne y 0 with rfl | residual_vector
  · exact (germ_zero_eventually_zero (K := K)).mono fun n a b => absurd (_root_.funext fun _ => a) b
  · filter_upwards [vector_x_one_ne_zero fun z => h (exists_mulVec_eq_zero_iff.1 ⟨y, residual_vector, z⟩), germ_matrix_vector_mult g y] with n a b _ using b ▸ a
theorem linear_change_polynomial_identity {k L : Type} [Field k] [Infinite k] [Field L] [Algebra k L] {F G : ι → MvPolynomial ι k} {g : Matrix ι ι k}
    (h : ∀ y, term_app F (g *ᵥ y) = g *ᵥ term_app G y) (z : ι → L) :
    (fun i => aeval (g.map (algebraMap k L) *ᵥ z) (F i)) = g.map (algebraMap k L) *ᵥ fun i => aeval z (G i) := by
  have nat_index_eq : ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (A : ι → MvPolynomial ι k),
      (fun i => aeval z (∑ j, C (g i j) * A j)) = g.map (algebraMap k L) *ᵥ fun j => aeval z (A j) :=
    fun L _ _ z A => _root_.funext fun i => by simp [mulVec, dotProduct]
  have pair_two_eq_add : ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (A : MvPolynomial ι k),
      aeval (g.map (algebraMap k L) *ᵥ z) A = aeval z (bind₁ (fun i => ∑ j, C (g i j) * X j) A) := fun L _ _ z A => by
    rw [aeval_bind₁, nat_index_eq]; simp only [aeval_X]
  rw [← nat_index_eq]
  exact _root_.funext fun i => (pair_two_eq_add L z _).trans (congrArg _ (MvPolynomial.funext fun y =>
    (pair_two_eq_add k y _).symm.trans ((congrFun (h y) i).trans (congrFun (nat_index_eq k y G) i).symm)))

theorem germ_valuation_lower_bound_approximation_germ_main {D : ℕ → ℕ} {w : ℕ → ℝ} (p : transcendence_setup_transcendence_approximation_main D w) {R : Type} [Field R] [IsAlgClosed R] (ρ : R →+* Q)
    (hρ : ∀ a, ρ a ∈ subfield_bounded_by_D_w D w) (G : ι → MvPolynomial ι R) {e : ℕ} (hG : ∀ i, (G i).IsHomogeneous e)
    (h : ∀ y : ι → R, (∀ i, eval y (G i) = 0) → y = 0) (z : ι → Q) : ∃ c : ℕ, ∀ᶠ n in germ_filter,
      e * weighted_sum_sieve_parameters_and_approximation (to_int_finsupp n z) ≤ weighted_sum_sieve_parameters_and_approximation (to_int_finsupp n fun i => eval₂ ρ z (G i)) + c * (D n : ℝ) ^ c * w n := by
  classical
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, .of_forall fun n => (congrArg (_ * ·) (reduction_valuation_roth.height_const_zero (germ_rep 0 n))).trans_le (by simpa using reduction_valuation_roth.abs_log_height_nonneg _)⟩
  obtain ⟨M, q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := E291425.nullstellensatz_homogeneous G e hG h
  obtain ⟨ι', _, x, ⟨c, a1⟩, ⟨i₁, a2⟩, a3⟩ := exists_sublist_covering p
    (Finset.univ.biUnion fun j : ι × ι => (q j.1 j.2).support.image fun α => ρ ((q j.1 j.2).coeff α)) fun a s => by
      obtain ⟨_, -, s⟩ := Finset.mem_biUnion.1 s
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 s
      exact (membership_iff_scalar_bounded p).1 (hρ _)
  have ev_negation_identity : ∀ l, z l ^ (M + e) = ∑ i, eval₂ ρ z (q l i) * eval₂ ρ z (G i) := fun l => by
    simpa only [eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X] using (congrArg (eval₂ ρ z) (existence_of_t_and_pi l)).symm
  obtain ⟨u, hu⟩ : ∃ u : ι → Q, ∀ i, eval₂ ρ z (G i) = u i := ⟨_, fun _ => rfl⟩
  simp only [hu] at ev_negation_identity ⊢
  obtain ⟨l₀, integral_operator_analytic⟩ := Function.ne_iff.1 z0
  have u0 : u ≠ 0 := fun s => pow_ne_zero (M + e) integral_operator_analytic (by simp [ev_negation_identity, s])
  obtain ⟨B, hB⟩ := successor_via.valuation_inequality_to_logarithmic_bound z (fun j : ι' × ι => x j.1 * u j.2) z0 e 1 one_ne_zero fun O _ => by
    obtain ⟨l, -, hl : value_group_of_family O z = O.valuation (z l)⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨l₀, Finset.mem_univ _⟩ fun i => O.valuation (z i)
    obtain ⟨j, -, hj : value_group_of_family O x = O.valuation (x j)⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ fun i => O.valuation (x i)
    have index_three : 0 < value_group_of_family O z := (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 integral_operator_analytic)).trans_le (valuation_of_element_le_sup_valuation O ⟨l₀, rfl⟩)
    rw [map_one, one_mul, pow_one]
    refine le_of_mul_le_mul_left ?_ (pow_pos index_three M)
    rw [← pow_add]
    refine ((congrArg (· ^ (M + e)) hl).trans (map_pow _ _ _).symm).trans_le ?_
    rw [ev_negation_identity]
    refine O.valuation.map_sum_le fun i _ => ?_
    rw [map_mul]
    refine (mul_le_mul' (valuation_eval_homogeneous_bound O ρ (field_extension_valuation_closure l i) (fun α s => valuation_of_element_le_sup_valuation O (a3 _ (Finset.mem_biUnion.2 ⟨(l, i), Finset.mem_univ _,
      Finset.mem_image_of_mem _ s⟩))) fun i => valuation_of_element_le_sup_valuation O ⟨i, rfl⟩) le_rfl).trans ?_
    rw [hj, mul_right_comm, ← map_mul, mul_comm]
    exact mul_le_mul' le_rfl (valuation_of_element_le_sup_valuation O ⟨(j, i), rfl⟩)
  obtain ⟨b, hb⟩ := exists_nat_ge B
  refine ⟨c + b, ?_⟩
  filter_upwards [a1, hB, p, vector_x_one_ne_zero (Function.ne_iff.2 ⟨i₁, a2.trans_ne one_ne_zero⟩ : x ≠ 0), vector_x_one_ne_zero u0,
    eventually_all.2 fun i : ι' × ι => germ_mul_eventually_mul (x i.1) (u i.2)] with n h s p x0 u0 r
  have d1 : (1 : ℝ) ≤ D n := Nat.one_le_cast.2 p.1
  have := entrywise_bound_add_group_action_estimates d1 (zero_le_one.trans p.2) c b
  have : (b : ℝ) * 1 * 1 ≤ b * D n ^ b * w n := by gcongr; exacts [one_le_pow₀ d1, p.2]
  have k := (congrArg weighted_sum_sieve_parameters_and_approximation (_root_.funext r)).trans (reduction_valuation_roth.height_mul_additive x0 u0)
  rw [Nat.cast_one, one_mul] at s
  exact le_trans s ((congrArg (· + B) k).trans_le (by change _ ≤ weighted_sum_sieve_parameters_and_approximation (to_int_finsupp n u) + _; linarith))

theorem enriched_data.top {δ n : ℕ} (d : enriched_data δ n) {g : Matrix (Fin 3) (Fin 3) dual_algebraic_closure_Q} (h : g.det ≠ 0) : ∃ z u : Fin 3 → dual_algebraic_closure_Q,
    n * (d.D : ℝ) ^ n * (d.τ + d.U / (δ : ℝ) ^ d.J) < weighted_sum_sieve_parameters_and_approximation z ∧ weighted_sum_sieve_parameters_and_approximation u ≤ weighted_sum_sieve_parameters_and_approximation z ∧ g *ᵥ u = d.f.up d.σ (g *ᵥ z) := by
  obtain ⟨γ, rfl⟩ : ∃ γ : GL (Fin 3) dual_algebraic_closure_Q, γ.1 = g := ⟨.mkOfDetNeZero g h, rfl⟩
  obtain ⟨y, hy⟩ := not_forall.1 fun s => d.option_condition ⟨γ⁻¹, s⟩
  obtain ⟨⟨a, b, c, lt, e⟩, hy⟩ := Classical.not_imp.1 hy
  obtain ⟨j, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := (Finset.range b).exists_max_image (fun j => weighted_sum_sieve_parameters_and_approximation ((γ⁻¹).1 *ᵥ (d.f.up d.σ)^[j] y))
    ⟨a, Finset.mem_range.2 lt⟩
  simp only [Finset.mem_range] at aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay
  have k : ∀ v : Fin 3 → dual_algebraic_closure_Q, γ.1 *ᵥ ((γ⁻¹).1 *ᵥ v) = v := fun v => by rw [mulVec_mulVec, γ.mul_inv, one_mulVec]
  refine ⟨_, (γ⁻¹).1 *ᵥ (d.f.up d.σ)^[j + 1] y, (not_le.1 hy).trans_le (j_cusp_form_discriminant_decay 0 (by omega)), ?_,
    by rw [k, k, Function.iterate_succ_apply']⟩
  rcases (Nat.succ_le_of_lt aeval_ring_hom_transcendence_composite_result).eq_or_lt with rfl | s
  · rw [e, mulVec_smul]
    rcases eq_or_ne c 0 with rfl | c0
    · rw [zero_smul]
      exact (reduction_valuation_roth.height_const_zero 0).trans_le (reduction_valuation_roth.abs_log_height_nonneg _)
    · exact (reduction_valuation_roth.height_smul_invariant_reduction_valuation_roth _ c0).trans_le (j_cusp_form_discriminant_decay a lt)
  · exact j_cusp_form_discriminant_decay _ s

theorem is_approximation_germ_main : emptiness_of_extension := fun δ S f hf => by
  refine ⟨S.satisfies_specialization_and_algebraic_closure_transfer, fun ⟨g, G, g_at_base, hG, h_frame_closure, e⟩ => ?_⟩
  haveI := subfield_of_alg_closed_field_is_alg_closed S.satisfies_specialization_and_algebraic_closure_transfer
  choose G₀ h₀ using fun i => lift_spec_x (h_frame_closure i)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = g.map (algebraMap S.algebraic_closure_type Q) := ⟨_, rfl⟩
  have h_gamma_nonneg : γ.det ≠ 0 := fun s => g_at_base ((algebraMap S.algebraic_closure_type Q).injective
    (((algebraMap S.algebraic_closure_type Q).map_det g).trans ((congrArg det hγ).symm.trans (s.trans (map_zero _).symm))))
  choose! z u a1 a2 a3 using fun n => (S.d n).top (g := γ.map (germ_rep · n))
  obtain ⟨Z, morphism_evaluation_at_points⟩ := germ_finite_surjective z
  obtain ⟨c, hc⟩ := germ_valuation_lower_bound_approximation_germ_main S.degree_tau_bound_convergence ((algebraMap S.algebraic_closure_type Q).comp S.subfield_from_data.subtype) (fun a => a.2) G₀
    (fun i => IsHomogeneous.of_map S.subfield_from_data.subtype.injective (h₀ i ▸ hG.hom i)) (fun y s => _root_.funext fun i =>
      Subtype.ext (congrFun (hG.factorial_from_nonvanishing (S.subfield_from_data.subtype ∘ y) fun j => by rw [← h₀, ← MvPolynomial.map_eval, s, map_zero]) i)) Z
  have k := linear_change_polynomial_identity e Z
  rw [← hγ, show (fun i => aeval Z (G i)) = fun i => eval₂ ((algebraMap S.algebraic_closure_type Q).comp S.subfield_from_data.subtype) Z (G₀ i) from
    _root_.funext fun i => by rw [← h₀, aeval_def, eval₂_map]] at k
  generalize (fun i => eval₂ ((algebraMap S.algebraic_closure_type Q).comp S.subfield_from_data.subtype) Z (G₀ i)) = W at k hc
  have : ∀ᶠ n in germ_filter, False := by
    filter_upwards [hc, morphism_evaluation_at_points, aeval_matrix_det h_gamma_nonneg, germ_matrix_vector_mult γ Z, germ_matrix_vector_mult γ W, hf.2, germ_filter_cofinite c, S.degree_tau_bound_convergence,
      eventually_all.2 fun i => S.approx_commutes_with_aeval (γ *ᵥ Z) (f.F i)] with n box_power box_scalar_multiple card_le_two_pow_threshold complex_expression_le_bound bound_le_two_pow_threshold poly_struct_invariance p_adic_quotient_comp h_bound_le_threshold implies_nine_le
    have nat_index_eq : γ.map (germ_rep · n) *ᵥ to_int_finsupp n W = γ.map (germ_rep · n) *ᵥ u n := by
      rw [← bound_le_two_pow_threshold, ← k, a3 n card_le_two_pow_threshold, ← box_scalar_multiple, ← complex_expression_le_bound]
      exact _root_.funext fun i => (implies_nine_le i).trans (by rw [poly_struct_invariance, eval_map]; rfl)
    rw [box_scalar_multiple, mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 card_le_two_pow_threshold.isUnit) nat_index_eq] at box_power
    have d1 : (1 : ℝ) ≤ (S.d n).D := Nat.one_le_cast.2 h_bound_le_threshold.1
    have d2 : (2 : ℝ) ≤ f.d := by exact_mod_cast hG.two
    have kronecker_delta_index := zero_le_one.trans h_bound_le_threshold.2
    have : c * ((S.d n).D : ℝ) ^ c * ((S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) ≤
      n * ((S.d n).D : ℝ) ^ n * ((S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) := by gcongr
    have := mul_le_mul_of_nonneg_right d2 (reduction_valuation_roth.abs_log_height_nonneg (z n))
    linarith [a1 n card_le_two_pow_threshold, a2 n card_le_two_pow_threshold]
  exact this.exists.elim fun _ => id

end
end height_chain_conjectures.approximation_germ_main

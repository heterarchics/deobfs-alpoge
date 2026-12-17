import Proofs.galois_descent_vanishing_transfer
import Proofs.integer_matrix_mod_equivalence
import Proofs.theta_transformation_formula
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
open Matrix Complex Filter Topology matrix_quadratic_form_bounds.number_theoretic_transfer matrix_quadratic_form_bounds.torus_fourier_theta_series matrix_quadratic_form_bounds.poly_q
open MvPolynomial (eval C X aeval monomial)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem eval_smul_homogeneous_height_chain_conjectures {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem greedy_fix (a2 : F.countable_subfield_galois_property_irreducible_component_dimension_3) {K : Subfield ℂ} (hK : Countable K) {c : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ c = c) : c ∈ K := by
  obtain ⟨-, a, b⟩ := a2 K hK
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, u, rfl⟩; exact h σ u))
  have x : ∀ i, IsAlgebraic K (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, s1, -, ⟨L, _, l1, sum_type_cardinality_bound⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h _ (s1 i), h _ (s1 j)]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨y, e⟩ := IntermediateField.mem_bot.1 (sum_type_cardinality_bound 0 1)
  exact (e.trans (div_one c)).subst (motive := (· ∈ K)) y.2

theorem diophantine_condition_holds (a2 : F.countable_subfield_galois_property_irreducible_component_dimension_3) : galois_descent_criterion_number_theoretic_transfer := by
  classical
  intro A κ _ Y θ K hK H k P
  induction hn : P.support.card using Nat.strong_induction_on generalizing P with | _ n ih =>
  intro h z
  subst hn
  have lt : ∀ {Q R : MvPolynomial κ ℂ} {m}, Q.support ⊆ P.support → R.support ⊆ P.support → m ∈ P.support →
      Q.coeff m = R.coeff m → (Q - R).support ⊂ P.support := fun a b c d => (Finset.ssubset_iff_of_subset
    ((MvPolynomial.support_sub _ _ _).trans (Finset.union_subset a b))).2 ⟨_, c, by simp [d]⟩
  have hs : ∀ {Q : MvPolynomial κ ℂ} (c : ℂ), Q.IsHomogeneous k → (c • Q).IsHomogeneous k := fun c =>
    (MvPolynomial.homogeneousSubmodule κ ℂ k).smul_mem c
  obtain rfl | ne := eq_or_ne P 0
  · exact zero_mem _
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 ne
  obtain ⟨Q, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, existence_of_z_v_t_pi, field_extension_rational_function_closure⟩ : ∃ Q : MvPolynomial κ ℂ, P.coeff m • Q = P ∧ Q.coeff m = 1 ∧ Q.support ⊆ P.support ∧
      Q.IsHomogeneous k ∧ ∀ τ ∈ Y, eval (θ τ) Q = 0 := ⟨(P.coeff m)⁻¹ • P, smul_inv_smul₀ hm P, by simp [hm],
    MvPolynomial.support_smul, hs _ h, fun τ a => by simp [z τ a]⟩
  by_cases! c : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → MvPolynomial.map σ.toRingHom Q - Q = 0
  · exact field_extension_valuation_closure ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨existence_of_z_v_t_pi, fun m => greedy_fix a2 hK fun σ a =>
      (MvPolynomial.coeff_map σ.toRingHom Q m).symm.trans (congrArg (·.coeff m) (sub_eq_zero.1 (c σ a))), field_extension_rational_function_closure⟩)
  obtain ⟨σ, a, c⟩ := c
  have r1 := lt ((MvPolynomial.support_map_subset σ.toRingHom Q).trans ev_negation_identity) ev_negation_identity (MvPolynomial.mem_support_iff.2 hm)
    (by simp [MvPolynomial.coeff_map, existence_of_t_and_pi])
  have r2 := (existence_of_z_v_t_pi.map σ.toRingHom).sub existence_of_z_v_t_pi
  have real_inequality_convexity : ∀ τ ∈ Y, eval (θ τ) (MvPolynomial.map σ.toRingHom Q - Q) = 0 := fun τ b => by
    obtain ⟨p, -, u, s, v, w⟩ := H σ.symm (fun y x => σ.symm_apply_eq.2 (a y x).symm) τ b
    have := field_extension_rational_function_closure p u
    rw [w, eval_smul_homogeneous_height_chain_conjectures existence_of_z_v_t_pi, mul_eq_zero, or_iff_right (pow_ne_zero k v)] at this
    rw [map_sub, field_extension_rational_function_closure τ b, sub_zero, ← map_zero σ.toRingHom, ← this, MvPolynomial.map_eval]
    congr 2; funext i; simp
  generalize MvPolynomial.map σ.toRingHom Q - Q = R at *
  obtain ⟨j, hj⟩ := MvPolynomial.ne_zero_iff.1 c
  rw [← sub_add_cancel P ((P.coeff j / R.coeff j) • R)]
  exact add_mem (ih _ (Finset.card_lt_card (lt subset_rfl (MvPolynomial.support_smul.trans r1.1)
    (r1.1 (MvPolynomial.mem_support_iff.2 hj)) (by simp [hj]))) _ rfl (h.sub (hs _ r2)) fun τ b => by simp [z τ b, real_inequality_convexity τ b])
    (Submodule.smul_mem _ _ (ih _ (Finset.card_lt_card r1) R rfl r2 real_inequality_convexity))

theorem ex_pow_monotone (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [← zpow_natCast, ← exp_integer_power, Int.cast_natCast]
theorem epsilon_M_exp_identity {M : ℕ} : epsilon_M M = ex (1 / (8 * M ^ 2)) ^ 4 := by
  rw [epsilon_M, ex_pow_monotone]; congr 1; push_cast; ring

theorem diophantine_finite_zero_set_consequence (dq : galois_descent_criterion_number_theoretic_transfer) (t0 : spec_condition_a) : finite_zero_set_completeness_number_theoretic_transfer := by
  rintro g M ⟨-, ⟨𝒯, ⟨M0, -, -, c, -, -, -, -, -, -, B⟩, hT⟩, g1, -⟩ c₀
  have hz := epsilon_M_exp_identity (M := M)
  generalize ex (1 / (8 * M ^ 2)) = ζ at *
  let φ : MvPolynomial (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ℤ →+* MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ := (aeval fun o => o.elim (C ζ) X : _ →ₐ[ℤ] _).toRingHom
  have e : ∀ x f, aeval (fun o : Option (extended_index_type_sieve_bilinear_intersection_axioms g M) => o.elim ζ x) f = eval x (φ f) := fun x =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := (aeval fun o : Option (extended_index_type_sieve_bilinear_intersection_axioms g M) => o.elim ζ x : _ →ₐ[ℤ] ℂ).toRingHom)
      (g := (eval x).comp φ) (RingHom.ext_int _ _) fun o => by cases o <;> simp [φ])
  obtain ⟨𝓔, hE⟩ := IsNoetherian.noetherian (⨅ τ ∈ {τ ∈ symm_implies g | rational_theta_series M τ c₀ ≠ 0}, RingHom.ker ((eval (boltzmann_factor M c₀ τ)).comp φ))
  replace hE : ∀ f, f ∈ Ideal.span (𝓔 : Set _) ↔ ∀ τ ∈ symm_implies g, rational_theta_series M τ c₀ ≠ 0 → eval (boltzmann_factor M c₀ τ) (φ f) = 0 := fun f => by
    rw [Ideal.span, hE]; simp
  simp only [e]
  refine ⟨𝓔, fun τ a b f c => (hE f).1 (Ideal.subset_span c) τ a b, fun x hx ⟨T, t1, t2⟩ => ?_⟩
  replace hx : ∀ F ∈ φ.range, (∀ τ ∈ symm_implies g, rational_theta_series M τ c₀ ≠ 0 → eval (boltzmann_factor M c₀ τ) F = 0) → eval x F = 0 := by
    rintro _ ⟨f, rfl⟩ a
    exact (Ideal.span_le (I := RingHom.ker ((eval x).comp φ))).2 hx ((hE f).2 a)
  have combined_left_adjustment : ∀ c, X c ∈ φ.range := fun c => ⟨X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap C)).2
    (Set.singleton_subset_iff.2 ⟨X none, by simp [φ]⟩)
  have one : x c₀ - 1 = 0 := by simpa using hx _ (sub_mem (combined_left_adjustment c₀) (one_mem _)) fun τ _ b => by simp [boltzmann_factor, b]
  obtain ⟨τ, a, s, -, rfl⟩ := B.image x ⟨T, (hT T).2 t1, Finset.prod_ne_zero_iff.2 t2⟩ fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ (symm_implies g) (rational_theta_series M) (Subfield.closure {ζ}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v =>
          ((t0 g M M0 g1).1 σ (by rw [hz, map_pow, u ζ (Subfield.subset_closure rfl)]) p v).imp
            fun _ w => w.elim fun _ w => w.2) k P h z)
    rintro Q ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩
    have mono : ∀ m, ∃ b ≠ 0, C b ∈ φ.range ∧ C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
      obtain ⟨u, hu, v, ratio_le_sum_cross, w⟩ := Subfield.mem_closure_iff.1 (existence_of_t_and_pi m)
      obtain rfl | v0 := eq_or_ne v 0
      · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
      refine ⟨v, v0, xC v ratio_le_sum_cross, ?_⟩
      rw [MvPolynomial.monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
      exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (combined_left_adjustment i) _)
    obtain ⟨b, index_three, -, box_power⟩ := Finset.sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
      (fun F => ∃ b ≠ 0, C b ∈ φ.range ∧ C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, index_three, box_power, box_scalar_multiple⟩ =>
        ⟨a * b, mul_ne_zero a0 index_three, by
          rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (C a) (C b), mul_assoc]
          exact ⟨mul_mem box_power a1, add_mem (mul_mem box_power a2) (mul_mem a1 box_scalar_multiple)⟩⟩)
      ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
    rw [← Q.as_sum] at box_power
    have := hx _ box_power fun τ a _ => by
      rw [map_mul, show boltzmann_factor M c₀ τ = (rational_theta_series M τ c₀)⁻¹ • rational_theta_series M τ from funext fun _ => div_eq_inv_mul _ _, eval_smul_homogeneous_height_chain_conjectures field_extension_valuation_closure,
        ev_negation_identity τ a, mul_zero, mul_zero]
    rw [map_mul, MvPolynomial.eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left index_three
  replace one : s * rational_theta_series M τ c₀ = 1 := sub_eq_zero.1 one
  exact ⟨τ, a, right_ne_zero_of_mul_eq_one one, funext fun c => by
    rw [boltzmann_factor, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left one]; rfl⟩

theorem matrix_action_mod_n {N : ℕ} {A : real_matrix g ℤ} (h : approx_mod_integer N A 1) (a : finite_index_full_lattice g) : ∃ n, A *ᵥ a = a + (N : ℤ) • n := by
  choose B hB using h
  exact ⟨of B *ᵥ a, by rw [← smul_mulVec, ← show A - 1 = (N : ℤ) • of B from Matrix.ext hB, sub_mulVec, one_mulVec]; abel⟩
theorem theta_shift_identity_galois_descent_theta_functions (τ : valuation_ring_structure g) (a n : finite_index_full_lattice g) {N : ℕ} (h : 0 < N) : (coefficient_true_branch τ fun i => ((a + ((2 * N : ℕ) : ℤ) • n) i : ℚ) / N) =
    ex (card_product_bound_T n a / N) * coefficient_true_branch τ fun i => (a i : ℚ) / N := by
  have := theta_integer_shift τ a ((2 : ℤ) • n) (Int.natCast_ne_zero.2 h.ne')
  rw [smul_smul, Int.cast_natCast, mul_comm (N : ℤ)] at this
  refine this.trans (congrArg (· * _) (ex_periodic_mod_two (2 * sign_of_bool n) ?_))
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  simp only [sign_of_bool, card_product_bound_T, smul_dotProduct, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2 : ℤ) _ 2, ← Finset.mul_sum]
  push_cast; field_simp; ring
def nat_seq_to_real_seq {M : ℕ} (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : finite_index_full_lattice g := fun i => ((c i : ℕ) : ℤ)
theorem coefficient_sum_formula {M : ℕ} (τ : valuation_ring_structure g) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : rational_theta_series M τ c = coefficient_true_branch τ fun i => (nat_seq_to_real_seq c i : ℚ) / M := by simp [rational_theta_series, nat_seq_to_real_seq]
theorem even_length_avg_formula (l : ℕ) (τ : valuation_ring_structure g) (a : finite_index_full_lattice g) : theta_function_evaluation_at_scaled_point (2 * l) τ a = coefficient_true_branch τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  rw [theta_function_evaluation_at_scaled_point]; congr 1; funext i; push_cast; ring

theorem alg_closed_reindexing_and_membership_galois_descent_theta_functions (sum_type_cardinality_bound : inductive_hypothesis) (analytic_zeta_polynomial_dependence_result : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) : automorphism_preserves_coefficients := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, g1, -⟩ σ c₀ τ hτ τ' hτ' h0 hz hr
  have ⟨M0, valuation_integral_closure_convergence, _, c, _, _, _, _, _, _, B⟩ := lv
  have height_bound_exponent_core_height_inequality : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have p2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨τ₁, u, mk, k, nat_index_eq, pair_two_eq_add⟩ := g1 σ τ hτ
  obtain ⟨r, pair_three_eq_mul⟩ := ex_equals_exp_ratio (pair_two_eq_add.symm.trans (show σ (epsilon_M M) = epsilon_M M by rw [epsilon_M_exp_identity, map_pow, hz]))
  have pair_four_eq_neg : k - 1 = (2 * M ^ 2 : ℕ) * r := by
    apply Int.cast_injective (α := ℂ); push_cast; field_simp at pair_three_eq_mul; linear_combination pair_three_eq_mul
  have curry_pair : approx_mod_integer (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [nat_index_eq]; rintro (i | i) (j | j) <;> simp only [Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq] <;> (try split_ifs) <;> simp_all
  obtain ⟨κ, kappa_witness, hκ⟩ := mk.val
  have n1 : ∀ c, σ (rational_theta_series M τ c) = κ * rational_theta_series M τ₁ c := fun c => by
    obtain ⟨n, hn⟩ := matrix_action_mod_n curry_pair (nat_seq_to_real_seq c)
    rw [coefficient_sum_formula, hκ M _ p2 dvd_rfl, hn, show ((2 * M ^ 2 : ℕ) : ℤ) = (2 * M : ℕ) * M by push_cast; ring, mul_smul,
      theta_shift_identity_galois_descent_theta_functions _ _ _ M0, ← coefficient_sum_formula, card_product_bound_T, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ height_bound_exponent_core_height_inequality,
      exp_int_one, one_mul]
  have term_one_x : rational_theta_series M τ₁ c₀ ≠ 0 := right_ne_zero_of_mul (n1 c₀ ▸ (map_ne_zero σ).2 h0)
  have total_scale : rational_theta_series M τ' c₀ ≠ 0 := fun z => by simpa [boltzmann_factor, h0, z] using hr c₀
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ₁ mk.tgt τ' hτ' ⟨_, div_ne_zero total_scale term_one_x, funext fun c => by
    have := hr c
    rw [boltzmann_factor, boltzmann_factor, map_div₀, n1, n1, mul_div_mul_left _ _ kappa_witness] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ total_scale]⟩
  obtain ⟨ε, e1, e2⟩ := exists_unit_norm_one_equiv_action sum_type_cardinality_bound γ (B.poly_congruent_mod_uniformizer_implies_divisibility γ hγ)
  rw [← e2 _ mk.tgt] at total_scale ⊢
  have rho_inv_mul_eq_one := convergence_right_translation analytic_zeta_polynomial_dependence_result mk ε (.inl (rel_dvd_of_dvd (valuation_integral_closure_convergence.mul_left 2) e1))
  have d : 2 * M ∣ 2 * M ^ 2 := mul_dvd_mul_left 2 (dvd_pow_self M two_ne_zero)
  have c2 : approx_mod_integer (2 * M) (ε.1 * u (2 * M ^ 2)) 1 := mul_one (1 : real_matrix g ℤ) ▸ equiv_conj_mul e1 (rel_dvd_of_dvd d curry_pair)
  refine ⟨_, rho_inv_mul_eq_one, mod_equiv_trans (rho_inv_mul_eq_one.zmod_cast_compatibility _ _ p2 d) c2, ?_⟩
  obtain ⟨κ, kappa_witness, hκ⟩ := rho_inv_mul_eq_one.val
  obtain ⟨n, hn⟩ := matrix_action_mod_n c2 (nat_seq_to_real_seq c₀)
  obtain ⟨k, s, hk⟩ : ∃ (k : ℕ) (s : ℤ), k + card_product_bound_T n (nat_seq_to_real_seq c₀) = M * s := ⟨(-card_product_bound_T n (nat_seq_to_real_seq c₀) % M).toNat, -(-card_product_bound_T n (nat_seq_to_real_seq c₀) / M), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; ring⟩
  refine ⟨8 * M * k, fun l N theta_nonvanishing_bound hN a => ?_⟩
  rw [unit_is_type_fn, unit_is_type_fn, map_div₀, even_length_avg_formula, even_length_avg_formula, hκ _ N theta_nonvanishing_bound (by convert hN using 1; ring), coefficient_sum_formula τ, hκ M _ p2 dvd_rfl, hn,
    theta_shift_identity_galois_descent_theta_functions _ _ _ M0, ← coefficient_sum_formula, mul_div_mul_left _ _ kappa_witness, div_mul_eq_div_div_swap, div_eq_iff (exp_complex_nonzero _), mul_right_comm,
    ex_pow_monotone, ← ex_additive_law, ex_periodic_mod_two (b := 0) s, ex_zero, one_mul]
  have := congrArg (Int.cast : ℤ → ℂ) hk
  push_cast at this ⊢
  field_simp
  linear_combination this

theorem analytic_on_symmetric_domain_galois_descent_theta_functions (m : good_uniformization_hypotheses.rational_point_modular_growth) : analytic_on_symmetric_domain_number_theoretic_transfer := fun g y => (m g y).1.1

end matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure

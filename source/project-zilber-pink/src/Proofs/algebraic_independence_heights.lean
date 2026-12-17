import Proofs.algebraic_independence_transfer_2
import Proofs.orbit_quadratic_forms
import Proofs.symplectic_block_matrix_3
import Proofs.galois_descent_theta_functions

set_option autoImplicit false
noncomputable section
namespace good_triples_height.K
open MvPolynomial Finset matrix_quadratic_form_bounds matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds theta_series_lie_algebra theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport Matrix
open approximation_growth_bounds (growth_param_conditions E Le)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (poly_size_bound)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (finset_inr_univ)
open roth_type_height_bounds (height_of_evaluation)

variable {g r M : ℕ}

theorem nonvanishing_coefficient_algebraic_independence_heights_2 (h2 : 2 ∣ M) (h : 0 < M) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (z : Fin g → ℂ) : ∃ c, poly_size_bound M τ c z ≠ 0 := by
  obtain ⟨q, rfl⟩ := h2
  obtain ⟨m, hm⟩ := theta_series_lie_algebra.compatible_complex_real_algebra_structure.theta_nonvanishing_shift hτ ((((2 * q : ℕ) : ℂ))⁻¹ • torus_fourier_theta_series.cast_vec_int_to_rat 0) z
  rw [← theta_series_lie_algebra.compatible_complex_real_algebra_structure.unit_factor_two (by omega)] at hm
  obtain ⟨p, k, -, e⟩ := theta_series_lie_algebra.compatible_complex_real_algebra_structure.truncated_composition_in_kernel h (0 + (q : ℤ) • m)
  rw [theta_series_lie_algebra.compatible_complex_real_algebra_structure.scaled_eval_eq_normalized]
  exact ⟨p, right_ne_zero_of_mul ((e τ z).symm.trans_ne hm)⟩

theorem approximation_with_polynomial_bound_algebraic_independence_heights_2 (h4 : 4 ∣ M) (h : 0 < M) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (h0 : ∀ c, theta_series_lie_algebra.co M T (none, c) = rational_theta_series M (delta_i T) c)
    {N d : ℕ} (triangular_action_conditions : 0 < N) (hz : height_bounds_and_theta_series_approximation.epsilon_M M ^ N = 1) (hd : N + 4 + 2 ^ (g + g) ≤ d) {s : ℂ} (s0 : s ≠ 0)
    {S : Option (coefficient_sum_type g r M) → ℂ} (S0 : S none = height_bounds_and_theta_series_approximation.epsilon_M M) (S1 : ∀ k, S (some k) = s * theta_series_lie_algebra.co M T k) (p : finset_inr_univ r)
    (e : p.1.1 ≠ p.1.2) : (∃ c, S (some (some p, c)) ≠ 0) ∧ ∃ t ≠ 0, ∀ c,
      ∃ A Q : MvPolynomial (Option (Fin 3 × separating_model_data g M)) ℤ, integer_matrix_properties A d (2 ^ d) ∧ integer_matrix_properties Q d (2 ^ d) ∧ aeval (S ∘ three_way_shifted_sum p) A ≠ 0 ∧
        t * (S (some (some p, c)) * aeval (S ∘ three_way_shifted_sum p) A) = aeval (S ∘ three_way_shifted_sum p) Q := by
  have h2 : 2 ∣ M := .trans ⟨2, rfl⟩ h4
  have d0 := le_of_add_le_left hd
  have hτ : delta_i T ∈ symm_implies g := hT.2
  have v0 : ∀ c, S (three_way_shifted_sum p (some (0, c))) = s * rational_theta_series M (delta_i T) c := fun c => (S1 _).trans (congrArg _ (h0 c))
  have v : ∀ o c, S (some (o, c)) = s * (poly_size_bound M (delta_i T) c (cross_block_apply T o) * ex (quadratic_form_bottom_block T o)) := fun o c => by rw [S1, co_gaussian_formula hT.1]
  have v1 : ∀ c, S (three_way_shifted_sum p (some (1, c))) = _ := v (some ⟨(p.1.1, p.1.1), le_rfl⟩)
  have v2 : ∀ c, S (three_way_shifted_sum p (some (2, c))) = _ := v (some ⟨(p.1.2, p.1.2), le_rfl⟩)
  have v3 := v (some p)
  have bound_g_by_beta_J : S (three_way_shifted_sum p none) = height_bounds_and_theta_series_approximation.epsilon_M M := S0
  rw [show cross_block_apply T (some p) = cross_block_apply T (some ⟨(p.1.1, p.1.1), le_rfl⟩) + cross_block_apply T (some ⟨(p.1.2, p.1.2), le_rfl⟩) by
    rw [cross_block_apply, cross_block_apply, cross_block_apply, ← mulVec_add]
    refine congrArg _ (_root_.funext fun j => ?_)
    by_cases a : j = p.1.1
    · simp [orbit_embedding, theta_series_lie_algebra.fin_enum_to_poly_ring, a, e]
    · simp [orbit_embedding, theta_series_lie_algebra.fin_enum_to_poly_ring, a]] at v3
  have x := fun o => torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series (quadratic_form_bottom_block T o)
  have x1 := x (some ⟨(p.1.1, p.1.1), le_rfl⟩)
  have c0_prime_bound := x (some ⟨(p.1.2, p.1.2), le_rfl⟩)
  have n0_times_c0_cubed_bound := x (some p)
  clear x v
  generalize ex (quadratic_form_bottom_block T (some p)) = m_divisible_by_three, ex (quadratic_form_bottom_block T (some ⟨(p.1.1, p.1.1), le_rfl⟩)) = l1,
    ex (quadratic_form_bottom_block T (some ⟨(p.1.2, p.1.2), le_rfl⟩)) = choice_q_H_pi_bound, cross_block_apply T (some ⟨(p.1.1, p.1.1), le_rfl⟩) = z,
    cross_block_apply T (some ⟨(p.1.2, p.1.2), le_rfl⟩) = w at *
  obtain ⟨b, hb⟩ := nonvanishing_coefficient_algebraic_independence_heights_2 h2 h hτ (z - w)
  obtain ⟨q, hq, -⟩ := theta_series_lie_algebra.compatible_complex_real_algebra_structure.zmod_char_group_homomorphism h4 h hτ 0
  refine ⟨(nonvanishing_coefficient_algebraic_independence_heights_2 h2 h hτ (z + w)).imp fun c a => (v3 c).trans_ne (mul_ne_zero s0 (mul_ne_zero a n0_times_c0_cubed_bound)),
    2 ^ g * poly_size_bound M (delta_i T) b (z - w) * (s * l1 ^ 2 * choice_q_H_pi_bound ^ 2 / m_divisible_by_three), mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hb)
      (div_ne_zero (mul_ne_zero (mul_ne_zero s0 (pow_ne_zero _ x1)) (pow_ne_zero _ c0_prime_bound)) n0_times_c0_cubed_bound), fun c => ?_⟩
  obtain ⟨u, hu, u1⟩ := theta_series_lie_algebra.compatible_complex_real_algebra_structure.zmod_char_group_homomorphism h4 h hτ (theta_series_lie_algebra.compatible_complex_real_algebra_structure.vec_to_int c + theta_series_lie_algebra.compatible_complex_real_algebra_structure.vec_to_int b + theta_series_lie_algebra.compatible_complex_real_algebra_structure.vec_to_int q)
  obtain ⟨n, y, hy⟩ := theta_series_lie_algebra.compatible_complex_real_algebra_structure.independence_union_theorem_instance g M h4 h c b q u fun i => by
    have := u1 i
    simp only [Pi.add_apply, theta_series_lie_algebra.compatible_complex_real_algebra_structure.vec_to_int] at this
    omega
  refine ⟨X (some (0, q)) * X (some (0, u)), ∑ η, X none ^ (n η % N) * (X (some (1, y η 0)) * X (some (1, y η 1)) *
    X (some (2, y η 2)) * X (some (2, y η 3))), ((integer_matrix_properties.X _).mul (integer_matrix_properties.X _)).mono (by omega) (by
      rw [mul_one]; exact one_le_pow₀ one_le_two), (integer_matrix_properties.height_sum_le_bounded_arithmetic_instances_3 univ (D := d) (B := 1) fun η _ => (((integer_matrix_properties.X _).pow _).mul
      ((((integer_matrix_properties.X _).mul (integer_matrix_properties.X _)).mul (integer_matrix_properties.X _)).mul (integer_matrix_properties.X _))).mono (by have := Nat.mod_lt (n η) triangular_action_conditions; omega) (by simp)).mono
      le_rfl ?_, ?_, ?_⟩
  · rw [mul_one]
    have : (univ : Finset (fin_g_coproduct g → Fin 2)).card ≤ 2 ^ d :=
      le_trans (le_of_eq (by simp)) ((le_of_add_le_right hd).trans Nat.lt_two_pow_self.le)
    exact_mod_cast this
  · simp only [map_mul, aeval_X, Function.comp_apply, v0]
    exact mul_ne_zero (mul_ne_zero s0 hq) (mul_ne_zero s0 hu)
  · simp only [map_sum, map_mul, map_pow, aeval_X, Function.comp_apply, v0, v1, v2, v3, bound_g_by_beta_J, ← pow_eq_pow_mod _ hz]
    have := congrArg (s ^ 4 * l1 ^ 2 * choice_q_H_pi_bound ^ 2 * ·) (hy _ hτ z w)
    simp only [mul_sum] at this
    refine Eq.trans (by field_simp) (this.trans (sum_congr rfl fun η _ => by ring))

theorem card_pairs_formula (n : ℕ) : 2 * Fintype.card (finset_inr_univ n) = n * (n + 1) := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin n)), Sym2.card, Nat.choose_two_right, Fintype.card_fin,
    Nat.add_sub_cancel, mul_comm (n + 1), Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]

def algebraic_independence_extension_algebraic_independence_heights_2 : Prop := ∀ g M b, approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M b → ∀ c₀ : separating_model_data g M, ∀ τ ∈ symm_implies g, rational_theta_series M τ c₀ ≠ 0 → ∃ p ∈ symm_implies g,
  rational_theta_series M p c₀ ≠ 0 ∧ ∃ j : finset_inr_univ g → separating_model_data g M, AlgebraicIndependent ℚ (growth_factor_growth_sequence_moments M c₀ p ∘ j)

theorem extension_preserves_projection {τ : triplet_structure g} (h : τ ∈ symm_implies g) (r : ℕ) : ∃ T ∈ extended_siegel_domain g r, delta_i T = τ := by
  have e : delta_i ((fromBlocks τ 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm : triplet_structure (g + r)) = τ := by
    ext i j; simp [delta_i]
  exact ⟨_, ⟨(IsSymm.fromBlocks h.1 transpose_zero isSymm_zero).submatrix _, (congrArg (· ∈ symm_implies g) e).mpr h⟩, e⟩

theorem finite_ideal_generator_completeness_group_representation_bounds (gl_int_to_matrix_R : main_prop_statement_good_triples_height) (cut : approximation_growth_bounds.Q.algebraic_dependence_transfer_algebraic_dependence_transfer_2) (gp : algebraic_independence_extension_algebraic_independence_heights_2) (dq : number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (weight_div_mul_left : theta_series_lie_algebra.orbit_stabilizer_axioms) (cl : theta_series_lie_algebra.prop_canonical_bound) (rk : theta_series_lie_algebra.vanishing_limit_property)
    (gc : theta_series_lie_algebra.galois_equivariance_prop) (bound_iterated : theta_series_lie_algebra.germ_valuation_axioms) : finite_ideal_generator_completeness_good_triples_height := by
  intro g M lv r R amf_construction c₀
  classical
  have G := gl_int_to_matrix_R g M lv
  have germ_at_zero := G.pure.1.1
  by_cases h0 : ∃ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.co M T c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => ⟨mem_singleton.1 h ▸ integer_matrix_properties.one_2.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun T a b => absurd ⟨T, a, b⟩ h0⟩, fun x h => absurd (h 1 (mem_singleton_self _)) (by simp)⟩
  obtain ⟨T₀, t1, t2⟩ := h0
  obtain ⟨𝔭, -, hp⟩ := (weight_div_mul_left g r).2.1
  obtain ⟨-, ⟨T, hT, c1, c2⟩, -, abs_le_one_cases⟩ := cl g r M _ _ G.good 𝔭 T₀ (hp T₀ t1).1
  rw [(hp T₀ t1).2.1] at hT c2 abs_le_one_cases
  rw [(hp T₀ t1).2.2] at c1
  have M0 := germ_at_zero.to_nat_primrec
  have h4 : 4 ∣ M := germ_at_zero.compatible_structure_canonical_family.2.1
  have triangular_action_conditions : 0 < 8 * M ^ 2 := by positivity
  have hz : height_bounds_and_theta_series_approximation.epsilon_M M ^ (8 * M ^ 2) = 1 := by
    rw [height_bounds_and_theta_series_approximation.epsilon_M, show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 triangular_action_conditions.ne'), mul_one, Complex.exp_two_pi_mul_I]
  have nu : ∀ T ∈ extended_siegel_domain g r, ∀ c, theta_series_lie_algebra.co M T (none, c) = rational_theta_series M (delta_i T) c := fun T a c =>
    (((bound_iterated g r).1 T a).2.2.2 M (none, c)).2
  obtain ⟨s, s0, hs⟩ := specialization_vanishing_transfer c2 (mem_algebraicClosure_iff.2 (.of_pow triangular_action_conditions (hz ▸ isAlgebraic_one)) : height_bounds_and_theta_series_approximation.epsilon_M M ∈ F.algebraic_closure_Q_in_C)
  have ind : ∀ {σ : Type} [Fintype σ] (k : coefficient_sum_type g r M) (j : σ → coefficient_sum_type g r M), ∀ T' ∈ extended_siegel_domain g r, theta_series_lie_algebra.co M T' k ≠ 0 →
      (AlgebraicIndependent ℚ fun i => theta_series_lie_algebra.co M T' (j i) / theta_series_lie_algebra.co M T' k) →
        AlgebraicIndependent ℚ fun o : Option σ => s * theta_series_lie_algebra.co M T (o.elim k j) := fun {σ} _ k j T' a b c => by
    obtain ⟨t, ht⟩ := scale_algebraic_independence c
    refine independence_transfer_via_vanishing (fun f v => ?_) ht
    have := hs (rename (fun o : Option σ => some (o.elim k j)) f) (by rw [aeval_rename]; exact v) T' a (t / theta_series_lie_algebra.co M T' k)
    rw [aeval_rename] at this
    exact (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp [b, div_mul_eq_mul_div, mul_div_assoc])).trans this
  obtain ⟨q, q_bracket_bound, -⟩ := theta_series_lie_algebra.compatible_complex_real_algebra_structure.zmod_char_group_homomorphism h4 M0 hT.2 0
  have pm_identity := (nu T hT q).trans_ne q_bracket_bound
  have ev_negation_identity : theta_series_lie_algebra.co M T ≠ 0 := fun e => pm_identity (congrFun e _)
  obtain ⟨j, hj⟩ := ((rk _ _ F.algebraic_closure_Q_in_C _ _ ev_negation_identity ev_negation_identity).1 _ pm_identity _).1 c1.ge
  have i_two_ge_one := transcendence_degree_and_diophantine_approximation.is_bounded_degree_poly_eval.independent_subset_lower_bound_trans_degree (fun o : Option (coefficient_sum_type g r M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) fun k => s * theta_series_lie_algebra.co M T k)
    (fun o : Option _ => some (o.elim (none, q) j)) (ind _ j T hT pm_identity (hj.restrictScalars (algebraMap ℚ F.algebraic_closure_Q_in_C).injective))
  obtain ⟨τ, p1, p2, f, hf⟩ := gp g M _ germ_at_zero q _ hT.2 q_bracket_bound
  obtain ⟨T', two_pow_le_ack_three, rfl⟩ := extension_preserves_projection p1 r
  have inv_gamma_mul_eq_one := ind (none, q) (fun i => (none, f i)) T' two_pow_le_ack_three ((nu T' two_pow_le_ack_three q).trans_ne p2) (by simp only [nu T' two_pow_le_ack_three]; exact hf)
  have hR := germ_at_zero.tower_one_lower_bound.mono amf_construction.1
  have l := fun j n (h : n ≤ 65536) => Le.self_2 (j := j) (R := R) h
  have a := fun j n (h : n ≤ R) => Le.le_of_le_R (j := j) h
  have g1 : g ≤ R := le_of_add_le_left amf_construction.2
  have r1 : r ≤ R := le_of_add_le_right amf_construction.2
  have n0 : Le 5 R (8 * M ^ 2 + 4 + 2 ^ (g + g)) := (((l 2 8 (by norm_num)).mul ((a 0 M (germ_at_zero.le.1.trans amf_construction.1)).pow
    (l 0 2 (by norm_num)))).add (l 3 4 (by norm_num))).add ((l 1 2 (by norm_num)).pow ((a 0 g g1).add (a 0 g g1))).mono
  have n1 := approximation_growth_bounds.le_one_of_le_enum hR (((l 5 1 (by norm_num)).add n0).add n0.mono).mono
  have shift_two := approximation_growth_bounds.le_one_of_le_enum hR (((((a 0 r r1).mul (a 0 r r1)).add (l 1 1 (by norm_num))).mul
    (a 2 _ (germ_at_zero.le.2.trans amf_construction.1))).add (l 3 1 (by norm_num))).mono
  have degree_triple : E 5 (E 2 (E 1 R)) ≤ E 9 R := by rw [approximation_growth_bounds.E_add_cancel, approximation_growth_bounds.E_add_cancel]; exact approximation_growth_bounds.E_mono_left (by norm_num) R
  have square_cubic_bound := amf_construction.1.trans (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R)
  have triple_product_cubic_bound : 65536 ≤ E 9 R := hR.E 9
  have height_zero_real := germ_at_zero.rel_zero_explicit_form
  have r2 := G.rel
  obtain ⟨𝓔, e1, e2⟩ := finite_defining_set_for_vanishing cut (fun o : Option (coefficient_sum_type g r M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) fun k => s * theta_series_lie_algebra.co M T k) (hR.E 1) (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_option]
    refine le_trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp)))
      (le_of_eq (by simp [two_mul])))) shift_two) fun L _ _ _ y hy => (transcendence_degree_bound_algebraic_independence_heights_2 (g := g) (f := fun o : Option (finset_inr_univ g) => o.elim q f)
      (by convert inv_gamma_mul_eq_one using 2 with o; cases o <;> rfl) triangular_action_conditions (by generalize 2 ^ (g + g) = t at n1; omega) hz
      (fun c => (height_zero_real fun o => o.elim c fun o => o.elim q f).imp fun P v => ⟨v.1, monotone_in_parameters_valuation_subring_separation_2 v.2.1 square_cubic_bound, by
        simp only [Option.elim_some, nu T hT]; exact v.2.2 _ hT.2 s⟩)
      (fun o c => (r2 (fun o => o.elim q f) c).imp fun P v => ⟨v.1, monotone_in_parameters_valuation_subring_separation_2 v.2.1 square_cubic_bound, by
        have := v.2.2 _ hT.2 (cross_block_apply T o) s (s * ex (quadratic_form_bottom_block T o))
        refine Eq.trans (congrArg (aeval · P) (_root_.funext ?_)) this
        rintro (i | i)
        · exact congrArg (s * ·) (nu T hT _)
        · exact (congrArg (s * ·) (co_gaussian_formula hT.1 o (c i))).trans ((mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _))⟩)
      n1 (approximation_with_polynomial_bound_algebraic_independence_heights_2 h4 M0 hT (nu T hT) triangular_action_conditions hz le_rfl s0 rfl fun _ => rfl) hy).trans (le_trans (by
        have d1 := card_pairs_formula g
        have d2 := card_pairs_formula r
        have d3 : (g + r) * (g + r + 1) = g * (g + 1) + r * (r + 1) + 2 * (r * g) := by ring
        rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin]
        omega) i_two_ge_one)
  generalize E 5 (E 2 (E 1 R)) = R', E 9 R = R'' at *
  refine ⟨insert (X (some c₀) - 1) 𝓔, forall_mem_insert _ _ _ |>.2 ⟨⟨((integer_matrix_properties.X _).sub_2 (integer_matrix_properties.one_2.mono (Nat.zero_le _)
    le_rfl)).mono (by omega) (by rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)),
    fun T₁ _ v => by simp [F.proportional_entries_from, v]⟩, fun P v => ⟨monotone_in_parameters_valuation_subring_separation_2 (e1 P v).1 degree_triple, fun T₁ w _ => Eq.trans (congrArg
      (fun x => aeval (fun o : Option (coefficient_sum_type g r M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) x) P) (_root_.funext fun k => div_eq_inv_mul _ _))
      (hs P (e1 P v).2 T₁ w _)⟩⟩, fun x hx off => ?_⟩
  have one : x c₀ = 1 := sub_eq_zero.1 (by simpa using hx _ (mem_insert_self _ _))
  obtain ⟨T₁, w, t, -, rfl⟩ := abs_le_one_cases x off fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ (extended_siegel_domain g r) (theta_series_lie_algebra.co M) (Subfield.closure {height_bounds_and_theta_series_approximation.epsilon_M M}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v =>
          (gc g r M M0 germ_at_zero.p_adic_main_theorem σ (by
            rw [matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.epsilon_M_exp_identity, map_pow]; exact congrArg (· ^ 4) (u _ (Subfield.subset_closure rfl))) p v).imp
            fun _ w => w.elim fun _ w => w.2) k P h z)
    rintro Q ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩
    obtain ⟨b, index_three, P, hP⟩ := hensel_lemma_style double_submodule_via_product
    refine (mul_eq_zero.1 ((hP x).symm.trans (e2 _ (fun f v => hx f (mem_insert_of_mem v)) P ?_))).resolve_left index_three
    rw [hP]
    exact mul_eq_zero_of_right _ ((matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.homogeneous_poly_scaling_analytic_independent_extension u1 s _).trans (mul_eq_zero_of_right _ (triple_product_of_t_minus_one_is_zero T hT)))
  have v : theta_series_lie_algebra.co M T₁ c₀ ≠ 0 := right_ne_zero_of_mul_eq_one one
  exact ⟨T₁, w, v, _root_.funext fun k => (div_eq_inv_mul _ _).trans
    (congrArg (· * _) (eq_inv_of_mul_eq_one_left one).symm)⟩

end good_triples_height.K

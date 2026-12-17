import Proofs.sieve_bilinear_implication_chain

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L)

variable {A : masking_structure} {n : ℕ}

private theorem monotone_in_parameters_main_estimates_and_descent (h_intro_116 : is_sieve) (bilinear_axioms : approximation_data_implies_structure_sieve_bilinear_intersection_axioms_3) (S : algebraic_cocycle_data A n) {𝒜 σ : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → integer_valued_function} {w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2}
    {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ} (h : S.multiplicative_homomorphism_structure Z w a y e p m)
    (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') : S.multiplicative_homomorphism_structure Z w a y e' p' m' := by
  classical
  exact (h_intro_116 S).mono h hm fun P hP hR =>
    (bilinear_axioms S P Z w a y e p hP hR).Z_satisfies_relation y e' p' (by simpa using he) hp

private theorem monotone_in_discriminant {R : ℕ} {D D' : ℝ} {y : A.M.F} (h : A.equivariant_module R D y) (hD : D ≤ D') :
    A.equivariant_module R D' y :=
  ⟨h.1, h.2.1, h.2.2.trans hD⟩

private theorem real_inequality_c_l_u_q {q u l c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hl : 0 ≤ l)
    (hc : c ≤ u) : c * (l / u ^ 5) ≤ l / q ^ 90 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hu0 : 0 < u := one_pos.trans_le hu1
  have q_le_u : q ^ 90 ≤ u ^ 4 :=
    ((pow_le_pow_right₀ hq (by norm_num)).trans hu).trans (le_self_pow₀ hu1 (by norm_num))
  calc c * (l / u ^ 5) ≤ u * (l / u ^ 5) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = l / u ^ 4 := by field_simp
    _ ≤ l / q ^ 90 := div_le_div_of_nonneg_left hl (by positivity) q_le_u

private theorem real_inequality_c_J_q {q u J c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (left_kernel_of_one_minus_eps : u ^ 36 ≤ J)
    (hc : c ≤ u) : c * J ^ (11 / 2 : ℝ) ≤ J ^ 6 / q ^ 20 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have j_squared_eq_neg_one : 0 < J := (one_le_pow₀ hu1).trans_lt' one_pos |>.trans_le left_kernel_of_one_minus_eps
  have hs : u * q ^ 20 ≤ J ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc u * q ^ 20 ≤ u * u :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hq (by norm_num)).trans hu) (by linarith)
      _ ≤ √J := by
          refine Real.le_sqrt_of_sq_le ?_
          calc (u * u) ^ 2 = u ^ 4 := by ring
            _ ≤ u ^ 36 := pow_le_pow_right₀ hu1 (by norm_num)
            _ ≤ J := left_kernel_of_one_minus_eps
  rw [le_div_iff₀ (by positivity)]
  calc c * J ^ (11 / 2 : ℝ) * q ^ 20 ≤ u * J ^ (11 / 2 : ℝ) * q ^ 20 := by gcongr
    _ = u * q ^ 20 * J ^ (11 / 2 : ℝ) := by ring
    _ ≤ J ^ (1 / 2 : ℝ) * J ^ (11 / 2 : ℝ) := by gcongr
    _ = J ^ 6 := by
      rw [← Real.rpow_add j_squared_eq_neg_one, show (1 / 2 : ℝ) + 11 / 2 = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]

private theorem real_inequality_t_le_J {u t l J : ℝ} (hu : 1 ≤ u) (ht : u ^ 60 ≤ t) (hl : t ^ 20 ≤ l)
    (left_kernel_of_one_minus_eps : l * t ^ 29 ≤ J ^ (1 / 10 : ℝ)) (j_squared_eq_neg_one : 0 ≤ J) : t ^ 49 ≤ J := by
  have main_hypothesis_bundle_instance : 1 ≤ t := (one_le_pow₀ hu).trans ht
  have h_sq_le_2 : t ^ 49 ≤ J ^ (1 / 10 : ℝ) :=
    calc t ^ 49 = t ^ 20 * t ^ 29 := by ring
      _ ≤ l * t ^ 29 := by gcongr
      _ ≤ J ^ (1 / 10 : ℝ) := left_kernel_of_one_minus_eps
  have hJ1 : 1 ≤ J := by
    by_contra hlt
    have : J ^ (1 / 10 : ℝ) < 1 := Real.rpow_lt_one j_squared_eq_neg_one (not_le.1 hlt) (by norm_num)
    linarith [one_le_pow₀ (n := 49) main_hypothesis_bundle_instance]
  calc t ^ 49 ≤ J ^ (1 / 10 : ℝ) := h_sq_le_2
    _ ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    _ = J := Real.rpow_one J

private theorem natural_number_inequality_bound_main_estimates_and_descent {Q V U n p r j : ℕ} (hq : 100 ≤ Q) (hj : j + 1 ≤ n) (hn : n ≤ Q)
    (hU : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    (j + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95 ≤ U := by
  have hP1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have hn1 : 1 ≤ n := by omega
  have h7 : 6 * n * (p + 1) ^ n + 1 ≤ 7 * n * (p + 1) ^ n := by
    nlinarith [Nat.mul_le_mul hn1 hP1]
  have hQ : 210 * Q ^ 3 * Q ^ 95 ≤ Q ^ 100 :=
    calc 210 * Q ^ 3 * Q ^ 95 = 210 * Q ^ 98 := by ring
      _ ≤ Q ^ 2 * Q ^ 98 := by gcongr; nlinarith
      _ = Q ^ 100 := by ring
  calc (j + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95
      ≤ n * (30 * n * (7 * n * (p + 1) ^ n) * (r + 1) ^ n) * V * Q ^ 95 := by gcongr
    _ = 210 * n ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by ring
    _ ≤ 210 * Q ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ ≤ Q ^ 100 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ = Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) := by ring
    _ ≤ U := hU

private theorem real_inequality_kappa_c_a_z {q u v l J κ c X a z : ℝ} (hq : 100 ≤ q) (hu : 1 ≤ u)
    (hc : c * v * q ^ 95 ≤ u) (hc0 : 0 ≤ c) (boolean_component_weight : 0 ≤ v) (left_kernel_of_one_minus_eps : 0 ≤ J) (h_nonneg_expression : 0 ≤ κ)
    (hκ : κ ≤ 2 / 5 * l ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ q) (hX : X * q ^ 95 ≤ 3 * J) :
    κ * (a * (z + X)) + c * (l ^ 2 * (v * J) / u) + c * (l ^ 2 * (v * J) / u ^ 3) ≤
      a * κ * z + l / q ^ 90 * l * J := by
  have zero_character_bounded_denominator : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have h_witness_72 : X ≤ 3 * J / q ^ 95 := by rw [le_div_iff₀ (by positivity)]; exact hX
  have h1 : κ * (a * X) ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) :=
    calc κ * (a * X) ≤ κ * (a * (3 * J / q ^ 95)) := by gcongr
      _ ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) := by gcongr
  have h3 : c * (l ^ 2 * (v * J) / u ^ 3) ≤ c * (l ^ 2 * (v * J) / u) := by
    gcongr
    exact le_self_pow₀ hu (by norm_num)
  have h2 : c * (l ^ 2 * (v * J) / u) ≤ l ^ 2 * J / q ^ 95 := by
    rw [mul_div_assoc', div_le_div_iff₀ hu0 (by positivity)]
    calc c * (l ^ 2 * (v * J)) * q ^ 95 = c * v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right hc hw
      _ = l ^ 2 * J * u := by ring
  have six_fifths_q_le_pow5 : 6 / 5 * q + 2 ≤ q ^ 5 := by
    have : q ^ 2 ≤ q ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have e1 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) =
      l ^ 2 * J * (6 / 5 * q + 2) / q ^ 95 := by field_simp; ring
  have e2 : l / q ^ 90 * l * J = l ^ 2 * J * q ^ 5 / q ^ 95 := by field_simp
  have h4 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) ≤
      l / q ^ 90 * l * J := by
    rw [e1, e2]; gcongr
  nlinarith

private theorem real_inequality_bound_main_estimates_and_descent_2 {q u v l J a : ℝ} (hq : 1 ≤ q) (hu : 1 ≤ u) (boolean_component_weight : v * q ^ 95 ≤ u)
    (cons_le_sum_pairs : 0 ≤ v) (left_kernel_of_one_minus_eps : 0 ≤ J) (ha : 0 ≤ a) :
    0 + ((1 : ℕ) : ℝ) * (l ^ 2 * (v * J) / u ^ 3) ≤ a + l / q ^ 90 * l * J := by
  have zero_character_bounded_denominator : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have h1 : l ^ 2 * (v * J) / u ^ 3 ≤ l ^ 2 * (v * J) / u :=
    div_le_div_of_nonneg_left (by positivity) hu0 (le_self_pow₀ hu (by norm_num))
  have h2 : l ^ 2 * (v * J) / u ≤ l ^ 2 * J / q ^ 95 := by
    rw [div_le_div_iff₀ hu0 (by positivity)]
    calc l ^ 2 * (v * J) * q ^ 95 = v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right boolean_component_weight hw
      _ = l ^ 2 * J * u := by ring
  have h3 : l ^ 2 * J / q ^ 95 ≤ l / q ^ 90 * l * J := by
    rw [show l / q ^ 90 * l * J = l ^ 2 * J / q ^ 90 by ring]
    exact div_le_div_of_nonneg_left hw (by positivity) (pow_le_pow_right₀ hq (by norm_num))
  simp only [Nat.cast_one, one_mul, zero_add]
  linarith

private theorem shifted_unit_function_is_pi_single (j : Fin n) :
    (index_indicator (n := n) (fun _ : Unit => (j : ℕ) + 1) : Unit × Fin n → ℝ≥0) =
      Pi.single ((), j) 1 := by
  funext q
  obtain ⟨⟨⟩, i⟩ := q
  simp [index_indicator, Pi.single_apply, Fin.ext_iff]

theorem eight_hypotheses_imply_opaque_conclusion : condition_n_proposition := by
  intro h_intro_116 h_intro_32 bilinear_axioms h_main_11 h_weight_le_submodule theta_in_nonunits h_intro_62 h_exists_base h_main_hypothesis_4 A n _ S _ _ Q V U p j₀ J t G Ω hP
  classical
  have hL := h_intro_62 hP
  have hB := h_exists_base hP
  have hF := h_main_hypothesis_4 hP
  have hpb := theta_in_nonunits hP
  have h_q_ge_100 : 100 ≤ Q := hP.par.q_lower_bound.1
  have n_lt_q : n ≤ Q := hP.par.q_lower_bound.2.2.1
  have h_vol_lower_bound : 8 ≤ V := hP.par.q_lower_bound.2.2.2.1
  have term_ccpivc : Q ^ 100 * V ≤ U := hpb.2.2.2.1.1
  have h_extra_48 : G.r + 1 ≤ U := hpb.2.2.2.1.2.1
  have h_omega_le_u : Ω.r ≤ U := hpb.2.2.2.1.2.2
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast h_q_ge_100
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ Q := by linarith
  have hV : (8 : ℝ) ≤ V := by exact_mod_cast h_vol_lower_bound
  have hU : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U := le_trans (Nat.le_mul_of_pos_right _ (by omega)) term_ccpivc
    exact_mod_cast this
  have extension_defect : (1 : ℝ) ≤ U := (one_le_pow₀ integral_valued_implies_bounded_denominator).trans hU
  have hVU : (V : ℝ) * (Q : ℝ) ^ 95 ≤ U := by
    have : V * Q ^ 95 ≤ U := le_trans (by
      calc V * Q ^ 95 ≤ V * Q ^ 100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
            (by norm_num))
        _ = Q ^ 100 * V := by ring) term_ccpivc
    exact_mod_cast this
  have h_sum_in_span : 0 ≤ log_three_times_bound_plus_house A.F := hP.par.size.2.1
  have h_diff_det_2 : 0 ≤ degree_dependent_constant A.F := (h_intro_32 (F := A.F) 0 0).2.2.2.2.2.2.2.1
  have hfg : 0 ≤ threshold_H A.F n := by unfold threshold_H; positivity
  have hsum : (Q : ℝ) ^ 100 * (log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + threshold_H A.F n) ≤ J :=
    hP.par.size.2.2.2
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (mul_nonneg (by positivity) (by linarith)) hsum
  have t_pow_49_le_j : t ^ 49 ≤ J :=
    real_inequality_t_le_J extension_defect hP.par.q_lower_bound.2.2.2.2 hpb.1 hpb.2.1 j_squared_eq_neg_one
  have t_ge_hundred : (100 : ℝ) ≤ t :=
    (hq.trans ((le_self_pow₀ integral_valued_implies_bounded_denominator (by norm_num)).trans hU)).trans
      ((le_self_pow₀ extension_defect (by norm_num)).trans hP.par.q_lower_bound.2.2.2.2)
  have main_hypothesis_bundle_instance : (1 : ℝ) ≤ t := by linarith
  have h_u_pow_le_j : (U : ℝ) ^ 36 ≤ J :=
    calc (U : ℝ) ^ 36 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ extension_defect (by norm_num)
      _ ≤ t := hP.par.q_lower_bound.2.2.2.2
      _ ≤ t ^ 49 := le_self_pow₀ main_hypothesis_bundle_instance (by norm_num)
      _ ≤ J := t_pow_49_le_j
  have height_of_pair_u_one : 100 * t ^ 2 ≤ J :=
    calc 100 * t ^ 2 ≤ t * t ^ 2 := by gcongr
      _ = t ^ 3 := by ring
      _ ≤ t ^ 49 := pow_le_pow_right₀ main_hypothesis_bundle_instance (by norm_num)
      _ ≤ J := t_pow_49_le_j
  have degree_const_bound : degree_dependent_constant A.F ≤ J / (Q : ℝ) ^ 13 := by
    rw [le_div_iff₀ (by positivity)]
    calc degree_dependent_constant A.F * (Q : ℝ) ^ 13 ≤ (log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + threshold_H A.F n) *
          (Q : ℝ) ^ 100 :=
          mul_le_mul (by linarith) (pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)) (by positivity)
            (by linarith)
      _ ≤ J := by linarith
  have h_nonneg_expression : 0 ≤ S.κ := le_trans (by positivity) hL.lam.2.1
  refine ⟨fun b z j W hsize h_trans_basis => ?_, fun Λ _ z hΛ => ?_⟩
  · have hoff : (fun I : Finset (Fin Ω.r) => z + weight_complement (extended_object S Q V U j₀ J t Ω).x I) =
        fun _ => z := by
      funext I
      simp [weight_complement, extended_object]
    have transcendence_basis_2 : realizes_L W (fun _ : Finset (Fin Ω.r) => z) 0 := hoff ▸ h_trans_basis
    have hj : (j : ℕ) + 1 ≤ n := j.isLt
    have ha0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by positivity
    have h_log_deriv : ((j : ℕ) : ℝ) + 1 ≤ Q := by exact_mod_cast hj.trans n_lt_q
    cases b with
    | false =>
      obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ Q ^ 13 + 1 ∧
          z = J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := hsize
      have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
      have h_div_nonneg_2 : J / (Q : ℝ) ^ 12 ≤ J / 100 :=
        div_le_div_of_nonneg_left j_squared_eq_neg_one (by norm_num) (hq.trans (le_self_pow₀ integral_valued_implies_bounded_denominator (by norm_num)))
      have ratio_bound : J / (Q : ℝ) ^ 13 ≤ J / 100 :=
        div_le_div_of_nonneg_left j_squared_eq_neg_one (by norm_num) (hq.trans (le_self_pow₀ integral_valued_implies_bounded_denominator (by norm_num)))
      have h_not_mem : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by gcongr
          _ = J + J / (Q : ℝ) ^ 13 := by field_simp
      have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      have hxz : (derived_object S V U J t).x ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := by
        show t ^ 2 ≤ _
        have : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
        nlinarith [sq_nonneg t]
      have h_section_30 : 4 * (J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13)) ≤
          (derived_object S V U J t).J := by
        show _ ≤ (V : ℝ) * J
        nlinarith
      have hcard : 2 ^ G.r + Fintype.card (Finset (Fin Ω.r)) + 2 ≤ (derived_object S V U J t).N := by
        show _ ≤ 2 ^ (U + 2)
        have h1 : 2 ^ G.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ Ω.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) h_omega_le_u
        have h3 : 2 ≤ 2 ^ U :=
          le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ U))
        rw [Fintype.card_finset, Fintype.card_fin, pow_add]
        omega
      set c : ℕ := ((j : ℕ) + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n) with h_c_def_4
      have hS := h_weight_le_submodule (derived_object S V U J t) hL G _ hF (fun I => (Ω.mon I : A.main_hypotheses_bundle_automorphic_transfer_framework_2))
        (J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13)) ⟨∅, Ω.one⟩ (fun I => Ω.le I) hcard
        hxz h_section_30 ((j : ℕ) + 1) hj
      unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup at hS
      rw [shifted_unit_function_is_pi_single] at hS
      obtain ⟨y, hy1, hy2⟩ := hS W transcendence_basis_2
      have pow_le_house_pow : c * V * Q ^ 95 ≤ U :=
        natural_number_inequality_bound_main_estimates_and_descent h_q_ge_100 hj n_lt_q (hP.par.count G.r G.r_le)
      have hcR : (c : ℝ) * V * (Q : ℝ) ^ 95 ≤ U := by exact_mod_cast pow_le_house_pow
      have hcU : (c : ℝ) ≤ U := by
        have h1 : (1 : ℝ) ≤ V * (Q : ℝ) ^ 95 :=
          one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ integral_valued_implies_bounded_denominator)
        have : (c : ℝ) ≤ c * V * (Q : ℝ) ^ 95 := by
          rw [mul_assoc]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
        linarith
      have filtration_weight : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast n_lt_q) 5
      have h_pow_ineq_2 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ integral_valued_implies_bounded_denominator
      have hX1 : (n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + 2 * threshold_H A.F n ≤
          3 * (Q : ℝ) ^ 5 * (log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + threshold_H A.F n) := by
        have h1 := mul_le_mul_of_nonneg_right filtration_weight h_sum_in_span
        have h2 := le_mul_of_one_le_left h_diff_det_2 h_pow_ineq_2
        have h3 := le_mul_of_one_le_left hfg h_pow_ineq_2
        have h4 : 0 ≤ (Q : ℝ) ^ 5 * log_three_times_bound_plus_house A.F := by positivity
        rw [show 3 * (Q : ℝ) ^ 5 * (log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + threshold_H A.F n) =
          3 * ((Q : ℝ) ^ 5 * log_three_times_bound_plus_house A.F) + 3 * ((Q : ℝ) ^ 5 * degree_dependent_constant A.F) +
            3 * ((Q : ℝ) ^ 5 * threshold_H A.F n) by ring]
        linarith
      have hX : ((n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + 2 * threshold_H A.F n) *
          (Q : ℝ) ^ 95 ≤ 3 * J :=
        calc ((n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + 2 * threshold_H A.F n) * (Q : ℝ) ^ 95
            ≤ 3 * (Q : ℝ) ^ 5 * (log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + threshold_H A.F n) *
              (Q : ℝ) ^ 95 := by gcongr
          _ = 3 * ((Q : ℝ) ^ 100 * (log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + threshold_H A.F n)) := by
              ring
          _ ≤ 3 * J := by linarith
      refine ⟨y, monotone_in_discriminant hy1 ?_, ?_⟩
      · have key := real_inequality_kappa_c_a_z (q := Q) (u := U) (v := V) (l := (S.lam : ℝ)) (J := J)
          (κ := S.κ) (c := c) (a := ((j : ℕ) : ℝ) + 1)
          (z := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13))
          (X := (n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + 2 * threshold_H A.F n)
          hq extension_defect hcR (Nat.cast_nonneg _) (Nat.cast_nonneg _) j_squared_eq_neg_one h_nonneg_expression hL.lam.2.2 ha0 h_log_deriv hX
        rw [Nat.cast_succ]
        exact key
      · exact monotone_in_parameters_main_estimates_and_descent h_intro_116 bilinear_axioms S hy2 (real_inequality_c_l_u_q integral_valued_implies_bounded_denominator hU (NNReal.coe_nonneg _) hcU)
          le_rfl (real_inequality_c_J_q integral_valued_implies_bounded_denominator hU h_u_pow_le_j hcU)
    | true =>
      have hz : z = t ^ 2 := hsize
      subst hz
      have hb := (h_main_11 _ hL).1 (t ^ 2) le_rfl (hB _ (Finset.mem_insert_self _ _)) j
      have hc := (((h_main_11 _ hL).2 (fun _ : Unit => t ^ 2) (fun _ _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2))).2 _ _ _
        hb).2.2 (fun _ : Unit => (∅ : Finset (Fin Ω.r))) (fun _ => t ^ 2)
        (fun _ : Unit => (extended_object S Q V U j₀ J t Ω).row true) (fun _ _ _ => rfl) rfl (fun _ v => by
          simp only [four_point_cayley_matrix, growth_data_sorting_network_permutation_bounds.row]
          change (∑ x : Finset (Fin Ω.r), (if x = ∅ then (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) else 0) * (v x : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) = _
          simp)
      obtain ⟨y, hy1, hy2⟩ := hc W transcendence_basis_2
      refine ⟨y, monotone_in_discriminant hy1 ?_, monotone_in_parameters_main_estimates_and_descent h_intro_116 bilinear_axioms S hy2 ?_ le_rfl ?_⟩
      · exact real_inequality_bound_main_estimates_and_descent_2 integral_valued_implies_bounded_denominator extension_defect hVU (by linarith) j_squared_eq_neg_one
          (mul_nonneg (mul_nonneg ha0 h_nonneg_expression) (sq_nonneg t))
      · exact real_inequality_c_l_u_q integral_valued_implies_bounded_denominator hU (NNReal.coe_nonneg _)
          (show ((1 : ℕ) : ℝ) ≤ (U : ℝ) by simpa using extension_defect)
      · exact real_inequality_c_J_q integral_valued_implies_bounded_denominator hU h_u_pow_le_j (show ((1 : ℕ) : ℝ) ≤ (U : ℝ) by simpa using extension_defect)
  · refine ⟨1, fun l => (Ω.small_set_annihilator_2 (z l)).choose, one_ne_zero, ?_, fun l => ?_⟩
    · have := (h_intro_32 (F := A.F) 0 0).2.2.2.2.2.2.1 1 J j_squared_eq_neg_one (by simpa using Real.one_le_exp j_squared_eq_neg_one)
      simp only [Int.cast_one] at this
      exact this
    · obtain ⟨h1, h2, h3⟩ := (Ω.small_set_annihilator_2 (z l)).choose_spec
      refine ⟨by rw [one_mul]; exact h1, h2, fun I => (h3 I).trans ?_⟩
      gcongr
      exact degree_const_bound

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

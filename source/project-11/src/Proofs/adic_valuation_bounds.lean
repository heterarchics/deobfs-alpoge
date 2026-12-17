import Proofs.number_field_degree_bounds

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_witt

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

private theorem p_adic_val_zero_of_zero : bounded_height_framework.negation_vector 0 = 0 := by simp [bounded_height_framework.negation_vector]

private theorem abs_log_mul_le_add (x y : ℤ) : bounded_height_framework.negation_vector (x * y) ≤ bounded_height_framework.negation_vector x + bounded_height_framework.negation_vector y := by
  unfold bounded_height_framework.negation_vector
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

private theorem p_adic_val_monotone_in_abs {x y : ℤ} (h : |x| ≤ |y|) : bounded_height_framework.negation_vector x ≤ bounded_height_framework.negation_vector y := by
  unfold bounded_height_framework.negation_vector
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

private theorem p_adic_val_pow_le_mul (x : ℤ) (n : ℕ) : bounded_height_framework.negation_vector (x ^ n) ≤ n * bounded_height_framework.negation_vector x := by
  induction n with
  | zero => simp [bounded_height_framework.negation_vector]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [abs_log_mul_le_add (x ^ n) x]

private theorem p_adic_val_abs_eq (x : ℤ) : bounded_height_framework.negation_vector |x| = bounded_height_framework.negation_vector x := by simp [bounded_height_framework.negation_vector]

private theorem p_adic_val_neg_eq (b : Prop) [Decidable b] (x : ℤ) :
    bounded_height_framework.negation_vector ((if b then 1 else -1) * x) = bounded_height_framework.negation_vector x := by
  split_ifs <;> simp [bounded_height_framework.negation_vector]

private theorem unit_lower_bound (F : Type) [Field F] [NumberField F] : 1 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system
  linarith [Real.log_nonneg h]

private theorem combined_degree_bound_lower_bounds {d k : ℕ} (hdk : d ≤ k) :
    20 * k ^ 2 * cubic_degree_bound_number_field_height_witt d ≤ combined_degree_bound_number_field_height_witt k ∧
      mixed_degree_bound_number_field_height_witt d k + 1 ≤ combined_degree_bound_number_field_height_witt k ∧
      quintic_degree_bound_number_field_height_witt d ≤ combined_degree_bound_number_field_height_witt k ∧
      20 * d * cubic_degree_bound_number_field_height_witt d ≤ combined_degree_bound_number_field_height_witt k ∧
      2 * k + 2 ≤ combined_degree_bound_number_field_height_witt k ∧
      cubic_degree_bound_number_field_height_witt d ≤ combined_degree_bound_number_field_height_witt k := by
  have hP : cubic_degree_bound_number_field_height_witt d ≤ cubic_degree_bound_number_field_height_witt k := by
    unfold cubic_degree_bound_number_field_height_witt; gcongr
  have hN : quintic_degree_bound_number_field_height_witt d ≤ quintic_degree_bound_number_field_height_witt k := by unfold quintic_degree_bound_number_field_height_witt; gcongr
  have hB : mixed_degree_bound_number_field_height_witt d k ≤ mixed_degree_bound_number_field_height_witt k k := by
    unfold mixed_degree_bound_number_field_height_witt; gcongr
  have h1 : 0 < cubic_degree_bound_number_field_height_witt k := by unfold cubic_degree_bound_number_field_height_witt; positivity
  have hS : mixed_degree_bound_number_field_height_witt k k + quintic_degree_bound_number_field_height_witt k + cubic_degree_bound_number_field_height_witt k ≤
      combined_degree_bound_number_field_height_witt k := Nat.le_mul_of_pos_left _ (by positivity)
  have hk : 20 * k ^ 2 * cubic_degree_bound_number_field_height_witt d ≤ combined_degree_bound_number_field_height_witt k :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hd : 20 * d * cubic_degree_bound_number_field_height_witt d ≤ 20 * k ^ 2 * cubic_degree_bound_number_field_height_witt d := by
    gcongr; exact hdk.trans (Nat.le_self_pow two_ne_zero k)
  have h2 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 * 1 := by nlinarith
  have h2' : 32 * (k + 1) ^ 2 * 1 ≤ combined_degree_bound_number_field_height_witt k := Nat.mul_le_mul_left _ (by omega)
  exact ⟨hk, by omega, by omega, hd.trans hk, h2.trans h2', by omega⟩

private theorem eval_commutes_with_int_cast_number_field_height_witt {σ R : Type} [CommRing R] (x : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval x P : ℤ) : R) = eval (fun s => (x s : R)) (map (Int.castRingHom R) P) :=
  (eval₂_comp (Int.castRingHom R) x P).trans (eval_map _ _ P).symm

private theorem aeval_eval_commute_homogeneous_height_bounds {σ τ R : Type} [CommRing R] (x : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval x (aeval h P) = eval (fun l => eval x (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

private theorem eval_scaled_homogeneous_component {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R)
    (x : σ → R) (hP : P.totalDegree ≤ e) :
    eval (fun l => Δ * x l) (homogenize_from_univariate Δ e P) = Δ ^ e * eval x P := by
  unfold homogenize_from_univariate
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have total_coeff_degree : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel total_coeff_degree]
  rw [this]
  ring

private theorem norm_of_integer_in_number_field_number_field_height_witt {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ (Δ : 𝓞 F) = Δ ^ Module.finrank ℚ F := by
  rw [← RingOfIntegers.rank, ← Algebra.norm_algebraMap, algebraMap_int_eq, eq_intCast]

theorem main_thm_prime_existence (F : Type) [Field F] [NumberField F] (d : ℕ)
    (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ)
    (hT : number_field_power_basis_structure F d θ f Δ co) (hdk : d ≤ k) (quadratic_form_real_part_nonnegativity : 0 < n) (hnk : n ≤ k)
    (h_exists_n : Nf.totalDegree ≤ d) (h_norm_poly : ∀ a, bounded_height_framework.negation_vector (Nf.coeff a) ≤ quintic_degree_bound_number_field_height_witt d *
        bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F)
    (nf_exists : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (w_bound_trans : ∀ q, (ρ' q).totalDegree ≤ k)
    (h_rho_prime : ∀ q a, bounded_height_framework.negation_vector ((ρ' q).coeff a) ≤
      J / (((Q + 1) * combined_degree_bound_number_field_height_witt k : ℕ) : ℝ) + mixed_degree_bound_number_field_height_witt d k *
          bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F)
    (h_rho_bound_2 : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (homogenize_from_univariate (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hC : bounded_height_framework.witt_vector_submodule_bounds (ι × Fin d) (κ × Fin d) Unit n s (combined_degree_bound_number_field_height_witt k) J₀ Q)
    (hJ₀ : J₀ ≤ J) (left_kernel_of_one_minus_eps : (((Q + 1) * combined_degree_bound_number_field_height_witt k : ℕ) : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ J)
    (hz : ∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * combined_degree_bound_number_field_height_witt k : ℕ) : ℝ) *
        Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0)
    (hu : ∀ j < s, g j ≤ k ∧ bounded_height_framework.negation_vector (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (bounded_height_framework.negation_vector (Algebra.norm ℤ (z (u j))) / J))
    (hM : M ≠ 0) (h_main_2 : bounded_height_framework.negation_vector M ≤ k * J) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ combined_degree_bound_number_field_height_witt k < p ∧
      def_witt_vector_vanishing_condition p n s (combined_degree_bound_number_field_height_witt k) ρ' (fun q => τ q.1 + inverse_square_bound_bounded_height_framework k)
        (fun j => γ j + inverse_square_bound_bounded_height_framework k * k) (sign_adjusted_renamed_polynomial co Nf z u) g
        (fun q => co (z q.1) q.2) := by
  have hk : 1 ≤ k := by omega
  obtain ⟨h_degree_bound_24, hrel, bounded_integer_matrix_span, h_degree_bound_21, two_pow_k_bound, hpe⟩ := combined_degree_bound_lower_bounds hdk
  set B := combined_degree_bound_number_field_height_witt k
  set z' : ι × Fin d → ℤ := fun q => co (z q.1) q.2
  have hD := unit_lower_bound F
  have hW : (0 : ℝ) < (((Q + 1) * B : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos Q.succ_pos (by omega))
  set x := J / (((Q + 1) * B : ℕ) : ℝ) with hx
  have rep_zero_witness : bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ x := by rw [hx, le_div_iff₀ hW]; linarith
  have hJx : Q * (B * x) + B * x = J := by
    have : (((Q + 1) * B : ℕ) : ℝ) * x = J := mul_div_cancel₀ J hW.ne'
    push_cast at this
    linear_combination this
  have aeval_ne_zero_2 : 0 ≤ (B : ℝ) * x := mul_nonneg B.cast_nonneg (by linarith)
  have qbx_le_j : (Q : ℝ) * (B * x) ≤ J := by linarith
  have hb_ne_zero : (B : ℝ) * x ≤ J := by linarith [mul_nonneg Q.cast_nonneg aeval_ne_zero_2]
  have hc : ∀ c : ℕ, c ≤ B → (c : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ B * x := fun c hc =>
    mul_le_mul (by exact_mod_cast hc) rep_zero_witness (by linarith) (by positivity)
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have hQ : ∀ y : ℝ, y ≤ B * x → (Q : ℝ) * y ≤ J := fun y hy =>
    (mul_le_mul_of_nonneg_left hy Q.cast_nonneg).trans qbx_le_j
  have hws : inverse_square_bound_bounded_height_framework k * (20 * k ^ 2) = 1 := by unfold inverse_square_bound_bounded_height_framework; field_simp
  have h_slice_property : 0 ≤ inverse_square_bound_bounded_height_framework k := by unfold inverse_square_bound_bounded_height_framework; positivity
  have h_inv_sq_bound : inverse_square_bound_bounded_height_framework k ≤ 1 / 20 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [this])
  have h_negation_bound_4 : bounded_height_framework.negation_vector (M * Δ) ≤ B * J := by
    have := hc _ hpe
    have h_orthogonal_3 : ((k : ℝ) + 1) * J ≤ B * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ B)) j_squared_eq_neg_one
    linarith [abs_log_mul_le_add M Δ, hT.negation_bound_2]
  have pos_log_bound : ∀ j, eval z' (sign_adjusted_renamed_polynomial co Nf z u j) = |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    have term_dxvbho : eval (co (z (u j))) Nf = Δ ^ d * Algebra.norm ℤ (z (u j)) := by
      rw [nf_exists, ← hT.product_expansion_via_structure_constants, map_mul, norm_of_integer_in_number_field_number_field_height_witt, hT.finrank_eq]
    rw [sign_adjusted_renamed_polynomial, map_mul, eval_C, eval_rename]
    change _ * eval (co (z (u j))) Nf = _
    rw [term_dxvbho]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  refine hC J z' ρ' (fun j _ => sign_adjusted_renamed_polynomial co Nf z u j) (fun j _ => g j)
    (fun q => τ q.1 + inverse_square_bound_bounded_height_framework k) (fun j => γ j + inverse_square_bound_bounded_height_framework k * k) (M * Δ) hJ₀ ?_ ?_ ?_
    (mul_ne_zero hM hT.ne_zero) h_negation_bound_4
  ·
    intro q
    have h1 : (cubic_degree_bound_number_field_height_witt d : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ inverse_square_bound_bounded_height_framework k * J := by
      have := hc _ h_degree_bound_24
      push_cast at this
      have e : (cubic_degree_bound_number_field_height_witt d : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F =
          inverse_square_bound_bounded_height_framework k * (20 * k ^ 2 * cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) := by
        linear_combination (-(cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F)) * hws
      rw [e]
      exact mul_le_mul_of_nonneg_left (this.trans hb_ne_zero) h_slice_property
    exact ⟨by linarith [hT.algebraic_integer_coefficient_log_bound (z q.1) q.2, (hz q.1).1],
      by linarith [(hz q.1).2]⟩
  ·
    intro q
    refine ⟨⟨(w_bound_trans q).trans (by omega), fun m => hQ _ ?_⟩, ?_⟩
    · have h1 : (mixed_degree_bound_number_field_height_witt d k : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ mixed_degree_bound_number_field_height_witt d k *
        x := by
        gcongr
      have h2 : ((mixed_degree_bound_number_field_height_witt d k + 1 : ℕ) : ℝ) * x ≤ B * x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hrel) (by linarith)
      push_cast at h2
      linarith [h_rho_prime q m]
    · obtain ⟨i, b⟩ := q
      have H := congrArg (eval fun q => (z' q : 𝓞 F)) (h_rho_bound_2 i)
      have hl : (fun l => eval (fun q => (z' q : 𝓞 F)) (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) =
          fun l => (Δ : 𝓞 F) * z l := by
        funext l
        simp [z', hT.product_expansion_via_structure_constants, mul_comm]
      rw [aeval_eval_commute_homogeneous_height_bounds, hl, eval_scaled_homogeneous_component _ _ _ _ ((hρ i).1.trans k.le_succ), (hρ i).2.2,
        mul_zero, map_sum] at H
      refine Fintype.linearIndependent_iff.1 hT.linearIndependent
        (fun c => eval z' (ρ' (i, c))) (Eq.trans ?_ H) b
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, eval_commutes_with_int_cast_number_field_height_witt, mul_comm]
  ·
    intro j hj
    obtain ⟨hgk, abs_norm_pos, h_diag_bound, sieve_nonzero_cond⟩ := hu j hj
    have valuation_bound_submodule_2 : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, p_adic_val_zero_of_zero, zero_div, mul_zero] at sieve_nonzero_cond
      have : (0 : ℝ) < 1 / k := by positivity
      linarith
    have ideal_restriction_norm_bound : bounded_height_framework.negation_vector (Algebra.norm ℤ (z (u j))) ≤ bounded_height_framework.negation_vector (Δ ^ d * Algebra.norm ℤ (z (u j))) :=
        by
      apply p_adic_val_monotone_in_abs
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne_zero))
    have bound_monotone_exponent : bounded_height_framework.negation_vector (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 : (d : ℝ) * bounded_height_framework.negation_vector Δ ≤ d * (cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) := by
        gcongr; exact hT.negation_bound_2
      have e2 := hc _ h_degree_bound_21
      push_cast at e2
      linarith [abs_log_mul_le_add (Δ ^ d) (Algebra.norm ℤ (z (u j))), p_adic_val_pow_le_mul Δ d]
    refine ⟨fun _ => ⟨⟨?_, fun m => hQ _ ?_⟩, by omega, ?_, ?_⟩,
      fun a b h => (h (Subsingleton.elim a b)).elim, by positivity, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · unfold sign_adjusted_renamed_polynomial
      rw [coeff_C_mul, p_adic_val_neg_eq]
      have hinj : Function.Injective fun a : Fin d => (u j, a) := fun a b h => congrArg Prod.snd h
      have hb : bounded_height_framework.negation_vector ((rename
          (fun a => (u j, a)) Nf).coeff m) ≤ quintic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact h_norm_poly b
        · rw [coeff_rename_eq_zero _ Nf m fun b hb => (h ⟨b, hb⟩).elim, p_adic_val_zero_of_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      exact hb.trans (hc _ bounded_integer_matrix_span)
    · rw [pos_log_bound]
      exact abs_pos.2 (mul_ne_zero (pow_ne_zero _ hT.ne_zero) valuation_bound_submodule_2)
    · rw [pos_log_bound, p_adic_val_abs_eq]
      exact bound_monotone_exponent
    · rw [Fintype.sum_unique, pos_log_bound, p_adic_val_abs_eq]
      have e1 : inverse_square_bound_bounded_height_framework k * k = 1 / 20 * (1 / k) := by unfold inverse_square_bound_bounded_height_framework; field_simp
      have e2 : 1 / (B : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 * k ≤ B))
      have eval_rename_sum_inr_eq_aeval_map : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (bounded_height_framework.negation_vector (Algebra.norm ℤ (z (u j))) / J) ≤
          g j * (bounded_height_framework.negation_vector (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) := by
        gcongr
      have : (0 : ℝ) < 1 / k := by positivity
      linarith

end multivariate_polynomial_homogeneous.number_field_height_witt

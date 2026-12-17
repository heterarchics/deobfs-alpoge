module

public import Proofs.sparse_poly_ops

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private def implicit_function_data_gaussian_theta_transformations.scale_by_polynomial {ι : Type} [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι)
    (D : MvPolynomial ι ℤ) : implicit_function_data_gaussian_theta_transformations ι where
  dependent := V.dependent
  eqn := V.eqn
  Δ := V.Δ * D
  det_divides_delta := V.det_divides_delta.mul_right D

private theorem implicit_function_data_gaussian_theta_transformations.scale_preserves_property_gaussian_theta_transformations {ι : Type} [DecidableEq ι]
    {V : implicit_function_data_gaussian_theta_transformations ι} (hV : V.separating_element_data) (D : MvPolynomial ι ℤ) :
    (V.scale_by_polynomial D).separating_element_data := by
  obtain ⟨d⟩ := hV
  exact ⟨⟨d.sub_fin_succ, d.sequence_membership, d.degree, d.degree_pos, d.leading, d.remainder, d.eqn_decomp,
    d.remainder_degree_lt, d.var_not_dependent, d.h_vars_indep, d.denominator, d.non_dependent_vars,
    d.cramer_vector, d.cramer_vars_bound, d.h_elimination, d.discriminant, d.vars_not_dependent,
    d.bezout_coeff_a_bezout_coefficients_and_padic_valuation, d.bezout_coeff_b_bezout_coefficients_and_padic_valuation, d.bezout_identity_for_norm_derivative, d.leading_dvd_discriminant.mul_right D,
    d.denominator_divides_discriminant.mul_right D, d.disc_dvd_delta.mul_right D⟩⟩

private theorem eval_bound_total_degree {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ l, bounded_height_framework.negation_vector (z l) ≤ B) :
    bounded_height_framework.negation_vector (eval z F) ≤
      F.totalDegree * B + Real.log (1 + ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|) := by
  set E := Real.exp B with h_e_def_2
  have fourier_parity : 1 ≤ E := Real.one_le_exp hB
  have h_z_bounded : ∀ l, |((z l : ℤ) : ℝ)| ≤ E := by
    intro l
    have h := hz l
    unfold bounded_height_framework.negation_vector at h
    have hpos : 0 < max 1 |((z l : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc |((z l : ℤ) : ℝ)| ≤ max 1 |((z l : ℤ) : ℝ)| := le_max_right _ _
      _ = Real.exp (Real.log (max 1 |((z l : ℤ) : ℝ)|)) := (Real.exp_log hpos).symm
      _ ≤ E := Real.exp_le_exp.mpr h
  set D := F.totalDegree
  set T := ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|
  have h_nat_degree_bound_3 : ∀ m ∈ F.support, |∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| ≤ E ^ D := by
    intro m hm
    rw [Finset.abs_prod]
    calc ∏ i ∈ m.support, |((z i : ℤ) : ℝ) ^ m i| ≤ ∏ i ∈ m.support, E ^ m i := by
          gcongr with i
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h_z_bounded i) _
      _ = E ^ (m.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
      _ ≤ E ^ D := pow_le_pow_right₀ fourier_parity (le_totalDegree hm)
  have habs : |((eval z F : ℤ) : ℝ)| ≤ T * E ^ D := by
    rw [eval_eq]
    push_cast
    calc _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ) * ∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)| * E ^ D := Finset.sum_le_sum fun m hm => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_nat_degree_bound_3 m hm) (abs_nonneg _)
      _ = T * E ^ D := by rw [Finset.sum_mul]
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_one_le_pow_5 : 1 ≤ E ^ D := one_le_pow₀ fourier_parity
  have hmax : max 1 |((eval z F : ℤ) : ℝ)| ≤ (1 + T) * E ^ D :=
    max_le (by nlinarith) (by nlinarith)
  unfold bounded_height_framework.negation_vector
  calc Real.log (max 1 |((eval z F : ℤ) : ℝ)|) ≤ Real.log ((1 + T) * E ^ D) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = D * B + Real.log (1 + T) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, h_e_def_2, Real.log_exp]
        ring

private theorem exp_bound_from {x : ℤ} {B : ℝ} (h : bounded_height_framework.negation_vector x ≤ B) :
    |(x : ℝ)| ≤ Real.exp B := by
  have hpos : 0 < max 1 |(x : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (Real.log (max 1 |(x : ℝ)|)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem log_height_mul_le_add_gaussian_theta_transformations_3 (x y : ℤ) : bounded_height_framework.negation_vector (x * y) ≤ bounded_height_framework.negation_vector x + bounded_height_framework.negation_vector y := by
  unfold bounded_height_framework.negation_vector
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have h3 : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have h4 : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (by nlinarith) (mul_le_mul h3 h4 (abs_nonneg _) (by linarith))

private theorem log_height_linear_combination_bound_gaussian_theta_transformations {ι : Type} [Fintype ι] (c z : ι → ℤ) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hc : ∀ l, |(c l : ℝ)| ≤ A) (hz : ∀ l, bounded_height_framework.negation_vector (z l) ≤ B) :
    bounded_height_framework.negation_vector (∑ l, c l * z l) ≤ B + Real.log (1 + Fintype.card ι * A) := by
  set E := Real.exp B with hE
  have fourier_parity : 1 ≤ E := Real.one_le_exp hB
  have habs : |((∑ l, c l * z l : ℤ) : ℝ)| ≤ Fintype.card ι * A * E := by
    push_cast
    calc |∑ l, (c l : ℝ) * z l| ≤ ∑ l, |(c l : ℝ) * z l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : ι, A * E := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul (hc l) (exp_bound_from (hz l)) (abs_nonneg _) hA
      _ = Fintype.card ι * A * E := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hermitian_matrix_eq : 0 ≤ (Fintype.card ι : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA
  have hmax : max 1 |((∑ l, c l * z l : ℤ) : ℝ)| ≤ (1 + Fintype.card ι * A) * E :=
    max_le (by nlinarith) (by nlinarith)
  unfold bounded_height_framework.negation_vector
  calc Real.log (max 1 |((∑ l, c l * z l : ℤ) : ℝ)|)
        ≤ Real.log ((1 + Fintype.card ι * A) * E) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = B + Real.log (1 + Fintype.card ι * A) := by
        rw [Real.log_mul (by positivity) (by positivity), hE, Real.log_exp]; ring

private theorem multivariate_polynomial_support_card_bound {σ : Type} [Fintype σ] (F : MvPolynomial σ ℤ) {d : ℕ}
    (hd : F.totalDegree ≤ d) : F.support.card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  have hle : ∀ m ∈ F.support, ∀ i, m i ≤ d := fun m hm i =>
    (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree F i).trans hd)
  calc F.support.card ≤ (Finset.univ : Finset (σ → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn (fun m i => ⟨min (m i) d, by omega⟩)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    _ = (d + 1) ^ Fintype.card σ := by simp
  intro m hm m' hm' h
  ext i
  have hi := congrArg (fun f : σ → Fin (d + 1) => ((f i : Fin (d + 1)) : ℕ)) h
  simp only at hi
  have h1 := hle m (Finset.mem_coe.1 hm) i
  have h2 := hle m' (Finset.mem_coe.1 hm') i
  omega

private theorem sum_abs_coeff_bound_gaussian_theta_transformations {σ : Type} [Fintype σ] (F : MvPolynomial σ ℤ) {s : ℕ}
    (hσ : Fintype.card σ ≤ s) (hd : F.totalDegree ≤ s) (hc : ∀ a, |F.coeff a| ≤ s) :
    ∑ m ∈ F.support, |F.coeff m| ≤ (((s + 1) ^ s * s : ℕ) : ℤ) := by
  calc ∑ m ∈ F.support, |F.coeff m| ≤ F.support.card • (s : ℤ) :=
        Finset.sum_le_card_nsmul _ _ _ fun m _ => hc m
    _ ≤ (((s + 1) ^ s * s : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]
      have h1 := multivariate_polynomial_support_card_bound F hd
      have h2 : (s + 1) ^ Fintype.card σ ≤ (s + 1) ^ s := Nat.pow_le_pow_right (by omega) hσ
      have h3 : F.support.card * s ≤ (s + 1) ^ s * s := Nat.mul_le_mul_right _ (h1.trans h2)
      exact_mod_cast h3

private theorem coeff_mul_bound {σ : Type} (F G : MvPolynomial σ ℤ) {B : ℤ}
    (hG : ∀ c, |G.coeff c| ≤ B) (a : σ →₀ ℕ) :
    |(F * G).coeff a| ≤ (∑ m ∈ F.support, |F.coeff m|) * B := by
  classical
  have hB : 0 ≤ B := (abs_nonneg _).trans (hG 0)
  conv_lhs => rw [F.as_sum, Finset.sum_mul, coeff_sum]
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [coeff_monomial_mul']
  split_ifs
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG _) (abs_nonneg _)
  · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) hB

private theorem rename_some_coeff_bound {ι : Type} (D : MvPolynomial ι ℤ) {B : ℤ}
    (hD : ∀ a, |D.coeff a| ≤ B) (hB : 0 ≤ B) (a : Option ι →₀ ℕ) :
    |(rename some D).coeff a| ≤ B := by
  classical
  by_cases h : ∃ u : ι →₀ ℕ, u.mapDomain some = a
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain some (Option.some_injective ι)]
    exact hD u
  · rw [coeff_rename_eq_zero some D a fun u hu => (h ⟨u, hu⟩).elim, abs_zero]
    exact hB

private theorem aeval_eq_eval_coe {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (fun l => (z l : K)) F = ((eval z F : ℤ) : K) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

private theorem divisibility_constant_term_unit {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : tree_truncation_data p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

private theorem norm_set_monotone_root_height_bounds_3 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : computable_with_exp_bound K dep} (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' := by
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show field_extension_degree p ω m ≤ γ from hF hm).trans h

private theorem exists_X_coeff_zero_eq {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : tree_node_tree_pullback_submodule (fun _ : ι => 2), v.1 = (l, 0) ∧
      (teichm_ller_lift p (fun _ : ι => 2) K l).coeff 0 = (X v : computable_with_exp_bound K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [teichm_ller_lift, WittVector.coeff_mk]⟩

private theorem ev_X_coeff_zero_pow_p {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : tree_truncation_data p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (map_stab p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, boolean_component_weight, hu⟩ := exists_X_coeff_zero_eq (p := p) (K := K) l
  rw [map_stab, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, boolean_component_weight]

private def embed_option_monomial {ι : Type} (v : tree_node_tree_pullback_submodule (fun _ : ι => 2)) : tree_node_tree_pullback_submodule (fun _ : Option ι => 2) :=
  ⟨(some v.1.1, v.1.2), v.2⟩

private theorem embed_option_monomial_injective {ι : Type} : Function.Injective (embed_option_monomial (ι := ι)) := by
  intro v w h
  have h1 := congrArg (fun x : tree_node_tree_pullback_submodule (fun _ : Option ι => 2) => x.1) h
  simp only [embed_option_monomial, Prod.mk.injEq, Option.some.injEq] at h1
  exact Subtype.ext (Prod.ext h1.1 h1.2)

private theorem ev_rename_some_eq_ev {p : ℕ} {ι K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (x : tree_truncation_data p (Option ι) S) (P : computable_with_exp_bound K (fun _ : ι => 2)) :
    ev K (fun _ : Option ι => 2) x (rename embed_option_monomial P) =
      ev K (fun _ : ι => 2) (fun l => x (some l)) P := by
  rw [ev, ev, aeval_rename]
  rfl

private theorem rename_preserves_membership_gaussian_theta_transformations {p : ℕ} {ι K : Type} [CommRing K] {ω : ι → ℝ}
    {ω' : Option ι → ℝ} (hω : ∀ l, ω' (some l) = ω l) {γ : ℝ} {P : computable_with_exp_bound K (fun _ : ι => 2)}
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ) : rename embed_option_monomial P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option ι => 2) K ω' γ := by
  classical
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at hP ⊢
  intro m hm
  rw [Finset.mem_coe, support_rename_of_injective embed_option_monomial_injective] at hm
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp hm
  have h : field_extension_degree p ω m₀ ≤ γ := hP (Finset.mem_coe.mpr hm₀)
  change field_extension_degree p ω' (Finsupp.mapDomain embed_option_monomial m₀) ≤ γ
  convert h using 1
  simp only [field_extension_degree, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · refine Finsupp.sum_congr fun v _ => ?_
    change _ • (ω' (some v.1.1) * _) = _
    rw [hω]
    rfl
  · intro v
    simp
  · intro v a b
    simp [add_smul]

private def max_evaluation_cost (s' : ℕ → ℕ) (N : ℕ) : ℕ :=
  N + s' N + (s' N + 1) ^ s' N * s' N * (N + 1)

private theorem composite_bound_property {J₀ : ℕ → ℕ → ℕ} {m s' : ℕ → ℕ} (hL : diophantine_approximation_condition_gaussian_theta_transformations J₀)
    (hS : effective_nullstellensatz_gaussian_theta_transformations_2 m s') :
    p_adic_bound_property (fun N n => J₀ (max_evaluation_cost s' N) n + 8 * (N * s' N + 1)) := by
  intro ι κ _ _ _ ρ D N k n hρ total_deg_le_d h_tower_fixed transition_matrix_existence transition_bound J z τ u γ M left_kernel_of_one_minus_eps hz norm_lt_rho hzu hγ hM h_mult_jacobian neg_vec_bound_3 H
  classical
  have hJ' : (((J₀ (max_evaluation_cost s' N) n + 8 * (N * s' N + 1) : ℕ)) : ℝ) ≤ J := left_kernel_of_one_minus_eps
  push_cast at hJ'
  obtain ⟨V, c, hV, hs_witness, h_roth_bound⟩ := hS ι κ ρ N hρ
  obtain ⟨t, height_of_unit_vector, h_remainder_13⟩ := h_roth_bound ℚ (fun l => (z l : ℚ)) fun j => by
    rw [aeval_eq_eval_coe, norm_lt_rho j, Int.cast_zero]
  set ζ : Option ι → ℤ := fun o => o.elim (∑ l, c t l * z l) z with hζ
  have existence_special_eigenvector : ∀ F : MvPolynomial (Option ι) ℤ,
      aeval (fun o : Option ι => o.elim (∑ l, ((c t l : ℤ) : ℚ) * ((z l : ℤ) : ℚ))
        (fun l => ((z l : ℤ) : ℚ))) F = ((eval ζ F : ℤ) : ℚ) := by
    intro F
    have h_sum_elim_eq : (fun o : Option ι => o.elim (∑ l, ((c t l : ℤ) : ℚ) * ((z l : ℤ) : ℚ))
        (fun l => ((z l : ℤ) : ℚ))) = fun o => ((ζ o : ℤ) : ℚ) := by
      funext o
      cases o <;> simp [hζ]
    rw [h_sum_elim_eq]
    exact aeval_eq_eval_coe ζ F
  have heq : ∀ i, eval ζ ((V t).eqn i) = 0 := by
    intro i
    have h := height_of_unit_vector i
    simp only [existence_special_eigenvector] at h
    exact_mod_cast h
  have hΔ : eval ζ (V t).Δ ≠ 0 := by
    intro h0
    apply h_remainder_13
    simp only [existence_special_eigenvector, h0, Int.cast_zero]
  obtain ⟨hprim, ⟨card_bound_10, heqs, h_degree_bound_42, eqs_property⟩, hc⟩ := hV t
  set s := s' N with hs
  set A := (s + 1) ^ s * s with hA
  set V' := (V t).scale_by_polynomial (rename some D) with hV'
  set k' := k + s + A with hk'
  set M' := M * eval ζ (V t).Δ with hM'
  set τ' : Option ι → ℝ := fun o => o.elim (1 / 4) τ with hτ'
  have h_s_def_3 : max_evaluation_cost s' N = N + s + A * (N + 1) := rfl
  have hA1 : A ≤ A * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have hA2 : A * N ≤ A * (N + 1) := Nat.mul_le_mul_left _ (Nat.le_succ N)
  have hsS : s ≤ max_evaluation_cost s' N := by rw [h_s_def_3]; omega
  have h_k_le_max_cost : k' ≤ max_evaluation_cost s' N := by rw [h_s_def_3]; omega
  have h_sum_le_max : s + N ≤ max_evaluation_cost s' N := by rw [h_s_def_3]; omega
  have h_cost_bound_7 : A * N ≤ max_evaluation_cost s' N := by rw [h_s_def_3]; omega
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hJ₀ : (J₀ (max_evaluation_cost s' N) n : ℝ) ≤ J := by
    have : (0 : ℝ) ≤ 8 * ((N : ℝ) * s + 1) := by positivity
    linarith
  have cubic_bound : 8 * ((N : ℝ) * s + 1) ≤ J := by
    have : (0 : ℝ) ≤ J₀ (max_evaluation_cost s' N) n := Nat.cast_nonneg _
    linarith
  have h_family_bound_2 : (0 : ℝ) ≤ N * s := mul_nonneg valuation_bound_submodule_2 hs0
  have hJ1 : 1 ≤ J := by linarith
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have hzJ : ∀ l, bounded_height_framework.negation_vector (z l) ≤ J / 8 := fun l => by
    have := mul_le_mul_of_nonneg_right (hz l).2.2 j_squared_eq_neg_one
    linarith [(hz l).1]
  have h_linear_map_3 : bounded_height_framework.negation_vector (∑ l, c t l * z l) ≤ 1 / 4 * J := by
    have h := log_height_linear_combination_bound_gaussian_theta_transformations (c t) z (A := s) (B := J / 8) hs0 (by linarith)
      (fun l => by have := hc l; exact_mod_cast this) hzJ
    have hcard : (Fintype.card ι : ℝ) ≤ N := by exact_mod_cast hρ.1
    have hcs : (Fintype.card ι : ℝ) * s ≤ N * s := mul_le_mul_of_nonneg_right hcard hs0
    have nonvanishing_log_representation : Real.log (1 + Fintype.card ι * s) ≤ Fintype.card ι * s := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + Fintype.card ι * s by positivity)
      linarith
    linarith
  have neg_vec_tau_bound : ∀ o, bounded_height_framework.negation_vector (ζ o) ≤ τ' o * J ∧ 0 ≤ τ' o ∧ τ' o ≤ 1 / 4 := by
    intro o
    cases o with
    | none => exact ⟨h_linear_map_3, show (0 : ℝ) ≤ 1 / 4 by norm_num, le_rfl⟩
    | some l => exact ⟨(hz l).1, (hz l).2.1, (hz l).2.2.trans (by norm_num)⟩
  have neg_vector_bound : ∀ o, bounded_height_framework.negation_vector (ζ o) ≤ J / 4 := fun o => by
    obtain ⟨h1, -, h3⟩ := neg_vec_tau_bound o
    have := mul_le_mul_of_nonneg_right h3 j_squared_eq_neg_one
    linarith
  have h_sum_abs_coeff := sum_abs_coeff_bound_gaussian_theta_transformations (V t).Δ card_bound_10 h_degree_bound_42 eqs_property
  have h_cone_bounded_2 : V'.bounded_size_condition (max_evaluation_cost s' N) := by
    refine ⟨card_bound_10.trans hsS, fun i => ⟨(heqs i).1.trans hsS,
      fun a => ((heqs i).2 a).trans (by exact_mod_cast hsS)⟩, ?_, ?_⟩
    · calc ((V t).Δ * rename some D).totalDegree
          ≤ (V t).Δ.totalDegree + (rename some D).totalDegree := totalDegree_mul _ _
        _ ≤ s + N := add_le_add h_degree_bound_42 ((totalDegree_rename_le _ _).trans total_deg_le_d)
        _ ≤ _ := h_sum_le_max
    · intro a
      calc |((V t).Δ * rename some D).coeff a|
          ≤ (∑ m ∈ (V t).Δ.support, |(V t).Δ.coeff m|) * N :=
            coeff_mul_bound _ _ (rename_some_coeff_bound D h_tower_fixed (Nat.cast_nonneg _)) a
        _ ≤ (A : ℤ) * N := mul_le_mul_of_nonneg_right h_sum_abs_coeff (Nat.cast_nonneg _)
        _ ≤ max_evaluation_cost s' N := by exact_mod_cast h_cost_bound_7
  have h_last_intro_3 : bounded_height_framework.negation_vector (eval ζ (V t).Δ) ≤ (s + A) * J := by
    have h := eval_bound_total_degree (V t).Δ ζ (J / 4) (by linarith) neg_vector_bound
    have h_sum_eq_10 : ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| ≤ A := by
      have : ((∑ m ∈ (V t).Δ.support, |(V t).Δ.coeff m| : ℤ) : ℝ) ≤ ((A : ℤ) : ℝ) := by
        exact_mod_cast h_sum_abs_coeff
      push_cast at this
      exact this
    have h0 : 0 ≤ ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have nonvanishing_log_representation : Real.log (1 + ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)|) ≤ A := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| by linarith)
      linarith
    have total_coeff_degree : ((V t).Δ.totalDegree : ℝ) ≤ s := by exact_mod_cast h_degree_bound_42
    have e1 : ((V t).Δ.totalDegree : ℝ) * (J / 4) ≤ s * (J / 4) :=
      mul_le_mul_of_nonneg_right total_coeff_degree (by linarith)
    have e2 : (s : ℝ) * (J / 4) ≤ s * J := mul_le_mul_of_nonneg_left (by linarith) hs0
    have eval_rename_sum_inr_eq_aeval_map : (A : ℝ) ≤ A * J := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ1
    nlinarith
  have h_k_prime_eq : (k' : ℝ) = k + s + A := by rw [hk']; push_cast; ring
  have h_neg_vec_bound_6 : bounded_height_framework.negation_vector M' ≤ (k' : ℝ) * J := by
    have := log_height_mul_le_add_gaussian_theta_transformations_3 M (eval ζ (V t).Δ)
    rw [h_k_prime_eq]
    nlinarith
  have h_m_prime_ne_zero : M' ≠ 0 := mul_ne_zero hM hΔ
  have hdvd : eval ζ V'.Δ ∣ M' := by
    change eval ζ ((V t).Δ * rename some D) ∣ M * eval ζ (V t).Δ
    rw [eval_mul, eval_rename, mul_comm M]
    exact mul_dvd_mul_left _ h_mult_jacobian
  have key := hL (Option ι) V' (max_evaluation_cost s' N) k' n
    (implicit_function_data_gaussian_theta_transformations.scale_preserves_property_gaussian_theta_transformations hprim _) h_cone_bounded_2 (by omega) h_k_le_max_cost J ζ τ' (some u) γ M'
    hJ₀ neg_vec_tau_bound heq hzu hγ h_m_prime_ne_zero hdvd h_neg_vec_bound_6 ?_
  · exact key
  intro p _ hp h_intro_63
  have hkp : k < p := lt_of_le_of_lt (by omega) hp
  have h_mem_filter_snd : ¬ (p : ℤ) ∣ M := fun h => h_intro_63 (Dvd.dvd.mul_right h _)
  obtain ⟨P, R, hP1, hR1, symplectic_period_result, hPz, hPR⟩ := H p hkp h_mem_filter_snd
  have degree_le_2 : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  refine ⟨rename embed_option_monomial P, rename embed_option_monomial R,
    rename_preserves_membership_gaussian_theta_transformations (fun _ => rfl) (norm_set_monotone_root_height_bounds_3 degree_le_2 hP1),
    rename_preserves_membership_gaussian_theta_transformations (fun _ => rfl) (norm_set_monotone_root_height_bounds_3 degree_le_2 hR1),
    rename_preserves_membership_gaussian_theta_transformations (fun _ => rfl) symplectic_period_result, ?_, ?_⟩
  · rw [ev_rename_some_eq_ev]
    exact hPz
  intro S _ _ x hx
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  obtain ⟨theta_diff_eq, hxu⟩ := hx
  have h_val_eq : IsUnit ((aeval x ((V t).Δ * rename some D)).coeff 0) := hxu
  have cone_delta_ne_zero : aeval x (V t).Δ ≠ 0 := by
    intro h0
    have := divisibility_constant_term_unit (dvd_mul_right (V t).Δ _) x h_val_eq
    rw [h0, WittVector.zero_coeff] at this
    exact not_isUnit_zero this
  have rep_zero_witness : IsUnit ((aeval (fun l => x (some l)) D).coeff 0) := by
    have := divisibility_constant_term_unit (dvd_mul_left (rename some D) (V t).Δ) x h_val_eq
    rw [aeval_rename] at this
    exact this
  have h_aeval_zero_14 : ∀ j, aeval (fun l => x (some l)) (ρ j) = 0 := by
    intro j
    have hle : Ideal.span (Set.range (V t).eqn) ≤ RingHom.ker (aeval x).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (theta_diff_eq i))
    have h0 : aeval x ((V t).Δ * rename some (ρ j)) = 0 := RingHom.mem_ker.mp (hle (hs_witness t j))
    rw [map_mul, aeval_rename] at h0
    exact (mul_eq_zero.mp h0).resolve_left cone_delta_ne_zero
  have fiber_product_construction := hPR S (fun l => x (some l)) h_aeval_zero_14 rep_zero_witness
  rw [ev_rename_some_eq_ev, map_mul, ev_X_coeff_zero_pow_p, ev_rename_some_eq_ev, fiber_product_construction, map_mul, ev_X_coeff_zero_pow_p]

theorem opaque_main_result_gaussian_theta_transformations_2 : computable_approximation_implies_effective_existence := by
  rintro ⟨J₀, h_j_zero_exists, hL⟩ ⟨m, s', -, h_membership_3, hS⟩
  refine ⟨fun N n => J₀ (max_evaluation_cost s' N) n + 8 * (N * s' N + 1), ?_, composite_bound_property hL hS⟩
  have bound_add_diophantine_approximation_bounds_7 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have house_pow_le_pow_house : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hsucc : Computable fun N : ℕ => N + 1 := bound_add_diophantine_approximation_bounds_7.comp Computable.id (Computable.const 1)
  have h1 : Computable fun N => N + s' N := bound_add_diophantine_approximation_bounds_7.comp Computable.id h_membership_3
  have h2 : Computable fun N => (s' N + 1) ^ s' N := house_pow_le_pow_house.comp (hsucc.comp h_membership_3) h_membership_3
  have h3 : Computable fun N => (s' N + 1) ^ s' N * s' N * (N + 1) :=
    hmul.comp (hmul.comp h2 h_membership_3) hsucc
  have hsize : Computable (max_evaluation_cost s') := bound_add_diophantine_approximation_bounds_7.comp h1 h3
  have h4 : Computable fun N => 8 * (N * s' N + 1) :=
    hmul.comp (Computable.const 8) (hsucc.comp (hmul.comp Computable.id h_membership_3))
  exact bound_add_diophantine_approximation_bounds_7.comp (h_j_zero_exists.comp (hsize.comp Computable.fst) Computable.snd) (h4.comp Computable.fst)

end bounded_height_framework.gaussian_theta_transformations

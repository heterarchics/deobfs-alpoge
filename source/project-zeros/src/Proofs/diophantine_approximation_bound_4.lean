module

public import Proofs.weighted_sum_truncation
public import Proofs.galois_field_decomposition
public import Proofs.diophantine_approximation_bound_5
public import Proofs.diophantine_approximation_bounds_3
public import Proofs.threshold_annihilation_bound
public import Proofs.diophantine_approximation_truncation
public import Proofs.truncated_weight_scalar
public import Proofs.truncated_series_approximation
public import Proofs.automorphism_card_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace indicator_sparse_sum

open Classical in
def indicator_triple_function (τ : L ≃ₐ[ℚ] L) (i F : ℕ) : weight_function_type L :=
  fun τ' j k => if τ' = τ ∧ j = i ∧ k < F then 1 else 0

theorem indicator_triple_eval (τ : L ≃ₐ[ℚ] L) (i F k : ℕ) :
    ((indicator_triple_function τ i F τ i k : ℝ≥0) : ℝ) = if k < F then 1 else 0 := by
  unfold indicator_triple_function
  by_cases hk : k < F <;> simp [hk]

theorem indicator_weighted_sum_eq (E : main_structure_spectral_character_approximation L) (τ : L ≃ₐ[ℚ] L) (i F : ℕ) :
    E.weighted_step_function (indicator_triple_function τ i F) = E.mk_word (single_embedding_indicator τ i F) := by
  funext τ' k μ
  simp only [weighted_step_function, mk_word, indicator_triple_function, single_embedding_indicator]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : τ' = τ ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hk : k < F <;> simp [hk]
  · have h' : ¬ (τ' = τ ∧ j = i ∧ k < F) := fun h'' => h ⟨h''.1, h''.2.1⟩
    simp [h, h']

theorem sparse_sum_bound {ι : Type*} (S : Finset ι) (g : ι → ℕ) (n : ℕ) (hg : ∀ x ∈ S, g x ≤ n)
    (h1 : ∀ x ∈ S, ∀ y ∈ S, g x ≠ 0 → g y ≠ 0 → x = y) : ∑ x ∈ S, g x ≤ n := by
  by_cases h : ∃ x ∈ S, g x ≠ 0
  · obtain ⟨x, hx, hgx⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx fun y hy hyx => by
      by_contra hgy
      exact hyx (h1 y hy x hx hgy hgx)]
    exact hg x hx
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    exact Nat.zero_le _

theorem arithmetic_series_shifted (r : ℝ) (F : ℕ) :
    ∑ i ∈ Finset.range F, (r - i) = r * F - (F : ℝ) * ((F : ℝ) - 1) / 2 := by
  induction F with
  | zero => simp
  | succ F ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem condition_implication (E : main_structure_spectral_character_approximation L) {m r q : ℕ} (h : E.size_condition_diophantine_approximation_main_10_3 m r q) : E.good_norm_condition m r q := by
  obtain ⟨h1, h2, h3⟩ := h
  have lo_sq_bound : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h_sc_lo_sq : (1 : ℝ) ≤ E.Υ := by exact_mod_cast lo_sq_bound
  refine ⟨?_, ?_, h3⟩
  · rcases le_or_gt 0 (E.sc.Y ^ m) with hY | hY
    · calc E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.sc.Y ^ m * (E.Υ : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_sc_lo_sq (by norm_num)) hY
        _ ≤ q := h1
    · have h0 : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) 2)
      exact h0.trans (Nat.cast_nonneg q)
  · calc E.P ^ r * E.Υ ^ 2 ≤ E.P ^ r * E.Υ ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lo_sq_bound (by norm_num))
      _ ≤ q := h2

end indicator_sparse_sum

open indicator_sparse_sum truncation_and_approximation_bounds

theorem main_lower_bound_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (n r q : ℕ) [NeZero q] (f : quotient_valid_sections L) (t : ℝ) (X : product_finite_type → vec_mod_q E.w.D q),
      1 ≤ n → n ≤ r → (r : ℝ) ≤ E.Z → (∀ τ j, f τ j ≤ n) →
      (∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.alg_closure_zmod_p_unitary_approximation_setup → y.2 < E.alg_closure_zmod_p_unitary_approximation_setup → f x.1 x.2 ≠ 0 → f y.1 y.2 ≠ 0 →
        E.galois_action_shift x = E.galois_action_shift y → x = y) →
      (∀ τ j, j < E.alg_closure_zmod_p_unitary_approximation_setup → f τ j ≠ 0 → (r : ℝ) * E.exponential_threshold_diophantine_approximation_main_10 j ≤ t) → t ≤ E.g.β * E.Z →
      E.parameter_size_constraints_complexity_degree_bounds n (E.mk_word f) q → E.size_condition_diophantine_approximation_main_10_3 n r q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → uniform_random_variable X →
      ∑ τ, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
          E.eta_times_n1_minus_one * E.exponential_threshold_diophantine_approximation_main_10 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.sieve_map_definition (E.mk_word f) q X) (E.S.base_point (t.toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power r X))) := by
  intro k
  obtain ⟨k', c1, hc1⟩ := local_contribution hH (k + 3)
  obtain ⟨c2, norm_inv_two_complex_le_one⟩ := diophantine_approximation_existence_diophantine_approximation_main_10 hH k'
  obtain ⟨matrix_divisibility_implies_subspace_preservation, hc3⟩ := sum_beta_bound_under_injectivity hH (k + 1)
  obtain ⟨four_element_fin_vector, h_c_sq_bound⟩ := diophantine_approximation_bound_truncation_and_approximation_bounds (L := L)
  refine ⟨max (max c1 c2) (max matrix_divisibility_implies_subspace_preservation four_element_fin_vector), ?_⟩
  intro E hE n r q _ f t X hn hnr h_lin_indep_3 bilinear_form_neg_left house_one_le_one_house_function_and_theta_polynomials ideal_restriction_norm_bound ht h_good_regime depth_bound_hypothesis h_upsilon_sq_bound hX
  classical
  have fourier_parity : E.valid_encoding_structure_conditional_midpoint_protocol c1 := hE.mono (by omega)
  have implies_euclidean_plane : E.valid_encoding_structure_conditional_midpoint_protocol c2 := hE.mono (by omega)
  have lie_adj_intertwining : E.valid_encoding_structure_conditional_midpoint_protocol matrix_divisibility_implies_subspace_preservation := hE.mono (by omega)
  have weight_decomp_proximity : E.valid_encoding_structure_conditional_midpoint_protocol four_element_fin_vector := hE.mono (by omega)
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.beta_pos_x
  have h_kg_tau_le_beta : 0 ≤ E.g.β * E.Z := mul_nonneg hβ.le h_z_nonneg.le
  have h_r_le_sc_n : r ≤ E.sc.n := by
    have := E.z_le_sc_n
    exact_mod_cast h_lin_indep_3.trans this
  have h_squared_norm_mul : (n : ℝ) ≤ E.Z := (Nat.cast_le.mpr hnr).trans h_lin_indep_3
  have h_property : n ≤ E.sc.n := hnr.trans h_r_le_sc_n
  have hr1 : 1 ≤ r := hn.trans hnr
  have h_r_le_cubic : (r : ℝ) ≤ E.Z ^ 3 := h_lin_indep_3.trans (le_self_pow₀ (by linarith) (by norm_num))
  have condition_implication_2 := condition_implication E depth_bound_hypothesis
  have hmax : (max t 0).toNNReal = t.toNNReal := by
    rcases le_total 0 t with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Real.toNNReal_zero, Real.toNNReal_of_nonpos h]
  obtain ⟨hvol, hdist⟩ := h_c_sq_bound E weight_decomp_proximity n r q (max t 0) X hn h_lin_indep_3 (le_max_right _ _) (max_le ht h_kg_tau_le_beta) depth_bound_hypothesis hX
  rw [hmax] at hvol hdist
  obtain ⟨f', hf'⟩ : ∃ f' : quotient_valid_sections L, f' = fun τ j => if j < E.alg_closure_zmod_p_unitary_approximation_setup then f τ j else 0 := ⟨_, rfl⟩
  have aeval_gen_zero : E.mk_word f' = E.mk_word f := by
    funext τ k μ
    simp only [mk_word, hf']
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (Finset.mem_range.mp hj)]
  have h_f_le_n : ∀ τ j, f' τ j ≤ n := by
    intro τ j
    rw [hf']
    simp only
    split_ifs
    exacts [bilinear_form_neg_left τ j, Nat.zero_le _]
  have h_f_ne_zero : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, f' x.1 x.2 ≠ 0 → x.2 < E.alg_closure_zmod_p_unitary_approximation_setup ∧ f x.1 x.2 ≠ 0 := by
    intro x hx
    rw [hf'] at hx
    simp only at hx
    split_ifs at hx with h
    · exact ⟨h, hx⟩
    · exact absurd rfl hx
  have one_mem_phi : ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f' x.1 x.2 ≠ 0 → f' y.1 y.2 ≠ 0 →
      E.galois_action_shift x = E.galois_action_shift y → x = y := by
    intro x y hx hy hxy
    obtain ⟨hx1, hx2⟩ := h_f_ne_zero x hx
    obtain ⟨hy1, hy2⟩ := h_f_ne_zero y hy
    exact house_one_le_one_house_function_and_theta_polynomials x y hx1 hy1 hx2 hy2 hxy
  have bound_second : ∀ V, E.fiber_sum f' V ≤ r := by
    intro V
    unfold fiber_sum
    refine (sparse_sum_bound _ _ n (fun x _ => h_f_le_n _ _) fun x hx y hy hfx hfy => ?_).trans hnr
    exact one_mem_phi x y hfx hfy (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
  have param_size_bound : E.parameter_size_constraints_complexity_degree_bounds n (E.mk_word f') q := by
    rw [aeval_gen_zero]
    exact h_good_regime
  have hsum := hc3 E lie_adj_intertwining n r q f' X (E.S.base_point (t.toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power r X))) hn h_r_le_cubic h_f_le_n one_mem_phi
    bound_second param_size_bound condition_implication_2 hX hvol hdist
  rw [aeval_gen_zero] at hsum
  have he : ∀ τ, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
      E.S.b (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ j (f' τ j))) q X) (E.S.base_point (t.toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power r X))) =
      ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
      E.S.b (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ j (f τ j))) q X) (E.S.base_point (t.toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power r X))) := by
    intro τ
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hf']
    simp only [if_pos (Finset.mem_range.mp hj)]
  simp only [he] at hsum
  have h_finite_set_3 : ∀ τ, ∀ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
      E.eta_times_n1_minus_one * E.exponential_threshold_diophantine_approximation_main_10 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) -
          E.g.β * (E.Z ^ (k + 3))⁻¹ ≤
        E.S.b (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ j (f τ j))) q X)
          (E.S.base_point (t.toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power r X))) := by
    intro τ j hj
    have j_not_in_k := Finset.mem_range.mp hj
    have exp_nilpotent_intertiner : 1 ≤ Real.exp ((j : ℝ) * E.N₁ * E.g.η) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) E.g.h_eta_pos_4.le)
    have l_pos : 0 ≤ E.exponential_threshold_diophantine_approximation_main_10 j := mul_nonneg hβ.le (Real.exp_pos _).le
    have h_ratio_bound_4 : E.g.β / E.sc.T ≤ E.exponential_threshold_diophantine_approximation_main_10 j := by
      have h1 : E.g.β / E.sc.T ≤ E.g.β := div_le_self hβ.le (by linarith [E.sc.sc_T_lower_bound])
      have h2 : E.g.β * 1 ≤ E.g.β * Real.exp ((j : ℝ) * E.N₁ * E.g.η) :=
        mul_le_mul_of_nonneg_left exp_nilpotent_intertiner hβ.le
      unfold exponential_threshold_diophantine_approximation_main_10
      linarith
    have omega1_relation : (0 : ℝ) ≤ max t 0 := le_max_right _ _
    have m_eq_n_mul_two_t : t ≤ max t 0 := le_max_left _ _
    have pair_weight_bound : max t 0 ≤ E.g.β * E.Z := max_le ht h_kg_tau_le_beta
    obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, σ = fun i => if i < r then max t 0 else 0 := ⟨_, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, α = fun i =>
        if f τ j = 0 then 0 else if i < r then ((r : ℝ) - i) * E.exponential_threshold_diophantine_approximation_main_10 j else 0 := ⟨_, rfl⟩
    have hanti : Antitone σ := by
      intro a b hab
      rw [hσ]
      simp only
      split_ifs <;> first | exact le_rfl | exact omega1_relation | omega
    have h_sigma_le : ∀ i, σ i ≤ E.g.β * E.Z := by
      intro i
      rw [hσ]
      simp only
      split_ifs
      exacts [pair_weight_bound, h_kg_tau_le_beta]
    have h_sigma_exists : ∀ i, r ≤ i → σ i = 0 := by
      intro i hi
      rw [hσ]
      simp only
      rw [if_neg (by omega)]
    have hα0 : ∀ i, r ≤ i → α i = 0 := by
      intro i hi
      rw [hα]
      simp only
      split_ifs <;> first | rfl | omega
    have h_alpha_le_sigma : ∀ i, α i ≤ σ i := by
      intro i
      rw [hα, hσ]
      simp only
      by_cases h0 : f τ j = 0
      · simp only [h0, ↓reduceIte]
        split_ifs
        exacts [omega1_relation, le_rfl]
      · by_cases hi : i < r
        · simp only [h0, hi, ↓reduceIte]
          have hl := ideal_restriction_norm_bound τ j j_not_in_k h0
          have h3 : ((r : ℝ) - i) * E.exponential_threshold_diophantine_approximation_main_10 j ≤ r * E.exponential_threshold_diophantine_approximation_main_10 j :=
            mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) l_pos
          linarith
        · simp [h0, hi]
    have h_degree : ∀ i, α i - α (i + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ α i - α (i + 1) ∧ α i - α (i + 1) ≤ E.exponential_threshold_diophantine_approximation_main_10 j) := by
      intro i
      rw [hα]
      simp only
      by_cases h0 : f τ j = 0
      · left
        simp [h0]
      · by_cases hi1 : i + 1 < r
        · have hi : i < r := by omega
          simp only [h0, hi, hi1, ↓reduceIte]
          right
          have h4 : ((r : ℝ) - i) * E.exponential_threshold_diophantine_approximation_main_10 j - ((r : ℝ) - ((i + 1 : ℕ) : ℝ)) * E.exponential_threshold_diophantine_approximation_main_10 j =
              E.exponential_threshold_diophantine_approximation_main_10 j := by
            push_cast
            ring
          rw [h4]
          exact ⟨h_ratio_bound_4, le_rfl⟩
        · by_cases hi : i < r
          · have hri : (r : ℝ) - i = 1 := by
              have h5 : r = i + 1 := by omega
              rw [h5]
              push_cast
              ring
            simp only [h0, hi, hi1, ↓reduceIte]
            right
            rw [hri, one_mul, sub_zero]
            exact ⟨h_ratio_bound_4, le_rfl⟩
          · have inv_le_one_2 : ¬ i + 1 < r := by omega
            simp only [h0, hi, inv_le_one_2, ↓reduceIte]
            left
            ring
    have base_result_concludes_main_package : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, single_embedding_indicator τ j (f τ j) x.1 x.2 ≠ 0 → x = (τ, j) := by
      intro x hx
      by_contra hc
      apply hx
      simp only [single_embedding_indicator]
      rw [if_neg]
      intro h
      exact hc (Prod.ext h.1 h.2)
    have h_step_integral_bound : E.parameter_size_constraints_complexity_degree_bounds n (E.weighted_step_function (indicator_triple_function τ j (f τ j))) q := by
      rw [indicator_weighted_sum_eq]
      obtain ⟨h1, h2, h3, h4, h5⟩ := h_good_regime
      exact ⟨h1, h2, h3, truncation_preserves_approximation_truncation_and_approximation_bounds E h4 τ j, h5⟩
    have h_closeness_cond : E.closeness_condition n r (E.Z ^ k')⁻¹ (E.weighted_step_function (indicator_triple_function τ j (f τ j))) := by
      refine norm_inv_two_complex_le_one E implies_euclidean_plane n r (indicator_triple_function τ j (f τ j)) (single_embedding_indicator τ j (f τ j)) hn h_squared_norm_mul h_property h_r_le_cubic ?_ ?_ ?_ ?_
      · intro τ' j'
        simp only [single_embedding_indicator]
        split_ifs
        exacts [bilinear_form_neg_left τ j, Nat.zero_le _]
      · rw [indicator_weighted_sum_eq]
        exact truncation_preserves_approximation_truncation_and_approximation_bounds E h_good_regime.2.2.2.1 τ j
      · intro τ' j' μ
        exact (congrFun (congrFun (congrFun (indicator_weighted_sum_eq E τ j (f τ j)) τ') j') μ).le
      · intro V
        unfold fiber_sum
        refine sparse_sum_bound _ _ r (fun x _ => ?_) fun x _ y _ hx hy => (base_result_concludes_main_package x hx).trans (base_result_concludes_main_package y hy).symm
        simp only [single_embedding_indicator]
        split_ifs
        exacts [(bilinear_form_neg_left τ j).trans hnr, Nat.zero_le _]
    have key := hc1 E fourier_parity n r r q σ α τ j (indicator_triple_function τ j (f τ j)) X hn hnr le_rfl h_lin_indep_3 h_r_le_sc_n j_not_in_k hanti
      h_sigma_le h_sigma_exists hα0 h_alpha_le_sigma h_degree h_step_integral_bound h_closeness_cond condition_implication_2 h_upsilon_sq_bound hX
    rw [indicator_weighted_sum_eq, hσ, truncated_weight_scalar_product E hr1 t X] at key
    have complex_sign_to_zmod2 : ∑ i ∈ Finset.range r, α i * ((indicator_triple_function τ j (f τ j) τ j i : ℝ≥0) : ℝ) =
        E.exponential_threshold_diophantine_approximation_main_10 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) := by
      by_cases h0 : f τ j = 0
      · rw [hα]
        simp [h0]
      · have hfr : f τ j ≤ r := (bilinear_form_neg_left τ j).trans hnr
        rw [← Finset.sum_range_add_sum_Ico _ hfr]
        have h1 : ∑ i ∈ Finset.range (f τ j), α i * ((indicator_triple_function τ j (f τ j) τ j i : ℝ≥0) : ℝ) =
            ∑ i ∈ Finset.range (f τ j), ((r : ℝ) - i) * E.exponential_threshold_diophantine_approximation_main_10 j := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          rw [hα, indicator_triple_eval]
          simp [h0, hi', show i < r by omega]
        have h2 : ∑ i ∈ Finset.Ico (f τ j) r, α i * ((indicator_triple_function τ j (f τ j) τ j i : ℝ≥0) : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' := (Finset.mem_Ico.mp hi).1
          rw [indicator_triple_eval]
          simp [show ¬ i < f τ j by omega]
        rw [h1, h2, add_zero, ← Finset.sum_mul, arithmetic_series_shifted]
        ring
    rw [complex_sign_to_zmod2] at key
    linarith
  have h_extra_16 := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (hj : j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup) => h_finite_set_3 τ j hj
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Finset.card_univ,
    nsmul_eq_mul] at h_extra_16
  have hcard := card_aut_times_bound_le_Z_squared E
  have hw : 0 ≤ E.g.β * (E.Z ^ (k + 3))⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr (pow_nonneg h_z_nonneg.le _))
  have hw1 : 0 ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr (pow_nonneg h_z_nonneg.le _))
  have e1 : (E.Z ^ (k + 3))⁻¹ * E.Z ^ 2 = (E.Z ^ (k + 1))⁻¹ := by
    field_simp
    ring
  have e2 : (E.Z ^ (k + 1))⁻¹ * E.Z = (E.Z ^ k)⁻¹ := by
    field_simp
    ring
  have weight_product_bound : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.alg_closure_zmod_p_unitary_approximation_setup * (E.g.β * (E.Z ^ (k + 3))⁻¹)) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.alg_closure_zmod_p_unitary_approximation_setup * (E.g.β * (E.Z ^ (k + 3))⁻¹)) =
          ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.alg_closure_zmod_p_unitary_approximation_setup) * (E.g.β * (E.Z ^ (k + 3))⁻¹) := by ring
      _ ≤ E.Z ^ 2 * (E.g.β * (E.Z ^ (k + 3))⁻¹) := mul_le_mul_of_nonneg_right hcard hw
      _ = E.g.β * ((E.Z ^ (k + 3))⁻¹ * E.Z ^ 2) := by ring
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by rw [e1]
  have valuation_product_bound : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [← e2]
    nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ E.Z by linarith) hw1]
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end


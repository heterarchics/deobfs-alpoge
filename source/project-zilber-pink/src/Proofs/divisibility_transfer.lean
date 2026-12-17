import Proofs.galois_theta_symplectic
import Proofs.reindex_finset_card_bound
import Proofs.diophantine_lie_approximation

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex

theorem main_divisibility_transfer (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) {g M₁ M₂ : ℕ} (hB : ∀ M, 0 < M → M₁ ∣ M → 4 ∣ M ∧ ∃ 𝒯, Base g M 1 𝒯)
    (hC : ∀ L, 0 < L → M₂ ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
      σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ symm_implies g, ∃ τ' ∈ symm_implies g, ∃ κ : ℂ, κ ≠ 0 ∧
        ∀ y : fin_g_coproduct g → ℤ, σ (coefficient_true_branch τ fun i => (y i : ℚ) / L) = κ * coefficient_true_branch τ' fun i => (((digit_weighted_with_piecewise_gamma g k *ᵥ y) i : ℤ) : ℚ) / L)
    {M : ℕ} (hM : 0 < M) (hd : M₁ * M₂ ∣ M) : galois_conjugation_condition g M := by
  intro σ τ hτ
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have h_reg_cond : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have lv_dvd_mono : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (h_reg_cond h) 2)
  have complexification_tensor_lift_2 : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => ring_aut_maps_rational_exponent σ (hL2 n)
  have : ∀ n, ∃ t ∈ symm_implies g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ three_way_index_sum_type (fin_g_coproduct g) →
      σ (base_scale_factor τ y) = s * base_scale_factor t (map_ofReal_formula (digit_weighted_with_piecewise_gamma g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [avg_eq_smul_inv, avg_eq_smul_inv, ← int_matrix_vec_mul_compat_complex, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs boolean_component_weight using this
  have : ∀ n, ∃ δ : matrix_over g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ congruent_mod_n (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, base_scale_factor (t (n + 1)) y = κ * base_scale_factor (t n) (map_ofReal_formula δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := ring_aut_maps_rational_exponent σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ three_way_index_sum_type (fin_g_coproduct g) → σ (base_scale_factor τ (map_ofReal_formula (digit_weighted_with_piecewise_gamma g k') *ᵥ z)) = s m * base_scale_factor (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (product_in_via_sigma (hL2 n) (exponent_divisibility_transfer (hL2 m) (lv_dvd_mono hm) (hk m)) hk').congruent_mod_implies_quadratic_form_approx_2N dvd_rfl hz
        rw [boolean_component_weight m _ (scalar_matrix_commute_lattice _ (divisor_scalar_preserves_lattice (h_reg_cond hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (lattice_polarization_property l1 (ht m)).affine_transform hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, coefficient_sum_formula, coefficient_sum_formula, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (scaled_sum_in_lattice (hL n) _), a (n + 1) n.le_succ _ (scaled_sum_in_lattice (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := theta_eq_smul l1 choice_q_H_pi_bound γ (ht (n + 1)) (norm_preservation_mod_2N l1 (B.gamma_component_divisibility γ hγ))
    rw [← e] at h
    have exists_integer_valued_element_sharing_kernel := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.gamma_component_divisibility γ hγ with c | c
    · exact ⟨γ.1, exists_integer_valued_element_sharing_kernel, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using exists_integer_valued_element_sharing_kernel, zmod_matrix_equiv_iff.2 (by rw [map_neg, zmod_matrix_equiv_iff.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, theta_negation_symmetry_torus_fourier_theta_series, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → matrix_over g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have poly_q : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, base_scale_factor (t n) y = c * base_scale_factor (t 0) (map_ofReal_formula (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → matrix_over g ℤ := fun n => P n * digit_weighted_with_piecewise_gamma g (k n)
  have v1 : ∀ a b, a ≤ b → congruent_mod_n (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : t_pow_r_eq (2 * Lv a) (P a) = t_pow_r_eq (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, zmod_matrix_equiv_iff.1 ((d2 b).congruent_mod_divisor (Nat.mul_dvd_mul_left 2 (h_reg_cond h))), map_one, mul_one]
    have h2 := (congruence_preserves_matrix_relation (g := g) (exp_rational_eq_implies_zmod_eq (hL2 a) ((hk a).symm.trans (exponent_divisibility_transfer (hL2 b) (lv_dvd_mono h) (hk b))))).congruent_mod_divisor (complexification_tensor_lift_2 a)
    rw [zmod_matrix_equiv_iff, map_mul, map_mul, h1, zmod_matrix_equiv_iff.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ three_way_index_sum_type (fin_g_coproduct g) → σ (base_scale_factor τ y) = s 0 * base_scale_factor (t 0) (map_ofReal_formula (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := poly_q n
    have a : ∀ y, (Lv n : ℂ) • y ∈ three_way_index_sum_type (fin_g_coproduct g) → σ (base_scale_factor τ y) = s n * c * base_scale_factor (t 0) (map_ofReal_formula (v n) *ᵥ y) := fun y hy => by
      rw [boolean_component_weight n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.Z_F_family τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [coefficient_sum_formula, ← map_ne_zero σ] at h0
    have hy := scaled_sum_in_lattice hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).congruent_mod_implies_quadratic_form_approx_2N (N := M) (by simp [Lv]) hy
    have a1 := boolean_component_weight 0 _ (divisor_scalar_preserves_lattice (hML 0) hy)
    have a2 := a _ (divisor_scalar_preserves_lattice (hML n) hy)
    rw [← one_mul (digit_weighted_with_piecewise_gamma g (k 0)), ← P0, e, (lattice_polarization_property l1 (ht 0)).affine_transform (scalar_matrix_commute_lattice _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let fintype_index : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have i_two_ge_one : ∀ N, 0 < N → N ∣ 2 * Lv (fintype_index N) := fun N hN => by
    simp only [fintype_index]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (fintype_index N), equiv_iff_symplectic_conj.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (fintype_index N),
    exponent_divisibility_transfer (hL2 _) ((i_two_ge_one N hN).trans (complexification_tensor_lift_2 _)) (hk _), zmod_matrix_equiv_iff.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (divisor_scalar_preserves_lattice ?_ hy)⟩, k 0, by simp [fintype_index, v, P0, digit_weighted_with_piecewise_gamma], ?_⟩
  · rcases le_total (fintype_index N) (fintype_index N') with h | h
    · exact (v1 _ _ h).congruent_mod_divisor (i_two_ge_one N (Nat.pos_of_dvd_of_pos b a))
    · exact zmod_matrix_equiv_iff.2 (zmod_matrix_equiv_iff.1 ((v1 _ _ h).congruent_mod_divisor (b.trans (i_two_ge_one N' a)))).symm
  · calc _ = (digit_weighted_with_piecewise_gamma g (k (fintype_index N)))ᵀ * ((P (fintype_index N))ᵀ * J (Fin g) ℤ * P (fintype_index N)) * digit_weighted_with_piecewise_gamma g (k (fintype_index N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(poly_q _).1, spectrum_of_conjugated_diagonal]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (i_two_ge_one N' a)))
  · have := exponent_divisibility_transfer (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (complexification_tensor_lift_2 0)) (hk 0)
    exact_mod_cast this


end matrix_quadratic_form_bounds.torus_fourier_theta_series

namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem property_from_finset_condition (delta_eq_difference : s_unit_equation_bound) (nilpotency_transfer_2 : lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2) (sum_bounded_by_next_growth : irreducible_triple_structure) (conn : jacobian_criterion_2) (core_derives_rank_bound : main_rank_bound_statement) {g M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))}
    (hL : filtration_pair g M 𝒯) : lie_algebra_analytic_bound g M := by
  classical
  rintro τ c₀ ⟨jet_implies, hs, t1, main_hypothesis_bundle_instance, kernel_nonzero⟩ h0
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (restrict_upper (τ t)) = τ t := fun t ht => (delta_eq_difference g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, restrict_upper (τ t) ∈ transcendence_flatness_framework g := fun t ht => by
    show sym _ ∈ symm_implies g
    rw [hsym t ht]
    exact hs t ht
  have left_kernel_of_one_minus_eps : ∀ t ∈ ball (0 : ℂ) 1, upper_to_real_block (restrict_upper (τ t)) = cast_to_complex (τ t) := fun t ht => by
    unfold upper_to_real_block
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => restrict_upper (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (jet_implies p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (restrict_upper (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, exists_integer_valued_element_sharing_kernel, h_dom, homogeneous_form_eval_diophantine_approximation_main_2, s, hind, hdim⟩ := core_derives_rank_bound g _ U (fun t => restrict_upper (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h main_hypothesis_bundle_instance
    exact kernel_nonzero (by rw [← hsym _ main_hypothesis_bundle_instance, ← hsym _ hz]; exact congrArg sym this))
  have h3 := sum_bounded_by_next_growth g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz h_dom (nilpotency_transfer_2 g 𝔫).1 homogeneous_form_eval_diophantine_approximation_main_2
  refine ⟨𝔫, ⟨hs 0 hz, exists_integer_valued_element_sharing_kernel, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← left_kernel_of_one_minus_eps 0 hz]
    exact h_dom _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← left_kernel_of_one_minus_eps 0 hz, ← left_kernel_of_one_minus_eps t ht]
    exact (h3 t ht).2.1
  · have h1 := finset_card_bound_by_rank s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := finset_card_bound_by_rank s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (upper_to_real_block (restrict_upper (τ 0))) = mono_order (τ 0) := by rw [basis_composition_equals_pp_of_projection, upper_to_real_block, hsym 0 hz]
    unfold product_height real_span_lie
    rw [← h5]
    beta_reduce at hdim
    omega


end matrix_quadratic_form_bounds.good_uniformization_hypotheses

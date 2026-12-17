module
public import Proofs.witt_vector_eval_compat

@[expose] public section

noncomputable section
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence

def bit_length_bound (s g ρ exponential_growth_bounds_4 : ℕ) : ℕ := Nat.log 2 (100 * exponential_growth_bounds_4 * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s) + 1

theorem product_lt_two_pow_bit_length (s g ρ exponential_growth_bounds_4 : ℕ) :
    100 * exponential_growth_bounds_4 * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ bit_length_bound s g ρ exponential_growth_bounds_4 :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem existence_of_witt_vector_solution_witt_coefficient_bounds {γ Φ B : Type} {s A l c W D₀ g ρ m : ℕ} (𝓜 : generating_tuple_data γ s Φ B) (𝒜 : auxiliary_data_type γ Φ B s A)
    (hA : auxiliary_data_valid 𝓜 l c W D₀ 𝒜) (κ : γ → ℤ) (hκ : 𝓜.representable κ) (p : ℕ) [Fact p.Prime] {𝒜' : Type}
    [CommRing 𝒜'] (M : jacobian_data_structure ℤ 𝒜' s g ρ Φ B) (hfr : ∀ β i, M.fr β i = 𝓜.fr β i) (bounded_integral_power_and_root : M.root = 𝓜.root)
    (h_z_eval : ∀ β, M.constant_2 β = M.gen (𝓜.lattice_elem_from_scalars β))
    (hχ : ∀ (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p (m + 1) S)
      (Θ : TruncatedWittVector p (m + 1) S), IsUnit (mv_eval_with_integer_and_ring_vars κ T 𝓜.dl) → eval_mod_p κ T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜' →+* TruncatedWittVector p (m + 1) S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, mv_eval_with_integer_and_ring_vars κ T 𝓜.dl * χ (M.gen f) = eval_mod_p κ T Θ (𝓜.el f))
    (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => m + 1) (f : index_tuple B s A) (κ' : ℕ)
    (hloc : M.wit_polynomial_condition p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Int.castRingHom _) l m (D₀ * p ^ m) κ' Q f.1 f.index_tuple_exponent f.sqrt_expression_nr
      (f.index_tuple_weight_bound l c W * p ^ m)) :
    ∃ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1,
      R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((1 * ((D₀ * p ^ m : ℕ) : ℝ) + κ') / (p : ℝ) ^ m) ∧
      R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (Sum.elim 0 1) ((0 * ((D₀ * p ^ m : ℕ) : ℝ) + κ') / (p : ℝ) ^ m) ∧
      𝒜.monic_homogeneous_degree_condition κ p (m + 1) f Q R := by
  obtain ⟨numerator_index_type_filtered_submodule_main_theorem, h_nm, hypothesis_2, radius_bound_2⟩ := hloc
  refine ⟨homogenize_poly_witt_coefficient_bounds (D₀ * p ^ m) numerator_index_type_filtered_submodule_main_theorem, mv_poly_degree_bound_membership p _ _ numerator_index_type_filtered_submodule_main_theorem h_nm hypothesis_2 1 1 le_rfl (fun _ => rfl)
    (fun _ => ⟨zero_le_one, le_rfl⟩), mv_poly_degree_bound_membership p _ _ numerator_index_type_filtered_submodule_main_theorem h_nm hypothesis_2 (Sum.elim 0 1) 0 zero_le_one
    (fun _ => rfl) (fun _ => ⟨zero_le_one, le_rfl⟩), ?_⟩
  intro S _ _ x Θ Y Z β hD hW hY morphism_evaluation_at_points hβ
  have hD0 : IsUnit (mv_eval_with_integer_and_ring_vars κ (fun v => (x v).coeff 0) 𝒜.D) := by rwa [← witt_vector_coeff_zero_eval_witt_coefficient_bounds]
  obtain ⟨hu0, rational_in_zmultiples_implies_zero⟩ := hA.2.2.2.2 κ S (fun v => (x v).coeff 0) (Θ.coeff 0)
  obtain ⟨h_is_unit_4, hx0⟩ := hu0.1 hD0
  obtain ⟨full_sum_bounds_and_degree_inequality, doubled_fin, index_type_sum_torus_fourier_theta_series, rational_zmult_zero, h_theta_vanishing, theta_vanishing_on_family_theta_vanishing_modular_invariance_3⟩ := rational_in_zmultiples_implies_zero f
  have h_w_nonneg : eval_mod_p κ (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) 𝓜.W = 0 := by
    have h := hW 0 (Nat.succ_pos m)
    rw [witt_vector_coeff_zero_poly_eval, hA.2.1, poly_eval_rename_inl, WittVector.zero_coeff] at h
    exact h
  have h_diff_det : IsUnit (mv_eval_with_integer_and_ring_vars κ (fun v => WittVector.truncate (m + 1) (x v)) 𝒜.D) := by
    rw [← eval_commutes_ring_hom]
    exact truncate_unit_of_unit_coeff0 (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m hD
  obtain ⟨hut, hft⟩ := hA.2.2.2.2 κ (TruncatedWittVector p (m + 1) S) (fun v => WittVector.truncate (m + 1) (x v))
    (WittVector.truncate (m + 1) Θ)
  obtain ⟨h_val_lt_one_5, -⟩ := hut.1 h_diff_det
  obtain ⟨-, -, -, -, j_extended_combined_conditions, h_lift_sum_bound⟩ := hft f
  have h_tendsto_3 : eval_mod_p κ (fun i => WittVector.truncate (m + 1) (x (.inl i))) (WittVector.truncate (m + 1) Θ) 𝓜.W = 0 := by
    have h := witt_vector_truncation_agreement_witt_coefficient_bounds hW
    rw [poly_eval_commutes_ring_hom, map_zero, hA.2.1, poly_eval_rename_inl] at h
    exact h
  obtain ⟨χ, h_last_cond_2, h_univ_witness⟩ := hχ S (fun i => WittVector.truncate (m + 1) (x (.inl i))) (WittVector.truncate (m + 1) Θ)
    h_val_lt_one_5 h_tendsto_3
  have hG : ∀ a, mv_eval_with_integer_and_ring_vars κ (fun i => (x (.inl i)).coeff 0) 𝓜.dl * (χ (M.gen a)).coeff 0 =
      eval_mod_p κ (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) (𝓜.el a) := by
    intro a
    have h := congrArg (fun y => TruncatedWittVector.coeff 0 y) (h_univ_witness a)
    simp only [truncated_witt_mul_coeff_zero] at h
    rw [← eval_commutes_ring_hom (WittVector.truncate (m + 1)) κ (fun i => x (.inl i)) 𝓜.dl,
      ← poly_eval_commutes_ring_hom (WittVector.truncate (m + 1)) κ (fun i => x (.inl i)) Θ (𝓜.el a), truncate_succ_coeff_zero,
      truncate_succ_coeff_zero, witt_vector_coeff_zero_eval_witt_coefficient_bounds, witt_vector_coeff_zero_poly_eval] at h
    exact h
  obtain ⟨-, hinv, -⟩ := hκ S (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) (fun a => (χ (M.gen a)).coeff 0) h_is_unit_4 h_w_nonneg hG
  have log_height_nonneg_4 : ∀ i, mv_eval_with_integer_and_ring_vars κ (fun v => (x v).coeff 0) 𝒜.D * Y i =
      eval_mod_p κ (fun v => (x v).coeff 0) (Θ.coeff 0) (𝒜.y f i) := by
    intro i
    have h := hY i
    rwa [witt_vector_coeff_zero_eval_witt_coefficient_bounds, witt_vector_coeff_zero_poly_eval] at h
  have h_z_nonneg : ∀ i, mv_eval_with_integer_and_ring_vars κ (fun v => (x v).coeff 0) 𝒜.D * (Z i).coeff 0 =
      eval_mod_p κ (fun v => (x v).coeff 0) (eval_mod_p κ (fun v => (x v).coeff 0) (Θ.coeff 0) (𝒜.sc_nnreal f i)) (𝒜.off_diagonal_block f i) := by
    intro i
    have h := morphism_evaluation_at_points i 0 (Nat.succ_pos m)
    rwa [WittVector.mul_coeff_zero, witt_vector_coeff_zero_eval_witt_coefficient_bounds, witt_vector_coeff_zero_poly_eval, witt_vector_coeff_zero_poly_eval] at h
  have w_closure_le : (Z none).coeff 0 = (x (.inr (f, false))).coeff 0 := by
    have h := h_z_nonneg none
    rw [(hA.2.2.1 f).2, eval_mod_p_at_zero_is_zero] at h
    exact unit_cancellation_witt_coefficient_bounds hD0 h h_theta_vanishing
  have h_im_symm : Y (.inr (.inl ())) = (x (.inr (f, true))).coeff 0 := unit_cancellation_witt_coefficient_bounds hD0 (log_height_nonneg_4 _) doubled_fin
  have h_decomp_12 : ∀ a, Y (.inl a) = (x (.inr (f, true))).coeff 0 * (χ (M.gen a)).coeff 0 :=
    fun a => unit_cancellation_with_factorization hD0 h_is_unit_4 (log_height_nonneg_4 _) (full_sum_bounds_and_degree_inequality a) (hG a)
  have beta_ne_zero_2 : (x (.inr (f, true))).coeff 0 ^ D₀ * (x (.inr (f, false))).coeff 0 ^ f.index_tuple_weight_bound l c W * β =
      (χ (M.gen (𝓜.lattice_elem_from_scalars f.1))).coeff 0 ^ l := by
    have h := hβ
    rw [witt_vector_coeff_zero_eval_witt_coefficient_bounds, witt_vector_coeff_zero_poly_eval] at h
    exact unit_power_substitution hD0 h_is_unit_4 h rational_zmult_zero (hG _)
  have ht : ∀ i, Y (.inr (.inr i)) * (Z (some i)).coeff 0 = (Z none).coeff 0 ^ f.sqrt_expression_nr := by
    intro i
    have hz := h_z_nonneg (some i)
    rw [(hA.2.2.2.1 f i).2, poly_eval_rename_inl] at hz
    rw [w_closure_le]
    exact unit_power_cancellation_witt_coefficient_bounds (by omega) hD0 h_is_unit_4 (hx0 _) (log_height_nonneg_4 _) (index_type_sum_torus_fourier_theta_series i) hz (theta_vanishing_on_family_theta_vanishing_modular_invariance_3 i _) (hG _) (hG _)
      (hinv _).1
  have h_radial_scaling_diff : WittVector.truncate (m + 1) (Z none) = WittVector.truncate (m + 1) (x (.inr (f, false))) := by
    have h := witt_vector_truncation_agreement_witt_coefficient_bounds (morphism_evaluation_at_points none)
    rw [(hA.2.2.1 f).2, eval_mod_p_at_zero_is_zero, map_mul, eval_commutes_ring_hom, poly_eval_commutes_ring_hom, map_zero] at h
    exact unit_cancellation_witt_coefficient_bounds h_diff_det h j_extended_combined_conditions
  have hd : ∀ i, χ (M.gen (M.fr f.1 i)) * WittVector.truncate (m + 1) (Z none) ^ (-f.index_tuple_exponent i).toNat =
      WittVector.truncate (m + 1) (Z none ^ (f.index_tuple_exponent i).toNat * Z (some i)) := by
    intro i
    have h := witt_vector_truncation_agreement_witt_coefficient_bounds (morphism_evaluation_at_points (some i))
    rw [(hA.2.2.2.1 f i).2, map_mul, eval_commutes_ring_hom, poly_eval_commutes_ring_hom, poly_eval_commutes_ring_hom, poly_eval_rename_inl] at h
    rw [hfr, map_mul, map_pow, h_radial_scaling_diff]
    exact unit_cross_identity h_diff_det h_val_lt_one_5 h (h_lift_sum_bound i _) (h_univ_witness _)
  have hσ : ∀ c, χ (algebraMap ℤ 𝒜' c) = WittVector.truncate (m + 1)
      (WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) ((Int.castRingHom (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) c)) :=
    fun c => by simp
  have log_bound_2 := radius_bound_2 S χ (Z none) (fun i => Z (some i)) (fun i => Y (.inr (.inr i))) hσ (w_closure_le ▸ hx0 _) ht hd
  have hQx : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q :=
    ev_congr_coeff (fun i j hj => by rw [bounded_integral_power_and_root, hfr, h_last_cond_2, truncate_coeff_eq_witt_coefficient_bounds _ hj]) Q
  rw [hQx, h_z_eval, w_closure_le] at log_bound_2
  have h_titch_coeff_zero : (WittVector.teichmuller p (Y (.inr (.inl ())))).coeff 0 = (x (.inr (f, true))).coeff 0 := by
    rw [WittVector.teichmuller_coeff_zero, h_im_symm]
  have hR : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) (homogenize_poly_witt_coefficient_bounds (D₀ * p ^ m) numerator_index_type_filtered_submodule_main_theorem) =
      (x (.inr (f, true))).coeff 0 ^ (D₀ * p ^ m) * aeval (Sum.elim (fun a => (χ (M.gen a)).coeff 0)
        (witt_coeff_extraction_witt_coefficient_bounds p (Z none) (fun i => Z (some i)) fun i => Y (.inr (.inr i)))) numerator_index_type_filtered_submodule_main_theorem := by
    simp only [ev]
    rw [aeval_homogenize_witt_coefficient_bounds (D₀ * p ^ m) numerator_index_type_filtered_submodule_main_theorem h_nm _ (fun a => (χ (M.gen a)).coeff 0)
      (witt_coeff_extraction_witt_coefficient_bounds p (Z none) (fun i => Z (some i)) fun i => Y (.inr (.inr i)))]
    · exact congrArg (· * _) (congrArg (· ^ (D₀ * p ^ m)) h_titch_coeff_zero)
    · rintro (a | ⟨o, j⟩ | i)
      · show (WittVector.teichmuller p (Y (.inl a))).coeff 0 =
          (WittVector.teichmuller p (Y (.inr (.inl ())))).coeff 0 * (χ (M.gen a)).coeff 0
        rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, h_im_symm, h_decomp_12]
      · cases o <;> rfl
      · show (WittVector.teichmuller p (Y (.inr (.inr i)))).coeff 0 = Y (.inr (.inr i))
        rw [WittVector.teichmuller_coeff_zero]
  rw [hR, Nat.add_sub_cancel]
  exact unit_power_factorization (hx0 _) log_bound_2 beta_ne_zero_2

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence

theorem bounded_height_framework.height_bound_implications.subalgebra_extension_existence.main_result_alias : bounded_height_framework.height_bound_implications.subalgebra_extension_existence.main_implication_chain_witt_coefficient_bounds := by
  intro hU h_val_bound_19 γ Φ B _ _ _ s 𝓜 hs
  obtain ⟨g, -, hUg⟩ := hU γ Φ B s 𝓜
  set c' := bit_length_bound s g 𝓜.W.natDegree (Fintype.card B)
  have hc' : 1 ≤ c' := by
    show 1 ≤ bit_length_bound s g 𝓜.W.natDegree (Fintype.card B)
    unfold bit_length_bound
    omega
  refine ⟨4 * c', 27 * g * s ^ 2 * (4 * c'), by omega, fun l A 𝒜 hA κ hκ p _ hp lt_max_right => ?_⟩
  obtain ⟨𝒜', _, M, hfr, bounded_integral_power_and_root, h_z_eval, hχ⟩ := hUg κ hκ
  have : DecidableEq B := Classical.decEq B
  obtain ⟨Q, h_log_height_nonneg_2, h_aeval_bound_2, h_frobenius_twisted⟩ := h_val_bound_19 p ℤ 𝒜' Φ B s g 𝓜.W.natDegree l c' M (Int.castRingHom _) hs hp
    (product_lt_two_pow_bit_length _ _ _ _)
  have pm_intertwining_2 : (0 : ℝ) < (p : ℝ) ^ 2 ^ l := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have key : ∀ f : index_tuple B s A, ∃ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1,
      R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      𝒜.monic_homogeneous_degree_condition κ p (2 ^ l + 1) f Q R := by
    intro f
    have hlocal : M.wit_polynomial_condition p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Int.castRingHom _) l (2 ^ l)
        (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q f.1 f.index_tuple_exponent
        f.sqrt_expression_nr (f.index_tuple_weight_bound l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) := by
      by_cases hk : f.2.1 = 0
      · have eigenvalue_ratio : f.sqrt_expression_nr = 0 := by simp [index_tuple.sqrt_expression_nr, hk]
        by_cases he : f.index_tuple_exponent = 0
        · have hN : f.index_tuple_weight_bound l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') = 0 := by
            simp [index_tuple.index_tuple_weight_bound, hk,      he]
          rw [eigenvalue_ratio, hN, zero_mul, he]
          exact (h_frobenius_twisted f.1).1
        · have hN : f.index_tuple_weight_bound l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') =
              min (l + 4 * c' + ∑ i,        (f.index_tuple_exponent i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') := by
            simp [index_tuple.index_tuple_weight_bound, hk,      he]
          rw [eigenvalue_ratio, hN]
          refine (h_frobenius_twisted f.1).2.1 f.index_tuple_exponent ?_
          obtain ⟨i, hi⟩ := Function.ne_iff.1 he
          refine ⟨i, fun hdvd => hi (Int.eq_zero_of_abs_lt_dvd hdvd ?_)⟩
          have hb := (f.2.2 i).2
          have hA' : (A : ℤ) < p := by      exact_mod_cast lt_max_right
          rw [abs_lt]
          simp only [index_tuple.index_tuple_exponent]
          constructor <;> linarith [hb.1,   hb.2]
      · have eigenvalue_ratio : f.sqrt_expression_nr = 1 := by simp [index_tuple.sqrt_expression_nr, hk]
        have hN : f.index_tuple_weight_bound l (4 * c') (2   ^ l * s * (l + 4 * c') + 4 * c') = 2 ^ l * s * (l + 4 * c') + 4 * c' := by
          simp [index_tuple.index_tuple_weight_bound, hk]
        rw [eigenvalue_ratio, hN]
        exact (h_frobenius_twisted f.1).2.2 f.index_tuple_exponent
    obtain ⟨R, h1, h2, h3⟩ := existence_of_witt_vector_solution_witt_coefficient_bounds 𝓜 𝒜 hA κ hκ p M hfr bounded_integral_power_and_root h_z_eval (hχ p (2 ^ l + 1)) Q f _ hlocal
    refine ⟨R, ?_, ?_, h3⟩
    · convert h1 using 2
      rw [eq_div_iff pm_intertwining_2.ne']
      push_cast
      ring
    · convert h2 using 2
      rw [eq_div_iff pm_intertwining_2.ne']
      push_cast
      ring
  choose R hR using key
  refine ⟨Q, R, h_log_height_nonneg_2, ?_, hR⟩
  refine mem_closed_sublevel_iff.2 fun e he => (mem_closed_sublevel_iff.1 h_aeval_bound_2 e he).trans (Nat.cast_le.2 ?_)
  have h1 : s * (l + 4 * c' + 1) ≤ 2 * (s * (l + 4 * c')) := by nlinarith
  have h2 : s * (l + 4 * c') ≤ 2 ^ l * s * (l + 4 * c') := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  linarith

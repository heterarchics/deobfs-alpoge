import Mathlib
import Proofs.monotone_valuation_implication

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv toroidal_decomposition_data growth_param_conditions map_int_to_rat transpose_2 has_good_index)

theorem conj_pred_and_closed {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : holds_for_all_large_primes_def P) (hQ : holds_for_all_large_primes_def Q) :
    holds_for_all_large_primes_def fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hd V hV =>
    ⟨h p hp (fun d => hd (Dvd.dvd.mul_right d _)) V hV, h' p hp (fun d => hd (Dvd.dvd.mul_left d _)) V hV⟩⟩

theorem monotone_pred_weakening {P Q : ∀ p, transcendental_witness p → Prop} (hP : contraction_like_map P) (h : ∀ p v, P p v → Q p v) : contraction_like_map Q := by
  obtain ⟨N, hN, hP⟩ := hP
  exact ⟨N, hN, fun p hp hd V hV hV' => h p _ (hP p hp hd V hV hV')⟩

theorem monotone_pred_and {P Q : ∀ p, transcendental_witness p → Prop} (hP : contraction_like_map P) (hQ : contraction_like_map Q) : contraction_like_map fun p v => P p v ∧ Q p v := by
  obtain ⟨N, hN, h⟩ := conj_pred_and_closed hP hQ
  exact ⟨N, hN, fun p hp hd V hV hV' => ⟨(h p hp hd V hV).1 hV', (h p hp hd V hV).2 hV'⟩⟩

theorem and_valuation_frobenius_approximation {P Q : ∀ p, transcendental_witness p → Prop} (hP : group_action_analytic_solution P) (hQ : group_action_analytic_solution Q) : group_action_analytic_solution fun p v => P p v ∧ Q p v := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨K', hK', hQ⟩ := hQ
  haveI := hK
  haveI := hK'
  refine ⟨K ⊔ K', inferInstance, monotone_pred_weakening (monotone_pred_and hP hQ) fun p v h hs => ⟨h.1 ?_, h.2 ?_⟩⟩
  · exact fun a ha => hs a (le_sup_left (a := K) ha)
  · exact fun a ha => hs a (le_sup_right (a := K) ha)

theorem denominator_divisibility {D : data_bundle_almost_complex_lattice_automorphic} (a b : ℕ) : D.tag_of (a * b) ≤ D.tag_of b :=
  Subgroup.closure_mono fun γ hγ => ⟨hγ.1, fun i j => Dvd.dvd.trans ⟨(a : ℤ), by push_cast; ring⟩ (hγ.2 i j)⟩

theorem relation_mul_preservation {D : data_bundle_almost_complex_lattice_automorphic} {d e : ℕ} {α : sq_matrix D.n ℚ} (h : multiplier_structure D D d α) (he : 0 < e) : multiplier_structure D D (d * e) α := by
  obtain ⟨hd, hH, β, hβ, h1, h2, hden⟩ := h
  refine ⟨Nat.mul_pos hd he, hH, β, hβ, h1, h2, fun i j => ⟨?_, ?_⟩⟩
  · have hq := (Rat.den_eq_one_iff _).1 (hden i j).1
    rw [show ((d * e : ℕ) : ℚ) * α i j = ((e * ((d : ℚ) * α i j).num : ℤ) : ℚ) by push_cast; rw [hq]; ring]
    exact Rat.den_intCast _
  · have hq := (Rat.den_eq_one_iff _).1 (hden i j).2
    rw [show ((d * e : ℕ) : ℚ) * β j i = ((e * ((d : ℚ) * β j i).num : ℤ) : ℚ) by push_cast; rw [hq]; ring]
    exact Rat.den_intCast _

theorem triple_step_reduction {p : ℕ} {v : transcendental_witness p} {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {h : vec_2 D.n ℂ} {δ : sq_matrix D.n ℚ} {m₀ : ℕ}
    (ht : toroidal_decomposition_data v 𝔱 (3 * m₀) h δ) : toroidal_decomposition_data v 𝔱 3 h δ := by
  obtain ⟨h1, h2, ⟨k, A, hA⟩, h4⟩ := ht
  refine ⟨h1, h2, ⟨k, (m₀ : ℤ) • A, ?_⟩, h4⟩
  rw [hA]
  ext a b
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  push_cast
  ring

theorem equiv_power_preservation {n r j : ℕ} {α : sq_matrix n ℚ} (h : Eqv r 3 α 1) : Eqv (r ^ (j + 1)) 3 α 1 := by
  obtain ⟨k, B, hB⟩ := h
  refine ⟨k, (r : ℤ) ^ (j * k) • B, ?_⟩
  ext a b
  have h := congrFun (congrFun hB a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul] at h ⊢
  push_cast at h ⊢
  rw [← pow_mul, show (j + 1) * k = j * k + k by ring, pow_add, mul_assoc, h]
  ring

theorem instance_valuation_frobenius_approximation_3 : opaque_main_implication_chain_valuation_frobenius_approximation := by
  intro h_intro_60 h_intro_70 h_bound_52 h_intro_117 h_m_def h_assumption_3 hr_applied h_solution_mod h_41 h_intro_9 h_intro_ctx_2 obtain_result_7 h_intro_var_47 density_of_good_elements S hS
  intro D 𝔱 T o m x h_growth_conditions_2 hIs hxQ m₀ hm₀
  have h0 : (0 : ℕ) < 3 := by norm_num
  have combined_height : strong_valuation_condition (S.C D) (o.pr x) 𝔱 := h_intro_9 D (S.C D) (o.pr x) 𝔱 ⟨S⟩ h_growth_conditions_2
  have h_finset_exists_2 := density_of_good_elements S hS D (o.pr x) 𝔱 h_growth_conditions_2 m₀ hm₀
  have divisibility_result_2 := obtain_result_7 S hS D (o.pr x) 𝔱 3 T o m h_growth_conditions_2 h0 dvd_rfl hIs
  obtain ⟨r, -, hr, h_approx_bound_7, map_r_eq_s, norm_quotient_ge_one⟩ := h_assumption_3.2 _ (and_valuation_frobenius_approximation h_finset_exists_2.2 divisibility_result_2) (3 * m₀) (by positivity)
  have hrM : ¬ r ∣ 3 := fun e => h_approx_bound_7 (e.mul_right _)
  have combined_height_2 := h_intro_117 D (S.C D) 3 T o m h0 dvd_rfl hIs (o.pr x) 𝔱 r h_growth_conditions_2 combined_height hr hrM norm_quotient_ge_one
  have hG := (h_m_def D (S.C D) 3 T o m h0 dvd_rfl hIs).2
  have hL := h_41 D (S.C D) 3 T o m h0 dvd_rfl hIs
  obtain ⟨Δ, -, hΔ, -⟩ := hL.1 r 3 𝔱
  have hK := h_intro_ctx_2 D (S.C D) 3 T o m h0 dvd_rfl hIs
  have hE := h_intro_var_47 S hS D (o.pr x) 𝔱 3 T o m h_growth_conditions_2 h0 dvd_rfl hIs
  have last_witness : contraction_like_map fun p v => ∀ d α y, multiplier_structure D D d α → has_good_index v (S.C D) y → has_good_index v (S.C D) (transpose_2 α y) := by
    obtain ⟨N₀, hN₀, hA⟩ := hS D D
    exact ⟨N₀, hN₀, fun p hp hd V _ h => (hA p hp hd ⟨V, h⟩).2.1⟩
  have h_bound_61 : contraction_like_map fun p v => m.triplet_structure v.V x := by
    obtain ⟨N, hN, h⟩ := (h_intro_60 T m m).2 x hxQ
    exact ⟨N, hN, fun p hp hd V hV _ => h p hp hd V hV⟩
  have kernel_nonzero : contraction_like_map fun p (_ : transcendental_witness p) => p ≠ r :=
    ⟨r, hr.pos, fun p _ hd _ _ _ e => hd (e ▸ dvd_rfl)⟩
  obtain ⟨K, hKf, hR⟩ := and_valuation_frobenius_approximation map_r_eq_s (and_valuation_frobenius_approximation combined_height_2 (and_valuation_frobenius_approximation hE norm_quotient_ge_one))
  obtain ⟨N, hN, cubic_diophantine_bound_for_helper_fn⟩ := monotone_pred_and hR (monotone_pred_and h_finset_exists_2.1 (monotone_pred_and hG
    (monotone_pred_and hL.2.1 (monotone_pred_and hK (monotone_pred_and last_witness (monotone_pred_and h_bound_61 kernel_nonzero))))))
  refine ⟨r, N, K, hr, h_approx_bound_7, hN, hKf, fun p hp h_prime_contains v => ?_⟩
  obtain ⟨mul_inv_cancel_3, hunr, ⟨hgd, h_poly_comb, -⟩, linear_le_tower, hkp, implies_hecke_eigenvec_and_sl2_triple_3, existence_special_eigenvector, hpr⟩ := cubic_diophantine_bound_for_helper_fn p hp h_prime_contains v.V v.lt v.lt
  refine ⟨hunr, fun h1 => ?_⟩
  obtain ⟨⟨δ', hS2⟩, hb, he, hd⟩ := mul_inv_cancel_3 h1
  have h_t_eq_s : weight_decomposition_data v (o.pr x) 𝔱 δ' := triple_step_reduction hS2.opaque_composition_claim
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := h_t_eq_s.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_intro_70 T m v.V p hgd x).1 existence_special_eigenvector
  obtain ⟨s, Φ, log_height_bound_10, -⟩ := hb δ x I τ h_t_eq_s rfl hxQ hτ
  refine ⟨δ, hS2, ⟨hgd, ?_, ?_, ?_, ⟨s, Φ, I, τ, log_height_bound_10⟩, ?_⟩⟩
  · intro M' A hM' term_jnpmxa h_pos_zero_two
    obtain ⟨A', hA', h_fderiv_dot, -⟩ := linear_le_tower M' 0 hM'
    refine h_bound_52 T m v.V p hgd A A' h_fderiv_dot (he M' 0 A' hM' hA') (fun g hg => ?_) term_jnpmxa
    obtain ⟨γ, hγ, h_n_2⟩ := (hA' g).1 hg
    exact h_pos_zero_two g γ (denominator_divisibility 3 M' hγ.1) h_n_2
  · intro d g hd l_maps_to_zero
    exact (hkp implies_hecke_eigenvec_and_sl2_triple_3 d hd (Or.inr fun N A hN hA => he N 0 A hN hA) g l_maps_to_zero g (Subgroup.mem_zpowers g)).1
  · intro g y hy
    obtain ⟨d, hdk⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    have h2 := implies_hecke_eigenvec_and_sl2_triple_3 d _ _ hdk ((h_poly_comb y).2 ⟨1, by simpa using hy⟩)
    rw [← o.eqv g y] at h2
    exact (h_poly_comb (g • y)).1 h2
  · refine ⟨Δ, fun g hg => ?_, hd Δ x hΔ rfl existence_special_eigenvector⟩
    obtain ⟨⟨j, hj⟩, hq⟩ := (hΔ g).1 hg
    refine ⟨r ^ (j + 1), Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).2 (Ne.symm hpr)), ?_, equiv_power_preservation hq⟩
    rw [pow_succ]
    exact relation_mul_preservation hj hr.pos

end almost_complex_lattice_automorphic.valuation_frobenius_approximation

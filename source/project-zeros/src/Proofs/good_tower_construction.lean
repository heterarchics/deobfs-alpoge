module
public import Proofs.extension_data_structure
public import Proofs.trivial_phi_covering
public import Proofs.good_tower_existence
public import Proofs.indexed_set_disjointness
public import Proofs.chinese_remainder_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.good_tower_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem outer_measure_monotone_crt_zmod_function_equivalences {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem basis_repr_of_reduction {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (x : vec_mod_q D q)
    (j : D) : b.repr (lift_vec_to_O b x) j = ((x j).val : ℤ) := by
  rw [additive_combinatorics_sieve.Field.lift_vec_to_O, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem reduction_roundtrip {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} [NeZero q]
    {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) : lift_vec_to_O b (basis_repr_to_zmod b q t) = t := by
  apply b.repr.injective
  ext j
  rw [basis_repr_of_reduction b]
  simp only [basis_repr_to_zmod]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem reduction_of_sum_identity {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {Q M' : ℕ} [NeZero Q]
    [NeZero M'] [NeZero (Q * M')] (x : vec_mod_q D Q) (y : vec_mod_q D M') :
    lift_vec_to_O b (basis_repr_to_zmod b (Q * M') (lift_vec_to_O b x + (Q : 𝓞 L) * lift_vec_to_O b y)) = lift_vec_to_O b x + (Q : 𝓞 L) * lift_vec_to_O b y := by
  apply reduction_roundtrip b
  intro j
  have hQ : (Q : 𝓞 L) * lift_vec_to_O b y = (Q : ℤ) • lift_vec_to_O b y := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [hQ, map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, basis_repr_of_reduction b, basis_repr_of_reduction b, smul_eq_mul]
  have hx : (x j).val < Q := ZMod.val_lt _
  have hy : (y j).val < M' := ZMod.val_lt _
  have hx' : ((x j).val : ℤ) < Q := by exact_mod_cast hx
  have hy' : ((y j).val : ℤ) + 1 ≤ M' := by exact_mod_cast hy
  refine ⟨by positivity, ?_⟩
  push_cast
  nlinarith [(Nat.cast_nonneg Q : (0 : ℤ) ≤ Q)]

theorem existence_of_good_polynomials (E : main_structure_spectral_character_approximation L) (r : ℕ) (G : field_data_structure_field_valuation_galois (E.w.basis_poly_term 1) E.w.supported_by_K_only) (hq : (G.q₀ : ℕ) = E.P)
    (hn : G.n = r) (hN : G.N = 2) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hM : G.M 0 = E.top) (hr : 1 ≤ r)
    (h_log_height_le : r ≤ ⌈E.Z ^ 5⌉₊) (hu : 2 * (G.n : ℝ) * Fintype.card E.w.D / G.u ≤ E.sc.τ / 4) :
    ∃ (g : Fin 2 → equiv_relabeling_as_monodromy_matrix) (Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) (H : Fin 2 → product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
      (∀ j : Fin 2, ∀ k < G.n,
        loc_action (g j) (G.X k) = E.w.elementary_row_map 1 (G.X k) fun o => G.weighted_sum_motive k * E.w.twisted_module_map 1 (G.sign_order_encard_bounds j.1) o) ∧
      uniform_random_variable (fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
      ∀ j : Fin 2, probability_x (fun ω => E.w.twisted_module_map 1 (loc_action (g j) fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (G.M 0) (G.lambda_at_least_100 0 ω)) ω ≠
        E.w.twisted_module_map 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 (H j) ω) ≤ E.sc.τ / 4 := by
  have key : ∀ (Q : ℕ) [NeZero Q], (G.q₀ : ℕ) ^ G.n = Q → G.M 0 = Q * E.complement_power r →
      ∃ (g : Fin 2 → equiv_relabeling_as_monodromy_matrix) (Ê : product_finite_type → vec_mod_q E.w.D Q) (H : Fin 2 → product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
        (∀ j : Fin 2, ∀ k < G.n,
          loc_action (g j) (G.X k) = E.w.elementary_row_map 1 (G.X k) fun o => G.weighted_sum_motive k * E.w.twisted_module_map 1 (G.sign_order_encard_bounds j.1) o) ∧
        uniform_random_variable (fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
        ∀ j : Fin 2, probability_x (fun ω => E.w.twisted_module_map 1 (loc_action (g j) fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (G.M 0) (G.lambda_at_least_100 0 ω)) ω ≠
          E.w.twisted_module_map 1 Ê ω + ((Q : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 (H j) ω) ≤ E.sc.τ / 4 := by
    intro Q _ hQ m_q_transpose_inv
    subst hQ
    obtain ⟨g, Ê, H, alg_hom_result, hunif, h_unif⟩ :=
      chinese_remainder_decomposition.lift_family_surjective G hπ hN (by omega) (E.complement_power r) m_q_transpose_inv
    refine ⟨fun j => g j.1, Ê, H, fun j k hk => (alg_hom_result j.1 (by rw [hN]; exact j.2)).1 k hk, hunif, fun j => ?_⟩
    refine le_trans (outer_measure_monotone_crt_zmod_function_equivalences fun ω hA => ?_) ((h_unif j).trans hu)
    intro hB
    apply hA
    haveI : NeZero ((G.q₀ : ℕ) ^ G.n * E.complement_power r) := ⟨by rw [← m_q_transpose_inv]; exact NeZero.ne _⟩
    show lift_vec_to_O (E.w.basis_poly_term 1) (loc_action (g j.1) (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (G.M 0) (G.lambda_at_least_100 0 ω)) ω) = _
    rw [hB, m_q_transpose_inv]
    have h := reduction_of_sum_identity (E.w.basis_poly_term 1) (Ê ω) (H j ω)
    push_cast at h ⊢
    exact h
  have hM' : G.M 0 = E.P ^ r * E.complement_power r := by
    rw [hM]
    unfold main_structure_spectral_character_approximation.top main_structure_spectral_character_approximation.complement_power
    rw [← pow_add]
    congr 1
    omega
  exact key (E.P ^ r) (by rw [hq, hn]) hM'

theorem nonempty_solution_existence : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c' →
    ∀ (m r : ℕ) (F : ℕ → main_structure_spectral_character_approximation.quotient_valid_sections L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r →
      (r : ℝ) ≤ E.Z ^ 3 → E.bounded_increment_path m r F → Nonempty (density_estimate_extension.extension_data_structure E m r F c) := by
  intro c
  obtain ⟨c', hc'⟩ := existence_of_good_tower (L := L) c
  refine ⟨c', fun E hE m r F hm1 witt_map_eq hmn hr1 h_lin_indep_3 hF => ?_⟩
  obtain ⟨approximation_step_frobenius_approximation_convergence, almost_every⟩ := exists_covering_family E hF
  obtain ⟨G, hq, hn, hN, hπ, hM, h_good_regime, hadm⟩ := hc' E hE m r approximation_step_frobenius_approximation_convergence hm1 witt_map_eq hmn hr1 h_lin_indep_3
  obtain ⟨C, hC⟩ := almost_every G.n (((G.q₀ : ℕ) : ℝ) * (1 - 1 / E.sc.T)) hn (by rw [hq])
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_log_height_le : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h1 : (r : ℝ) ≤ E.Z ^ 5 := h_lin_indep_3.trans (pow_le_pow_right₀ jac_det_field (by norm_num))
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hu : 2 * (G.n : ℝ) * Fintype.card E.w.D / G.u ≤ E.sc.τ / 4 := by
    have z_sub_x_ne_zero := h_good_regime.cubic_bound_inequality_2
    have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
    have hd : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    rw [div_le_iff₀ hu0] at z_sub_x_ne_zero ⊢
    change 8 * ((G.n : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * G.u at z_sub_x_ne_zero
    nlinarith
  obtain ⟨g, Ê, H, alg_hom_result, hunif, h_log_height_bound_7⟩ := existence_of_good_polynomials E r G hq hn hN hπ hM hr1 h_log_height_le hu
  have h_cong_lift : ∀ i ≤ G.n, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (C.weighted_step_function i) := by
    intro i hi
    rw [hC i hi]
    have hFi : E.bounded_increment_path m i F :=
      ⟨hF.1, fun i' hi' => hF.2.1 i' (by omega), fun i' hi' => hF.2.2 i' (by omega)⟩
    exact ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, indexed_set_covering_construction.construction_preserves_property_indexed_set_covering_construction E ⟨F, hFi, rfl⟩⟩
  exact ⟨⟨approximation_step_frobenius_approximation_convergence, G, C, hq, hn, hN, hπ, hM, hC, h_good_regime, h_cong_lift, hadm, g, alg_hom_result, Ê, H, hunif, h_log_height_bound_7⟩⟩

end spectral_character_approximation.good_tower_construction

namespace spectral_character_approximation.density_estimate_extension

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nonempty_solution_existence : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c' →
    ∀ (m r : ℕ) (F : ℕ → main_structure_spectral_character_approximation.quotient_valid_sections L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r →
      (r : ℝ) ≤ E.Z ^ 3 → E.bounded_increment_path m r F → Nonempty (extension_data_structure E m r F c) :=
  spectral_character_approximation.good_tower_construction.nonempty_solution_existence

end spectral_character_approximation.density_estimate_extension

end

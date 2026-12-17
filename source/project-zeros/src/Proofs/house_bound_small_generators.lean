module
public import Proofs.ai_transformed_family_weights
public import Proofs.galois_ideal_height_bound
public import Proofs.projection_contraction_props
public import Proofs.frobenius_ideal_norm

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ} [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2]

private theorem house_bound_of_embeddings {x : L} {r : ℝ} (h : ∀ φ : L →+* ℂ, ‖φ x‖ ≤ r) :
    NumberField.house x ≤ r :=
  (NumberField.canonicalEmbedding.norm_le_iff x r).2 h

private theorem real_rpow_le_of_pow_le {N a : ℝ} {d : ℕ} (hd : 0 < d) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (h : N ≤ a ^ d) : N ^ ((1 : ℝ) / d) ≤ a := by
  calc N ^ ((1 : ℝ) / d) ≤ (a ^ d) ^ ((1 : ℝ) / d) := Real.rpow_le_rpow hN h (by positivity)
    _ = a := by rw [one_div, Real.pow_rpow_inv_natCast ha hd.ne']

private theorem prime_ne_bot (p : place_type_measure_minkowski_constructions L) : p.1.ker_2 ≠ ⊥ := by
  intro h
  have hm : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.ker_2 := prime_in_ker p.1.ι
  rw [h, Ideal.mem_bot] at hm
  exact (Nat.cast_ne_zero.2 p.1.P.2.ne_zero) hm

namespace large_construction_data
variable (D : large_construction_data w c c₁ k κ bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2)

theorem ps_disjoint_p2 : Disjoint D.Ps D.P₂ := by
  rw [Finset.disjoint_left]
  intro p hp hp2
  exact (D.frobenius_condition p hp).2.2.2.2 ((mem_primes_in_set_finset_iff D.Qs p).1 hp2)

theorem sum_log_eq_log_norm : ∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p = Real.log D.N₀ := by
  classical
  have h := sum_log_primes_splitting (L := L) D.Qs (fun _ => (1 : ℝ))
  rw [Finset.filter_true_of_mem fun Q hQ => (D.h_good_bounds Q hQ).1] at h
  simp only [mul_one] at h
  have hw : ∀ p : place_type_measure_minkowski_constructions L, w.normalized_log_norm_field_ext_galois_submodule p = Real.log (p.1.P : ℕ) / Module.finrank ℚ L := by
    intro p
    simp only [Ext.normalized_log_norm_field_ext_galois_submodule]
    rw [w.card_D_eq_finrank]
  simp only [hw]
  rw [show D.P₂ = primes_in_set_finset D.Qs from rfl, h, large_construction_data.N₀, Nat.cast_prod,
    Real.log_prod (fun Q _ => by exact_mod_cast Q.2.ne_zero)]

open Classical in
theorem exists_small_generators (hc : 20 * c₁ + 1 ≤ c) :
    ∃ π : place_type_measure_minkowski_constructions L → 𝓞 L, ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.place_ideal p ≠ ⊥ ∧ D.place_ideal p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c₁ * ((Ideal.absNorm (D.place_ideal p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
  have analytic_approx : (1 : ℝ) ≤ D.sc.T := by linarith [D.sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) ≤ D.sc.T := by linarith
  have hT' : D.sc'.T = D.sc.T ^ 20 := D.inner'.2.2.2.2.1
  have h_t_le_sq : D.sc.T ≤ D.sc.T ^ 20 := le_self_pow₀ analytic_approx (by norm_num)
  have h_weight_bound_12 : D.sc'.T ^ c₁ = D.sc.T ^ (20 * c₁) := by rw [hT', ← pow_mul]
  have hd : 0 < Fintype.card w.D := w.card_D_pos
  have hdr : Fintype.card w.D = Module.finrank ℤ (𝓞 L) := by
    rw [w.card_D_eq_finrank, NumberField.RingOfIntegers.rank]
  have hm0 : 0 < w.m0 := w.entropy_admissible.h_m0_pos_2
  have supported_by_k_3 : (100 : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.hundred
  have product_positive : 0 < D.N₀ := Finset.prod_pos fun Q _ => Q.2.pos
  have hN₀ : (1 : ℝ) ≤ D.N₀ := by exact_mod_cast product_positive
  have hu : ∀ α, D.sc.T ^ c ≤ (D.u α : ℝ) := by
    intro α
    have hq : (1 : ℝ) ≤ (D.q₀ : ℝ) ^ ((((D.amf_construction α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast D.q₀.2.one_lt.le) (by positivity)
    exact le_trans (le_mul_of_one_le_right (pow_nonneg valuation_subring_integral _) hq) (D.tendsto_bound α)
  have house_pow_le_pow_house : D.sc.T ^ (20 * c₁) * D.sc.T ≤ D.sc.T ^ c := by
    rw [← pow_succ]; exact pow_le_pow_right₀ analytic_approx hc
  have c_power_form : D.sc.T ^ (20 * c₁) ≤ D.sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
  have sym_implies : ∀ α, (D.Ω α : ℝ) = w.m0 * (D.N₀ * D.u α) := by
    intro α; simp only [large_construction_data.Ω, large_construction_data.M]; push_cast; ring
  have span_quotient_mk_eq_bot : Ideal.span {((w.m0 : ℕ) : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hm0.ne'
  have h_rho_short := fun p : place_type_measure_minkowski_constructions L => w.entropy_admissible.short p.1.ker_2 (prime_ne_bot p)
  choose πs h_pi_in_stabilizer 𝔪 h_m h_pi_select hφ using h_rho_short
  refine ⟨fun p => if p ∈ D.Ps then πs p else ((p.1.P : ℕ) : 𝓞 L), ?_⟩
  intro p hp
  by_cases hPs : p ∈ D.Ps
  · have hn : D.place_ideal p = p.1.ker_2 * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      rw [large_construction_data.place_ideal, if_pos hPs]; rfl
    obtain ⟨-, next_witness, wronskian_vanishing_membership, -, -⟩ := D.frobenius_condition p hPs
    obtain ⟨scalar_point_eq_zero, -, hf⟩ := main_existence_theorem.absNorm_equals_prime_pow_degree p
    simp only [if_pos hPs]
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have h_subset_span : ((p.1.P : ℕ) : ℝ) ≤ D.sc.T := le_trans (le_self_pow₀ hP1 hd.ne') wronskian_vanishing_membership
    have h_case : w.supported_by_K_only ≤ D.sc.T ^ 20 := le_trans (by linarith) h_t_le_sq
    have norm_eq_a : (Ideal.absNorm p.1.ker_2 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := by
      rw [scalar_point_eq_zero]; push_cast
      exact pow_le_pow_right₀ hP1 (by rw [w.card_D_eq_finrank]; exact hf)
    have abs_norm_ge_one_2 : (1 : ℝ) ≤ (Ideal.absNorm p.1.ker_2 : ℝ) := by
      rw [scalar_point_eq_zero]; push_cast; exact one_le_pow₀ hP1
    have bounded_integral_power_and_root : (Ideal.absNorm p.1.ker_2 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ ((p.1.P : ℕ) : ℝ) :=
      real_rpow_le_of_pow_le hd (by positivity) (by linarith) norm_eq_a
    have h_delta_bound_12 : (1 : ℝ) ≤ (Ideal.absNorm p.1.ker_2 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) :=
      Real.one_le_rpow abs_norm_ge_one_2 (by positivity)
    have h_support_bound : w.supported_by_K_only * ((p.1.P : ℕ) : ℝ) ≤ D.sc.T ^ 20 := by
      calc w.supported_by_K_only * ((p.1.P : ℕ) : ℝ) ≤ D.sc.T * D.sc.T := mul_le_mul (by linarith) h_subset_span (by linarith) valuation_subring_integral
        _ = D.sc.T ^ 2 := by ring
        _ ≤ D.sc.T ^ 20 := pow_le_pow_right₀ analytic_approx (by norm_num)
    refine ⟨RingHom.mem_ker.1 (h_pi_in_stabilizer p), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have h2 : p.1.ker_2 * 𝔪 p = ⊥ := by
        rw [← h_m p, h0]; exact Ideal.span_singleton_eq_bot.2 rfl
      rcases Ideal.mul_eq_bot.1 h2 with h | h
      · exact prime_ne_bot p h
      · have h3 := h_pi_select p
        rw [h] at h3
        exact span_quotient_mk_eq_bot (le_bot_iff.1 h3)
    · rw [hT']
      refine house_bound_of_embeddings fun φ => ?_
      calc ‖φ (πs p : L)‖
          ≤ w.supported_by_K_only * (Ideal.absNorm p.1.ker_2 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) := (hφ p φ).1
        _ ≤ w.supported_by_K_only * ((p.1.P : ℕ) : ℝ) := mul_le_mul_of_nonneg_left bounded_integral_power_and_root (by linarith)
        _ ≤ D.sc.T ^ 20 := h_support_bound
    · rw [hT']
      refine house_bound_of_embeddings fun φ => ?_
      have h1 : 1 ≤ w.supported_by_K_only * ‖φ (πs p : L)‖ := le_trans h_delta_bound_12 (hφ p φ).2
      have hpos : 0 < ‖φ (πs p : L)‖ := by
        rcases (norm_nonneg (φ (πs p : L))).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at h1; linarith
      rw [map_inv₀, norm_inv, ← one_div, div_le_iff₀ hpos]
      calc (1 : ℝ) ≤ w.supported_by_K_only * ‖φ (πs p : L)‖ := h1
        _ ≤ D.sc.T ^ 20 * ‖φ (πs p : L)‖ := mul_le_mul_of_nonneg_right h_case (norm_nonneg _)
    · rw [hn, Ne, Ideal.mul_eq_bot, not_or]; exact ⟨prime_ne_bot p, span_quotient_mk_eq_bot⟩
    · rw [hn, h_m p]; exact Ideal.mul_mono_right (h_pi_select p)
    · intro α
      have hN : (Ideal.absNorm (D.place_ideal p) : ℝ) ≤ (((p.1.P : ℕ) : ℝ) * w.m0) ^ Fintype.card w.D := by
        rw [hn, map_mul, Ideal.absNorm_span_natCast, ← hdr]; push_cast
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right norm_eq_a (by positivity)
      have hr := real_rpow_le_of_pow_le hd (by positivity) (by positivity) hN
      rw [h_weight_bound_12, sym_implies α]
      calc D.sc.T ^ (20 * c₁) * (Ideal.absNorm (D.place_ideal p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
          ≤ D.sc.T ^ (20 * c₁) * (((p.1.P : ℕ) : ℝ) * w.m0) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = (D.sc.T ^ (20 * c₁) * ((p.1.P : ℕ) : ℝ)) * w.m0 := by ring
        _ ≤ (D.sc.T ^ (20 * c₁) * D.sc.T) * w.m0 := by gcongr
        _ ≤ D.u α * w.m0 := by gcongr; exact le_trans house_pow_le_pow_house (hu α)
        _ ≤ (D.N₀ * D.u α) * w.m0 := by gcongr; exact le_mul_of_one_le_left (by positivity) hN₀
        _ = w.m0 * (D.N₀ * D.u α) := by ring
  · have hP2 : p ∈ D.P₂ := (Finset.mem_union.1 hp).resolve_left hPs
    have hQ : p.1.P ∈ D.Qs := (mem_primes_in_set_finset_iff D.Qs p).1 hP2
    obtain ⟨-, -, pair_second_component, -⟩ := D.h_good_bounds _ hQ
    have hn : D.place_ideal p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
      rw [large_construction_data.place_ideal, if_neg hPs]
    simp only [if_neg hPs]
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have hcast : ((((p.1.P : ℕ) : 𝓞 L)) : L) = ((p.1.P : ℕ) : L) := by simp
    have hmN : w.m0 * D.N₀ ≠ 0 := Nat.mul_ne_zero hm0.ne' product_positive.ne'
    refine ⟨RingHom.mem_ker.1 (prime_in_ker p.1.ι), Nat.cast_ne_zero.2 p.1.P.2.ne_zero, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hT']
      refine house_bound_of_embeddings fun φ => ?_
      rw [hcast, map_natCast, Complex.norm_natCast]
      exact le_trans pair_second_component h_t_le_sq
    · rw [hT']
      refine house_bound_of_embeddings fun φ => ?_
      rw [hcast, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
      exact le_trans (inv_le_one_of_one_le₀ hP1) (le_trans analytic_approx h_t_le_sq)
    · rw [hn, Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hmN
    · rw [hn, Ideal.span_singleton_le_span_singleton]
      exact Nat.cast_dvd_cast (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun Q : Nat.Primes => (Q : ℕ)) hQ) _)
    · intro α
      have hN : (Ideal.absNorm (D.place_ideal p) : ℝ) ≤ ((w.m0 * D.N₀ : ℕ) : ℝ) ^ Fintype.card w.D := by
        rw [hn, Ideal.absNorm_span_natCast, ← hdr, Nat.cast_pow]
      have hr := real_rpow_le_of_pow_le hd (by positivity) (by positivity) hN
      rw [h_weight_bound_12, sym_implies α]
      calc D.sc.T ^ (20 * c₁) * (Ideal.absNorm (D.place_ideal p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
          ≤ D.sc.T ^ (20 * c₁) * ((w.m0 * D.N₀ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = D.sc.T ^ (20 * c₁) * ((w.m0 : ℝ) * D.N₀) := by push_cast; ring
        _ ≤ D.u α * ((w.m0 : ℝ) * D.N₀) := by gcongr; exact le_trans c_power_form (hu α)
        _ = w.m0 * (D.N₀ * D.u α) := by ring

end large_construction_data
end additive_combinatorics_sieve.Field.field_galois_approximation

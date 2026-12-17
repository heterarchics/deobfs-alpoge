module
public import Proofs.degree_split_embedding
public import Proofs.field_data_coefficient_formulas
public import Proofs.sieve_moment_construction

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds.degree_cardinality_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.approximation_embedding_construction spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only}
  {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {p₀ : place_type_measure_minkowski_constructions L} {approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)}

namespace product_log_bounds

variable (G) in
theorem product_SuB0w_positive : 0 < G.S * G.u * G.B₀ * G.field_R_bound :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.prime_bound_positive)
    (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem log_product_nonneg_product_log_bounds : 0 ≤ Real.log ((G.S * G.u * G.B₀ * G.field_R_bound : ℕ) : ℝ) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (product_SuB0w_positive G))

variable (w) in
theorem card_D_at_least_one : (1 : ℝ) ≤ Fintype.card w.D :=
  Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr (w.basis_poly_term 1).index_nonempty)

theorem log_inequality_pq (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) {t : ℝ}
    (ht : t ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    t * Real.log ((G.S * G.u * G.B₀ * G.field_R_bound : ℕ) : ℝ) ≤ sc.T :=
  (mul_le_mul_of_nonneg_right ht (log_product_nonneg_product_log_bounds G)).trans hF.size_le

theorem pow_bound_exp (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) {m : ℕ}
    (hm : (m : ℝ) ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    (((G.S * G.u * G.B₀ * G.field_R_bound) ^ m : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have hP : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.field_R_bound : ℕ) : ℝ) := by exact_mod_cast product_SuB0w_positive G
  rw [Nat.cast_pow, ← Real.exp_log hP, ← Real.exp_nat_mul, Real.exp_le_exp]
  exact log_inequality_pq hF hm

theorem log_q_card_bound (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) {x : ℕ} (hx : 0 < x)
    (hxP : x ≤ G.S * G.u * G.B₀ * G.field_R_bound) : (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T :=
  calc (Fintype.card w.D : ℝ) * Real.log x
      ≤ (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.field_R_bound : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxP))
          (Nat.cast_nonneg _)
    _ ≤ sc.T := log_inequality_pq hF (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by linarith [(G.n.cast_nonneg : (0 : ℝ) ≤ G.n)]))

theorem log_one_plus_h_le_T (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) {h : ℝ} (h0 : 0 ≤ h)
    (hh : 1 + h ≤ ((G.S * G.u * G.B₀ * G.field_R_bound : ℕ) : ℝ)) : Real.log (1 + h) ≤ sc.T :=
  calc Real.log (1 + h) ≤ Real.log ((G.S * G.u * G.B₀ * G.field_R_bound : ℕ) : ℝ) := Real.log_le_log (by linarith) hh
    _ = 1 * Real.log ((G.S * G.u * G.B₀ * G.field_R_bound : ℕ) : ℝ) := (one_mul _).symm
    _ ≤ sc.T := log_inequality_pq hF (by
        nlinarith [card_D_at_least_one w, mul_nonneg (G.n.cast_nonneg : (0 : ℝ) ≤ G.n)
          (zero_le_one.trans (card_D_at_least_one w))])

variable (G) in
theorem field_R_bound_le_B0 : G.field_R_bound ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ w.supported_by_K_only ^ 4 * G.field_val := one_le_mul_of_one_le_of_one_le (one_le_pow₀ G.law.one_le) G.h_valuation_bound_20
  have h3 : (G.field_R_bound : ℝ) ≤ w.supported_by_K_only ^ 4 * G.field_val * (G.field_R_bound : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  exact_mod_cast h3.trans G.h_bound_ineq_4

variable (G) in
theorem B0_le_product_log_bounds (a : ℕ) : G.B₀ ≤ G.modulus_exponent_shifted a :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem B0_le_M (m : ℕ) : G.B₀ ≤ G.M m :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem le_product_product_log_bounds_2 (a : ℕ) : G.modulus_exponent_shifted a ≤ G.S * G.u * G.B₀ * G.field_R_bound := by
  have hq := G.q₀.2.pos
  have h2 : 2 * G.e * (G.n - a - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
  calc G.modulus_exponent_shifted a ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n + G.e) * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    _ = G.S * G.u * G.B₀ := by rw [pow_add]
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem bound_M_by_product (m : ℕ) : G.M m ≤ G.S * G.u * G.B₀ * G.field_R_bound := by
  have hq := G.q₀.2.pos
  calc G.M m ≤ G.S * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    _ ≤ G.S * G.u * G.B₀ :=
        Nat.mul_le_mul_right _ (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ hq))
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem le_product_product_log_bounds_3 : G.field_R_bound ≤ G.S * G.u * G.B₀ * G.field_R_bound :=
  le_mul_of_one_le_left (Nat.zero_le _)
    (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.prime_bound_positive)

variable (G) in
theorem u_le_s : G.u ≤ G.s := Nat.pow_le_pow_right G.q₀.2.pos (by omega)

variable (G) in
theorem one_plus_s_le_product (hn : 0 < G.n) : 1 + G.s ≤ G.S * G.u * G.B₀ * G.field_R_bound := by
  have hq := G.q₀.2.pos
  have hsS : G.s ≤ G.S := Nat.pow_le_pow_right hq (Nat.le_mul_of_pos_right _ hn)
  have hu2 : 2 ≤ G.u :=
    calc 2 ≤ (G.q₀ : ℕ) := G.q₀.2.two_le
      _ = (G.q₀ : ℕ) ^ 1 := (pow_one _).symm
      _ ≤ G.u := Nat.pow_le_pow_right hq G.e_at_least_one
  have hs1 : 1 ≤ G.s := Nat.one_le_pow _ _ hq
  have hm := Nat.mul_le_mul hsS hu2
  calc 1 + G.s ≤ G.S * G.u := by linarith
    _ ≤ G.S * G.u * G.B₀ := le_mul_of_one_le_right (Nat.zero_le _) G.prime_bound_positive
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem le_u_real : G.field_val ≤ (G.u : ℝ) :=
  (le_mul_of_one_le_left (zero_le_one.trans G.h_valuation_bound_20) (one_le_pow₀ G.law.one_le)).trans G.le_u

omit [IsGalois ℚ L] in
theorem house_zero_is_zero_product_log_bounds : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem t_nonneg (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) : 0 ≤ sc.T :=
  le_trans (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hF.card_le

end product_log_bounds

open product_log_bounds in
theorem bound_by_T_pow_degree_cardinality_bounds_2 (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (index_to_degree G k γ : ℝ) := by
  refine hF.cubic_bound_inequality_3.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (field_R_bound_le_B0 G).trans (B0_le_product_log_bounds G a)
  · exact (field_R_bound_le_B0 G).trans (B0_le_M G _)

open product_log_bounds in
theorem bound_by_T_pow_degree_cardinality_bounds_3 (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) {k : ℕ} (hk : k < G.n)
    (γ : Fin k ⊕ Fin (G.n - k)) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (index_to_degree_ext G k γ : ℝ) := by
  refine hF.cubic_bound_inequality_3.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (field_R_bound_le_B0 G).trans (B0_le_product_log_bounds G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show index_to_degree_ext G k (.inr j) = G.modulus_exponent_shifted (k + 1 + j) from if_pos h]
      exact (field_R_bound_le_B0 G).trans (B0_le_product_log_bounds G _)
    · rw [show index_to_degree_ext G k (.inr j) = G.field_R_bound from if_neg h]

open product_log_bounds in
theorem card_D_log_le_T_degree_cardinality_bounds_2 (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (Fintype.card w.D : ℝ) * Real.log (index_to_degree G k γ) ≤ sc.T := by
  rcases γ with a | j
  · exact log_q_card_bound hF (NeZero.pos _) (le_product_product_log_bounds_2 G a)
  · exact log_q_card_bound hF (NeZero.pos _) (bound_M_by_product G _)

open product_log_bounds in
theorem card_D_log_le_T_degree_cardinality_bounds_3 (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) {k : ℕ} (hk : k < G.n)
    (γ : Fin k ⊕ Fin (G.n - k)) : (Fintype.card w.D : ℝ) * Real.log (index_to_degree_ext G k γ) ≤ sc.T := by
  rcases γ with a | j
  · exact log_q_card_bound hF (NeZero.pos _) (le_product_product_log_bounds_2 G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show index_to_degree_ext G k (.inr j) = G.modulus_exponent_shifted (k + 1 + j) from if_pos h]
      exact log_q_card_bound hF (NeZero.pos _) (le_product_product_log_bounds_2 G _)
    · rw [show index_to_degree_ext G k (.inr j) = G.field_R_bound from if_neg h]
      exact log_q_card_bound hF (NeZero.pos _) (le_product_product_log_bounds_3 G)

open product_log_bounds in
theorem card_D_log_G_le_T (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) (k : ℕ) :
    (Fintype.card w.D : ℝ) * Real.log (G.modulus_exponent_shifted k) ≤ sc.T :=
  log_q_card_bound hF (NeZero.pos _) (le_product_product_log_bounds_2 G k)

open product_log_bounds in
theorem card_le_exp_T_degree_cardinality_bounds_2 (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) (k : ℕ) :
    (Fintype.card (low_part_type G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (filter_cardinality_bound G k)).trans (pow_bound_exp hF (by
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]))

open product_log_bounds in
theorem card_le_exp_T_degree_cardinality_bounds_3 (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) (k : ℕ) :
    (Fintype.card (high_part_type G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (non_divisible_elements_bound G k)).trans (pow_bound_exp hF (by
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]))

open product_log_bounds in
theorem inr_times_T_pow_le_degree_cardinality_bounds_2 (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (index_to_degree G k (.inr j) : ℝ) * sc.T ^ c ≤ G.modulus_exponent_shifted k := by
  have hN : G.modulus_exponent_shifted k = G.M (k + 1 + j) * G.u := by
    show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀ =
      (G.q₀ : ℕ) ^ (2 * G.e * (G.n - (k + 1 + j))) * G.B₀ * (G.q₀ : ℕ) ^ G.e
    rw [hj, add_zero, Nat.sub_sub, pow_add]
    ring
  calc (index_to_degree G k (.inr j) : ℝ) * sc.T ^ c ≤ (G.M (k + 1 + j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.tendsto_bound (Nat.cast_nonneg _)
    _ = G.modulus_exponent_shifted k := by rw [hN]; exact (Nat.cast_mul _ _).symm

open product_log_bounds in
theorem inr_times_T_pow_le_degree_cardinality_bounds_3 (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (index_to_degree_ext G k (.inr j) : ℝ) * sc.T ^ c ≤ G.modulus_exponent_shifted k := by
  have hq := G.q₀.2.pos
  have key : index_to_degree_ext G k (.inr j) * G.u ≤ G.modulus_exponent_shifted k := by
    by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show index_to_degree_ext G k (.inr j) = G.modulus_exponent_shifted (k + 1 + j) from if_pos h]
      rw [hj, add_zero] at h ⊢
      have hm : G.n - k - 1 = (G.n - (k + 1) - 1) + 1 := by omega
      show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k + 1) - 1)) * G.B₀ * (G.q₀ : ℕ) ^ G.e ≤
        (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
      rw [mul_right_comm, ← pow_add, hm, mul_add_one]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    · rw [show index_to_degree_ext G k (.inr j) = G.field_R_bound from if_neg h]
      have h0 : G.n - k - 1 = 0 := by omega
      calc G.field_R_bound * G.u ≤ G.B₀ * G.u := Nat.mul_le_mul (field_R_bound_le_B0 G) le_rfl
        _ = G.modulus_exponent_shifted k := by
          show G.B₀ * (G.q₀ : ℕ) ^ G.e = (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
          rw [h0, mul_zero, add_zero, mul_comm]
  calc (index_to_degree_ext G k (.inr j) : ℝ) * sc.T ^ c ≤ (index_to_degree_ext G k (.inr j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.tendsto_bound (Nat.cast_nonneg _)
    _ ≤ G.modulus_exponent_shifted k := by exact_mod_cast key

theorem card_div_u_le_tau_div_four (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) :
    (Fintype.card w.D : ℝ) / G.u ≤ sc.τ / 4 := by
  have h := hF.cubic_bound_inequality_2
  have hx : 0 ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
  rw [mul_div_assoc] at h
  have hn : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  nlinarith [mul_nonneg hn hx]

theorem inv_u_le_tau_div_four (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) : 1 / (G.u : ℝ) ≤ sc.τ / 4 :=
  calc 1 / (G.u : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u :=
        div_le_div_of_nonneg_right (product_log_bounds.card_D_at_least_one w) (Nat.cast_nonneg _)
    _ ≤ sc.τ / 4 := card_div_u_le_tau_div_four hF

open product_log_bounds in
theorem log_house_le_T (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) {k : ℕ} (hk : k < G.n) :
    Real.log (1 + NumberField.house (((G.s : ℕ) : 𝓞 L) : L)) ≤ sc.T := by
  have hh : NumberField.house (((G.s : ℕ) : 𝓞 L) : L) = (G.s : ℝ) := by
    have h := NumberField.house_intCast (K := L) (G.s : ℤ)
    rw [Int.cast_natCast, Nat.abs_cast, Int.cast_natCast] at h
    have e : (((G.s : ℕ) : 𝓞 L) : L) = ((G.s : ℕ) : L) := by first | norm_cast | simp | rfl
    rw [e, h]
  rw [hh]
  exact log_one_plus_h_le_T hF (Nat.cast_nonneg _) (by exact_mod_cast one_plus_s_le_product G (by omega))

open product_log_bounds in
theorem log_one_plus_house_pi_le_T (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) {k : ℕ} (hk : k < G.n) {c₀ : ℤ}
    (hc : c₀ = 0 ∨ c₀ = 1) :
    Real.log (1 + NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)) ≤
      sc.T := by
  have hc1 : ((|c₀| : ℤ) : ℝ) ≤ 1 := by rcases hc with rfl | rfl <;> simp
  have hH : NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) ≤ G.field_val := by
    split_ifs
    · exact G.house_bound_by_infinite_places_place_valuation_product_bounds k
    · have e1 : (((G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) = ((G.π k : 𝓞 L) : L) * ((c₀ : ℤ) : L) := by push_cast; rfl
      rw [e1]
      calc _ ≤ NumberField.house ((G.π k : 𝓞 L) : L) * NumberField.house ((c₀ : ℤ) : L) :=
            NumberField.house_mul_le _ _
        _ ≤ G.field_val * 1 := by
          rw [NumberField.house_intCast]
          exact mul_le_mul (G.house_bound_by_infinite_places_place_valuation_product_bounds k) hc1 (by positivity) (zero_le_one.trans G.h_valuation_bound_20)
        _ = G.field_val := mul_one _
  have h0 := NumberField.house_nonneg (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)
  refine log_one_plus_h_le_T hF h0 ?_
  have hs : (1 : ℝ) + G.s ≤ ((G.S * G.u * G.B₀ * G.field_R_bound : ℕ) : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr (one_plus_s_le_product G (by omega))
  have hus : (G.u : ℝ) ≤ G.s := Nat.cast_le.mpr (u_le_s G)
  linarith [le_u_real G]

theorem house_bound_by_log (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) :
    Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
  rw [show (((0 : 𝓞 L)) : L) = 0 from map_zero _, product_log_bounds.house_zero_is_zero_product_log_bounds, add_zero, Real.log_one]
  exact product_log_bounds.t_nonneg hF

end spectral_character_approximation.lattice_approximation_and_height_bounds.degree_cardinality_bounds

import Proofs.schanuel_height_determinant
import Proofs.weighted_log_sum_heights
import Proofs.height_one_valuation_log_2
import Proofs.valuation_ramification_transfer
import Proofs.indexed_family_valuation_defs

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
open NumberField IsDedekindDomain witt_vector_height_assembly.hensel_lift_transcendence
  witt_vector_height_assembly.valuation_transfer_main

namespace padic_valuation_bounds

open weighted_log_sum_valuation

theorem valuation_prime_uniqueness {F : Type} [Field F] [NumberField F] {P : number_field_height_closure.height_one_spectrum_number_field_height_closure F} {q q' : ℕ} (h
    : number_field_height_closure.prime_in_valuation_ideal P q)
    (h' : number_field_height_closure.prime_in_valuation_ideal P q') :
    q = q' := by
  by_contra kernel_nonzero
  have hc : IsCoprime (q : ℤ) (q' : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes h.1 h'.1).2 kernel_nonzero)
  obtain ⟨u, u', h_u_le_pow13⟩ := hc.map (Int.castRingHom (𝓞 F))
  have h1 : (1 : 𝓞 F) ∈ P.asIdeal := by
    rw [← h_u_le_pow13]
    exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ (by simpa using h.2))
      (P.asIdeal.mul_mem_left _ (by simpa using h'.2))
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem finite_primes_with_nonunit_image (F : Type) [Field F] [NumberField F] :
    {q : Nat.Primes | ∃ P : number_field_height_closure.height_one_spectrum_number_field_height_closure F, number_field_height_closure.prime_in_valuation_ideal P q ∧ number_field_height_closure.height_one_valuation_log P
        ((q : ℕ) : F) ≠ 1}.Finite := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ 0 := differentIdeal_ne_bot
  refine ((Ideal.finite_factors hD).biUnion fun P _ =>
    (?_ : {q : Nat.Primes | number_field_height_closure.prime_in_valuation_ideal P q}.Subsingleton).finite).subset ?_
  · exact fun q hq q' hq' => Subtype.ext (valuation_prime_uniqueness hq hq')
  · rintro q ⟨P, hP, kernel_nonzero⟩
    refine Set.mem_biUnion (x := P) ?_ hP
    change P.asIdeal ∣ differentIdeal ℤ (𝓞 F)
    rw [dvd_differentIdeal_iff]
    intro h_product_bound_4
    apply kernel_nonzero
    rw [valuation_transfer_main.valuation_ramification.valuation_of_prime_eq_ramification_index P hP.1 hP.2,
        Ideal.ramificationIdx_eq_one_of_isUnramifiedAt]
    rfl

theorem valuation_invariant_under_galois_galois_valuation_factorial_bounds {L : Type} [Field L] [NumberField L] {y : L} {w :
    number_field_height_closure.height_one_spectrum_number_field_height_closure L}
    {q : Nat.Primes}
    (hw : number_field_height_closure.prime_in_valuation_ideal w q) (hq : q ∉ valuation_transfer_main.height_one_place_valuation.primes_with_nonunit_valuation y) (g : L ≃ₐ[ℚ] L) :
        w.valuation L (g y) = 1 := by
  rw [← valuation_transfer_main.height_one_place_valuation.comap_valuation_eq]
  by_contra h
  exact hq ⟨valuation_transfer_main.height_one_place_valuation.height_one_place_comap g w, valuation_transfer_main.height_one_place_valuation.adic_abv_condition_preserved_under_galois_twist g hw,
      h⟩

theorem vandermonde_det_galois_equivariance {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ}
    (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) (g : L ≃ₐ[ℚ] L) :
    (evaluation_matrix_schanuel_height_assembly x₀ (fun a => (g : L →ₐ[ℚ] L).comp (ψ a)) u).det = g (evaluation_matrix_schanuel_height_assembly x₀ ψ u).det := by
  rw [AlgEquiv.map_det]
  rfl

theorem local_factor_formula {F : Type} [Field F] [NumberField F] (P : number_field_height_closure.height_one_spectrum_number_field_height_closure F) (q : ℕ) (x₀ :
    F) :
    local_correction_factor P q x₀ = if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
        1 then 1 - 1 / (number_field_height_closure.height_one_valuation_log P (q : F) : ℝ) else 1 := by
  unfold local_correction_factor
  split_ifs <;> rfl

theorem average_bounded_by_sup {G : Type} [Fintype G] [Nonempty G] (f : G → ℝ) {c : ℝ} (h : ∀ g, f g ≤ c) :
    (∑ g, f g) / Nat.card G ≤ c := by
  have hn : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [div_le_iff₀ hn, Nat.card_eq_fintype_card]
  calc ∑ g, f g ≤ ∑ _g : G, c := Finset.sum_le_sum fun g _ => h g
    _ = c * Fintype.card G := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem log_bound_4d4d {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h_a4_ne_zero : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

theorem padic_val_factorial_le_d_galois_valuation_factorial_bounds {q : ℕ} (hq : q.Prime) (d : ℕ) :
    padicValNat q d.factorial ≤ d := by
  have := Fact.mk hq
  have h := sub_one_mul_padicValNat_factorial (p := q) d
  have h1 : 1 ≤ q - 1 := by have := hq.two_le; omega
  calc padicValNat q d.factorial ≤ (q - 1) * padicValNat q d.factorial :=
        Nat.le_mul_of_pos_left _ h1
    _ ≤ d := by rw [h]; exact Nat.sub_le _ _

theorem weighted_sum_bound_by_J_cubed_over_2 {d s q : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) (hq : q.Prime) (h_fourth_component : q ≤ d) :
    (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) * Real.log q ≤
        7 * d ^ 4 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have h_logb_mul_log : Real.logb q (4 * d * 4 ^ d) * Real.log q = Real.log (4 * d * 4 ^ d) := by
    rw [Real.logb, div_mul_cancel₀ _ hlq.ne']
  have h_log_le_d : Real.log q ≤ d := by
    have := Real.log_le_sub_one_of_pos (by exact_mod_cast hq.pos : (0 : ℝ) < q)
    have : (q : ℝ) ≤ d := by exact_mod_cast h_fourth_component
    linarith
  have boolean_component_weight : (padicValNat q d.factorial : ℝ) ≤ d := by exact_mod_cast padic_val_factorial_le_d_galois_valuation_factorial_bounds hq d
  have hK := log_bound_4d4d hd
  have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
    nlinarith)
  have e : (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) *
      Real.log q = s * Real.log q + s * d *
          (padicValNat q d.factorial * Real.log q) + s * d * Real.log (4 * d * 4 ^ d) := by
    rw [← h_logb_mul_log]; ring
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have cons_le_sum_pairs : (0 : ℝ) ≤ padicValNat q d.factorial := Nat.cast_nonneg _
  have t1 : (s : ℝ) * Real.log q ≤ d * d := mul_le_mul hs' h_log_le_d hlq.le (by linarith)
  have t2 : (padicValNat q d.factorial : ℝ) * Real.log q ≤ d * d :=
      mul_le_mul boolean_component_weight h_log_le_d hlq.le (by linarith)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : (s : ℝ) * d ≤ d * d := mul_le_mul_of_nonneg_right hs' (by linarith)
  have symplectic_action_implies_matrix_en : (s : ℝ) * d * (padicValNat q d.factorial * Real.log q) ≤ d * d * (d * d) :=
    mul_le_mul bound_on_bind_one_pow_lie_lattice_entry_bounds t2 (mul_nonneg cons_le_sum_pairs hlq.le) (by positivity)
  have height_decrease_and_nor_bound_conclusion : (s : ℝ) * d * Real.log (4 * d * 4 ^ d) ≤ d * d * (5 * d) :=
      mul_le_mul bound_on_bind_one_pow_lie_lattice_entry_bounds hK hK0 (by positivity)
  have iterated_deriv_eq : (1 : ℝ) ≤ d * d := by nlinarith
  have modular_difference_expression_derivative : (d : ℝ) * d ≤ d ^ 4 := by
    calc (d : ℝ) * d = d * d * 1 := by ring
      _ ≤ d * d * (d * d) := mul_le_mul_of_nonneg_left iterated_deriv_eq (by positivity)
      _ = d ^ 4 := by ring
  have h_poly_expr : (d : ℝ) * d * (5 * d) ≤ 5 * d ^ 4 := by
    have : (d : ℝ) ^ 3 ≤ d ^ 4 := pow_le_pow_right₀ hd' (by norm_num)
    nlinarith
  rw [e]
  nlinarith

theorem lower_bound_G_prime_log_height_bounds_2 {d s : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) :
    s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
            (degree_factorial_bound d : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have linear_le_tower : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_log_two_nonneg_2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hK := log_bound_4d4d hd
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have a1 : (s : ℝ) * Real.log 2 ≤ d := by nlinarith
  have a2 : (s : ℝ) * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) ≤ d * (d * (5 * d) + 2) := by
    have : (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 ≤ d * (5 * d) + 2 := by
      have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
      linarith
    have hp : 0 ≤ (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 := by
      have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
        nlinarith)
      positivity
    exact mul_le_mul hs' this hp (by linarith)
  have finrank_eq_2 : s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
      (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      ((22 * d ^ 5 + d.factorial : ℕ) : ℝ) := by
    push_cast
    have p1 : (d : ℝ) ≤ d ^ 5 := by
      calc (d : ℝ) = d ^ 1 := (pow_one _).symm
        _ ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have two_pow_le_ack_three : (d : ℝ) ^ 3 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have pow_four_le_two_pow : (d : ℝ) ^ 4 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have e2 : (d : ℝ) * (d * (5 * d) + 2) = 5 * d ^ 3 + 2 * d := by ring
    have eval_rename_sum_inr_eq_aeval_map : ((d : ℝ) + 1) * (7 * d ^ 4) = 7 * d ^ 5 + 7 * d ^ 4 := by ring
    nlinarith
  refine finrank_eq_2.trans ?_
  have hN : 24 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 4 ≤ d + 3 by omega)
    simpa [Nat.factorial] using this
  have term_vblmqd : d ≤ (d + 3).factorial := (by omega : d ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have key : 22 * d ^ 5 + d.factorial ≤ (d + 3).factorial ^ 6 := by
    set N := (d + 3).factorial
    have q_bracket_bound : d ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left term_vblmqd 5
    have pm_identity : N ≤ N ^ 5 := Nat.le_self_pow (by norm_num) N
    have ev_negation_identity : 23 * N ^ 5 ≤ N ^ 6 := by
      calc 23 * N ^ 5 ≤ N * N ^ 5 := Nat.mul_le_mul_right _ (by omega)
        _ = N ^ 6 := by ring
    omega
  unfold degree_factorial_bound
  exact_mod_cast key

end padic_valuation_bounds

open padic_valuation_bounds weighted_log_sum_valuation in
theorem height_hypotheses_chain_result : padic_valuation_bounds := by
  intro h_option_equiv_eq hSM m_le_m_sq gamma_reduced_eq h_local_bound g_norm_bound hCA h_sigma h_transpose_commute h_coeff_bounded_2 F ι _ _ d s e x₀ v x V hd hx0 hx1 hli h_intro_b hsym
  have h_sequence_prop : evaluation_data_conditions d s e x₀ v x V := ⟨hd, hx0, hx1, hli, h_intro_b, hsym⟩
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have theorem_aux : s ≤ d := by
    have := hli.fintype_card_le_finrank
    simpa using this
  obtain ⟨L, _, _, _, ⟨σ⟩⟩ := h_option_equiv_eq F d hd
  obtain ⟨A, hA⟩ := hSM F L d s x₀ σ v hd hli fun b => by
    obtain ⟨γ, hγ⟩ := h_intro_b (Pi.single b 1)
    refine ⟨γ, ?_⟩
    have hu : (fun l => ∑ b', (Pi.single b (1 : ℚ) : Fin s → ℚ) b' * v b' l) = v b := by
      funext l
      simp [Pi.single_apply]
    rwa [hu] at hγ
  set M := (evaluation_matrix_schanuel_height_assembly x₀ (fun a => σ (A a)) v).det
  have omega1_relation : M ≠ 0 := hA
  set ψ : (L ≃ₐ[ℚ] L) → Fin s → (F →ₐ[ℚ] L) := fun g a => (g : L →ₐ[ℚ] L).comp (σ (A a))
  have h_det_map : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), (evaluation_matrix_schanuel_height_assembly x₀ (ψ g) (C * v)).det =
      (C.det : L) * g M := fun g C => by
    rw [m_le_m_sq F L d s x₀ (ψ g) C v]
    exact congrArg _ (vandermonde_det_galois_equivariance x₀ (fun a => σ (A a)) v g)
  have hψ : ∀ g a y, ψ g a y = g (σ (A a) y) := fun _ _ _ => rfl
  have h_vec_mul_zero_2 : ∀ g : L ≃ₐ[ℚ] L, g M ≠ 0 := fun g => (map_ne_zero g).2 omega1_relation
  have conj_det_ne_zero : ∀ g, (evaluation_matrix_schanuel_height_assembly x₀ (ψ g) v).det ≠ 0 := fun g => by
    rw [show (evaluation_matrix_schanuel_height_assembly x₀ (ψ g) v).det = g M from vandermonde_det_galois_equivariance x₀ (fun a => σ (A a)) v g]
    exact h_vec_mul_zero_2 g
  have h_exists_place_over_prime : ∀ q : Nat.Primes, ∃ w : number_field_height_closure.height_one_spectrum_number_field_height_closure L, number_field_height_closure.prime_in_valuation_ideal w q :=
      fun q => valuation_transfer_main.height_one_place_valuation.transcendental_element_gives_place q.2
  choose w hw using h_exists_place_over_prime
  obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have exists_mv_poly :=
      fun (q : Nat.Primes) (g : L ≃ₐ[ℚ] L) (a : Fin s) =>
          valuation_transfer_main.height_one_place_valuation.exists_chart_structure (ψ g a) (hw q)
  choose P hP using exists_mv_poly
  have h_sigma_exists : ∀ a, σ (A a) x₀ ≠ 0 := fun a => (map_ne_zero (σ (A a))).2 hx0
  have hσ1 : ∀ a, 1 - σ (A a) x₀ ≠ 0 := fun a => by
    rw [← map_one (σ (A a)), ← map_sub]
    exact (map_ne_zero (σ (A a))).2 (sub_ne_zero.2 hx1.symm)
  have hfin : ((⋃ a : Fin s, valuation_transfer_main.height_one_place_valuation.primes_with_nonunit_valuation (σ (A a) x₀) ∪
      valuation_transfer_main.height_one_place_valuation.primes_with_nonunit_valuation
          (1 - σ (A a) x₀)) ∪ valuation_transfer_main.height_one_place_valuation.primes_with_nonunit_valuation M ∪
      {q : Nat.Primes | ∃ Q : number_field_height_closure.height_one_spectrum_number_field_height_closure F, number_field_height_closure.prime_in_valuation_ideal Q q ∧ number_field_height_closure.height_one_valuation_log
          Q ((q : ℕ) : F) ≠ 1}).Finite :=
    ((Set.finite_iUnion
        fun a => (valuation_transfer_main.height_one_place_valuation.primes_with_nonunit_valuation_finite (h_sigma_exists a)).union
            (valuation_transfer_main.height_one_place_valuation.primes_with_nonunit_valuation_finite (hσ1 a))).union
      (valuation_transfer_main.height_one_place_valuation.primes_with_nonunit_valuation_finite omega1_relation)).union (finite_primes_with_nonunit_image F)
  obtain ⟨S, h_s_def_3⟩ : ∃ S : Finset Nat.Primes, S = (Finset.range (d + 1)).preimage
      (fun q : Nat.Primes => (q : ℕ)) (fun _ _ _ _ h => Subtype.ext h) ∪ hfin.toFinset :=
    ⟨_, rfl⟩
  have hoff : ∀ q ∉ S, d < (q : ℕ) ∧ (∀ a, q ∉ valuation_transfer_main.height_one_place_valuation.primes_with_nonunit_valuation (σ (A a) x₀) ∧
      q ∉ valuation_transfer_main.height_one_place_valuation.primes_with_nonunit_valuation (1 - σ (A a) x₀)) ∧ q ∉
          valuation_transfer_main.height_one_place_valuation.primes_with_nonunit_valuation M ∧ ∀ Q : number_field_height_closure.height_one_spectrum_number_field_height_closure F,
              number_field_height_closure.prime_in_valuation_ideal Q q →
          number_field_height_closure.height_one_valuation_log Q ((q : ℕ) : F) = 1 := by
    intro q hq
    have h1 : q ∉ (Finset.range (d + 1)).preimage (fun q : Nat.Primes => (q : ℕ))
        (fun _ _ _ _ h => Subtype.ext h) := fun h => hq (h_s_def_3 ▸ Finset.mem_union_left _ h)
    have h2 : q ∉ hfin.toFinset := fun h => hq (h_s_def_3 ▸ Finset.mem_union_right _ h)
    replace h1 : ¬ (q : ℕ) < d + 1 := fun h => h1 (Finset.mem_preimage.2 (Finset.mem_range.2 h))
    rw [Set.Finite.mem_toFinset] at h2
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and,
        not_not] at h2
    exact ⟨by omega, h2.1.1, h2.1.2, h2.2⟩
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have valuation_axioms := fun q : Nat.Primes => witt_vector_height_assembly.l_function_analytic.valuation_axioms_hold_valuation_axioms L (w q) q (hw q)
  have hunit : ∀ q ∉ S, ∀ (g : L ≃ₐ[ℚ] L) a, (w q).valuation L (g (σ (A a) x₀)) = 1 ∧
      (w q).valuation L (1 - g (σ (A a) x₀)) = 1 := by
    intro q hq g a
    refine ⟨valuation_invariant_under_galois_galois_valuation_factorial_bounds (hw q) ((hoff q hq).2.1 a).1 g, ?_⟩
    rw [show 1 - g (σ (A a) x₀) = g (1 - σ (A a) x₀) by simp]
    exact valuation_invariant_under_galois_galois_valuation_factorial_bounds (hw q) ((hoff q hq).2.1 a).2 g
  let construct_lattice_data : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => ∑ a, number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio (w q) q) (g (σ (A a) x₀))
  let ev_join_meet_defect : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => if d < (q : ℕ) then ∑ a, local_correction_factor (P q g a) q x₀ else
    s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d)))
  let deg_lex_monomial_order : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q g => number_field_height_closure.valuation_ratio (w q) q (g M)
  let sup_of_set_or_bot : (L ≃ₐ[ℚ] L) → ℝ :=
      fun g => ∑ a, number_field_height_closure.truncated_valuation_sum (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))
  let sigma_fst_is_nat_fn : (L ≃ₐ[ℚ] L) → ℝ := fun g => -Real.log ‖τ (g M)‖
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log
      s.factorial :=
    ⟨_, rfl⟩
  have hloc : ∀ (q : Nat.Primes) g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 →
      (∀ a, padic_valuation_condition q x ((C * V) a)) → construct_lattice_data q g - ev_join_meet_defect q g - deg_lex_monomial_order q g ≤ padicValRat q C.det := by
    intro q g C hC h_det_bound
    have hb : construct_lattice_data q g - ev_join_meet_defect q g ≤ number_field_height_closure.valuation_ratio (w q) q (evaluation_matrix_schanuel_height_assembly x₀ (ψ g) (C *
        v)).det := by
      by_cases hq : d < (q : ℕ)
      · have := gamma_reduced_eq F L ι d s e x₀ v x V (ψ g) (P q g) (w q) q C h_sequence_prop (hw q) hq (hP q g)
            (conj_det_ne_zero g) hC h_det_bound
        simp only [ev_join_meet_defect, ite_eq_left hq, construct_lattice_data, ← Finset.sum_sub_distrib]
        exact this
      · have := h_local_bound F L ι d s e x₀ v x V (ψ g) (w q) q C h_sequence_prop (hw q) (conj_det_ne_zero g) hC h_det_bound
        simp only [ev_join_meet_defect, ite_eq_right hq, construct_lattice_data]
        exact this
    have hC' : ((C.det : ℚ) : L) ≠ 0 := by exact_mod_cast hC
    rw [h_det_map, (valuation_axioms q).2.1 _ _ hC' (h_vec_mul_zero_2 g), (valuation_axioms q).1 _ hC] at hb
    simp only [deg_lex_monomial_order]
    linarith
  have hinf : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 → (∀ a l, |(C * V) a l / x l| ≤ 1) →
      sup_of_set_or_bot g - K - sigma_fst_is_nat_fn g ≤ -Real.log |(C.det : ℝ)| := by
    intro g C hC aeval_homogeneous_scaling_span_integrality_transcendence
    have := g_norm_bound F L ι d s e x₀ v x V (ψ g) τ C h_sequence_prop (conj_det_ne_zero g) hC aeval_homogeneous_scaling_span_integrality_transcendence
    have h1 : |((C.det : ℚ) : ℝ)| ≠ 0 := abs_ne_zero.2 (by exact_mod_cast hC)
    have h2 : ‖τ (g M)‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero τ).2 (h_vec_mul_zero_2 g))
    rw [h_det_map, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast, Real.log_mul h1 h2,
        ← hK] at this
    simp only [hψ] at this
    simp only [sup_of_set_or_bot, sigma_fst_is_nat_fn]
    linarith
  let o : Nat.Primes → ℝ := fun q =>
    if q ∈ S then (∑ g, (construct_lattice_data q g - ev_join_meet_defect q g - deg_lex_monomial_order q g)) / Nat.card (L ≃ₐ[ℚ] L) else 0
  let o' : ℝ := (∑ g, (sup_of_set_or_bot g - K - sigma_fst_is_nat_fn g)) / Nat.card (L ≃ₐ[ℚ] L)
  refine ⟨S, o, o', fun q hq => by simp [o, hq], ?_, fun C hC => ⟨fun q h_det_bound => ?_, fun aeval_homogeneous_scaling_span_integrality_transcendence => ?_⟩⟩
  rotate_left
  · by_cases q_in_set : q ∈ S
    · simp only [o, ite_eq_left q_in_set]
      exact average_bounded_by_sup _ fun g => hloc q g C hC h_det_bound
    · simp only [o, ite_eq_right q_in_set]
      have h := hloc q 1 C hC h_det_bound
      obtain ⟨h_fourth_component, -, hMq, h_diff_det_hyp⟩ := hoff q q_in_set
      have hc : construct_lattice_data q 1 = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hu := hunit q q_in_set 1 a
        have h0 := ((valuation_axioms q).2.2 _ ((map_ne_zero _).2 (h_sigma_exists a))).2.1 hu.1
        have h1 := ((valuation_axioms q).2.2 _ (by simpa using hσ1 a)).2.1 hu.2
        simp only [number_field_height_closure.truncated_valuation_sum, h0, h1, max_self, neg_zero, add_zero, sub_zero]
      have hl : ev_join_meet_defect q 1 = 0 := by
        simp only [ev_join_meet_defect, ite_eq_left h_fourth_component]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hPa := hP q 1 a
        have over_field : number_field_height_closure.prime_in_valuation_ideal (P q 1 a) q := ⟨q.2,
            (valuation_transfer_main.height_one_place_valuation.valuation_lt_one_iff_in_ideal_height_one_place_valuation _ q).1 ((hPa q).2 (by
          rw [map_natCast]
          exact (valuation_transfer_main.height_one_place_valuation.valuation_lt_one_iff_in_ideal_height_one_place_valuation _ q).2 (hw q).2))⟩
        have cons_le_sum_pairs : (P q 1 a).valuation F x₀ = 1 :=
            (valuation_transfer_main.height_one_place_valuation.valuation_eq_one_preserved_under_embedding hPa hx0).2 (hunit q q_in_set 1 a).1
        have hv1 : (P q 1 a).valuation F (x₀ - 1) = 1 := by
          refine (valuation_transfer_main.height_one_place_valuation.valuation_eq_one_preserved_under_embedding hPa (sub_ne_zero.2 hx1)).2
              ?_
          rw [map_sub, map_one, Valuation.map_sub_swap]
          exact (hunit q q_in_set 1 a).2
        rw [local_factor_formula, ite_eq_left ⟨cons_le_sum_pairs, hv1⟩, h_diff_det_hyp _ over_field]
        simp
      have hm : deg_lex_monomial_order q 1 = 0 := by
        simp only [deg_lex_monomial_order, AlgEquiv.one_apply]
        exact valuation_transfer_main.height_one_place_valuation.valuation_vanishes_outside_support (hw q) hMq
      rw [hc, hl, hm] at h
      linarith
  · exact average_bounded_by_sup _ fun g => hinf g C hC aeval_homogeneous_scaling_span_integrality_transcendence
  · have hT : ∑ q ∈ S, o q * Real.log (q : ℕ) + o' =
        valuation_transfer_main.weighted_log_sum_valuation.card_sum_le_nq_pow_100 S
            (fun q g => construct_lattice_data q g - ev_join_meet_defect q g - deg_lex_monomial_order q g) (fun g => sup_of_set_or_bot g - K - sigma_fst_is_nat_fn g) / Nat.card
            (L ≃ₐ[ℚ] L) := by
      simp only [valuation_transfer_main.weighted_log_sum_valuation.card_sum_le_nq_pow_100, o, o']
      rw [add_div, Finset.sum_div S]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq => ?_) rfl
      rw [ite_eq_left hq, div_mul_eq_mul_div, Finset.sum_mul]
    have hsplit : valuation_transfer_main.weighted_log_sum_valuation.card_sum_le_nq_pow_100 S
        (fun q g => construct_lattice_data q g - ev_join_meet_defect q g - deg_lex_monomial_order q g) (fun g => sup_of_set_or_bot g - K - sigma_fst_is_nat_fn g) =
        valuation_transfer_main.weighted_log_sum_valuation.card_sum_le_nq_pow_100 S construct_lattice_data sup_of_set_or_bot - ∑ q ∈ S, ∑ g, ev_join_meet_defect q g * Real.log (q : ℕ) -
            Nat.card (L ≃ₐ[ℚ] L) * K -
          valuation_transfer_main.weighted_log_sum_valuation.card_sum_le_nq_pow_100 S deg_lex_monomial_order sigma_fst_is_nat_fn := by
      simp only [valuation_transfer_main.weighted_log_sum_valuation.card_sum_le_nq_pow_100, sub_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card]
      ring
    have h1 : (s : ℝ) * ((diophantine_approximation_height_bounds.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) ≤
        valuation_transfer_main.weighted_log_sum_valuation.card_sum_le_nq_pow_100 S construct_lattice_data sup_of_set_or_bot := by
      have he : valuation_transfer_main.weighted_log_sum_valuation.card_sum_le_nq_pow_100 S construct_lattice_data sup_of_set_or_bot = ∑ a,
          valuation_transfer_main.weighted_log_sum_valuation.card_sum_le_nq_pow_100 S
              (fun q g => number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio (w q) q) (g (σ (A a) x₀)))
          (fun g => number_field_height_closure.truncated_valuation_sum (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        rw [← valuation_transfer_main.weighted_log_sum_valuation.finite_sum_weighted_log_sum_valuation S Finset.univ
            (fun a q g => number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio (w q) q) (g (σ (A a) x₀)))
          (fun a g => number_field_height_closure.truncated_valuation_sum (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀)))]
        congr 1
        · funext q g
          simp [construct_lattice_data, Finset.sum_apply]
        · funext g
          simp [sup_of_set_or_bot, Finset.sum_apply]
      rw [he]
      have hper : ∀ a, (diophantine_approximation_height_bounds.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) ≤
          valuation_transfer_main.weighted_log_sum_valuation.card_sum_le_nq_pow_100 S
              (fun q g => number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio (w q) q) (g (σ (A a) x₀)))
            (fun g => number_field_height_closure.truncated_valuation_sum (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        intro a
        have := hCA L F (σ (A a)) w τ x₀ S hw hx0 hx1 (fun q hq g => hunit q hq g a)
        simp only [finsum_eq_sum_of_fintype] at this
        rw [le_div_iff₀ hn] at this
        exact this
      calc (s : ℝ) * ((diophantine_approximation_height_bounds.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) =
            ∑ _a : Fin s, (diophantine_approximation_height_bounds.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ => hper a
    have h2 : ∑ q ∈ S, ∑ g, ev_join_meet_defect q g * Real.log (q : ℕ) ≤
        Nat.card (L ≃ₐ[ℚ] L) * (s * (diophantine_approximation_height_bounds.normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / d)) +
          Nat.card (L ≃ₐ[ℚ] L) * ((d + 1) * (7 * d ^ 4)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun q : Nat.Primes => d < (q : ℕ))]
      refine add_le_add ?_ ?_
      · have hr : ∀ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
            local_correction_factor (P q g a) q x₀ * Real.log (q : ℕ) ≤
              Nat.card (L ≃ₐ[ℚ] L) * (diophantine_approximation_height_bounds.normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / d) := by
          intro a
          have := h_coeff_bounded_2 h_transpose_commute L F (σ (A a)) w x₀ (fun q g => P q g a)
              (S.filter fun q : Nat.Primes => d < (q : ℕ))
            hw hx0 hx1 (fun q g y => hP q g a y)
          simp only [finsum_eq_sum_of_fintype, hd] at this
          rw [div_le_iff₀ hn] at this
          simp only [local_factor_formula]
          linarith
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, ev_join_meet_defect q g * Real.log (q : ℕ) =
              ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, ∑ a,
                local_correction_factor (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun g _ => by
              simp only [ev_join_meet_defect, ite_eq_left (Finset.mem_filter.1 hq).2, Finset.sum_mul]
          _ = ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ a, ∑ g,
                local_correction_factor (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
          _ = ∑ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
                local_correction_factor (P q g a) q x₀ * Real.log (q : ℕ) := Finset.sum_comm
          _ ≤ ∑ _a : Fin s, Nat.card (L ≃ₐ[ℚ] L) *
              (diophantine_approximation_height_bounds.normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / d) :=
            Finset.sum_le_sum fun a _ => hr a
          _ = _ := by simp; ring
      · have hcard : (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card ≤ d + 1 := by
          have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => ¬ d < (q : ℕ))
            (t := Finset.range (d + 1)) (fun q : Nat.Primes => (q : ℕ))
            (fun q hq => by
              rw [Finset.mem_coe, Finset.mem_filter] at hq
              rw [Finset.mem_coe, Finset.mem_range]
              show (q : ℕ) < d + 1
              omega)
            (fun a _ b _ hab => Subtype.ext hab)
          simpa using this
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)), ∑ g, ev_join_meet_defect q g * Real.log (q : ℕ)
            ≤ ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)),
                (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (7 * d ^ 4) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have h_fourth_component := (Finset.mem_filter.1 hq).2
              simp only [ev_join_meet_defect, ite_eq_right h_fourth_component, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Nat.card_eq_fintype_card]
              exact mul_le_mul_of_nonneg_left (weighted_sum_bound_by_J_cubed_over_2 moller_column_decomposition theorem_aux q.2 (by omega)) hn.le
          _ = (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card *
              (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = _ := by ring
    have h3 : valuation_transfer_main.weighted_log_sum_valuation.card_sum_le_nq_pow_100 S deg_lex_monomial_order sigma_fst_is_nat_fn = 0 := by
      have := valuation_transfer_main.weighted_log_sum_valuation.valuation_product_formula_weighted_log_sum_valuation w τ id M S fun q hq g => by
        rw [id, ← valuation_transfer_main.height_one_place_valuation.adic_abv_of_composed_galois_eq_adic_abv_of_galois_action]
        exact valuation_transfer_main.height_one_place_valuation.valuation_vanishes_outside_support
            (valuation_transfer_main.height_one_place_valuation.adic_abv_condition_preserved_under_galois_twist g (hw q)) (hoff q hq).2.2.1
      rw [h_sigma L w τ M hw omega1_relation, zero_mul] at this
      exact this.symm
    have hc := mul_le_mul_of_nonneg_left (lower_bound_G_prime_log_height_bounds_2 moller_column_decomposition theorem_aux) hn.le
    rw [← hK] at hc
    rw [hT, le_div_iff₀ hn, hsplit, h3]
    nlinarith

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly

module

public import Proofs.combinatorial_transfer
import Proofs.encoding_lift_lemma
import Proofs.coloring_lift_permutation

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace sign_decomposition_obstruction
variable {H D : Type} [Fintype H] [Fintype D]

lemma port_fiber_cardinality_bound (port : D × Bool ↪ H) (b : Bool) (u : H) : #{p | select_from_pair port p b = u} ≤ card H := by
  refine (card_le_card_of_injOn (fun p : (D × Bool) × H => cond b p.2 (port p.1))
    (fun _ _ => mem_univ _) fun p hp q hq h => ?_).trans card_univ.le
  have := (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
  cases b
  exacts [Prod.ext (port.injective h) this, Prod.ext (port.injective this) h]

lemma sum_quadratic_bound_bounded_encoding_sum_decomposition {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have hs := Finset.sum_le_sum fun o (_ : o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, h2] at hs ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, Nat.zero_le (∑ o, w o)]

lemma natural_number_inequality_cF (cF pi_form_sum m K : ℕ) :
    cF * ((pi_form_sum + 11) * (m * (K + 1)) + 1) + (pi_form_sum * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((pi_form_sum + 11) * m + 1) * (K + 1) := by
  nlinarith [Nat.zero_le (cF * K)]

lemma distributive_inequality (a b c e f g B Y : ℕ) :
    a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by
  nlinarith [Nat.zero_le (a * Y)]

end sign_decomposition_obstruction
open sign_decomposition_obstruction

set_option maxHeartbeats 1600000 in
theorem merge_map {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D]
    [AddCommGroup H] [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H)
    {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : sub_approximation_closure f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : augmented_filter_structure) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ),
    Lift π π' ε v → 𝒜.valid_encoding_structure_conditional_midpoint_protocol → 𝒜.k < 𝒜.km → group_local_satisfiability 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld →
    efficient_domain_existence 𝒜 c nR N (perm_cond_apply π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.S_bound c' ≤ 𝒜.nb →
    ∃ (pm : structure_compatibility_and_submodule_decomposition G₁ G → H → Equiv.Perm X') (perm_h : structure_compatibility_and_submodule_decomposition G₁ G → Equiv.Perm H) (ker_cod_restrict : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      efficient_domain_existence (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (perm_cond_apply fun k => perm_from_product_equiv ε (pm k) (perm_h k)) (c' * (K + 1)) ker_cod_restrict ∧
      card G₁ * card G * ker_cod_restrict ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hC⟩ := existence_of_bound_constants hR (port_fiber_cardinality_bound port)
  choose zeta_norm_bounds be hr hbe hsq intertwining_structured_decomposition_partition_3 using hC
  obtain ⟨pi_form_sum, h_ce_upper, hE⟩ := inductive_step_main_bounded_encoding_sum_decomposition_3 fl β ld (c + (card H * (c + 2) + c) +
    (card D * (2 * card H + 2) + 2 * card H + 6) +
    (card ((D × Bool) × H) * (c + 2) + c) + (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hF⟩ := finish port (Sum.elim f₁ fl) pi_form_sum
  obtain ⟨m, hm⟩ : ∃ m, m = C * (card ((D × Bool) × H) + 1) + card H := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (cF + 1) * ((pi_form_sum + 11) * m + 1) + ((2 * card H + 2) * 11 +
    card H * (2 * β * card H + 1) * (2 * C) + pi_form_sum * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * (pi_form_sum * (2 * C)))) +
    pi_form_sum + cF + 3 +
    (4 * C + card G₁ * card G * cF) + 2 * card G * card H * card G * pi_form_sum := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL h_theta_param_2 hk h_sigma_9 h_contradiction hz psi_convergent hnR hnb => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, approximation_step_frobenius_approximation_convergence, V, h1, hV, h2, h3, h4, h5⟩ := h_contradiction
  have hX' : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hT : (cF + 1) * ((pi_form_sum + 11) * m + 1) * (K + 1) ≤ t * (K + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hK1 := ((Nat.le_add_left _ _).trans (natural_number_inequality_cF cF pi_form_sum m K)).trans_lt (hT.trans_lt hz)
  let al := fun o ω (p : (D × Bool) × H) => n p.1.1 (reindex_map_def π' ε v o p) ω
  have hε : ∀ g : X → ℕ, ∑ o, ∑ f, g (ε (o, f)) = ∑ x, g x :=
    fun g => (Fintype.sum_prod_type' _).symm.trans (ε.sum_comp g)
  have gamma_bound_sub := fun k o => with_gamma_bound.iInf_mem_x fun f => h3 k (ε (o, f))
  have hsum : ∀ {Y : Type} [Fintype Y] {g : Y → ℕ}, (∀ i, g i ≤ K) → ∑ i, g i ≤ card Y * K :=
    fun h => by simpa using sum_le_card_nsmul univ _ K fun i _ => h i
  have hHK : card H * K ≤ m * (K + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ K)
  have hCK : ∀ o κ, C * (∑ p, al o κ p + 1) ≤ m * (K + 1) := fun o κ =>
    (Nat.mul_le_mul_left C (Nat.succ_le_succ (hsum (g := al o κ) fun p => h4 _ _ _))).trans
      (by rw [hm]; nlinarith)
  have hB : ∀ κ, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence κ → ∑ k, ∑ x, n k x κ ≤ B := fun κ hκ => sum_le_sqrt_bound (h5 κ hκ) psi_convergent
  have hO : ∀ κ, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence κ → ∑ o, C * (∑ p, al o κ p + 1) ≤ 2 * C * (B + card X) :=
    fun κ hκ => by
    have : ∑ o, ∑ p, al o κ p = _ := double_sum_reindexing_identity_bounded_encoding_sum_decomposition π' ε v fun k x => n k x κ
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    nlinarith [Nat.mul_le_mul_left C (hB κ hκ), Nat.mul_le_mul_left C hX']
  obtain ⟨Λ₁, _, ce, ci, hP⟩ := coloring_lift_with_port port hL gamma_bound_sub
    (fun k o ω => by linarith [hsum fun f => h4 k (ε (o, f)) ω, Nat.zero_le (pi_form_sum * (m * (K + 1)))])
    hB h2
  have ho₂ := fun o => with_gamma_bound.iInf_mem_x fun (p : (D × Bool) × H) => h3 p.1.1 (reindex_map_def π' ε v o p)
  obtain ⟨Λ₂, _, μ, mk_renaming_perm, curry_pair, h_span_ideal⟩ := encoding_lift_lemma intertwining_structured_decomposition_partition_3 ε (al := al) ho₂
    (fun o ω p => (h4 _ _ _).trans (((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hHK).trans
      (by omega))) (fun o ω => (hCK o ω).trans (by omega)) hO hP
  obtain ⟨R', inv_m2_le_inv, _, _, option_extension, V', ι, μ', M, cm, hR', hV', h_log_height_bound_8, finite_prod_swap, place_log_norm_bound, square_le_pow_log, hSt⟩ :=
    hE 𝒜 X X' R Λ₂ ε approximation_step_frobenius_approximation_convergence V _ (fun o κ => zeta_norm_bounds (al o κ)) curry_pair _ ((2 * C + 1) * (B + card X)) h_theta_param_2 hk
      h_sigma_9 hV
      (fun o => ((ho₂ o).map zeta_norm_bounds).mono (by omega))
      (fun o κ => (Nat.mul_le_mul_left pi_form_sum ((hr _).trans (hCK o κ))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left _ B).trans (Nat.le_mul_of_pos_left _ (by omega)))
        (gamma_monotone_bounded_approximation_arrays (by omega))).trans hnb)
      (fun κ hκ => by
        have := sum_le_sum fun o (_ : o ∈ univ) => hr (al o κ)
        simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
        nlinarith [hO κ hκ, hX'])
      h_span_ideal
  let h_exists_function := fun o (ω : R' → F) (p : H × (G₁ ⊕ G)) =>
    p.2.elim (fun i => be (al o fun r => ω (ι r)) (p.1, i)) fun _ => M o ω
  have hb : ∀ o ω p, h_exists_function o ω p ≤ pi_form_sum * (C * (∑ q, al o (fun r => ω (ι r)) q + 1)) := by
    rintro o ω ⟨u, i | i⟩
    exacts [(hbe _ _).trans (Nat.le_mul_of_pos_left _ (by omega)),
      (place_log_norm_bound o ω).trans (Nat.mul_le_mul_left _ (hr _))]
  obtain ⟨psi1_eq_f, x_exists⟩ : ∃ x : ℝ, x = (8 * lam + 1) * card H * Ψ + 2 * C * card X +
    card G * card H * card G * (pi_form_sum * (𝒜.z * 𝒜.σ₁)) := ⟨_, rfl⟩
  obtain ⟨pm, perm_h, pm_intertwining, pm_approx_bound⟩ := hF (𝒜.next 1) X X' R' inv_m2_le_inv π' ε option_extension V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun i => ω (ι i)) (fun k b j => μ' (μ (ce k b j))) h_exists_function
    (fun v s => s.1.2.elim (fun i => μ' (mk_renaming_perm v ((s.1.1, i), s.2))) fun i => cm v ((s.1.1, i), s.2))
    ((pi_form_sum + 11) * (m * (K + 1))) _ ((1 + card (H × (G₁ ⊕ G)) * (pi_form_sum * (2 * C))) * (B + card X)) psi1_eq_f hV'
    (fun k o => (((gamma_bound_sub k o).map fun g => ∑ f, g f).comp ι).mono (by omega))
    (by
      rintro o ⟨u, i | i⟩
      exacts [(((ho₂ o).map fun g => be g (u, i)).comp ι).mono (by omega), finite_prod_swap o])
    (hSt.congr fun ω a => prop_to_field_indicator_iff (by
      simp [h_exists_function, has_exp_sq2_growth, perm_apply_cond, forall_and, and_assoc]))
    (fun k o ω =>
      (hsum fun f => h4 k (ε (o, f)) _).trans (hHK.trans (Nat.le_mul_of_pos_left _ (by omega))))
    (fun o ω p =>
      (hb o ω p).trans ((Nat.mul_le_mul_left _ (hCK _ _)).trans
        (Nat.mul_le_mul_right _ (by omega))))
    (((Nat.le_add_right _ _).trans ((natural_number_inequality_cF cF pi_form_sum m K).trans hT)).trans_lt hz)
    (fun ω hω => by
      have hκ := h_log_height_bound_8 ω hω
      have h := sum_le_sum fun o (_ : o ∈ univ) => sum_le_card_nsmul univ _ _ fun p _ => hb o ω p
      simp only [smul_eq_mul, card_univ] at h
      rw [← mul_sum, ← mul_sum] at h
      nlinarith [hB _ hκ, Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * pi_form_sum) (hO _ hκ),
        sum_congr rfl fun k (_ : k ∈ univ) => hε fun x => n k x fun i => ω (ι i)])
    (fun ω hω => by
      have hκ := h_log_height_bound_8 ω hω
      set κ : R → F := fun i => ω (ι i)
      have hA : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) κ) ^ 2 ≤ card H * ∑ k, ∑ x, n k x κ ^ 2 := by
        rw [mul_sum]; gcongr with k
        rw [← hε fun x => n k x κ ^ 2, mul_sum]; gcongr with o
        exact sq_sum_le_card_mul_sum_sq.trans_eq (by simp)
      simp only [h_exists_function, sum_const, card_univ, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
      refine (Nat.cast_le.2 (add_le_add hA (sum_quadratic_bound_bounded_encoding_sum_decomposition (fun o => hsq _)
        (double_sum_reindexing_identity_bounded_encoding_sum_decomposition π' ε v fun k x => n k x κ ^ 2) (square_le_pow_log ω hω)))).trans ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (h5 _ hκ)
          (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H),
        mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hX') (by positivity : (0 : ℝ) ≤ 2 * C)])
  have h_min_spec : (card G₁ * card G : ℝ) ≠ 0 := by positivity
  refine ⟨pm, perm_h, _, pm_intertwining, pm_approx_bound.mono (by omega) ?_ ?_ ?_ le_rfl, ?_⟩
  · nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (by omega : 3 ≤ t)]
  · nlinarith [(distributive_inequality (2 * card H + 2) (card H * (2 * β * card H + 1)) (2 * C) pi_form_sum (2 * C + 1)
      (1 + card (H × (G₁ ⊕ G)) * (pi_form_sum * (2 * C))) B (card X)).trans
      (Nat.mul_le_mul (by omega : _ ≤ t) (Nat.le_add_right _ 𝒜.σ₁))]
  · exact (Nat.le_add_right _ _).trans ((natural_number_inequality_cF cF pi_form_sum m K).trans hT)
  · have h_iterate_bound_10 : (4 * C + card G₁ * card G * cF : ℝ) ≤ t := by exact_mod_cast (by omega)
    have h_two_g_le_iter : (2 * card G * card H * card G * pi_form_sum : ℝ) ≤ t := by exact_mod_cast (by omega)
    nlinarith [mul_div_cancel₀ psi1_eq_f h_min_spec, mul_le_mul_of_nonneg_right h_iterate_bound_10 (Nat.cast_nonneg (card X)),
      mul_le_mul_of_nonneg_right h_two_g_le_iter (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)]
end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays

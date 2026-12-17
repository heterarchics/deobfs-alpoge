module

public import Proofs.combinatorial_protocol_bound
import Proofs.bounded_encoding_existence
import Proofs.conditional_perm_lift

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace sign_decomposition_obstruction
variable {H D : Type} [Fintype H] [Fintype D]

lemma fiber_card_bound (port : D × Bool ↪ H) (b : Bool) (u : H) : #{p | conditional_port_select port p b = u} ≤ card H := by
  cases b
  · exact card_le_card_of_injOn (t := univ) (fun p => port p.1) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective h) (by simp [conditional_port_select] at hp hq; grind)
  · exact card_le_card_of_injOn (t := univ) (fun p => p.2) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective (by simp [conditional_port_select] at hp hq; grind)) h

lemma sum_inequality {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have k := sum_le_sum fun o (_ : o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, h2, sum_const, card_univ, smul_eq_mul] at k ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, Nat.zero_le (∑ o, w o)]

lemma nat_arith_inequality_2 (cF pi_form_sum m K : ℕ) : cF * ((pi_form_sum + 11) * (m * (K + 1)) + 1) + (pi_form_sum * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((pi_form_sum + 11) * m + 1) * (K + 1) := by nlinarith [Nat.zero_le (cF * K)]

lemma nat_arith_inequality (a b c e f g B Y : ℕ) : a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by nlinarith [Nat.zero_le (a * Y)]

end sign_decomposition_obstruction
open sign_decomposition_obstruction

theorem merge_map {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D] [AddCommGroup H]
    [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H) {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : height_function_structure_valuation_module_main_theorems f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : augmented_filter_structure) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ), Lift π π' ε v →
    𝒜.valid_encoding_structure_conditional_midpoint_protocol → 𝒜.k < 𝒜.km → group_local_satisfiability 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → efficient_domain_existence 𝒜 c nR N (perm_cond_apply π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c' ≤ 𝒜.nb →
    ∃ (pm : structure_compatibility_and_submodule_decomposition G₁ G → H → Equiv.Perm X') (perm_h : structure_compatibility_and_submodule_decomposition G₁ G → Equiv.Perm H) (ker_cod_restrict : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      efficient_domain_existence (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (perm_cond_apply fun k => perm_congr_left_right ε (pm k) (perm_h k)) (c' * (K + 1)) ker_cod_restrict ∧
      card G₁ * card G * ker_cod_restrict ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hp⟩ := existence_of_encoding_with_bounds hR (fiber_card_bound port)
  choose scaled_reduction be hr hb hE hP using hp
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card H * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = card ((D × Bool) × H) * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨pi_form_sum, h_ce_upper, hep⟩ := inductive_step_main_bounded_encoding_sum_decomposition_2 fl β ld (c + c₁ + (card D * (2 * card H + 2) + 2 * card H + 6) + c₂ +
    (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hfin⟩ := finish port (Sum.elim f₁ fl) pi_form_sum
  obtain ⟨m, hm⟩ : ∃ m, m = C * (card ((D × Bool) × H) + 1) + card H := ⟨_, rfl⟩
  obtain ⟨z_j_not_in_T, norm_eq_self⟩ : ∃ z_j_not_in_T, z_j_not_in_T = (2 * card H + 2) * 11 + card H * (2 * β * card H + 1) * (2 * C) + pi_form_sum * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * pi_form_sum * (2 * C)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (cF + 1) * ((pi_form_sum + 11) * m + 1) + z_j_not_in_T + pi_form_sum + cF + 3 + (4 * C + card G₁ * card G * cF) +
    2 * (card G * card H * card G * pi_form_sum) := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL ok hk hH ⟨R, Λ, _, _, cl, n, approximation_step_frobenius_approximation_convergence, V, h1, hV, h2, h3, h4, h5⟩
    hz hB hnR hnb => ?_⟩
  have height_eq_one_when_in_ring : 0 < t := by omega
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = m * (K + 1) := ⟨_, rfl⟩
  have hK : cF * ((pi_form_sum + 11) * K₁ + 1) + (pi_form_sum * K₁ + 11 * K₁) ≤ t * (K + 1) :=
    le_trans (hK₁ ▸ nat_arith_inequality_2 ..) (Nat.mul_le_mul_right _ (by omega : (cF + 1) * ((pi_form_sum + 11) * m + 1) ≤ t))
  have hX : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hW : ∀ ω, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence ω → ∑ k, ∑ x, n k x ω ≤ B := fun ω hω => mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding (h5 ω hω) hB
  have exponential_size_bound : ∀ k o ω, ∑ f, n k (ε (o, f)) ω ≤ K₁ := fun k o ω =>
    (sum_le_card_nsmul _ _ K fun _ _ => h4 ..).trans (hK₁ ▸ Nat.mul_le_mul (by simp; omega) (by omega))
  let al : X' → (R → F) → (D × Bool) × H → ℕ := fun o ω p => n p.1.1 (lifted_action_composition π' ε v o p) ω
  have product_le_exponential : ∀ o ω, C * (∑ p, al o ω p + 1) ≤ K₁ := fun o ω => by
    have := Nat.succ_le_succ (sum_le_card_nsmul univ (al o ω) K fun p _ => h4 ..)
    refine (Nat.mul_le_mul_left _ (this.trans (nat_mul_succ_bound (Nat.lt_add_one _)))).trans ?_
    rw [← mul_assoc, hK₁]
    exact Nat.mul_le_mul_right _ (by rw [card_univ]; omega)
  have card_le_two_pow_threshold : ∀ ω, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence ω → ∑ o, C * (∑ p, al o ω p + 1) ≤ 2 * C * (B + card X) := fun ω hω => by
    have := hW ω hω
    rw [← mul_sum, sum_add_distrib, mul_comm 2, mul_assoc, double_sum_partition_identity π' ε v fun k x => n k x ω]
    exact Nat.mul_le_mul_left _ (by simp; omega)
  have one_le_I1 : ∀ k o, with_gamma_bound 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω := fun k o => hc₁ ▸ with_gamma_bound.Sub_prod fun f => h3 k _
  have three_le_two_pow_I1 : ∀ o, with_gamma_bound 𝒜.Γ c₂ (al o) := fun o => hc₂ ▸ with_gamma_bound.Sub_prod fun p : (D × Bool) × H => h3 p.1.1 _
  obtain ⟨Λ₁, _, ce, ci, s1⟩ := lifted_equality_extension port hL one_le_I1 (fun k o ω => by have := exponential_size_bound k o ω; omega) hW h2
  obtain ⟨Λ₂, _, μ₂, option_indexed_sequence, curry_pair, s2⟩ := encoding_extension_with_parameters hP ε three_le_two_pow_I1 (cl := ci)
    (fun o ω p => (h4 ..).trans ((K.le_succ.trans (Nat.le_mul_of_pos_left _ height_eq_one_when_in_ring)).trans hz.le))
    (fun o ω => by have := product_le_exponential o ω; omega) card_le_two_pow_threshold s1
  obtain ⟨R', inv_m2_le_inv, _, _, extend_indexed_option, V', ι, μ₃, M, cm, hR', hV', hG, h_gamma_bound_5, hM, hM2, main_theorem_chain_2_main_implication_chains⟩ :=
    hep 𝒜 X X' R Λ₂ ε approximation_step_frobenius_approximation_convergence V _ (fun o ω => scaled_reduction (al o ω)) curry_pair _ ((2 * C + 1) * (B + card X)) ok hk hH hV
      (fun o => ((three_le_two_pow_I1 o).map scaled_reduction).mono (by omega))
      (fun o ω => (Nat.mul_le_mul_left _ ((hr _).trans (product_le_exponential o ω))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ height_eq_one_when_in_ring)) (gamma_monotone_bounded_approximation_arrays (by omega))).trans hnb)
      (fun ω hω => by
        have := (sum_le_sum fun o _ => hr (al o ω)).trans (card_le_two_pow_threshold ω hω)
        rw [sum_add_distrib, add_mul]
        simp; omega) s2
  obtain ⟨h_exists_function, hbe⟩ : ∃ h_exists_function : X' → (R' → F) → H × (G₁ ⊕ G) → ℕ,
    h_exists_function = fun o ω p => p.2.elim (fun i => be (al o fun j => ω (ι j)) (p.1, i)) fun _ => M o ω := ⟨_, rfl⟩
  have complex_expression_le_bound : ∀ o ω p, h_exists_function o ω p ≤ pi_form_sum * (C * (∑ p, al o (fun j => ω (ι j)) p + 1)) := by
    rintro o ω ⟨u, i | i⟩
    · exact hbe ▸ (hb ..).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact hbe ▸ (hM ..).trans (Nat.mul_le_mul_left _ (hr _))
  have key := hfin (𝒜.next 1) X X' R' inv_m2_le_inv π' ε extend_indexed_option V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun j => ω (ι j)) (fun k b j => μ₃ (μ₂ (ce k b j))) h_exists_function
    (fun u s => s.1.2.elim (fun i => μ₃ (option_indexed_sequence u ((s.1.1, i), s.2))) fun i => cm u ((s.1.1, i), s.2))
    ((pi_form_sum + 11) * K₁) _ ((1 + card (H × (G₁ ⊕ G)) * pi_form_sum * (2 * C)) * (B + card X))
    ((8 * lam + 1) * card H * Ψ + (2 * C * card X + card G * card H * card G * (pi_form_sum * (𝒜.z * 𝒜.σ₁)) : ℕ)) hV'
    (fun k o => (((one_le_I1 k o).comp ι).map fun s => ∑ f, s f).mono (by omega)) ?_ (main_theorem_chain_2_main_implication_chains.congr fun ω a => ?_)
    (fun k o ω => (exponential_size_bound ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
    (fun o ω p => (complex_expression_le_bound ..).trans (Nat.mul_le_mul (by omega) (product_le_exponential ..))) (by dsimp only; omega)
    (fun ω hω => ?_) fun ω hω => ?_
  · obtain ⟨pm, perm_h, pm_intertwining, key⟩ := key
    refine ⟨pm, perm_h, _, pm_intertwining, key.mono (by omega) (hR'.trans (add_le_add h1 ?_)) ?_ (by omega) le_rfl, ?_⟩
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · rw [add_assoc, add_assoc, add_assoc]
      refine Nat.add_le_add_left (le_trans ?_ (Nat.mul_le_mul (by omega : z_j_not_in_T ≤ t) (Nat.le_add_right ..))) _
      exact norm_eq_self ▸ nat_arith_inequality ..
    · have hG : (0 : ℝ) < card G₁ * card G := by exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
      have ceiling_quotient_formula := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (card X) (by omega : 4 * C + card G₁ * card G * cF ≤ t))
      have degree_formula_local_embedding_approximation := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (𝒜.z * 𝒜.σ₁) (by omega : 2 * (card G * card H * card G * pi_form_sum) ≤ t))
      rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hG.ne']
      push_cast at ceiling_quotient_formula degree_formula_local_embedding_approximation ⊢
      linarith
  · rintro o ⟨u, i | i⟩
    · exact hbe ▸ (((three_le_two_pow_I1 o).comp ι).map (be · (u, i))).mono (by omega)
    · exact hbe ▸ h_gamma_bound_5 o
  · simp only [hbe, sorting_network_permutation_bounds.grothendieck_group, Prod.forall, Sum.forall, forall_and, and_assoc, Sum.elim_inl, Sum.elim_inr, perm_apply_cond]
  · have ceiling_quotient_formula := hW _ (hG ω hω)
    simp only [← ε.sum_comp, Fintype.sum_prod_type] at ceiling_quotient_formula
    have degree_formula_local_embedding_approximation := Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * pi_form_sum) (card_le_two_pow_threshold _ (hG ω hω))
    rw [add_mul, one_mul, mul_assoc _ (2 * C)]
    refine add_le_add (ceiling_quotient_formula.trans (Nat.le_add_right ..)) (le_trans ?_ degree_formula_local_embedding_approximation)
    rw [mul_sum]
    exact sum_le_sum fun o _ => (sum_le_card_nsmul _ _ _ fun p _ => complex_expression_le_bound o ω p).trans_eq (mul_assoc ..).symm
  · obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, ∑ x, n k x (fun j => ω (ι j)) ^ 2 := ⟨_, rfl⟩
    have drop_first_var_aeval : (S : ℝ) ≤ Ψ := by rw [hS]; exact_mod_cast h5 _ (hG ω hω)
    have ceiling_quotient_formula : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) fun j => ω (ι j)) ^ 2 ≤ card H * S := by
      simp only [hS, ← ε.sum_comp, Fintype.sum_prod_type, mul_sum (s := (univ : Finset D)),
        mul_sum (s := (univ : Finset X'))]
      exact sum_le_sum fun k _ => sum_le_sum fun o _ => sq_sum_le_card_mul_sum_sq
    have degree_formula_local_embedding_approximation := sum_inequality (fun o => hE (al o fun j => ω (ι j)))
      (hS ▸ double_sum_partition_identity π' ε v fun k x => n k x (fun j => ω (ι j)) ^ 2) (hM2 ω hω)
    have unit_shift_lemma := (Nat.cast_le (α := ℝ)).2 (add_le_add ceiling_quotient_formula (degree_formula_local_embedding_approximation.trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * C) hX) _) _)))
    simp only [hbe, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, smul_eq_mul]
    refine unit_shift_lemma.trans ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left drop_first_var_aeval (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H)]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays

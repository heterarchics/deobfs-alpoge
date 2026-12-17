module
public import Proofs.spectral_frame_parameters
public import Proofs.gauss_sum_multi_estimate
public import Proofs.sieve_frame_existence
public import Proofs.sieve_spectral_inequality
public import Proofs.sieve_bound_inequality
public import Proofs.cell_distance_bound
public import Proofs.conditional_projection_equiv
public import Proofs.approximation_bound_zeta
public import Proofs.weighted_integral_cone
public import Proofs.frame_approximation_main
public import Proofs.sieve_estimation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace crt_frame_approximation

section Helpers

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' ceiling_of_N : σ → ℕ)
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (ceiling_of_N α)]

theorem product_surjection : uniform_fiber_cardinality (lifted_one_point_eval N ch q q' ceiling_of_N) := by
  intro c
  let e : {p : jacobian_chart_compatibility_lifting N ch q ceiling_of_N × weight_function_bounds N ch q q' // lifted_one_point_eval N ch q q' ceiling_of_N p = c} ≃
      (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (ceiling_of_N k.1.1)) ×
        (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) :=
    { toFun := fun p => (fun k => (p.1.1 k).2, p.1.2.1)
      invFun := fun ex => ⟨(fun k => (c k.1 - (((ex.1 k).val : ℕ) : ZMod (q k.1.1)) -
          ((ceiling_of_N k.1.1 * (ex.2 k).val : ℕ) : ZMod (q k.1.1)), ex.1 k), ex.2, fun k => c k.1), by
        funext k
        by_cases h : k.1 ∈ ch
        · simp only [lifted_one_point_eval, dif_pos h]
          abel
        · simp only [lifted_one_point_eval, dif_neg h]⟩
      left_inv := by
        rintro ⟨⟨C, X', Z⟩, rfl⟩
        refine Subtype.ext (Prod.ext (funext fun k => Prod.ext ?_ rfl) (Prod.ext rfl (funext fun k => ?_)))
        · simp only [lifted_one_point_eval, dif_pos k.2]
          abel
        · simp only [lifted_one_point_eval, dif_neg k.2]
      right_inv := fun ex => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piEquivPiSubtypeProd (fun k : σ × Fin N => k.1 ∈ ch) fun k => ZMod (q k.1))]
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
  rw [Finset.prod_mul_distrib]
  ring

theorem fst_surjective_2 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] : uniform_fiber_cardinality (Prod.fst : Γ × Δ → Γ) := by
  intro c
  let e : {p : Γ × Δ // p.1 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(c, d), rfl⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, rfl⟩
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem weighted_log_sum_inequality_crt_frame_approximation {σ : Type} [DecidableEq σ] {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ)
    (ch : Finset σ) (hA : ∀ j, A j ⊆ ch) (d L : σ → ℝ) (hd : ∀ α, 0 ≤ d α)
    (hL : ∀ α ∈ ch, L α ≤ Real.log (product_primes_containing Q A α)) :
    ∑ α ∈ ch, d α * L α ≤ ∑ j, Real.log (Q j) * ∑ α ∈ A j, d α := by
  have hsplit : ∀ α, Real.log (product_primes_containing Q A α) =
      ∑ j ∈ Finset.univ.filter (fun j => α ∈ A j), Real.log (Q j) := by
    intro α
    unfold product_primes_containing
    rw [Nat.cast_prod, Real.log_prod]
    intro j _
    exact_mod_cast (Q j).2.ne_zero
  calc ∑ α ∈ ch, d α * L α ≤ ∑ α ∈ ch, d α * Real.log (product_primes_containing Q A α) :=
        Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_left (hL α hα) (hd α)
    _ = ∑ α ∈ ch, ∑ j ∈ Finset.univ.filter (fun j => α ∈ A j), d α * Real.log (Q j) := by
        simp only [hsplit, Finset.mul_sum]
    _ = ∑ j, ∑ α ∈ A j, d α * Real.log (Q j) := by
        rw [Finset.sum_comm' (t' := Finset.univ) (s' := A)]
        intro α j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨hA j h, h⟩⟩
    _ = ∑ j, Real.log (Q j) * ∑ α ∈ A j, d α := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => mul_comm _ _

end Helpers

end crt_frame_approximation

section local_data_modular_frame_parameters

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' ceiling_of_N : σ → ℕ)

abbrev chinese_remainder_ch_type : Type := ∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q k.1.1) × ZMod (ceiling_of_N k.1.1)

abbrev complement_crt_type : Type :=
  (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) × (∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (q k.1.1))

def crt_combine_spectral_character_approximation (p : chinese_remainder_ch_type N ch q ceiling_of_N × complement_crt_type N ch q q') : ∀ k : σ × Fin N, ZMod (q k.1) := fun k =>
  if h : k.1 ∈ ch then
    (p.1 ⟨k, h⟩).1 + (((p.1 ⟨k, h⟩).2.val : ℕ) : ZMod (q k.1)) + ((ceiling_of_N k.1 * (p.2.1 ⟨k, h⟩).val : ℕ) : ZMod (q k.1))
  else p.2.2 ⟨k, h⟩

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (ceiling_of_N α)]

theorem crt_combine_preserves_property (Z : product_finite_type → chinese_remainder_ch_type N ch q ceiling_of_N × complement_crt_type N ch q q') (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    uniform_random_variable fun o => crt_combine_spectral_character_approximation N ch q q' ceiling_of_N (Z o) :=
  uniform_random_variable.comp one_point_weighted_sum_probabilistic_independence_bounds (crt_frame_approximation.product_surjection N ch q q' ceiling_of_N)

theorem fst_preserves_property_spectral_character_approximation (Z : product_finite_type → chinese_remainder_ch_type N ch q ceiling_of_N × complement_crt_type N ch q q') (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    uniform_random_variable fun o => (Z o).1 :=
  uniform_random_variable.comp one_point_weighted_sum_probabilistic_independence_bounds crt_frame_approximation.fst_surjective_2

def crt_truncation_map {w : main_construction_data_additive_combinatorics_sieve} (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) : approximation_data_field_sieve_construction w (complement_crt_type N ch q q') :=
  approximation_data_field_sieve_construction.proj (approximation_data_field_sieve_construction.cycle_add (y.preimage_2 (crt_combine_spectral_character_approximation N ch q q' ceiling_of_N) (crt_combine_preserves_property N ch q q' ceiling_of_N))
    ((approximation_data_field_sieve_construction.scaled_cycle (Γ := chinese_remainder_ch_type N ch q ceiling_of_N) ρ).preimage_2 Prod.fst (fst_preserves_property_spectral_character_approximation N ch q q' ceiling_of_N)))

end local_data_modular_frame_parameters

theorem main_crt_approximation (hH : uniform_nonempty_property) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.field_sieve_data sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → structure_with_cell_distance_bound w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : product_finite_type → ZMod (q' α)), uniform_random_variable X →
        |norm_from_origin ((ζ' α h).Y X) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : product_finite_type → ∀ k : σ × Fin N, ZMod (q k.1), uniform_random_variable X → w.approximation_sequence (y.Y X) R D o ∧
        dist (y.Y X) (w.build_mf_from_j_x N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∃ (ceiling_of_N : σ → ℕ) (_ : ∀ α, NeZero (ceiling_of_N α)),
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (ceiling_of_N α) P) ∧
      (∀ α ∈ ch, (ceiling_of_N α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) ∧
      (∀ α ∈ ch, Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T) ≤ Real.log (ceiling_of_N α)) ∧
      ∀ Z : product_finite_type → complement_crt_type N ch q q', uniform_random_variable Z →
        dist ((crt_truncation_map N ch q q' ceiling_of_N y (S ^ 10).toNNReal).Y Z)
            ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction)
              (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toapproximation_data_field_sieve_construction)).Y Z) ≤
          (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) ∧
        w.approximation_sequence ((crt_truncation_map N ch q q' ceiling_of_N y (S ^ 10).toNNReal).Y Z)
          (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
          (D - N * ∑ α ∈ ch, sum_of_integrals sc.n (a α) *
              (Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) +
            ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
          (o + 2 / sc.T) := by
  obtain ⟨conditional_weight_function, hP⟩ := main_frame_existence hH
  obtain ⟨nat_seq_to_real_seq, hI⟩ := crt_frame_approximation.frame_approximation_main hH
  obtain ⟨cH, h_def_eq_2⟩ := crt_frame_approximation.main_sieve_estimation hH
  obtain ⟨c, next_witness, h_is_integral_16, h_card_mul_le, hc1⟩ : ∃ c : ℕ, conditional_weight_function ≤ c ∧ nat_seq_to_real_seq ≤ c ∧ cH ≤ c ∧ 1 ≤ c :=
    ⟨max (max conditional_weight_function nat_seq_to_real_seq) (max cH 1), by omega, by omega, by omega, by omega⟩
  refine ⟨c, ?_⟩
  intro w hw sc g S z h_card_bound_14 σ _ _ N a q Ω _ h_extra_hypothesis_4 J M hM h_main_hypothesis h_ch_3 ch q' _ hypothesis_7 approximation_bound_4 ζ' hζ' y R D o ε hy hR1 hRT
    hD0 h_valuation_bound_13 h_o_nonneg h_eq_image hε0 epsilon_minus_one_mem
  obtain ⟨m, Q, A, hm, mul_vec_injective, pair_second_component, h_sum_ne_zero_2, hA, hb, H_product_rule⟩ :=
    hP c next_witness w hw sc g S z h_card_bound_14 σ N a q Ω h_extra_hypothesis_4 J ch q' (fun α => NeZero.one_le) approximation_bound_4
  have subset_filter : ∀ j, A j ⊆ ch := fun j => by rw [hA j]; exact Finset.filter_subset _ _
  let ceiling_of_N : σ → ℕ := fun α => if α ∈ ch then product_primes_containing Q A α else 1
  have ceiling_ne_zero : ∀ α, ceiling_of_N α ≠ 0 := by
    intro α
    by_cases h : α ∈ ch
    · simp only [ceiling_of_N, if_pos h, product_primes_containing]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => (Q j).2.ne_zero
    · simp only [ceiling_of_N, if_neg h]
      exact one_ne_zero
  haveI h_ne_zero_ceiling : ∀ α, NeZero (ceiling_of_N α) := fun α => ⟨ceiling_ne_zero α⟩
  have h_ceiling_eq_product : ∀ α ∈ ch, ceiling_of_N α = product_primes_containing Q A α := fun α h => if_pos h
  have card_lower_bound_4 : sc.T < sc.lo := by
    obtain ⟨_, _, _, h_bound_122, term_rcuemq, _⟩ := h_card_bound_14.beta_T_bounds
    have hT := sc.sc_T_lower_bound
    have hc0 : c ≠ 0 := by omega
    have h1 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) hc0
    have hβ : sc.T ≤ g.β := h1.trans h_bound_122
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by nlinarith) hc0
    nlinarith
  have hcop : ∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (ceiling_of_N α) P := by
    intro α hα P hP'
    rw [h_ceiling_eq_product α hα]
    unfold product_primes_containing
    apply Nat.Coprime.prod_left
    intro j _
    rw [Nat.coprime_primes (Q j).2 P.2]
    intro q_exists
    have h1 : ((Q j : ℕ) : ℝ) ≤ sc.T := (pair_second_component j).2
    have h2 : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.scaled_component_has P hP').1
    have h3 : ((Q j : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by exact_mod_cast q_exists
    linarith
  have hb1 : ∀ α ∈ ch, (ceiling_of_N α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α := fun α h => by
    rw [h_ceiling_eq_product α h]; exact (H_product_rule α h).1
  refine ⟨ceiling_of_N, h_ne_zero_ceiling, hcop, hb1, fun α h => by rw [h_ceiling_eq_product α h]; exact (H_product_rule α h).2, fun Z one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  obtain ⟨C, hC, h_coefficient_eq⟩ := exists_independent_rename (crt_frame_approximation.jacobian_chart_compatibility_lifting N ch q ceiling_of_N) one_point_weighted_sum_probabilistic_independence_bounds.1
  have h_param_14 : uniform_random_variable (shifted_pair C Z) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hC, one_point_weighted_sum_probabilistic_independence_bounds, h_coefficient_eq⟩
  have h_module_closure : (crt_truncation_map N ch q q' ceiling_of_N y (S ^ 10).toNNReal).Y Z =
      preserves_truncation Z (crt_frame_approximation.pre N ch q q' ceiling_of_N y (S ^ 10).toNNReal C Z) := by
    rw [crt_truncation_map, approximation_data_field_sieve_construction.proj_y_action_decomp_via_proj _ C Z h_param_14]
    rfl
  rw [h_module_closure]
  refine ⟨hI c h_is_integral_16 w hw sc g S z h_card_bound_14 σ N a q Ω h_extra_hypothesis_4 J M hM h_main_hypothesis h_ch_3 ch q' hypothesis_7 approximation_bound_4 ζ' hζ' y R D o ε hy hR1
    hRT hD0 h_valuation_bound_13 h_o_nonneg h_eq_image hε0 epsilon_minus_one_mem ceiling_of_N hcop hb1 C Z h_param_14, ?_⟩
  refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ (h_def_eq_2 c h_card_mul_le w hw sc g S z h_card_bound_14 σ N a q Ω h_extra_hypothesis_4 J M hM h_main_hypothesis h_ch_3 ch q' hypothesis_7 approximation_bound_4 ζ' hζ' y R D o ε hy hR1
    hRT hD0 h_valuation_bound_13 h_o_nonneg h_eq_image hε0 epsilon_minus_one_mem m Q A hm mul_vec_injective pair_second_component h_sum_ne_zero_2 subset_filter hb ceiling_of_N h_ceiling_eq_product hcop hb1 C Z h_param_14) le_rfl ?_ le_rfl
  have moller_column_decomposition : ∀ α, 0 ≤ sum_of_integrals sc.n (a α) := fun α =>
    Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => NNReal.coe_nonneg _
  have hL := crt_frame_approximation.weighted_log_sum_inequality_crt_frame_approximation Q A ch subset_filter (fun α => sum_of_integrals sc.n (a α))
    (fun α => Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) moller_column_decomposition
    (fun α h => (H_product_rule α h).2)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have := mul_le_mul_of_nonneg_left hL hN
  linarith

end spectral_character_approximation

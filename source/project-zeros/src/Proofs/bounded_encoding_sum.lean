module
public import Proofs.encode_decode_state

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace sign_decomposition_obstruction

section extend_to_power_of_two
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : growth_data_sorting_network_permutation_bounds (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : gate_structure}

lemma bounded_sum_preserves_property {ν : (R → F) → N} (h : with_gamma_bound Γ c ν) (r : ι → R) (f : ι → N → F → ℕ) (hι : cost_structure z c' ι)
    (hf : ∀ j n t, f j n t ≤ L) : with_gamma_bound Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) := by
  have total_scale := hz.out
  have coordinate_satisfies_H : 1 ≤ z := by omega
  have hm : card ι * L ≤ z ^ (c' + L) := by
    rw [pow_add]; exact Nat.mul_le_mul hι (nat_le_self_pow L)
  have hι' : cost_structure z (c' + L) ι := hι.trans (Nat.pow_le_pow_right coordinate_satisfies_H (by omega))
  have := h.sum' (fun j => some (r j)) f hι' le_rfl (m := z ^ (c' + L)) (fun n b => (Finset.sum_le_card_nsmul _ _ _
    fun j _ => hf j n (b j)).trans (by simpa using hm)) (by positivity)
  refine this.mono ?_ le_rfl
  calc 2 * z ^ (c' + L) ≤ z * z ^ (c' + L) := Nat.mul_le_mul_right _ total_scale
    _ = z ^ (c' + L + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right coordinate_satisfies_H (by omega)

lemma index_set_property_H : cost_structure z (card H + 4) (derivation_approximation_framework z H) := by
  have total_scale := hz.out
  have h1 : card H ≤ z ^ card H := (Nat.lt_pow_self (by omega)).le
  show card (derivation_approximation_framework z H) ≤ _
  simp only [derivation_approximation_framework, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]
  calc z * card H * (2 + 1) ≤ z * z ^ card H * (z * z) := by gcongr; nlinarith
    _ ≤ z ^ (card H + 4) := by
      rw [show card H + 4 = 1 + card H + 2 + 1 by ring, pow_add, pow_add, pow_add, pow_one, pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)

lemma bound_bounded_encoding_sum_decomposition_2 (h β ld : ℕ) (s : optional_bool) : group_side_count h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [group_side_count]

private lemma index_set_property_product : cost_structure z (2 * card H + card (H × G) + 10) ((H × G) × Fin z) := by
  have total_scale := hz.out
  show card ((H × G) × Fin z) ≤ _
  rw [Fintype.card_prod (H × G), Fintype.card_fin]
  calc card (H × G) * z ≤ z ^ card (H × G) * z := by gcongr; exact (Nat.lt_pow_self (by omega)).le
    _ = z ^ (card (H × G) + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private lemma index_set_property_sum_option : cost_structure z (2 * card H + card (H × G) + 10) (derivation_approximation_framework z H ⊕ Option (Fin z × H)) := by
  have total_scale := hz.out
  have hX : card (derivation_approximation_framework z H) ≤ z ^ (card H + 4) := index_set_property_H
  have hY : card (Fin z × H) ≤ card (derivation_approximation_framework z H) := by
    simp only [derivation_approximation_framework, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_unit]; omega
  have h1 : 1 ≤ z ^ (card H + 4) := Nat.one_le_pow _ _ (by omega)
  show card (derivation_approximation_framework z H ⊕ Option (Fin z × H)) ≤ _
  rw [Fintype.card_sum, Fintype.card_option]
  calc card (derivation_approximation_framework z H) + (card (Fin z × H) + 1) ≤ z ^ 2 * z ^ (card H + 4) := by
        nlinarith [Nat.pow_le_pow_left total_scale 2]
    _ = z ^ (card H + 6) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

variable {r : (R → F) → ℕ} (hr : with_gamma_bound Γ c r) (monomial_eval_polynomial_representation_degree : derivation_approximation_framework z H → R)
include hr

lemma sum_property : with_gamma_bound Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, conditional_weight β ld (r ω) (fun i => ω (monomial_eval_polynomial_representation_degree i)) i := by
  refine bounded_sum_preserves_property hr monomial_eval_polynomial_representation_degree (fun i n t => if i.1.1 < n ∧ t = 1 then group_side_count (card H) β ld (bool_unit_to_optional_bool_elim i.2) else 0) index_set_property_H
    fun i n t => ?_
  split_ifs
  exacts [bound_bounded_encoding_sum_decomposition_2 .., Nat.zero_le _]

lemma component_property_bounded_encoding_sum_decomposition_2 (i : derivation_approximation_framework z H) : with_gamma_bound Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => sqrt_2 (conditional_weight β ld (r ω) fun i => ω (monomial_eval_polynomial_representation_degree i)) i := by
  refine bounded_sum_preserves_property hr monomial_eval_polynomial_representation_degree (fun j n t => if Fintype.equivFin _ j < Fintype.equivFin _ i then
    if j.1.1 < n ∧ t = 1 then group_side_count (card H) β ld (bool_unit_to_optional_bool_elim j.2) else 0 else 0) index_set_property_H fun j n t => ?_
  split_ifs
  exacts [bound_bounded_encoding_sum_decomposition_2 .., Nat.zero_le _, Nat.zero_le _]


lemma component_property_bounded_encoding_sum_decomposition_3 (i : Option (Fin z × H)) : with_gamma_bound Γ (2 * c + 2 * card H + 2000) fun ω => option_condition (r ω) (fun i => ω (monomial_eval_polynomial_representation_degree i)) i := by
  cases i with
  | none =>
    have := (hr.min_as_double_indicator_sum monomial_eval_polynomial_representation_degree (fun j n t => ¬ j.1.1 < n ∧ t = 1) index_set_property_H).map (· ≠ 0)
    refine (this.mono ?_).congr fun ω => ?_
    · omega
    · simp only [option_condition]; congr 2; ext; simp
  | some j =>
    exact ((hr.shifted_pair (with_gamma_bound.iInf_mem_x fun t : Bool ⊕ Unit => with_gamma_bound.for_large_Z_power (Γ := Γ) (monomial_eval_polynomial_representation_degree (j, t)))).map
      fun p => j.1 < p.1 ∧ ¬ has_unique_one p.2).mono (by simp; omega)

lemma combined_property_bounded_encoding_sum_decomposition (fl : G → Equiv.Perm H) (A : H → group_assignment_family 𝓦.W H G β ld) (curry_pair : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : derivation_approximation_framework z H ⊕ Option (Fin z × H)) : with_gamma_bound Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => choice_function_on_sum fl A curry_pair (r ω) (fun i => ω (monomial_eval_polynomial_representation_degree i)) v i := by
  cases i with
  | inl i =>
    exact ((hr.shifted_pair ((with_gamma_bound.for_large_Z_power (Γ := Γ) (monomial_eval_polynomial_representation_degree i)).shifted_pair (component_property_bounded_encoding_sum_decomposition_2 hr monomial_eval_polynomial_representation_degree (β := β) (ld := ld) i))).map fun p =>
      lift_assignment_with_offset (twist_action fl) (fun v w => A i.1.2 (bool_unit_to_optional_bool_elim i.2) v fun l => w (l.map (curry_pair v i.1) id))
        (i.1.1 < p.1 ∧ p.2.1 = 1) p.2.2 v).mono (by omega)
  | inr i =>
    have := (component_property_bounded_encoding_sum_decomposition_3 hr monomial_eval_polynomial_representation_degree i).map fun p (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (of_submodule (¬ p) : valuation_and_derivative_properties)
    exact this.mono (by omega)
end extend_to_power_of_two

section pair_from_finset
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev sum_elim_function (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim approximation_step_frobenius_approximation_convergence fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma bound_sigma {ω} (h : good_function_structure_probabilistic_independence_bounds σ (sum_elim_function approximation_step_frobenius_approximation_convergence U i) ω) (c : Bool) : counting_of_predicate (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ := by
  refine le_trans ?_ (h (i, c))
  refine Finset.card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun u hu => ?_) fun u _ v _ e => ?_
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨by simp [sum_elim_function], hu⟩
  · simpa using e

lemma sum_bound_2sigma {ω} (h : good_function_structure_probabilistic_independence_bounds σ (sum_elim_function approximation_step_frobenius_approximation_convergence (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, count_below_r (r o) (fun i : derivation_approximation_framework z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  calc ∑ o, count_below_r (r o) (fun i : derivation_approximation_framework z H => ω (.inr ((o, i.1), i.2)))
      ≤ ∑ o, ∑ j : Fin z × H, ∑ c : Bool, (if ω (.inr ((o, j), .inl c)) = 1 then 1 else 0) := by
        gcongr with o
        rw [count_below_r, card_eq_sum_indicator, Fintype.sum_prod_type]
        gcongr with j _ c
        split_ifs <;> simp_all
    _ = ∑ c : Bool, ∑ u : X' × Fin z × H, (if ω (.inr (u, .inl c)) = 1 then 1 else 0) := by
        conv_rhs => rw [Finset.sum_comm, Fintype.sum_prod_type]
    _ ≤ ∑ _c : Bool, σ := by
        gcongr with c
        rw [← card_eq_sum_indicator]
        exact bound_sigma h c
    _ = 2 * σ := by simp

lemma optimal_upper_bound {β ld : ℕ} {ω} (h : good_function_structure_probabilistic_independence_bounds σ (sum_elim_function approximation_step_frobenius_approximation_convergence (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, conditional_weight β ld (r o) (fun i : derivation_approximation_framework z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  set boolean_component_weight := fun o => count_below_r (r o) (fun i : derivation_approximation_framework z H => ω (.inr ((o, i.1), i.2)))
  have key : ∀ o, (∑ j, conditional_weight β ld (r o) (fun i : derivation_approximation_framework z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * boolean_component_weight o := by
    intro o
    have h1 := K_bound (β := β) (ld := ld) (r := r o) fun i : derivation_approximation_framework z H => ω (.inr ((o, i.1), i.2))
    have h2 : boolean_component_weight o ≤ 2 * z * card H :=
      (z_sigma_le_w_unit _).trans (by have := hr o; nlinarith)
    set S := ∑ j, conditional_weight β ld (r o) (fun i : derivation_approximation_framework z H => ω (.inr ((o, i.1), i.2))) j
    set a := r o * card H * (ld + 1)
    set B := 2 * β * card H
    have h3 : (B * boolean_component_weight o) ^ 2 ≤ B ^ 2 * (2 * z * card H) * boolean_component_weight o := by
      rw [mul_pow, sq (boolean_component_weight o), mul_assoc]; gcongr
    change S ≤ a + B * boolean_component_weight o at h1
    have h4 : (a + B * boolean_component_weight o) ^ 2 ≤ 2 * a ^ 2 + 2 * (B * boolean_component_weight o) ^ 2 := by
      zify; nlinarith [sq_nonneg ((a : ℤ) - B * boolean_component_weight o)]
    nlinarith [Nat.pow_le_pow_left h1 2]
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * boolean_component_weight o) :=
        Finset.sum_le_sum fun o _ => key o
    _ = 2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * ∑ o, boolean_component_weight o := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        have := sum_bound_2sigma h r
        have : 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * ∑ o, boolean_component_weight o ≤
            2 * (2 * β * card H) ^ 2 * (2 * z * card H) * (2 * σ) := by gcongr
        nlinarith
end pair_from_finset

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]

def consistent_indexing {W Λ : Type} {z β : ℕ} (curry_pair : H → Fin z × H → Bool × Fin β → Λ) (r : ℕ) (x : H → Λ → W) : Prop :=
  ∀ u : Fin z × H, u.1 < r → ∀ v t, x v (curry_pair v u (true, t)) = x (v + u.2) (curry_pair (v + u.2) u (false, t))

theorem inductive_step_main_bounded_encoding_sum_decomposition_3 (fl : G → Equiv.Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : augmented_filter_structure) (X X' R Λ : Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.option_bool_fin_pair_type → 𝒜.W) → valuation_and_derivative_properties) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (r : X' → (R → F) → ℕ)
    (curry_pair : H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N' : ℕ), 𝒜.valid_encoding_structure_conditional_midpoint_protocol → 𝒜.k < 𝒜.km →
    group_local_satisfiability 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → constraint_satisfaction_property 𝒜.P 𝒜.k 𝒜.f approximation_step_frobenius_approximation_convergence V → (∀ o, with_gamma_bound 𝒜.Γ c (r o)) →
    (∀ o κ, c' * r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X * 𝒜.Γ.S_bound c' ≤ 𝒜.nb →
    (∀ κ, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence κ → ∑ o, (r o κ + 1) ≤ N') →
    approximation_data_admissible_function_sieve 𝒜 c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence) V (fun κ a => of_submodule (q κ a ∧ ∀ o, consistent_indexing curry_pair (r o κ) fun v => a (ε (o, v)))) →
    ∃ (R' Λ' : Type) (_ : Fintype R') (_ : Fintype Λ') (option_extension : R' → Option (ℕ × Bool))
      (V' : (R' → F) → (𝒜.option_bool_fin_pair_type → 𝒜.W) → valuation_and_derivative_properties) (ι : R → R') (μ : Λ → Λ') (M : X' → (R' → F) → ℕ)
      (cm : H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R + 3 * card X * 𝒜.z ∧ constraint_satisfaction_property 𝒜.P (𝒜.k + 1) 𝒜.f option_extension V' ∧
      (∀ ω, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ option_extension ω → good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence fun i => ω (ι i)) ∧ (∀ o, with_gamma_bound 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c' * r o fun i => ω (ι i)) ∧
      (∀ ω, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ option_extension ω → ∑ o, M o ω ^ 2 ≤
        2 * ∑ o, ((r o fun i => ω (ι i)) * card H * (ld + 1)) ^ 2 + c' * (𝒜.z * 𝒜.σ₁)) ∧
      approximation_data_admissible_function_sieve (𝒜.next 1) c' (N + c' * N') (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ option_extension) V' fun ω (a : X → Λ' → 𝒜.W) =>
        of_submodule (q (fun i => ω (ι i)) (fun x l => a x (μ l)) ∧
          ∀ o, has_exp_sq2_growth (perm_apply_cond fl) (fun _ => M o ω) fun v s => a (ε (o, v)) (cm v s)) := by
  classical
  refine ⟨c + (3 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 2000) + 4 * card H + card (H × G) + 20 +
    card H * (ld + 1 + 4 * β * card H) +
    card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) +
    8 * card H * (2 * β * card H) ^ 2, by omega, ?_⟩
  intro 𝒜 X X' R Λ _ _ _ _ ε approximation_step_frobenius_approximation_convergence V q r curry_pair N N' h_theta_param_2 hk h_sigma_9 h_sigma_3 h_extra_bound_5 h_log_deriv_eq h1 h2 hN' hst
  have := 𝒜.hz
  have total_scale := 𝒜.hz.out
  set L := card H * (ld + 1 + 4 * β * card H) with hL
  set n₁ := card H * (card H * card G * L + 4 * card H + 1) with hn₁
  set c₁ := 3 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 2000 with hc₁
  set K := 8 * card H * (2 * β * card H) ^ 2 with hK
  generalize hc' : c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ + K = c' at h_log_deriv_eq h2 ⊢
  have hX : card X = card X' * card H := by rw [← Fintype.card_prod]; exact (Fintype.card_congr ε).symm
  have coeff_complex_height_bound : 𝒜.z ≤ 𝒜.Γ.S_bound c' :=
    le_trans (le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ c'))) gamma_weight_function_power_bound
  have hD : 𝒜.𝓕.D = 𝒜.P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D := h_theta_param_2.1
  choose A hA h_extra_19 using h_sigma_9
  have hst' : approximation_data_admissible_function_sieve 𝒜 c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence) V fun κ a => of_submodule (q κ a) * ∏ u : X' × Fin 𝒜.z × H,
      of_submodule ((u.2.1 : ℕ) < r u.1 κ → ∀ v t, a (ε (u.1, v)) (curry_pair v u.2 (true, t)) =
        a (ε (u.1, v + u.2.2)) (curry_pair (v + u.2.2) u.2 (false, t))) :=
    hst.congr fun κ a => by
      rw [indicator_prod_eq_forall, prop_to_field_indicator_mul]
      exact prop_to_field_indicator_iff ⟨fun h => ⟨h.1, fun o j => h.2 (o, j)⟩, fun h => ⟨h.1, fun u => h.2 u.1 u.2⟩⟩
  have hg : ∀ κ (a : X → Λ → 𝒜.W) (u : X' × Fin 𝒜.z × H),
      smoothness_data_structure 𝒜.P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p ((u.2.1 : ℕ) < r u.1 κ → ∀ v t, a (ε (u.1, v)) (curry_pair v u.2 (true, t)) =
        a (ε (u.1, v + u.2.2)) (curry_pair (v + u.2.2) u.2 (false, t)))
      (fun s => if (u.2.1 : ℕ) < r u.1 κ then
        sum_over_theta_product (𝓦 := 𝒜.augmented_at_level) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (curry_pair v u.2 t)) s else of_submodule (s = none)) := by
    intro κ a u
    by_cases hact : (u.2.1 : ℕ) < r u.1 κ
    · simp only [hact, ite_true, true_imp_iff]
      rw [← hD]
      exact hA u.2.2 fun v t => a (ε (u.1, v)) (curry_pair v u.2 t)
    · simp only [hact, ite_false, false_imp_iff]
      exact smoothness_data_structure.entropy_weight _
  have h3 : card (X' × Fin 𝒜.z × H) ≤ 𝒜.nb := by
    refine le_trans ?_ h2
    rw [hX, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    calc card X' * (𝒜.z * card H) = card X' * card H * 𝒜.z := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ coeff_complex_height_bound
  obtain ⟨V', h_threshold_conv, iterate_stabilized⟩ := approximation_data_admissible_function_sieve.nat_cast_shift (U := X' × Fin 𝒜.z × H) (B := Unit) h_theta_param_2 hk h_sigma_3 q _ _
    (fun κ a u b => sign_to_pair ((u.2.1 : ℕ) < r u.1 κ)
      (sum_over_theta_product (𝓦 := 𝒜.augmented_at_level) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (curry_pair v u.2 t))) b)
    hg (fun κ a u s => by convert conditional_sum_decomposition _ _ s) (fun κ a u b h0 h1 => both_bool_inl_one_eq_zero _ _ h0 h1) h1
    (le_trans (Nat.mul_le_mul_left _ (gamma_monotone_bounded_approximation_arrays (by omega))) h2) h3 hst'
  have : Nonempty H := ⟨0⟩
  have h_iterate_stabilized : approximation_data_admissible_function_sieve (𝒜.next 1) c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ (sum_elim_function approximation_step_frobenius_approximation_convergence (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k))) V'
      fun ω (a : X → Λ → 𝒜.W) => of_submodule (q (fun i => ω (.inl i)) a) * ∏ _u : Unit, ∏ o : X',
        (fun x : H → Λ → 𝒜.W => ∏ j : Fin 𝒜.z × H, sign_to_pair ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (sum_over_theta_product (𝓦 := (𝒜.next 1).augmented_at_level) fl (A j.2) fun v t => x v (curry_pair v j t)) fun t => ω (.inr ((o, j), t)))
          fun v => a (ε (o, v)) :=
    iterate_stabilized.congr fun ω a => by
      rw [Fintype.prod_unique, Fintype.prod_prod_type]
      rfl
  have hA' : ∀ q s v, (𝒜.next 1).augmented_at_level.augmented_predicate _ (A q s v) := h_extra_19
  have card_bound_2 : ∀ o (ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F),
      ∑ i, conditional_weight β ld (r o fun i => ω (.inl i)) (fun i : derivation_approximation_framework 𝒜.z H => ω (.inr ((o, i.1), i.2))) i ≤
        c' * r o fun i => ω (.inl i) :=
    fun o ω => (sum_simplified_bound _).trans (Nat.mul_le_mul_right _ (by omega))
  have one_le_I_one : ∀ (_ : Unit) o v (s : (H × G) × Fin 𝒜.z), with_gamma_bound 𝒜.Γ c₁ fun ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F =>
      (∃ b, perm_apply_cond fl s.1 b = v) ∧ (s.2 : ℕ) <
        ∑ i, conditional_weight β ld (r o fun i => ω (.inl i)) (fun i : derivation_approximation_framework 𝒜.z H => ω (.inr ((o, i.1), i.2))) i := by
    intro _ o v s
    refine ((sum_property (β := β) (ld := ld) ((h_extra_bound_5 o).comp Sum.inl)
      (fun i : derivation_approximation_framework 𝒜.z H => Sum.inr ((o, i.1), i.2))).map fun n => (∃ b, perm_apply_cond fl s.1 b = v) ∧ (s.2 : ℕ) < n).mono ?_
    omega
  have three_le_two_pow_I_one : ∀ (_ : Unit) o v (i : derivation_approximation_framework 𝒜.z H ⊕ Option (Fin 𝒜.z × H)),
      with_gamma_bound 𝒜.Γ c₁ fun ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F =>
        choice_function_on_sum (𝓦 := (𝒜.next 1).augmented_at_level) fl A curry_pair (r o fun i => ω (.inl i)) (fun i : derivation_approximation_framework 𝒜.z H => ω (.inr ((o, i.1), i.2))) v i := by
    intro _ o v i
    refine (combined_property_bounded_encoding_sum_decomposition (𝓦 := (𝒜.next 1).augmented_at_level) (β := β) (ld := ld) ((h_extra_bound_5 o).comp Sum.inl) (fun i : derivation_approximation_framework 𝒜.z H => Sum.inr ((o, i.1), i.2)) fl A curry_pair v i).mono ?_
    omega
  have h_gen_bound : ∀ (_ : Unit) o (ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F),
      decomposition_bounded_approximation_arrays (𝓦 := (𝒜.next 1).augmented_at_level) (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) *
                                                  ((r o fun i => ω (.inl i)) + 1)) (perm_apply_cond fl)
        (fun _ => ∑ i, conditional_weight β ld (r o fun i => ω (.inl i)) (fun i : derivation_approximation_framework 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
        (fun x : H → Λ → 𝒜.W => ∏ j : Fin 𝒜.z × H, sign_to_pair ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (sum_over_theta_product (𝓦 := (𝒜.next 1).augmented_at_level) fl (A j.2) fun v t => x v (curry_pair v j t)) fun t => ω (.inr ((o, j), t)))
        (id : (H × G) × Fin 𝒜.z → _)
        (fun v (s : (H × G) × Fin 𝒜.z) => (∃ b, perm_apply_cond fl s.1 b = v) ∧ (s.2 : ℕ) <
          ∑ i, conditional_weight β ld (r o fun i => ω (.inl i)) (fun i : derivation_approximation_framework 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
        (choice_function_on_sum (𝓦 := (𝒜.next 1).augmented_at_level) fl A curry_pair (r o fun i => ω (.inl i))
          fun i : derivation_approximation_framework 𝒜.z H => ω (.inr ((o, i.1), i.2))) :=
    fun _ o ω => main_combinatorial_bound_bounded_encoding_sum_decomposition (𝓦 := (𝒜.next 1).augmented_at_level) (r := r o fun i => ω (.inl i)) fl A hA' curry_pair
      (fun i : derivation_approximation_framework 𝒜.z H => ω (.inr ((o, i.1), i.2))) ((card_bound_2 o ω).trans (h_log_deriv_eq o _))
  have hU : cost_structure 𝒜.z (2 * card H + card (H × G) + 10) ((H × G) × Fin 𝒜.z) := index_set_property_product
  have hC : cost_structure 𝒜.z (2 * card H + card (H × G) + 10) (derivation_approximation_framework 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) := index_set_property_sum_option
  have hrw := approximation_data_admissible_function_sieve.congruence_with_label_bound_decomposition (𝒜 := 𝒜.next 1) (Q := Unit) (valuation_subring_def_valuation_subring_approximation_5 := X') (filtration_index_type := H) (P := H × G) (en := perm_apply_cond fl)
    (U := (H × G) × Fin 𝒜.z) (C' := derivation_approximation_framework 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (c₁ := c₁)
    (c₂ := 2 * card H + card (H × G) + 10)
    (N' := card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * N')
    hU hC (fun _ v o => ε (o, v)) (fun _ v o o' e => by simpa using ε.injective e) id
    (m := fun _ o ω => card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) *
      ((r o fun i => ω (.inl i)) + 1))
    (ld := fun _ o ω _ => ∑ i, conditional_weight β ld (r o fun i => ω (.inl i)) (fun i : derivation_approximation_framework 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
    (g := fun _ o ω (x : H → Λ → 𝒜.W) => ∏ j : Fin 𝒜.z × H, sign_to_pair ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (sum_over_theta_product (𝓦 := (𝒜.next 1).augmented_at_level) fl (A j.2) fun v t => x v (curry_pair v j t)) fun t => ω (.inr ((o, j), t)))
    (lv := fun _ o ω v (s : (H × G) × Fin 𝒜.z) => (∃ b, perm_apply_cond fl s.1 b = v) ∧ (s.2 : ℕ) <
          ∑ i, conditional_weight β ld (r o fun i => ω (.inl i)) (fun i : derivation_approximation_framework 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
    (op' := fun _ o ω => choice_function_on_sum (𝓦 := (𝒜.next 1).augmented_at_level) fl A curry_pair (r o fun i => ω (.inl i))
          fun i : derivation_approximation_framework 𝒜.z H => ω (.inr ((o, i.1), i.2)))
    (channel_compatible := fun ω (a : X → Λ → 𝒜.W) => of_submodule (q (fun i => ω (.inl i)) a))
    (V := V') (c := c) (N := N) (quadruple_with_auxiliary_type := good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ (sum_elim_function approximation_step_frobenius_approximation_convergence (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k)))
    one_le_I_one three_le_two_pow_I_one h_gen_bound (fun ω hω => by
      rw [Fintype.sum_unique, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (hN' _ (good_function_structure_probabilistic_independence_bounds.zero_left_pair hω))) h_iterate_stabilized
  have exp_nilpotent_intertiner : card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) ≤ c' := by
    rw [← hc', hn₁, hL]; omega
  refine ⟨R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit), Λ ⊕ (Unit × H) × ((H × G) × Fin 𝒜.z), inferInstance,
    inferInstance, sum_elim_function approximation_step_frobenius_approximation_convergence (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k), V', Sum.inl, Sum.inl,
    fun o ω => ∑ i, conditional_weight β ld (r o fun i => ω (.inl i)) (fun i : derivation_approximation_framework 𝒜.z H => ω (.inr ((o, i.1), i.2))) i,
    fun v s => .inr (((), v), s), ?_, h_threshold_conv, fun ω hω => good_function_structure_probabilistic_independence_bounds.zero_left_pair hω, fun o => ?_, fun o ω => card_bound_2 o ω,
    fun ω hω => ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, hX]
    apply le_of_eq; ring
  · refine (sum_property (β := β) (ld := ld) ((h_extra_bound_5 o).comp Sum.inl)
      (fun i : derivation_approximation_framework 𝒜.z H => Sum.inr ((o, i.1), i.2))).mono ?_
    omega
  · refine (optimal_upper_bound (β := β) (ld := ld) hω (fun o => r o fun i => ω (.inl i))
      fun o => le_trans (Nat.le_mul_of_pos_left _ (by omega)) (h_log_deriv_eq o _)).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · refine (hrw.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ exp_nilpotent_intertiner) _)).congr fun ω a => ?_
    · rw [show card (Unit × H) = card H by simp]; omega
    · rw [prop_to_field_indicator_mul]
      exact prop_to_field_indicator_iff ⟨fun h => ⟨h.1, fun _ o => h.2 o⟩, fun h => ⟨h.1, fun o => h.2 () o⟩⟩

end sign_decomposition_obstruction

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays

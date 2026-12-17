module

public import Proofs.weighted_product_encoding

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace sign_decomposition_obstruction

section witness_extension
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : valuation_system_axioms (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : gate_structure}

lemma bounded_sum_composition {ν : (R → F) → N} (h : with_gamma_bound Γ c ν) (r : ι → R) (f : ι → N → F → ℕ) (hι : bounded_val_structure z c' ι)
    (hf : ∀ j n t, f j n t ≤ L) : with_gamma_bound Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) :=
  (h.sum' (fun j => some (r j)) f (hι.mono (Nat.le_add_right _ L)) le_rfl
    (fun n b => (sum_le_card_nsmul _ _ _ fun j _ => hf j n _).trans (mul_le_pow_x hι (le_self_pow_sorting_network_permutation_bounds L)))
    (pow_le_pow_of_le_sorting_network_permutation_bounds (c := 0) zero_le)).mono ((mul_le_pow_x (le_self_pow_sorting_network_permutation_bounds 2) le_rfl).trans (pow_le_pow_of_le_sorting_network_permutation_bounds (by omega))) le_rfl

lemma index_set_cardinality : bounded_val_structure z (card H + 4) (derivation_approximation_framework z H) :=
  (bounded_val_structure.finprod_2 (bounded_val_structure.finprod_2 bounded_val_structure.fin (bounded_val_structure.card_le_pow_self H)) (bounded_val_structure.card_le_pow_self (Bool ⊕ Unit))).mono (by simp; omega)

lemma bound_bounded_encoding_sum_decomposition_2 (h β ld : ℕ) (s : optional_bool) : group_side_count h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [group_side_count]

variable {r : (R → F) → ℕ} (hr : with_gamma_bound Γ c r) (monomial_eval_polynomial_representation_degree : derivation_approximation_framework z H → R)
include hr

lemma bounded_sum_explicit : with_gamma_bound Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, conditional_weight β ld (r ω) (fun i => ω (monomial_eval_polynomial_representation_degree i)) i :=
  bounded_sum_composition hr monomial_eval_polynomial_representation_degree (fun i n t => if i.1.1 < n ∧ t = 1 then group_side_count (card H) β ld (bool_unit_to_optional_bool_elim i.2) else 0) index_set_cardinality
    fun i n t => by split_ifs; exacts [bound_bounded_encoding_sum_decomposition_2 .., zero_le]

lemma bounded_valuation_at_index (i : derivation_approximation_framework z H) : with_gamma_bound Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => sqrt_2 (conditional_weight β ld (r ω) fun i => ω (monomial_eval_polynomial_representation_degree i)) i :=
  bounded_sum_composition hr monomial_eval_polynomial_representation_degree (fun i' n t => if Fintype.equivFin _ i' < Fintype.equivFin _ i then
    (if i'.1.1 < n ∧ t = 1 then group_side_count (card H) β ld (bool_unit_to_optional_bool_elim i'.2) else 0) else 0) index_set_cardinality
    fun i n t => by split_ifs; exacts [bound_bounded_encoding_sum_decomposition_2 .., zero_le, zero_le]

lemma bounded_bounded_encoding_sum_decomposition_2 (i : Option (Fin z × H)) : with_gamma_bound Γ (2 * c + 2 * card H + 2000) fun ω => bad_locus (r ω) (fun i => ω (monomial_eval_polynomial_representation_degree i)) i := by
  rcases i with _ | j
  · have h := (hr.haar_measure_def monomial_eval_polynomial_representation_degree (fun i n t => ¬ i.1.1 < n ∧ t = 1) index_set_cardinality).map (· ≠ 0)
    exact (h.mono (by omega)).congr fun ω => by simp [bad_locus]
  · exact ((hr.prod_mk_2 (with_gamma_bound.Sub_prod fun t => with_gamma_bound.mv_to_adjoin (monomial_eval_polynomial_representation_degree (j, t)))).map fun s => j.1 < s.1 ∧ ¬ has_unique_one s.2).mono
      (by simp; omega)

lemma bounded_bounded_encoding_sum_decomposition_3 (fl : G → Equiv.Perm H) (A : H → group_assignment_family 𝓦.W H G β ld) (curry_pair : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : derivation_approximation_framework z H ⊕ Option (Fin z × H)) : with_gamma_bound Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => choice_function_on_sum fl A curry_pair (r ω) (fun i => ω (monomial_eval_polynomial_representation_degree i)) v i := by
  rcases i with i | i
  · exact (((hr.prod_mk_2 (with_gamma_bound.mv_to_adjoin (monomial_eval_polynomial_representation_degree i))).prod_mk_2 (bounded_valuation_at_index (β := β) (ld := ld) hr monomial_eval_polynomial_representation_degree i)).map fun s =>
      lift_assignment_with_offset (z := z) (of_option fl) (fun v w => A i.1.2 (bool_unit_to_optional_bool_elim i.2) v fun l => w (l.map (curry_pair v i.1) id))
        (i.1.1 < s.1.1 ∧ s.1.2 = 1) s.2 v).mono (by omega)
  · exact ((bounded_bounded_encoding_sum_decomposition_2 hr monomial_eval_polynomial_representation_degree i).map fun (s : Prop) (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (is_unit_of_is_unit_submodule (¬ s) : nnreal_weighted_index)).mono (by omega)
end witness_extension

section pair_from_finset
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev sum_elim_function (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim approximation_step_frobenius_approximation_convergence fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma left_injection_preserves_bound {ω} (h : good_function_structure_probabilistic_independence_bounds σ (sum_elim_function approximation_step_frobenius_approximation_convergence U i) ω) : good_function_structure_probabilistic_independence_bounds σ approximation_step_frobenius_approximation_convergence fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)

lemma right_injection_count_bound_bounded_encoding_sum_decomposition {ω} (h : good_function_structure_probabilistic_independence_bounds σ (sum_elim_function approximation_step_frobenius_approximation_convergence U i) ω) (c : Bool) : count_in_set (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, c))

lemma sum_over_index_bounded {ω} (h : good_function_structure_probabilistic_independence_bounds σ (sum_elim_function approximation_step_frobenius_approximation_convergence (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, count_below_r (r o) (fun i : derivation_approximation_framework z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  have k : ∀ o, count_below_r (r o) (fun i : derivation_approximation_framework z H => ω (.inr ((o, i.1), i.2))) ≤
      ∑ c : Bool, count_in_set fun j : Fin z × H => ω (.inr ((o, j), .inl c)) = 1 := fun o =>
    (mono_2 fun _ h => h.2).trans_eq (by simp only [counting_of_eq_sum_indicator]; exact Fintype.sum_prod_type_right _)
  refine (sum_le_sum fun o _ => k o).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ σ fun c _ => ?_).trans_eq (by simp)
  exact (prod_decompose fun u : X' × Fin z × H => ω (.inr (u, .inl c)) = 1).ge.trans (right_injection_count_bound_bounded_encoding_sum_decomposition h c)

lemma sum_squared_bound {β ld : ℕ} {ω} (h : good_function_structure_probabilistic_independence_bounds σ (sum_elim_function approximation_step_frobenius_approximation_convergence (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, conditional_weight β ld (r o) (fun i : derivation_approximation_framework z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  have k := sum_over_index_bounded h r
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 4 * card H * (2 * β * card H) ^ 2 * z *
        count_below_r (r o) fun i : derivation_approximation_framework z H => ω (.inr ((o, i.1), i.2))) := sum_le_sum fun o _ => by
        refine ((Nat.pow_le_pow_left (sum_weighted_bound _) 2).trans add_sq_le).trans ?_
        have := (count_below_r_bound_bool (r := r o) fun i : derivation_approximation_framework z H => ω (.inr ((o, i.1), i.2))).trans
          (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (hr o)))
        generalize count_below_r (r o) (fun i : derivation_approximation_framework z H => ω (.inr ((o, i.1), i.2))) = f at this ⊢
        rw [mul_add, mul_pow _ f]
        have := Nat.mul_le_mul_left (2 * (2 * β * card H) ^ 2 * f) this
        nlinarith
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ k).trans_eq (by ring)) _
end pair_from_finset

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]

def closure_properties_package {W Λ : Type} {z β : ℕ} (curry_pair : H → Fin z × H → Bool × Fin β → Λ) (r : ℕ) (x : H → Λ → W) : Prop :=
  ∀ u : Fin z × H, u.1 < r → ∀ v t, x v (curry_pair v u (true, t)) = x (v + u.2) (curry_pair (v + u.2) u (false, t))

theorem inductive_step_main_bounded_encoding_sum_decomposition_2 (fl : G → Equiv.Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : augmented_filter_structure) (X X' R Λ : Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.option_bool_fin_pair_type → 𝒜.W) → nnreal_weighted_index) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (r : X' → (R → F) → ℕ)
    (curry_pair : H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N' : ℕ), 𝒜.valid_encoding_structure_conditional_midpoint_protocol → 𝒜.k < 𝒜.km →
    group_local_satisfiability 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → main_structure_main_estimates_and_descent 𝒜.P 𝒜.k 𝒜.f approximation_step_frobenius_approximation_convergence V → (∀ o, with_gamma_bound 𝒜.Γ c (r o)) →
    (∀ o κ, c' * r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X * 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c' ≤ 𝒜.nb →
    (∀ κ, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence κ → ∑ o, (r o κ + 1) ≤ N') →
    compatible_valuation_family_structure 𝒜 c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence) V (fun κ a => is_unit_of_is_unit_submodule (q κ a ∧ ∀ o, closure_properties_package curry_pair (r o κ) fun v => a (ε (o, v)))) →
    ∃ (R' Λ' : Type) (_ : Fintype R') (_ : Fintype Λ') (extend_indexed_option : R' → Option (ℕ × Bool))
      (V' : (R' → F) → (𝒜.option_bool_fin_pair_type → 𝒜.W) → nnreal_weighted_index) (ι : R → R') (μ : Λ → Λ') (M : X' → (R' → F) → ℕ)
      (cm : H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R + 3 * card X * 𝒜.z ∧ main_structure_main_estimates_and_descent 𝒜.P (𝒜.k + 1) 𝒜.f extend_indexed_option V' ∧
      (∀ ω, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ extend_indexed_option ω → good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence fun i => ω (ι i)) ∧ (∀ o, with_gamma_bound 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c' * r o fun i => ω (ι i)) ∧
      (∀ ω, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ extend_indexed_option ω → ∑ o, M o ω ^ 2 ≤
        2 * ∑ o, ((r o fun i => ω (ι i)) * card H * (ld + 1)) ^ 2 + c' * (𝒜.z * 𝒜.σ₁)) ∧
      compatible_valuation_family_structure (𝒜.next 1) c' (N + c' * N') (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ extend_indexed_option) V' fun ω (a : X → Λ' → 𝒜.W) =>
        is_unit_of_is_unit_submodule (q (fun i => ω (ι i)) (fun x l => a x (μ l)) ∧
          ∀ o, grothendieck_group (perm_apply_cond fl) (fun _ => M o ω) fun v s => a (ε (o, v)) (cm v s)) := by
  obtain ⟨L, hL⟩ : ∃ L, L = card H * (ld + 1 + 4 * β * card H) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = card H * (card H * card G * L + 4 * card H + 1) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ +
    8 * card H * (2 * β * card H) ^ 2 := ⟨_, rfl⟩
  refine ⟨c', by omega, fun 𝒜 X X' R Λ _ _ _ _ ε approximation_step_frobenius_approximation_convergence V q r curry_pair N N' ok hk hH hR hr hz h1 h2 hN h => ?_⟩
  choose A hA hA' using hH
  have hX : card X = card X' * card H := by rw [← Fintype.card_congr ε, Fintype.card_prod]
  have hU : card (X' × Fin 𝒜.z × H) = card X * 𝒜.z := by simp [hX]; ring
  have coordinate_satisfies_H : 𝒜.z ≤ 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c' := ((pow_one _).ge.trans gamma_weight_function_power_bound).trans (gamma_monotone_bounded_approximation_arrays (by omega))
  obtain ⟨V', hR', s1⟩ := compatible_valuation_family_structure.borel_step (U := X' × Fin 𝒜.z × H) (B := Unit) ok hk hR q
    (fun κ a u => u.2.1 < r u.1 κ → ∀ v t, a (ε (u.1, v)) (curry_pair v u.2 (true, t)) =
      a (ε (u.1, v + u.2.2)) (curry_pair (v + u.2.2) u.2 (false, t)))
    (fun κ a u s => if u.2.1 < r u.1 κ then
      sum_over_theta_product (𝓦 := (𝒜.next 1).augmented_at_level) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (curry_pair v u.2 t)) s else is_unit_of_is_unit_submodule (s = none))
    (fun κ a u => sign_to_pair (u.2.1 < r u.1 κ)
      (sum_over_theta_product (𝓦 := (𝒜.next 1).augmented_at_level) fl (A u.2.2) fun v t => a (ε (u.1, v)) (curry_pair v u.2 t)))
    (fun κ a u => by
      by_cases hu : u.2.1 < r u.1 κ
      · simp only [hu, ite_true, forall_const]
        exact ok.1 ▸ hA u.2.2 fun v t => a (ε (u.1, v)) (curry_pair v u.2 t)
      · simpa only [hu, ite_false, false_imp_iff] using derivation_on_polynomial_ring.entropy_weight 𝒜.p)
    (fun κ a u s => by convert indicator_sum_decomposition _ _ s) (fun κ a u b => both_true_implies_zero _ _) h1
    ((Nat.mul_le_mul_left _ (gamma_monotone_bounded_approximation_arrays (by omega))).trans h2) (hU ▸ (Nat.mul_le_mul_left _ coordinate_satisfies_H).trans h2)
    (h.congr fun κ a => by simp only [prod_ite_eq_ite_all, prop_to_field_indicator_mul, closure_properties_package, Prod.forall])
  let monomial_eval_polynomial_representation_degree : X' → derivation_approximation_framework 𝒜.z H → R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) := fun o i => .inr ((o, i.1), i.2)
  let M : X' → (R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F) → ℕ := fun o ω =>
    ∑ i, conditional_weight β ld (r o fun i => ω (.inl i)) (fun i => ω (monomial_eval_polynomial_representation_degree o i)) i
  have hM : ∀ o ω, M o ω ≤ c' * r o fun i => ω (.inl i) := fun o ω =>
    (sum_weighted_simplified_bound _).trans (Nat.mul_le_mul_right _ (by omega))
  have h_gamma_bound_5 : ∀ o, with_gamma_bound 𝒜.Γ c₁ (M o) := fun o => (bounded_sum_explicit ((hr o).comp Sum.inl) (monomial_eval_polynomial_representation_degree o)).mono (by omega)
  have s2 := compatible_valuation_family_structure.complexity_bound_with_indexed_constraint (𝒜 := 𝒜.next 1) (Q := Unit) (en := perm_apply_cond fl) (c₂ := 2 * card H + card (H × G) + 10)
    (U := (H × G) × Fin 𝒜.z) (C' := derivation_approximation_framework 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (N' := n₁ * N')
    (channel_compatible := fun ω a => is_unit_of_is_unit_submodule (q (fun i => ω (.inl i)) a)) ((bounded_val_structure.finprod_2 (bounded_val_structure.card_le_pow_self _) bounded_val_structure.fin).mono (by omega))
    ((bounded_val_structure.growth_bound_finset_sum index_set_cardinality (show bounded_val_structure 𝒜.z (1 + card H + 0 + 1) (Option (Fin 𝒜.z × H)) by
      rw [bounded_val_structure, Fintype.card_option]
      exact add_le_pow_succ (c := 1 + card H) (c' := 0) (bounded_val_structure.finprod_2 bounded_val_structure.fin (bounded_val_structure.card_le_pow_self H)) (pow_zero _).ge)).mono (by omega))
    (fun _ v o => ε (o, v)) (fun _ _ _ _ h => congrArg Prod.fst (ε.injective h)) id
    (fun _ o v s => (h_gamma_bound_5 o).map fun m => (∃ c, perm_apply_cond fl s.1 c = v) ∧ s.2 < m)
    (fun _ o v i => hc₁ ▸ bounded_bounded_encoding_sum_decomposition_3 (𝓦 := (𝒜.next 1).augmented_at_level) ((hr o).comp Sum.inl) (monomial_eval_polynomial_representation_degree o) fl A curry_pair v i)
    (fun _ o ω => pigeonhole_bound_with_choice (𝓦 := (𝒜.next 1).augmented_at_level) fl A hA' curry_pair (fun i => ω (monomial_eval_polynomial_representation_degree o i)) ((hM o ω).trans (hz ..)))
    (fun ω hω => by
      rw [Fintype.sum_unique, ← hL, ← hn₁, ← mul_sum]
      exact Nat.mul_le_mul_left _ (hN _ (left_injection_preserves_bound hω)))
    (s1.congr fun ω a => by simp only [Fintype.prod_unique, Fintype.prod_prod_type (α₁ := X')]; rfl)
  refine ⟨_, _, _, _, _, V', Sum.inl, Sum.inl, M, fun v s => .inr (((), v), s), ?_, hR', fun ω => left_injection_preserves_bound,
    fun o => (h_gamma_bound_5 o).mono (by omega), hM, fun ω hω => ?_,
    (s2.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)).congr fun ω a => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod _ (Bool ⊕ Unit), hU]; simp; ring_nf; rfl
  · exact (sum_squared_bound hω _ fun o => (Nat.le_mul_of_pos_left _ (by omega)).trans (hz o _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · rw [Fintype.card_prod Unit, Fintype.card_unit]; omega
  · simp only [prop_to_field_indicator_mul, Unique.forall_iff, id]; rfl

end sign_decomposition_obstruction

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays

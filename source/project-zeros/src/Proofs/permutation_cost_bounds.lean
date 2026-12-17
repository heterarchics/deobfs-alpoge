module

public import Proofs.permutation_state_injection
public import Proofs.evaluation_complexity_bound
public import Proofs.efficient_domain_existence

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.group_permutation_cost_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : augmented_filter_structure} {D good_points_density X Λ R : Type} [Fintype D] [Fintype good_points_density] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : bool_prod_fin_succ2 D good_points_density → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : bool_prod_fin_succ2 D good_points_density → X → (R → F) → ℕ} {V : (R → F) → (𝒜.option_bool_fin_pair_type → 𝒜.W) → valuation_and_derivative_properties}

private lemma base_case_z_ge_2 {z : ℕ} [Fact (2 ≤ z)] : cost_structure z (1 + 8) (Fin z × Fin 8) :=
  cost_structure.fin.prod_finite ((cost_structure.c_of_sub_eval (Fin 8)).mono (show card (Fin 8) ≤ 8 by simp))

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (quadruple_with_auxiliary_type D good_points_density × X) × Fin z → Bool ⊕ Unit → R) (o : X)
  (ω : R → F) (g : quadruple_with_auxiliary_type D good_points_density)
def function_from_p (j : Fin z) : weight_support_and_adic_conditions := fun b => ω (bit ((g, o), j) b)
def construction_group_permutation_cost_bounds : sequence_property_preservation :=
  (count_pair (n · · ω) o g, fun row =>
    counting_of_predicate (valid_pair_predicate row (quarter_min (count_pair (n · · ω) o g)) fun j => sign_to_pair (function_from_p bit o ω g j)))
def count_below_r : ℕ :=
  counting_of_predicate fun j : Fin z => j < quarter_min (count_pair (n · · ω) o g) ∧ (sign_to_pair (function_from_p bit o ω g j)).isRight

variable {n} {Γ : growth_data_sorting_network_permutation_bounds (Fin z) z}
lemma main_lemma (hn : ∀ k o, with_gamma_bound Γ c (n k o)) :
    with_gamma_bound Γ (card (quadruple_with_auxiliary_type D good_points_density) * (14 * c + 1400 + 2) + (14 * c + 1400)) (construction_group_permutation_cost_bounds n bit o) := by
  refine with_gamma_bound.iInf_mem_x fun g => ?_
  have hl := (hn (place_indicator_w0 g) o).shifted_pair (hn (map_quadruple_to_restricted_triple_inr g) o)
  refine ((hl.shifted_pair (with_gamma_bound.iInf_mem_x fun row : Bool => hl.cardinality_bound_under_evaluation (fun t => bit ((g, o), t.1))
    (fun t s b => t.1 < quarter_min s ∧ t.2 < side_count row (sign_to_pair b))
    base_case_z_ge_2)).mono ?_).congr
    fun ω => rfl
  simp <;> omega
end data

def strategy_construction (π : D → Equiv.Perm X) (cl : bool_prod_fin_succ2 D good_points_density → Bool → Fin 𝒜.z → Λ)
    (n : bool_prod_fin_succ2 D good_points_density → X → (R → F) → ℕ) (bit : (quadruple_with_auxiliary_type D good_points_density × X) × Fin 𝒜.z → Bool ⊕ Unit → R)
    (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → valuation_and_derivative_properties)
    (ω : R → F) (a : X × sum_type_with_bool_pair D good_points_density → Λ → 𝒜.W) : valuation_and_derivative_properties :=
  of_submodule (shift_erase π cl (n · · ω) a) * ∏ g, ∏ o, weighted_product_sum (𝓦 := 𝒜.augmented_at_level) ψ (quarter_min (count_pair (n · · ω) o g))
    (linear_bound_coefficient cl g (count_pair (n · · ω) o g)) (fun j => sign_to_pair (function_from_p bit o ω g j))
    (∀ j : Fin 𝒜.z, active_validity_condition (j < quarter_min (count_pair (n · · ω) o g)) (function_from_p bit o ω g j))
    fun v => a (pair_map_group_permutation_cost_bounds π g v o)

abbrev option_extension {U : Type} (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (i : ℕ) :
    R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim approximation_step_frobenius_approximation_convergence fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma flat_product_sum_inequality {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → valuation_and_derivative_properties}
    (ok : 𝒜.valid_encoding_structure_conditional_midpoint_protocol) (hk : 𝒜.k < 𝒜.km)
    (hψ : ∀ x, smoothness_data_structure 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : constraint_satisfaction_property 𝒜.P 𝒜.k 𝒜.f approximation_step_frobenius_approximation_convergence V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × sum_type_with_bool_pair D good_points_density) * 𝒜.Γ.S_bound c ≤ 𝒜.nb) (h3 : card ((quadruple_with_auxiliary_type D good_points_density × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : approximation_data_admissible_function_sieve 𝒜 c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence) V fun ω (a : X × sum_type_with_bool_pair D good_points_density → Λ → 𝒜.W) =>
      of_submodule (∀ k o (j : Fin 𝒜.z), j < n k o ω →
        a (perm_cond_apply π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
          a (perm_cond_apply π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', constraint_satisfaction_property 𝒜.P (𝒜.k + 1) 𝒜.f (option_extension (U := (quadruple_with_auxiliary_type D good_points_density × X) × Fin 𝒜.z) approximation_step_frobenius_approximation_convergence (𝒜.P.i₀ + 𝒜.k)) V' ∧
      approximation_data_admissible_function_sieve (𝒜.next 1) c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ (option_extension approximation_step_frobenius_approximation_convergence (𝒜.P.i₀ + 𝒜.k))) V'
        (strategy_construction (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r))
          (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hR', hS⟩ := approximation_data_admissible_function_sieve.nat_cast_shift (U := (quadruple_with_auxiliary_type D good_points_density × X) × Fin 𝒜.z) ok hk hR
    (fun κ => shift_erase π cl (n · · κ)) _
    (fun κ a u => eval_option_sum (fun s => ψ s (feasible_set_def π cl (n · · κ) a u.1.1 u.1.2 u.2))
      (u.2 < quarter_min (count_pair (n · · κ) u.1.2 u.1.1)))
    _
    (fun κ a u => by rw [← ok.1]; exact mellin_act_transfer (hψ _)) (fun _ _ _ => mellin_act_expansion)
    (fun _ _ _ _ => mellin_act_vanishing) h1 h2 h3 (h.congr fun ω a => by
      rw [indicator_prod_eq_forall, prop_to_field_indicator_mul]; exact (prop_to_field_indicator_iff (agreement_iff_symmetry_condition (hn · · ω) a)).symm)
  refine ⟨V', hR', hS.congr fun ω a => ?_⟩
  rw [strategy_construction, Fintype.prod_prod_type (α₁ := quadruple_with_auxiliary_type D good_points_density × X),
    Fintype.prod_prod_type (α₁ := quadruple_with_auxiliary_type D good_points_density)]
  congr 1
  exact prod_congr rfl fun g _ => prod_congr rfl fun o _ => (product_over_fin_z_equals_partition (𝓦 := 𝒜.augmented_at_level) _).symm

variable {bit : (quadruple_with_auxiliary_type D good_points_density × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

private lemma count_times_four_le_degree_bound {z : ℕ} [Fact (2 ≤ z)] (n bit) (ω : R → F) (o : X) (g : quadruple_with_auxiliary_type D good_points_density) :
    quarter_min (construction_group_permutation_cost_bounds (z := z) n bit o ω g).1 * 4 ≤ n (place_indicator_w0 g) o ω :=
  (bound_on_shift_function o g).1

lemma measure_bound_for_constructed_function (A : assignment_family 𝒜.W) (o : X) (hμ : with_gamma_bound 𝒜.Γ c₁ (construction_group_permutation_cost_bounds n bit o)) (g : quadruple_with_auxiliary_type D good_points_density) (v : Fin 4)
    (j : Option (Fin 𝒜.z)) :
    with_gamma_bound 𝒜.Γ (19 * c₁ + 6000) fun ω => entry_selector (𝓦 := 𝒜.augmented_at_level) A (!opt (construction_group_permutation_cost_bounds n bit o ω))
      (quarter_min (count_pair (n · · ω) o g)) (linear_bound_coefficient cl g (count_pair (n · · ω) o g)) (fun j => sign_to_pair (function_from_p bit o ω g j))
      (∀ j : Fin 𝒜.z, active_validity_condition (j < quarter_min (count_pair (n · · ω) o g)) (function_from_p bit o ω g j)) v j := by
  rcases j with _ | j
  · refine ((hμ.cardinality_bound_under_evaluation (fun j : Fin 𝒜.z => bit ((g, o), j))
      (fun j μ b => ¬ active_validity_condition (j < quarter_min (μ g).1) b) cost_structure.fin).map
        fun m (_ : Λ ⊕ Bool × Fin 𝒜.z → 𝒜.W) => (of_submodule (m = 0) : valuation_and_derivative_properties)).mono ?_ |>.congr
      fun ω => funext fun w => ?_
    · simp <;> omega
    exact prop_to_field_indicator_iff (by simp [Finset.eq_empty_iff_forall_notMem] <;> rfl)
  refine (((with_gamma_bound.iInf_mem_x fun i : Fin 8 => hμ.cardinality_bound_under_evaluation (fun t => bit ((g, o), t.1))
    (fun t μ b => (t.1 < quarter_min (μ g).1 ∧ t.2 < side_count (!opt μ) (sign_to_pair b)) ∧
      Fintype.equivFin _ t < Fintype.equivFin _ (j, i))
    base_case_z_ge_2).shifted_pair hμ).shifted_pair
    (with_gamma_bound.approx_index_embedding fun b => bit ((g, o), j) b)).map (fun x =>
      local_constraint_value (𝓦 := 𝒜.augmented_at_level) A (!opt x.1.2) (quarter_min (x.1.2 g).1) (linear_bound_coefficient cl g (x.1.2 g).1) v j (sign_to_pair x.2)
        x.1.1) |>.mono ?_ |>.congr fun ω => ?_
  · simp <;> omega
  simp only [entry_selector, Option.elim]
  congr 1
  funext i
  unfold rank_in_subset
  congr 1
  ext
  simp only [Finset.mem_filter]
  rfl

lemma row_update_pair {A : assignment_family 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → valuation_and_derivative_properties}
    (hA : ∀ row s side, 𝒜.augmented_predicate _ (A row s side))
    (hψ : ∀ row s x, ψ s x =
      ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (four_element_index row side p.1) p.2) θ))
    (hμ : ∀ o, with_gamma_bound 𝒜.Γ c₁ (construction_group_permutation_cost_bounds n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : approximation_data_admissible_function_sieve 𝒜 c N G V (strategy_construction π cl n bit ψ)) :
    approximation_data_admissible_function_sieve 𝒜 (c + card (quadruple_with_auxiliary_type D good_points_density × Fin 4) + (19 * c₁ + 6000) + 3 + 2)
      (N + (13 * B + 4 * card (quadruple_with_auxiliary_type D good_points_density) * card X)) G V
      fun ω a => of_submodule (consistency_property π cl (n · · ω) (construction_group_permutation_cost_bounds n bit · ω) (fun o => opt (construction_group_permutation_cost_bounds n bit o ω)) a) := by
  have hz : 2 ≤ 𝒜.z := Fact.out
  have hC : cost_structure 𝒜.z (2 + 1) (Option (Fin 𝒜.z)) := by
    unfold cost_structure
    rw [show card (Option (Fin 𝒜.z)) = 𝒜.z + 1 by simp,
      show 𝒜.z ^ (2 + 1) = 𝒜.z * 𝒜.z * 𝒜.z by ring]
    exact le_trans (by omega) (Nat.mul_le_mul (Nat.mul_le_mul hz hz) le_rfl)
  refine (approximation_data_admissible_function_sieve.congruence_with_auxiliary_decomposition (((cost_structure.c_of_sub_eval Bool).mono (show card Bool ≤ 2 by simp)).prod_finite cost_structure.fin) hC (pair_map_group_permutation_cost_bounds π)
    (injection_of_pi_g π) (fun g o v u =>
      ((hμ o).map fun μ => valid_index_pair (quarter_min (μ g).1) ((μ g).2 (!opt μ)) v u).mono (by omega))
    (fun g o v => measure_bound_for_constructed_function A o (hμ o) g v)
    (fun g o ω => psi_satisfies_constraint_system (hA _) (hψ _) (by
      show 8 * quarter_min (construction_group_permutation_cost_bounds n bit o ω g).1 ≤ _; have := count_times_four_le_degree_bound n bit ω o g; have := hn (place_indicator_w0 g) o ω; omega)
      _ _ _)
    (fun ω hω => ?_) h).congr fun ω a => (prop_to_field_indicator_mul _ _).symm
  calc _ ≤ ∑ g : quadruple_with_auxiliary_type D good_points_density, ∑ o, (13 * n (place_indicator_w0 g) o ω + 4) :=
        sum_le_sum fun g _ => sum_le_sum fun o _ => by
          have := count_times_four_le_degree_bound n bit ω o g; omega
    _ ≤ _ := by
        have := hB ω hω; rw [sum_decomposition_over_index_set] at this
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]; ring_nf; omega

lemma measure_bound_for_composite_construction {μ : X → (R → F) → quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation} {op : X → (R → F) → Bool}
    (hn : ∀ k o, with_gamma_bound 𝒜.Γ c₁ (n k o)) (hμ : ∀ o, with_gamma_bound 𝒜.Γ c₁ (μ o)) (ho : ∀ o, with_gamma_bound 𝒜.Γ c₁ (op o))
    (q p o) :
    with_gamma_bound 𝒜.Γ (card (restricted_triple_subtype D good_points_density) * (c₁ + 2) + 3 * c₁ + 4) fun ω =>
      norm_cone_card_bound π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · refine ((((with_gamma_bound.iInf_mem_x fun k' : restricted_triple_subtype D good_points_density => hn k' o).shifted_pair (ho o)).shifted_pair (ho (π k.1.1 o))).map
      fun x => extended_state_from_m cl x.1.1 x.1.2 x.2 k p).mono ?_
    omega
  · refine (((hμ o).shifted_pair (ho o)).map fun x => indexed_tuple_construction cl x.1 x.2 g p).mono ?_
    omega

lemma complexity_bound_with_equality_constraint {μ : X → (R → F) → quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation} {op : X → (R → F) → Bool} (ho : ∀ o, with_gamma_bound 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = count_pair (n · · ω) o g)
    (h : approximation_data_admissible_function_sieve 𝒜 c N G V fun ω a => of_submodule (consistency_property π cl (n · · ω) (μ · ω) (op · ω) a)) :
    approximation_data_admissible_function_sieve 𝒜 (card (sum_type_with_bool_pair D good_points_density × sum_type_with_bool_pair D good_points_density) + c + 2 * c₁ + 414) N G V
      fun ω (a : X → galois_orbit_finiteness_2 D good_points_density Λ 𝒜.z → 𝒜.W) =>
      of_submodule (∀ q o p (j : Fin 𝒜.z), j < (norm_cone_card_bound π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (perm_action_def π q (norm_cone_card_bound π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((norm_cone_card_bound π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (perm_action_def π q (norm_cone_card_bound π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((norm_cone_card_bound π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) := by
  refine (approximation_data_admissible_function_sieve.pair_equiv_fin_mul h (fun ω x => triple_split_construction π (op x.1 ω) x) (fun y => ((perm_from_sum_elim π y.2.2)⁻¹ y.1, y.2.1))
    (fun ω x => by simp [triple_split_construction]) fun y => (ho _).map fun b => triple_split_construction π b _ = y).congr fun ω a =>
      prop_to_field_indicator_iff (pairwise_balance_equivalence (fun o g => hμ o ω g) a)

section good
variable {U : Type} [Fintype U] {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {i σ : ℕ}
  {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma sigma_bound_preserved_under_inl (h : good_function_structure_probabilistic_independence_bounds σ (option_extension approximation_step_frobenius_approximation_convergence i) ω) : good_function_structure_probabilistic_independence_bounds σ approximation_step_frobenius_approximation_convergence fun r => ω (.inl r) := good_function_structure_probabilistic_independence_bounds.zero_left_pair h
lemma sigma_bound_for_inr_with_bool (h : good_function_structure_probabilistic_independence_bounds σ (option_extension approximation_step_frobenius_approximation_convergence i) ω) (b : Bool) :
    counting_of_predicate (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun u hu => by simpa using hu)
    fun u _ v _ e => by simpa using e) (h (i, b))
end good

lemma z_sigma_le_w_unit {σ : ℕ} {ω : R → F} (h : ∀ b, counting_of_predicate (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, count_below_r n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have hf : ∀ b, ∑ o, ∑ g, counting_of_predicate (fun j => ω (bit ((g, o), j) (.inl b)) = 1) ≤ σ := fun b => by
    have := h b; rwa [count_product_decomposition, Fintype.sum_prod_type (α₁ := quadruple_with_auxiliary_type D good_points_density), sum_comm] at this
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * ∑ b, counting_of_predicate fun j => ω (bit ((g, o), j) (.inl b)) = 1 :=
        sum_le_sum fun o _ => sum_le_sum fun g _ => by
          rw [sq]
          refine Nat.mul_le_mul ((count_monotonicity (q := fun _ => True) fun _ _ => trivial).trans_eq
            (by simp))
            ((counting_of_surjective_bound (q := fun t : Bool × Fin 𝒜.z => ω (bit ((g, o), t.2) (.inl t.1)) = 1)
              Prod.snd fun j hj => ?_).trans_eq (count_product_decomposition _))
          exact (right_component_nonvanishing hj.2).elim (⟨(false, j), ·, rfl⟩) (⟨(true, j), ·, rfl⟩)
    _ ≤ 2 * (𝒜.z * σ) := by
        simp only [Fintype.sum_bool, mul_add, sum_add_distrib, ← mul_sum]
        nlinarith [hf true, hf false]

lemma weighted_sum_of_squares_bound_group_permutation_cost_bounds {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, counting_of_predicate (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((norm_cone_card_bound π cl (n · · ω) (construction_group_permutation_cost_bounds n bit · ω) (fun o => opt (construction_group_permutation_cost_bounds n bit o ω)) q p o).step_filtration_upper : ℝ))
      ^ 2 / summand_weight q ≤
      (1 + δ) * (Ψ / 640 + card (quadruple_with_auxiliary_type D good_points_density) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have hH : ∑ o, ∑ g, (count_below_r n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast z_sigma_le_w_unit h
  rw [sum_comm] at hΨ ⊢
  simp only [weighted_squared_sum_identity_group_permutation_cost_bounds]
  calc _ ≤ ∑ o, ((1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (quadruple_with_auxiliary_type D good_points_density)) +
          (1 + δ⁻¹) * ∑ g, (count_below_r n bit o ω g : ℝ) ^ 2) := sum_le_sum fun o _ => by
        have := approximation_ratio_bound_group_permutation_cost_bounds hδ (construction_group_permutation_cost_bounds n bit o ω) (count_below_r n bit o ω) fun g =>
          relation_for_row (by have := count_times_four_le_degree_bound n bit ω o g; have := hn (place_indicator_w0 g) o; omega) _
        rw [sum_decomposition_over_index_set]
        simp only [construction_group_permutation_cost_bounds, count_pair] at this ⊢
        nlinarith [mul_nonneg hδ.le (sum_nonneg fun (k : restricted_triple_subtype D good_points_density) (_ : k ∈ univ) =>
          sq_nonneg (n k o ω : ℝ))]
    _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left hΨ hδ.le,
          mul_le_mul_of_nonneg_left hH (inv_pos.2 hδ).le]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.group_permutation_cost_bounds

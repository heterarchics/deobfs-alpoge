module

public import Proofs.permutation_state_injection
public import Proofs.evaluation_complexity_bound
public import Proofs.efficient_domain_existence

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.germ_abbrev
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : augmented_filter_structure} {D automorphic_data_structure_automorphic_equivariance_bounds X Λ R : Type} [Fintype D] [Fintype automorphic_data_structure_automorphic_equivariance_bounds] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : decomposition_data_weight_decomposition_proximity D automorphic_data_structure_automorphic_equivariance_bounds → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : decomposition_data_weight_decomposition_proximity D automorphic_data_structure_automorphic_equivariance_bounds → X → (R → F) → ℕ} {V : (R → F) → (𝒜.auxiliary_structure_hypotheses_transcendence_flatness_framework → 𝒜.W) → p_adic_condition}

private lemma base_case_z_ge_2 {z : ℕ} [Fact (2 ≤ z)] : theta_function_properties_trace_identities_and_valuation_bounds z (1 + 8) (Fin z × Fin 8) :=
  theta_function_properties_trace_identities_and_valuation_bounds.fin.height_prod_le ((theta_function_properties_trace_identities_and_valuation_bounds.ring_hom_agreement_on_vanishing_elements (Fin 8)).mono (show card (Fin 8) ≤ 8 by simp))

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds × X) × Fin z → Bool ⊕ Unit → R) (o : X)
  (ω : R → F) (g : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds)
def function_from_p (j : Fin z) : filtration_structure_filtration_weight_decomposition := fun b => ω (bit ((g, o), j) b)
def filter_mul_step : is_homomorphism_on :=
  (count_pair (n · · ω) o g, fun row =>
    count_in_set (valid_pair_predicate row (quarter_min (count_pair (n · · ω) o g)) fun j => sign_to_pair (function_from_p bit o ω g j)))
def count_below_r : ℕ :=
  count_in_set fun j : Fin z => j < quarter_min (count_pair (n · · ω) o g) ∧ (sign_to_pair (function_from_p bit o ω g j)).isRight

variable {n} {Γ : growth_data_sorting_network_permutation_bounds (Fin z) z}
lemma main_lemma (hn : ∀ k o, with_gamma_bound Γ c (n k o)) :
    with_gamma_bound Γ (card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) * (14 * c + 1400 + 2) + (14 * c + 1400)) (filter_mul_step n bit o) := by
  refine with_gamma_bound.iInf_mem_x fun g => ?_
  have hl := (hn (origin_point g) o).pair_height_add (hn (single_index g) o)
  refine ((hl.pair_height_add (with_gamma_bound.iInf_mem_x fun row : Bool => hl.cardinality_bound_under_evaluation (fun t => bit ((g, o), t.1))
    (fun t s b => t.1 < quarter_min s ∧ t.2 < side_count row (sign_to_pair b))
    base_case_z_ge_2)).mono ?_).congr
    fun ω => rfl
  simp <;> omega
end data

def strategy_construction (π : D → Equiv.Perm X) (cl : decomposition_data_weight_decomposition_proximity D automorphic_data_structure_automorphic_equivariance_bounds → Bool → Fin 𝒜.z → Λ)
    (n : decomposition_data_weight_decomposition_proximity D automorphic_data_structure_automorphic_equivariance_bounds → X → (R → F) → ℕ) (bit : (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds × X) × Fin 𝒜.z → Bool ⊕ Unit → R)
    (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → p_adic_condition)
    (ω : R → F) (a : X × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds → Λ → 𝒜.W) : p_adic_condition :=
  lift_equiv (def_complement_element π cl (n · · ω) a) * ∏ g, ∏ o, weighted_product_sum (𝓦 := 𝒜.augmented_at_level) ψ (quarter_min (count_pair (n · · ω) o g))
    (linear_bound_coefficient cl g (count_pair (n · · ω) o g)) (fun j => sign_to_pair (function_from_p bit o ω g j))
    (∀ j : Fin 𝒜.z, admissible_moduli (j < quarter_min (count_pair (n · · ω) o g)) (function_from_p bit o ω g j))
    fun v => a (pair_map_group_permutation_cost_bounds π g v o)

abbrev option_extension {U : Type} (scaled_ker_projection : R → Option (ℕ × Bool)) (i : ℕ) :
    R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim scaled_ker_projection fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma three_term_max_bound {scaled_ker_projection : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → p_adic_condition}
    (ok : 𝒜.base_change_data) (hk : 𝒜.k < 𝒜.km)
    (hψ : ∀ x, principal_element_conditions 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : main_data_structure_sieve_bilinear_intersection_axioms_2 𝒜.P 𝒜.k 𝒜.f scaled_ker_projection V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) * 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ 𝒜.nb) (h3 : card ((hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ scaled_ker_projection) V fun ω (a : X × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds → Λ → 𝒜.W) =>
      lift_equiv (∀ k o (j : Fin 𝒜.z), j < n k o ω →
        a (perm_cond_apply π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
          a (perm_cond_apply π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', main_data_structure_sieve_bilinear_intersection_axioms_2 𝒜.P (𝒜.k + 1) 𝒜.f (option_extension (U := (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds × X) × Fin 𝒜.z) scaled_ker_projection (𝒜.P.i₀ + 𝒜.k)) V' ∧
      good_tuple_structure_polynomial_representation_and_determinant_solvers (𝒜.next 1) c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ (option_extension scaled_ker_projection (𝒜.P.i₀ + 𝒜.k))) V'
        (strategy_construction (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r))
          (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hR', hS⟩ := good_tuple_structure_polynomial_representation_and_determinant_solvers.approximate_function (U := (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds × X) × Fin 𝒜.z) ok hk hR
    (fun κ => def_complement_element π cl (n · · κ)) _
    (fun κ a u => block_embed (fun s => ψ s (feasible_set_def π cl (n · · κ) a u.1.1 u.1.2 u.2))
      (u.2 < quarter_min (count_pair (n · · κ) u.1.2 u.1.1)))
    _
    (fun κ a u => by rw [← ok.1]; exact mellin_act_transfer (hψ _)) (fun _ _ _ => mellin_act_expansion)
    (fun _ _ _ _ => mellin_act_vanishing) h1 h2 h3 (h.congr fun ω a => by
      rw [indicator_prod_eq_forall, prop_to_field_indicator_mul]; exact (prop_to_field_indicator_iff (agreement_iff_symmetry_condition (hn · · ω) a)).symm)
  refine ⟨V', hR', hS.congr fun ω a => ?_⟩
  rw [strategy_construction, Fintype.prod_prod_type (α₁ := hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds × X),
    Fintype.prod_prod_type (α₁ := hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds)]
  congr 1
  exact prod_congr rfl fun g _ => prod_congr rfl fun o _ => (product_over_fin_z_equals_partition (𝓦 := 𝒜.augmented_at_level) _).symm

variable {bit : (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

private lemma toAffine_a4_eq_phi_a4 {z : ℕ} [Fact (2 ≤ z)] (n bit) (ω : R → F) (o : X) (g : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) :
    quarter_min (filter_mul_step (z := z) n bit o ω g).1 * 4 ≤ n (origin_point g) o ω :=
  (bound_on_shift_function o g).1

lemma measure_bound_for_constructed_function (A : assignment_family 𝒜.W) (o : X) (hμ : with_gamma_bound 𝒜.Γ c₁ (filter_mul_step n bit o)) (g : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) (v : Fin 4)
    (j : Option (Fin 𝒜.z)) :
    with_gamma_bound 𝒜.Γ (19 * c₁ + 6000) fun ω => entry_selector (𝓦 := 𝒜.augmented_at_level) A (!opt (filter_mul_step n bit o ω))
      (quarter_min (count_pair (n · · ω) o g)) (linear_bound_coefficient cl g (count_pair (n · · ω) o g)) (fun j => sign_to_pair (function_from_p bit o ω g j))
      (∀ j : Fin 𝒜.z, admissible_moduli (j < quarter_min (count_pair (n · · ω) o g)) (function_from_p bit o ω g j)) v j := by
  rcases j with _ | j
  · refine ((hμ.cardinality_bound_under_evaluation (fun j : Fin 𝒜.z => bit ((g, o), j))
      (fun j μ b => ¬ admissible_moduli (j < quarter_min (μ g).1) b) theta_function_properties_trace_identities_and_valuation_bounds.fin).map
        fun m (_ : Λ ⊕ Bool × Fin 𝒜.z → 𝒜.W) => (lift_equiv (m = 0) : p_adic_condition)).mono ?_ |>.congr
      fun ω => funext fun w => ?_
    · simp <;> omega
    exact prop_to_field_indicator_iff (by simp [Finset.eq_empty_iff_forall_notMem] <;> rfl)
  refine (((with_gamma_bound.iInf_mem_x fun i : Fin 8 => hμ.cardinality_bound_under_evaluation (fun t => bit ((g, o), t.1))
    (fun t μ b => (t.1 < quarter_min (μ g).1 ∧ t.2 < side_count (!opt μ) (sign_to_pair b)) ∧
      Fintype.equivFin _ t < Fintype.equivFin _ (j, i))
    base_case_z_ge_2).pair_height_add hμ).pair_height_add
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

lemma row_update_pair {A : assignment_family 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → p_adic_condition}
    (hA : ∀ row s side, 𝒜.shift_le_x _ (A row s side))
    (hψ : ∀ row s x, ψ s x =
      ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (four_element_index row side p.1) p.2) θ))
    (hμ : ∀ o, with_gamma_bound 𝒜.Γ c₁ (filter_mul_step n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c N G V (strategy_construction π cl n bit ψ)) :
    good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 (c + card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds × Fin 4) + (19 * c₁ + 6000) + 3 + 2)
      (N + (13 * B + 4 * card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) * card X)) G V
      fun ω a => lift_equiv (consistency_property π cl (n · · ω) (filter_mul_step n bit · ω) (fun o => opt (filter_mul_step n bit o ω)) a) := by
  have hz : 2 ≤ 𝒜.z := Fact.out
  have hC : theta_function_properties_trace_identities_and_valuation_bounds 𝒜.z (2 + 1) (Option (Fin 𝒜.z)) := by
    unfold theta_function_properties_trace_identities_and_valuation_bounds
    rw [show card (Option (Fin 𝒜.z)) = 𝒜.z + 1 by simp,
      show 𝒜.z ^ (2 + 1) = 𝒜.z * 𝒜.z * 𝒜.z by ring]
    exact le_trans (by omega) (Nat.mul_le_mul (Nat.mul_le_mul hz hz) le_rfl)
  refine (good_tuple_structure_polynomial_representation_and_determinant_solvers.congruence_with_auxiliary_decomposition (((theta_function_properties_trace_identities_and_valuation_bounds.ring_hom_agreement_on_vanishing_elements Bool).mono (show card Bool ≤ 2 by simp)).height_prod_le theta_function_properties_trace_identities_and_valuation_bounds.fin) hC (pair_map_group_permutation_cost_bounds π)
    (injection_of_pi_g π) (fun g o v u =>
      ((hμ o).map fun μ => valid_index_pair (quarter_min (μ g).1) ((μ g).2 (!opt μ)) v u).mono (by omega))
    (fun g o v => measure_bound_for_constructed_function A o (hμ o) g v)
    (fun g o ω => psi_satisfies_constraint_system (hA _) (hψ _) (by
      show 8 * quarter_min (filter_mul_step n bit o ω g).1 ≤ _; have := toAffine_a4_eq_phi_a4 n bit ω o g; have := hn (origin_point g) o ω; omega)
      _ _ _)
    (fun ω hω => ?_) h).congr fun ω a => (prop_to_field_indicator_mul _ _).symm
  calc _ ≤ ∑ g : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds, ∑ o, (13 * n (origin_point g) o ω + 4) :=
        sum_le_sum fun g _ => sum_le_sum fun o _ => by
          have := toAffine_a4_eq_phi_a4 n bit ω o g; omega
    _ ≤ _ := by
        have := hB ω hω; rw [sum_decomposition_over_index_set] at this
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]; ring_nf; omega

lemma measure_bound_for_composite_construction {μ : X → (R → F) → hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds → is_homomorphism_on} {op : X → (R → F) → Bool}
    (hn : ∀ k o, with_gamma_bound 𝒜.Γ c₁ (n k o)) (hμ : ∀ o, with_gamma_bound 𝒜.Γ c₁ (μ o)) (ho : ∀ o, with_gamma_bound 𝒜.Γ c₁ (op o))
    (q p o) :
    with_gamma_bound 𝒜.Γ (card (m_def D automorphic_data_structure_automorphic_equivariance_bounds) * (c₁ + 2) + 3 * c₁ + 4) fun ω =>
      extract_witness_from_existential_bounded_field_degree_framework π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · refine ((((with_gamma_bound.iInf_mem_x fun k' : m_def D automorphic_data_structure_automorphic_equivariance_bounds => hn k' o).pair_height_add (ho o)).pair_height_add (ho (π k.1.1 o))).map
      fun x => extended_state_from_m cl x.1.1 x.1.2 x.2 k p).mono ?_
    omega
  · refine (((hμ o).pair_height_add (ho o)).map fun x => indexed_tuple_construction cl x.1 x.2 g p).mono ?_
    omega

lemma complexity_bound_with_equality_constraint {μ : X → (R → F) → hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds → is_homomorphism_on} {op : X → (R → F) → Bool} (ho : ∀ o, with_gamma_bound 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = count_pair (n · · ω) o g)
    (h : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c N G V fun ω a => lift_equiv (consistency_property π cl (n · · ω) (μ · ω) (op · ω) a)) :
    good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 (card (good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) + c + 2 * c₁ + 414) N G V
      fun ω (a : X → LT_condition_structure D automorphic_data_structure_automorphic_equivariance_bounds Λ 𝒜.z → 𝒜.W) =>
      lift_equiv (∀ q o p (j : Fin 𝒜.z), j < (extract_witness_from_existential_bounded_field_degree_framework π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (eval_theta π q (extract_witness_from_existential_bounded_field_degree_framework π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((extract_witness_from_existential_bounded_field_degree_framework π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (eval_theta π q (extract_witness_from_existential_bounded_field_degree_framework π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((extract_witness_from_existential_bounded_field_degree_framework π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) := by
  refine (good_tuple_structure_polynomial_representation_and_determinant_solvers.valuation_subring_from_prime_ideal_valuation_galois_descent h (fun ω x => triple_split_construction π (op x.1 ω) x) (fun y => ((perm_from_sum_elim π y.2.2)⁻¹ y.1, y.2.1))
    (fun ω x => by simp [triple_split_construction]) fun y => (ho _).map fun b => triple_split_construction π b _ = y).congr fun ω a =>
      prop_to_field_indicator_iff (pairwise_balance_equivalence (fun o g => hμ o ω g) a)

section good
variable {U : Type} [Fintype U] {scaled_ker_projection : R → Option (ℕ × Bool)} {i σ : ℕ}
  {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma sigma_bound_preserved_under_inl (h : good_function_structure_probabilistic_independence_bounds σ (option_extension scaled_ker_projection i) ω) : good_function_structure_probabilistic_independence_bounds σ scaled_ker_projection fun r => ω (.inl r) := good_function_structure_probabilistic_independence_bounds.zero_left_pair h
lemma sigma_bound_for_inr_with_bool (h : good_function_structure_probabilistic_independence_bounds σ (option_extension scaled_ker_projection i) ω) (b : Bool) :
    count_in_set (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun u hu => by simpa using hu)
    fun u _ v _ e => by simpa using e) (h (i, b))
end good

lemma z_sigma_le_w_unit {σ : ℕ} {ω : R → F} (h : ∀ b, count_in_set (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, count_below_r n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have hf : ∀ b, ∑ o, ∑ g, count_in_set (fun j => ω (bit ((g, o), j) (.inl b)) = 1) ≤ σ := fun b => by
    have := h b; rwa [count_product_decomposition, Fintype.sum_prod_type (α₁ := hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds), sum_comm] at this
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * ∑ b, count_in_set fun j => ω (bit ((g, o), j) (.inl b)) = 1 :=
        sum_le_sum fun o _ => sum_le_sum fun g _ => by
          rw [sq]
          refine Nat.mul_le_mul ((count_monotonicity (q := fun _ => True) fun _ _ => trivial).trans_eq
            (by simp))
            ((le_k_sq (q := fun t : Bool × Fin 𝒜.z => ω (bit ((g, o), t.2) (.inl t.1)) = 1)
              Prod.snd fun j hj => ?_).trans_eq (count_product_decomposition _))
          exact (right_component_nonvanishing hj.2).elim (⟨(false, j), ·, rfl⟩) (⟨(true, j), ·, rfl⟩)
    _ ≤ 2 * (𝒜.z * σ) := by
        simp only [Fintype.sum_bool, mul_add, sum_add_distrib, ← mul_sum]
        nlinarith [hf true, hf false]

lemma weighted_sum_of_squares_bound_group_permutation_cost_bounds {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, count_in_set (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((extract_witness_from_existential_bounded_field_degree_framework π cl (n · · ω) (filter_mul_step n bit · ω) (fun o => opt (filter_mul_step n bit o ω)) q p o).p_in_weight_set : ℝ))
      ^ 2 / summand_weight q ≤
      (1 + δ) * (Ψ / 640 + card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have hH : ∑ o, ∑ g, (count_below_r n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast z_sigma_le_w_unit h
  rw [sum_comm] at hΨ ⊢
  simp only [weighted_squared_sum_identity_group_permutation_cost_bounds]
  calc _ ≤ ∑ o, ((1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds)) +
          (1 + δ⁻¹) * ∑ g, (count_below_r n bit o ω g : ℝ) ^ 2) := sum_le_sum fun o _ => by
        have := approximation_ratio_bound_group_permutation_cost_bounds hδ (filter_mul_step n bit o ω) (count_below_r n bit o ω) fun g =>
          relation_for_row (by have := toAffine_a4_eq_phi_a4 n bit ω o g; have := hn (origin_point g) o; omega) _
        rw [sum_decomposition_over_index_set]
        simp only [filter_mul_step, count_pair] at this ⊢
        nlinarith [mul_nonneg hδ.le (sum_nonneg fun (k : m_def D automorphic_data_structure_automorphic_equivariance_bounds) (_ : k ∈ univ) =>
          sq_nonneg (n k o ω : ℝ))]
    _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left hΨ hδ.le,
          mul_le_mul_of_nonneg_left hH (inv_pos.2 hδ).le]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.germ_abbrev

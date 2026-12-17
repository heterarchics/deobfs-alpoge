module

public import Proofs.state_type_pair_map
public import Proofs.bounded_complexity_extension
public import Proofs.efficient_domain_existence

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.group_permutation_cost_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : augmented_filter_structure} {D good_points_density X Λ R : Type} [Fintype D] [Fintype good_points_density] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : bool_prod_fin_succ2 D good_points_density → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : bool_prod_fin_succ2 D good_points_density → X → (R → F) → ℕ} {V : (R → F) → (𝒜.option_bool_fin_pair_type → 𝒜.W) → nnreal_weighted_index}

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (quadruple_with_auxiliary_type D good_points_density × X) × Fin z → Bool ⊕ Unit → R) (o : X) (ω : R → F) (g : quadruple_with_auxiliary_type D good_points_density)
def function_from_p (j : Fin z) : weight_support_and_adic_conditions := fun b => ω (bit ((g, o), j) b)
def element_construction_group_permutation_cost_bounds : sequence_property_preservation :=
  (count_pair (n · · ω) o g, fun row => count_in_set (valid_pair_predicate row (span_2 (count_pair (n · · ω) o g)) fun j => sign_to_pair (function_from_p bit o ω g j)))
def count_below_r : ℕ := count_in_set fun j : Fin z => j < span_2 (count_pair (n · · ω) o g) ∧ (sign_to_pair (function_from_p bit o ω g j)).isRight

variable {n} {Γ : growth_data_sorting_network_permutation_bounds (Fin z) z}
lemma bound_for_group_permutation_cost_bounds (hn : ∀ k o, with_gamma_bound Γ c (n k o)) :
    with_gamma_bound Γ (card (quadruple_with_auxiliary_type D good_points_density) * (14 * c + 1400 + 2) + (14 * c + 1400)) (element_construction_group_permutation_cost_bounds n bit o) := by
  refine with_gamma_bound.Sub_prod fun g => ?_
  have len : with_gamma_bound Γ _ fun ω => count_pair (n · · ω) o g := (hn (map_quadruple_to_restricted_triple_inl g) o).shifted_pair (hn (map_quadruple_to_restricted_triple_inr g) o)
  exact (len.shifted_pair (with_gamma_bound.Sub_prod fun row => len.bounded_complexity_composition (fun t : Fin z × Fin 8 => bit ((g, o), t.1))
    (fun t s b => t.1 < span_2 s ∧ t.2 < side_count row (sign_to_pair b)) (cost_structure.fin.finset_prod_x (cost_structure.card_le_pow_self _)))).mono (by simp; omega)
end data

def complex_product_construction (π : D → Equiv.Perm X) (cl : bool_prod_fin_succ2 D good_points_density → Bool → Fin 𝒜.z → Λ) (n : bool_prod_fin_succ2 D good_points_density → X → (R → F) → ℕ)
    (bit : (quadruple_with_auxiliary_type D good_points_density × X) × Fin 𝒜.z → Bool ⊕ Unit → R) (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → nnreal_weighted_index)
    (ω : R → F) (a : X × sum_type_with_bool_pair D good_points_density → Λ → 𝒜.W) : nnreal_weighted_index :=
  ite_one_zero (lower_step_map π cl (n · · ω) a) * ∏ g, ∏ o, product_over_columns_group_permutation_cost_bounds (𝓦 := 𝒜.augmented_at_level) ψ (span_2 (count_pair (n · · ω) o g))
    (shifted_cl_index cl g (count_pair (n · · ω) o g)) (fun j => sign_to_pair (function_from_p bit o ω g j))
    (∀ j : Fin 𝒜.z, active_validity_condition (j < span_2 (count_pair (n · · ω) o g)) (function_from_p bit o ω g j)) fun v => a (pair_map_group_permutation_cost_bounds π g v o)

abbrev extend_indexed_option {U : Type} (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim approximation_step_frobenius_approximation_convergence fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma inductive_step_extension {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → nnreal_weighted_index} (ok : 𝒜.valid_encoding_structure_conditional_midpoint_protocol)
    (hk : 𝒜.k < 𝒜.km) (hψ : ∀ x, derivation_on_polynomial_ring 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : generalized_approx_predicate 𝒜.P 𝒜.k 𝒜.f approximation_step_frobenius_approximation_convergence V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × sum_type_with_bool_pair D good_points_density) * 𝒜.Γ.S_bound c ≤ 𝒜.nb) (h3 : card ((quadruple_with_auxiliary_type D good_points_density × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : compatible_valuation_family_structure 𝒜 c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence) V fun ω (a : X × sum_type_with_bool_pair D good_points_density → Λ → 𝒜.W) => ite_one_zero (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (perm_cond_apply π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
        a (perm_cond_apply π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', generalized_approx_predicate 𝒜.P (𝒜.k + 1) 𝒜.f (extend_indexed_option (U := (quadruple_with_auxiliary_type D good_points_density × X) × Fin 𝒜.z) approximation_step_frobenius_approximation_convergence (𝒜.P.i₀ + 𝒜.k)) V' ∧
      compatible_valuation_family_structure (𝒜.next 1) c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ (extend_indexed_option approximation_step_frobenius_approximation_convergence (𝒜.P.i₀ + 𝒜.k))) V'
        (complex_product_construction (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r)) (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hV, hS⟩ := compatible_valuation_family_structure.succ_construction (U := (quadruple_with_auxiliary_type D good_points_density × X) × Fin 𝒜.z) (B := Unit) ok hk hR
    (fun κ a => lower_step_map π cl (n · · κ) a) _
    (fun κ a u => eval_option_sum (ψ · (feasible_set_def π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < span_2 (count_pair (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => weighted_assignment_eval (ψ · (feasible_set_def π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < span_2 (count_pair (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => conditional_independence_transfer (ok.1 ▸ hψ _)) (fun κ a u => eval_as_sum_over_assignments) (fun κ a u b => both_true_gives_zero) h1 h2 h3
    (h.congr fun κ a => by rw [prod_ite_eq_ite_all, prop_to_field_indicator_mul]; exact (prop_to_field_indicator_iff (consistency_equivalence (hn · · κ) a)).symm)
  refine ⟨V', hV, hS.congr fun ω a => ?_⟩
  rw [complex_product_construction, Fintype.prod_prod_type (α₁ := quadruple_with_auxiliary_type D good_points_density × X), Fintype.prod_prod_type (α₂ := X)]
  exact congrArg _ (prod_congr rfl fun g _ => prod_congr rfl fun o _ => (product_over_fin_z_equals_partition _).symm)

variable {bit : (quadruple_with_auxiliary_type D good_points_density × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

lemma measure_bound_with_scaled_constant (A : assignment_family 𝒜.W) (o : X) (hμ : with_gamma_bound 𝒜.Γ c₁ (element_construction_group_permutation_cost_bounds n bit o)) (g : quadruple_with_auxiliary_type D good_points_density) (v : Fin 4) (j : Option (Fin 𝒜.z)) :
    with_gamma_bound 𝒜.Γ (19 * c₁ + 6000) fun ω => edge_weight_def (𝓦 := 𝒜.augmented_at_level) A (!opt (element_construction_group_permutation_cost_bounds n bit o ω)) (span_2 (count_pair (n · · ω) o g))
      (shifted_cl_index cl g (count_pair (n · · ω) o g)) (fun j => sign_to_pair (function_from_p bit o ω g j))
      (∀ j : Fin 𝒜.z, active_validity_condition (j < span_2 (count_pair (n · · ω) o g)) (function_from_p bit o ω g j)) v j := by
  rcases j with _ | j
  · refine (((hμ.bounded_complexity_composition (fun j => bit ((g, o), j)) (fun j s b => ¬ active_validity_condition (j < span_2 (s g).1) b) cost_structure.fin).map
      fun m _ => ite_one_zero (m = 0)).mono (by simp; omega)).congr fun ω => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left, not_not]; rfl
  · have card_fin_option_le_nq := with_gamma_bound.Sub_prod fun i : Fin 8 => hμ.bounded_complexity_composition (fun t : Fin 𝒜.z × Fin 8 => bit ((g, o), t.1))
      (fun t s b => (t.1 < span_2 (s g).1 ∧ t.2 < side_count (!opt s) (sign_to_pair b)) ∧
        Fintype.equivFin _ t < Fintype.equivFin _ (j, i)) (cost_structure.fin.finset_prod_x (cost_structure.card_le_pow_self _))
    refine ((((hμ.shifted_pair (with_gamma_bound.bounded_evaluation_bounded_approximation_arrays (bit ((g, o), j)))).shifted_pair card_fin_option_le_nq).map fun s => matrix_entry_conditional (𝓦 := 𝒜.augmented_at_level) A (!opt s.1.1)
      (span_2 (s.1.1 g).1) (shifted_cl_index cl g (s.1.1 g).1) v j (sign_to_pair s.1.2) s.2).mono (by simp; omega)).congr fun ω => ?_
    simp only [edge_weight_def, Option.elim, rank_in_subset, ← eq_card]; rfl

lemma row_update_pair {A : assignment_family 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → nnreal_weighted_index} (hA : ∀ row s side, 𝒜.good_point_structure_auxiliary_data_good_points _ (A row s side))
    (hψ : ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (four_element_index row side p.1) p.2) θ))
    (hμ : ∀ o, with_gamma_bound 𝒜.Γ c₁ (element_construction_group_permutation_cost_bounds n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : compatible_valuation_family_structure 𝒜 c N G V (complex_product_construction π cl n bit ψ)) :
    compatible_valuation_family_structure 𝒜 (c + card (quadruple_with_auxiliary_type D good_points_density × Fin 4) + (19 * c₁ + 6000) + 3 + 2) (N + (13 * B + 4 * card (quadruple_with_auxiliary_type D good_points_density) * card X)) G V
      fun ω a => ite_one_zero (invariant_predicate π cl (n · · ω) (element_construction_group_permutation_cost_bounds n bit · ω) (fun o => opt (element_construction_group_permutation_cost_bounds n bit o ω)) a) := by
  refine (compatible_valuation_family_structure.complexity_bound_with_sum_type (channel_compatible := fun ω a => ite_one_zero (lower_step_map π cl (n · · ω) a)) ((cost_structure.card_le_pow_self Bool).finset_prod_x cost_structure.fin) ?_ (pair_map_group_permutation_cost_bounds π) (pair_map_injective π)
    (fun g o v u => ?_) (fun g o => measure_bound_with_scaled_constant A o (hμ o) g)
    (fun g o ω => approximate_counting_bound (𝓦 := 𝒜.augmented_at_level) (hA _) (hψ _) ?_ _ _ _) (fun ω hω => ?_) h).congr fun ω a => (prop_to_field_indicator_mul ..).symm
  · have := 𝒜.hz.out; simp [cost_structure]; nlinarith [sq_nonneg 𝒜.z]
  · exact ((hμ o).map fun s => valid_offset_predicate (span_2 (s g).1) ((s g).2 !opt s) v u).mono (by omega)
  · have := count_bound_lemma (n := (n · · ω)) o g; have := hn (map_quadruple_to_restricted_triple_inl g) o ω; omega
  · have h1 : ∑ g, ∑ o, n (map_quadruple_to_restricted_triple_inl g) o ω ≤ B := le_trans (by rw [sum_decomposition_group_permutation_cost_bounds]; omega) (hB ω hω)
    have h2 : ∑ g, ∑ o, span_2 (count_pair (n · · ω) o g) * 4 ≤ ∑ g, ∑ o, n (map_quadruple_to_restricted_triple_inl g) o ω :=
      sum_le_sum fun g _ => sum_le_sum fun o _ => (count_bound_lemma (n := (n · · ω)) o g).1
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, smul_eq_mul] at h2 ⊢
    nlinarith

lemma measure_bound_composed_triple {μ : X → (R → F) → quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation} {op : X → (R → F) → Bool} (hn : ∀ k o, with_gamma_bound 𝒜.Γ c₁ (n k o))
    (hμ : ∀ o, with_gamma_bound 𝒜.Γ c₁ (μ o)) (ho : ∀ o, with_gamma_bound 𝒜.Γ c₁ (op o)) (q p o) :
    with_gamma_bound 𝒜.Γ (card (restricted_triple_subtype D good_points_density) * (c₁ + 2) + 3 * c₁ + 4) fun ω => build_step_result π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · exact (((with_gamma_bound.Sub_prod fun k : restricted_triple_subtype D good_points_density => hn k o).shifted_pair ((ho o).shifted_pair (ho (π k.1.1 o)))).mono (by omega)).map
      fun s => extended_state_from_m cl s.1 s.2.1 s.2.2 k p
  · exact (((hμ o).shifted_pair (ho o)).mono (by omega)).map fun s => extended_state_from_mu cl s.1 s.2 g p

lemma witness_equality_extension {μ : X → (R → F) → quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation} {op : X → (R → F) → Bool} (ho : ∀ o, with_gamma_bound 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = count_pair (n · · ω) o g)
    (h : compatible_valuation_family_structure 𝒜 c N G V fun ω a => ite_one_zero (invariant_predicate π cl (n · · ω) (μ · ω) (op · ω) a)) :
    compatible_valuation_family_structure 𝒜 (card (sum_type_with_bool_pair D good_points_density × sum_type_with_bool_pair D good_points_density) + c + 2 * c₁ + 414) N G V fun ω (a : X → galois_orbit_finiteness_2 D good_points_density Λ 𝒜.z → 𝒜.W) =>
      ite_one_zero (∀ q o p (j : Fin 𝒜.z), j < (build_step_result π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (perm_from_sum_and_group π q (build_step_result π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((build_step_result π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (perm_from_sum_and_group π q (build_step_result π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((build_step_result π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) :=
  (h.choose_witness (fun ω x => pair_update_group_permutation_cost_bounds π (op x.1 ω) x) (fun y => ((perm_from_sum_elim π y.2.2)⁻¹ y.1, y.2.1)) (fun _ _ => by simp [pair_update_group_permutation_cost_bounds])
    fun y => (ho ((perm_from_sum_elim π y.2.2)⁻¹ y.1)).map fun s => pair_update_group_permutation_cost_bounds π s ((perm_from_sum_elim π y.2.2)⁻¹ y.1, y.2.1) = y).congr
    fun ω a => prop_to_field_indicator_iff (invariant_equivalence (hμ · ω) a)

section good
variable {U : Type} [Fintype U] {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {i σ : ℕ} {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma extend_option_preserves_relation (h : good_function_structure_probabilistic_independence_bounds σ (extend_indexed_option approximation_step_frobenius_approximation_convergence i) ω) : good_function_structure_probabilistic_independence_bounds σ approximation_step_frobenius_approximation_convergence fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)
lemma right_injection_count_bound_group_permutation_cost_bounds (h : good_function_structure_probabilistic_independence_bounds σ (extend_indexed_option approximation_step_frobenius_approximation_convergence i) ω) (b : Bool) : count_in_set (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, b))
end good

lemma count_below_r_bound_bool {σ : ℕ} {ω : R → F} (h : ∀ b, count_in_set (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, count_below_r n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have one : ∀ o g, count_below_r n bit o ω g ≤ ∑ b, count_in_set fun j => ω (bit ((g, o), j) (.inl b)) = 1 := fun o g => by
    simp only [count_below_r, counting_of_eq_sum_indicator, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h0 h1 h2 <;> first | omega | exact absurd (right_projection_implies_true h0.2) (by simp [function_from_p, *])
  have all : ∑ o, ∑ g, count_below_r n bit o ω g ≤ 2 * σ := calc
    _ ≤ ∑ b, count_in_set fun u => ω (bit u (.inl b)) = 1 := by
      simp only [prod_decompose (α := quadruple_with_auxiliary_type D good_points_density × X), Fintype.sum_prod_type (α₂ := X)]
      rw [sum_comm, sum_comm (γ := Bool)]
      exact sum_le_sum fun g _ => by rw [sum_comm]; exact sum_le_sum fun o _ => one o g
    _ ≤ 2 * σ := by simpa [two_mul] using add_le_add (h true) (h false)
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * count_below_r n bit o ω g := sum_le_sum fun o _ => sum_le_sum fun g _ => by
        rw [sq]; exact Nat.mul_le_mul_right _ ((mono_2 fun _ _ => trivial).trans (by simp))
    _ ≤ _ := by simp only [← mul_sum]; nlinarith

lemma amplified_sum_of_squares_bound {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, count_in_set (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((build_step_result π cl (n · · ω) (element_construction_group_permutation_cost_bounds n bit · ω) (fun o => opt (element_construction_group_permutation_cost_bounds n bit o ω)) q p o).step_filtration_upper : ℝ)) ^ 2 / summand_weight q ≤
      (1 + δ) * (Ψ / 640 + card (quadruple_with_auxiliary_type D good_points_density) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have node : ∀ o, ∑ q, (∑ p, ((build_step_result π cl (n · · ω) (element_construction_group_permutation_cost_bounds n bit · ω) (fun o => opt (element_construction_group_permutation_cost_bounds n bit o ω)) q p o).step_filtration_upper : ℝ)) ^ 2 /
      summand_weight q ≤ (1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (quadruple_with_auxiliary_type D good_points_density)) +
        (1 + δ⁻¹) * ∑ g, (count_below_r n bit o ω g : ℝ) ^ 2 := fun o => by
    have h1 := cost_bound_with_offset hδ (element_construction_group_permutation_cost_bounds n bit o ω) (count_below_r n bit o ω) fun g =>
      cardinality_decomposition (c := span_2 (count_pair (n · · ω) o g))
        (by have := count_bound_lemma (n := (n · · ω)) o g; have := hn (map_quadruple_to_restricted_triple_inl g) o; omega) _
    have h2 : 0 ≤ δ * ∑ k : restricted_triple_subtype D good_points_density, (n k o ω : ℝ) ^ 2 := by positivity
    rw [weighted_sum_identity_group_permutation_cost_bounds, sum_decomposition_group_permutation_cost_bounds]
    simp only [element_construction_group_permutation_cost_bounds, count_pair] at h1 ⊢
    linarith
  have lower_bound_on_true_count : ∑ o, ∑ g, (count_below_r n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast count_below_r_bound_bool h
  rw [sum_comm] at hΨ ⊢
  refine (sum_le_sum fun o _ => node o).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_comm (card X : ℝ)]
  gcongr

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.group_permutation_cost_bounds

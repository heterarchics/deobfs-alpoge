module

public import Proofs.state_type_pair_map
public import Proofs.bounded_complexity_extension
public import Proofs.efficient_domain_existence

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays.germ_abbrev
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : augmented_filter_structure} {D diagonal_structure X Λ R : Type} [Fintype D] [Fintype diagonal_structure] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : bool_prod_fin_succ2 D diagonal_structure → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : bool_prod_fin_succ2 D diagonal_structure → X → (R → F) → ℕ} {V : (R → F) → (𝒜.delta_integrality_condition → 𝒜.W) → weight_data}

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (full_data_transcendence_bounded_freeness D diagonal_structure × X) × Fin z → Bool ⊕ Unit → R) (o : X) (ω : R → F) (g : full_data_transcendence_bounded_freeness D diagonal_structure)
def function_from_p (j : Fin z) : bounded_height_hom_structure := fun b => ω (bit ((g, o), j) b)
def sigma_fst_U : valuation_function_type :=
  (count_pair (n · · ω) o g, fun row => count_in_set (valid_pair_predicate row (span_2 (count_pair (n · · ω) o g)) fun j => arith_term_encode (function_from_p bit o ω g j)))
def count_below_r : ℕ := count_in_set fun j : Fin z => j < span_2 (count_pair (n · · ω) o g) ∧ (arith_term_encode (function_from_p bit o ω g j)).isRight

variable {n} {Γ : growth_data_sorting_network_permutation_bounds (Fin z) z}
lemma bound_for_group_permutation_cost_bounds (hn : ∀ k o, with_gamma_bound Γ c (n k o)) :
    with_gamma_bound Γ (card (full_data_transcendence_bounded_freeness D diagonal_structure) * (14 * c + 1400 + 2) + (14 * c + 1400)) (sigma_fst_U n bit o) := by
  refine with_gamma_bound.Sub_prod fun g => ?_
  have len : with_gamma_bound Γ _ fun ω => count_pair (n · · ω) o g := (hn (origin_point g) o).computable_pair_computable_function_closure_5_2 (hn (exp_split_pi_i_16 g) o)
  exact (len.computable_pair_computable_function_closure_5_2 (with_gamma_bound.Sub_prod fun row => len.bounded_complexity_composition (fun t : Fin z × Fin 8 => bit ((g, o), t.1))
    (fun t s b => t.1 < span_2 s ∧ t.2 < side_count row (arith_term_encode b)) (cost_structure.fin.prod_2 (cost_structure.const_nat_is_pred _)))).mono (by simp; omega)
end data

def complex_product_construction (π : D → Equiv.Perm X) (cl : bool_prod_fin_succ2 D diagonal_structure → Bool → Fin 𝒜.z → Λ) (n : bool_prod_fin_succ2 D diagonal_structure → X → (R → F) → ℕ)
    (bit : (full_data_transcendence_bounded_freeness D diagonal_structure × X) × Fin 𝒜.z → Bool ⊕ Unit → R) (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → weight_data)
    (ω : R → F) (a : X × bounded_mv_polynomial_norm D diagonal_structure → Λ → 𝒜.W) : weight_data :=
  is_unit_of_is_unit_submodule (epsilon_index π cl (n · · ω) a) * ∏ g, ∏ o, product_over_columns_group_permutation_cost_bounds (𝓦 := 𝒜.augmented_at_level) ψ (span_2 (count_pair (n · · ω) o g))
    (shifted_cl_index cl g (count_pair (n · · ω) o g)) (fun j => arith_term_encode (function_from_p bit o ω g j))
    (∀ j : Fin 𝒜.z, active_validity_condition (j < span_2 (count_pair (n · · ω) o g)) (function_from_p bit o ω g j)) fun v => a (pair_map_group_permutation_cost_bounds π g v o)

abbrev extend_indexed_option {U : Type} (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim approximation_step_frobenius_approximation_convergence fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma dehomogenization {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → weight_data} (ok : 𝒜.density_condition_good_points_density)
    (hk : 𝒜.k < 𝒜.km) (hψ : ∀ x, derivation_on_polynomial_ring 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : main_data_structure_sieve_bilinear_intersection_axioms_2 𝒜.P 𝒜.k 𝒜.f approximation_step_frobenius_approximation_convergence V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × bounded_mv_polynomial_norm D diagonal_structure) * 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ 𝒜.nb) (h3 : card ((full_data_transcendence_bounded_freeness D diagonal_structure × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : valuation_compatible_data 𝒜 c N (good_basis_data 𝒜.σ₁ approximation_step_frobenius_approximation_convergence) V fun ω (a : X × bounded_mv_polynomial_norm D diagonal_structure → Λ → 𝒜.W) => is_unit_of_is_unit_submodule (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (perm_cond_apply π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
        a (perm_cond_apply π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', main_data_structure_sieve_bilinear_intersection_axioms_2 𝒜.P (𝒜.k + 1) 𝒜.f (extend_indexed_option (U := (full_data_transcendence_bounded_freeness D diagonal_structure × X) × Fin 𝒜.z) approximation_step_frobenius_approximation_convergence (𝒜.P.i₀ + 𝒜.k)) V' ∧
      valuation_compatible_data (𝒜.next 1) c N (good_basis_data 𝒜.σ₁ (extend_indexed_option approximation_step_frobenius_approximation_convergence (𝒜.P.i₀ + 𝒜.k))) V'
        (complex_product_construction (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r)) (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hV, hS⟩ := valuation_compatible_data.hensel_derivative_val_one_factorization (U := (full_data_transcendence_bounded_freeness D diagonal_structure × X) × Fin 𝒜.z) (B := Unit) ok hk hR
    (fun κ a => epsilon_index π cl (n · · κ) a) _
    (fun κ a u => eval_option_sum (ψ · (feasible_set_def π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < span_2 (count_pair (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => weighted_assignment_eval (ψ · (feasible_set_def π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < span_2 (count_pair (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => conditional_independence_transfer (ok.1 ▸ hψ _)) (fun κ a u => eval_as_sum_over_assignments) (fun κ a u b => both_true_gives_zero) h1 h2 h3
    (h.congr fun κ a => by rw [prod_ite_eq_ite_all, prop_to_field_indicator_mul]; exact (prop_to_field_indicator_iff (consistency_equivalence (hn · · κ) a)).symm)
  refine ⟨V', hV, hS.congr fun ω a => ?_⟩
  rw [complex_product_construction, Fintype.prod_prod_type (α₁ := full_data_transcendence_bounded_freeness D diagonal_structure × X), Fintype.prod_prod_type (α₂ := X)]
  exact congrArg _ (prod_congr rfl fun g _ => prod_congr rfl fun o _ => (product_over_fin_z_equals_partition _).symm)

variable {bit : (full_data_transcendence_bounded_freeness D diagonal_structure × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

lemma measure_bound_with_scaled_constant (A : assignment_family 𝒜.W) (o : X) (hμ : with_gamma_bound 𝒜.Γ c₁ (sigma_fst_U n bit o)) (g : full_data_transcendence_bounded_freeness D diagonal_structure) (v : Fin 4) (j : Option (Fin 𝒜.z)) :
    with_gamma_bound 𝒜.Γ (19 * c₁ + 6000) fun ω => edge_weight_def (𝓦 := 𝒜.augmented_at_level) A (!opt (sigma_fst_U n bit o ω)) (span_2 (count_pair (n · · ω) o g))
      (shifted_cl_index cl g (count_pair (n · · ω) o g)) (fun j => arith_term_encode (function_from_p bit o ω g j))
      (∀ j : Fin 𝒜.z, active_validity_condition (j < span_2 (count_pair (n · · ω) o g)) (function_from_p bit o ω g j)) v j := by
  rcases j with _ | j
  · refine (((hμ.bounded_complexity_composition (fun j => bit ((g, o), j)) (fun j s b => ¬ active_validity_condition (j < span_2 (s g).1) b) cost_structure.fin).map
      fun m _ => is_unit_of_is_unit_submodule (m = 0)).mono (by simp; omega)).congr fun ω => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left, not_not]; rfl
  · have option_eval_helper := with_gamma_bound.Sub_prod fun i : Fin 8 => hμ.bounded_complexity_composition (fun t : Fin 𝒜.z × Fin 8 => bit ((g, o), t.1))
      (fun t s b => (t.1 < span_2 (s g).1 ∧ t.2 < side_count (!opt s) (arith_term_encode b)) ∧
        Fintype.equivFin _ t < Fintype.equivFin _ (j, i)) (cost_structure.fin.prod_2 (cost_structure.const_nat_is_pred _))
    refine ((((hμ.computable_pair_computable_function_closure_5_2 (with_gamma_bound.bounded_evaluation_bounded_approximation_arrays (bit ((g, o), j)))).computable_pair_computable_function_closure_5_2 option_eval_helper).map fun s => matrix_entry_conditional (𝓦 := 𝒜.augmented_at_level) A (!opt s.1.1)
      (span_2 (s.1.1 g).1) (shifted_cl_index cl g (s.1.1 g).1) v j (arith_term_encode s.1.2) s.2).mono (by simp; omega)).congr fun ω => ?_
    simp only [edge_weight_def, Option.elim, rank_in_subset, ← eq_card]; rfl

lemma cross_mul_eq {A : assignment_family 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → weight_data} (hA : ∀ row s side, 𝒜.tale_point_data _ (A row s side))
    (hψ : ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (four_element_index row side p.1) p.2) θ))
    (hμ : ∀ o, with_gamma_bound 𝒜.Γ c₁ (sigma_fst_U n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : valuation_compatible_data 𝒜 c N G V (complex_product_construction π cl n bit ψ)) :
    valuation_compatible_data 𝒜 (c + card (full_data_transcendence_bounded_freeness D diagonal_structure × Fin 4) + (19 * c₁ + 6000) + 3 + 2) (N + (13 * B + 4 * card (full_data_transcendence_bounded_freeness D diagonal_structure) * card X)) G V
      fun ω a => is_unit_of_is_unit_submodule (invariant_predicate π cl (n · · ω) (sigma_fst_U n bit · ω) (fun o => opt (sigma_fst_U n bit o ω)) a) := by
  refine (valuation_compatible_data.complexity_bound_with_sum_type (specialization_structure_main := fun ω a => is_unit_of_is_unit_submodule (epsilon_index π cl (n · · ω) a)) ((cost_structure.const_nat_is_pred Bool).prod_2 cost_structure.fin) ?_ (pair_map_group_permutation_cost_bounds π) (pair_map_injective π)
    (fun g o v u => ?_) (fun g o => measure_bound_with_scaled_constant A o (hμ o) g)
    (fun g o ω => approximate_counting_bound (𝓦 := 𝒜.augmented_at_level) (hA _) (hψ _) ?_ _ _ _) (fun ω hω => ?_) h).congr fun ω a => (prop_to_field_indicator_mul ..).symm
  · have := 𝒜.hz.out; simp [cost_structure]; nlinarith [sq_nonneg 𝒜.z]
  · exact ((hμ o).map fun s => valid_offset_predicate (span_2 (s g).1) ((s g).2 !opt s) v u).mono (by omega)
  · have := count_bound_lemma (n := (n · · ω)) o g; have := hn (origin_point g) o ω; omega
  · have h1 : ∑ g, ∑ o, n (origin_point g) o ω ≤ B := le_trans (by rw [sum_decomposition_group_permutation_cost_bounds]; omega) (hB ω hω)
    have h2 : ∑ g, ∑ o, span_2 (count_pair (n · · ω) o g) * 4 ≤ ∑ g, ∑ o, n (origin_point g) o ω :=
      sum_le_sum fun g _ => sum_le_sum fun o _ => (count_bound_lemma (n := (n · · ω)) o g).1
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, smul_eq_mul] at h2 ⊢
    nlinarith

lemma measure_bound_composed_triple {μ : X → (R → F) → full_data_transcendence_bounded_freeness D diagonal_structure → valuation_function_type} {op : X → (R → F) → Bool} (hn : ∀ k o, with_gamma_bound 𝒜.Γ c₁ (n k o))
    (hμ : ∀ o, with_gamma_bound 𝒜.Γ c₁ (μ o)) (ho : ∀ o, with_gamma_bound 𝒜.Γ c₁ (op o)) (q p o) :
    with_gamma_bound 𝒜.Γ (card (restricted_triple_subtype D diagonal_structure) * (c₁ + 2) + 3 * c₁ + 4) fun ω => mollified_bound π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · exact (((with_gamma_bound.Sub_prod fun k : restricted_triple_subtype D diagonal_structure => hn k o).computable_pair_computable_function_closure_5_2 ((ho o).computable_pair_computable_function_closure_5_2 (ho (π k.1.1 o)))).mono (by omega)).map
      fun s => extended_state_from_m cl s.1 s.2.1 s.2.2 k p
  · exact (((hμ o).computable_pair_computable_function_closure_5_2 (ho o)).mono (by omega)).map fun s => extended_state_from_mu cl s.1 s.2 g p

lemma witness_equality_extension {μ : X → (R → F) → full_data_transcendence_bounded_freeness D diagonal_structure → valuation_function_type} {op : X → (R → F) → Bool} (ho : ∀ o, with_gamma_bound 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = count_pair (n · · ω) o g)
    (h : valuation_compatible_data 𝒜 c N G V fun ω a => is_unit_of_is_unit_submodule (invariant_predicate π cl (n · · ω) (μ · ω) (op · ω) a)) :
    valuation_compatible_data 𝒜 (card (bounded_mv_polynomial_norm D diagonal_structure × bounded_mv_polynomial_norm D diagonal_structure) + c + 2 * c₁ + 414) N G V fun ω (a : X → main_construction_polynomial_degree_height_tower D diagonal_structure Λ 𝒜.z → 𝒜.W) =>
      is_unit_of_is_unit_submodule (∀ q o p (j : Fin 𝒜.z), j < (mollified_bound π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (perm_from_sum_and_group π q (mollified_bound π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((mollified_bound π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (perm_from_sum_and_group π q (mollified_bound π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((mollified_bound π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) :=
  (h.var_selector (fun ω x => pair_update_group_permutation_cost_bounds π (op x.1 ω) x) (fun y => ((perm_from_sum_elim π y.2.2)⁻¹ y.1, y.2.1)) (fun _ _ => by simp [pair_update_group_permutation_cost_bounds])
    fun y => (ho ((perm_from_sum_elim π y.2.2)⁻¹ y.1)).map fun s => pair_update_group_permutation_cost_bounds π s ((perm_from_sum_elim π y.2.2)⁻¹ y.1, y.2.1) = y).congr
    fun ω a => prop_to_field_indicator_iff (invariant_equivalence (hμ · ω) a)

section good
variable {U : Type} [Fintype U] {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {i σ : ℕ} {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma extend_option_preserves_relation (h : good_basis_data σ (extend_indexed_option approximation_step_frobenius_approximation_convergence i) ω) : good_basis_data σ approximation_step_frobenius_approximation_convergence fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)
lemma right_injection_count_bound_group_permutation_cost_bounds (h : good_basis_data σ (extend_indexed_option approximation_step_frobenius_approximation_convergence i) ω) (b : Bool) : count_in_set (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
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
      simp only [prod_decompose (α := full_data_transcendence_bounded_freeness D diagonal_structure × X), Fintype.sum_prod_type (α₂ := X)]
      rw [sum_comm, sum_comm (γ := Bool)]
      exact sum_le_sum fun g _ => by rw [sum_comm]; exact sum_le_sum fun o _ => one o g
    _ ≤ 2 * σ := by simpa [two_mul] using add_le_add (h true) (h false)
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * count_below_r n bit o ω g := sum_le_sum fun o _ => sum_le_sum fun g _ => by
        rw [sq]; exact Nat.mul_le_mul_right _ ((mono_2 fun _ _ => trivial).trans (by simp))
    _ ≤ _ := by simp only [← mul_sum]; nlinarith

lemma amplified_sum_of_squares_bound {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, count_in_set (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((mollified_bound π cl (n · · ω) (sigma_fst_U n bit · ω) (fun o => opt (sigma_fst_U n bit o ω)) q p o).base_weighted_sum : ℝ)) ^ 2 / summand_weight q ≤
      (1 + δ) * (Ψ / 640 + card (full_data_transcendence_bounded_freeness D diagonal_structure) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have node : ∀ o, ∑ q, (∑ p, ((mollified_bound π cl (n · · ω) (sigma_fst_U n bit · ω) (fun o => opt (sigma_fst_U n bit o ω)) q p o).base_weighted_sum : ℝ)) ^ 2 /
      summand_weight q ≤ (1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (full_data_transcendence_bounded_freeness D diagonal_structure)) +
        (1 + δ⁻¹) * ∑ g, (count_below_r n bit o ω g : ℝ) ^ 2 := fun o => by
    have h1 := cost_bound_with_offset hδ (sigma_fst_U n bit o ω) (count_below_r n bit o ω) fun g =>
      cardinality_decomposition (c := span_2 (count_pair (n · · ω) o g))
        (by have := count_bound_lemma (n := (n · · ω)) o g; have := hn (origin_point g) o; omega) _
    have h2 : 0 ≤ δ * ∑ k : restricted_triple_subtype D diagonal_structure, (n k o ω : ℝ) ^ 2 := by positivity
    rw [weighted_sum_identity_group_permutation_cost_bounds, sum_decomposition_group_permutation_cost_bounds]
    simp only [sigma_fst_U, count_pair] at h1 ⊢
    linarith
  have n_lt_T_bound : ∑ o, ∑ g, (count_below_r n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast count_below_r_bound_bool h
  rw [sum_comm] at hΨ ⊢
  refine (sum_le_sum fun o _ => node o).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_comm (card X : ℝ)]
  gcongr

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays.germ_abbrev

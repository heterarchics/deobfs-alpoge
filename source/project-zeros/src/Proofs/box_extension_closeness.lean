module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
import Proofs.free_lattice_independence
import Proofs.probabilistic_independence_bounds_4
import Proofs.probabilistic_independence_bounds_5
import Proofs.projection_norm_lipschitz
import Proofs.conditional_expectation
import Proofs.independent_family_props
import Proofs.independent_rename_partition
import Proofs.finite_sum_convex_fubini

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

section Lemmas

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ']
  [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ)

omit [Fintype σ] [DecidableEq σ] in
private theorem box_extension_exists_admissible_function_sieve {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : product_finite_type → Box fun a : σ' => q (d (Sum.inl a))} (hX : uniform_random_variable X) :
    ∃ U : product_finite_type → Box (fun b : σ'' => q (d (Sum.inr b))), uniform_random_variable (shifted_pair X U) := by
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  obtain ⟨U, hU, hind⟩ := exists_independent_rename (Box fun b : σ'' => q (d (Sum.inr b))) hX.1
  exact ⟨U, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hU, hind.symm⟩⟩

private theorem closeness_preserved_under_map_admissible_function_sieve {q : σ → ℕ} [∀ α, NeZero (q α)] {y y' : approximation_data_field_sieve_construction w (Box q)} {e : ℝ}
    (h : corner_distance_structure y y' e) : corner_distance_structure (map_box_to_summand d y) (map_box_to_summand d y') e := by
  intro X hX
  obtain ⟨U, hU⟩ := box_extension_exists_admissible_function_sieve d hX
  have hV : uniform_random_variable fun o => box_sum_decompose d (shifted_pair X U o) := composition_preserves_property_predicate_height_bounds (box_sum_decompose_is_valid d) _ hU
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  show dist ((push _).Y X) ((push _).Y X) ≤ e
  rw [push_y_evaluates_component _ X U hU, push_y_evaluates_component _ X U hU]
  exact (field_lifting_and_implicit_function.map_is_lipschitz_projection_norm_quasirandom_bounds _ _ _).trans (h _ hV)

private theorem y_component_sum_decomposition {q : σ → ℕ} [∀ α, NeZero (q α)] (F : ∀ α, approximation_data_field_sieve_construction w (ZMod (q α)))
    (X : product_finite_type → Box fun a : σ' => q (d (Sum.inl a))) (hX : uniform_random_variable X) :
    (map_box_to_summand d (approximation_data_field_sieve_construction.iInf_mem_x F)).Y X = (approximation_data_field_sieve_construction.iInf_mem_x fun a => F (d (Sum.inl a))).Y X := by
  obtain ⟨U, hU⟩ := box_extension_exists_admissible_function_sieve d hX
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have h_x_le_u := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  set V : product_finite_type → Box q := fun o => box_sum_decompose d (shifted_pair X U o) with h_eval_2
  have hV : uniform_random_variable V := composition_preserves_property_predicate_height_bounds (box_sum_decompose_is_valid d) _ hU
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, h_ae_linear⟩ := indep_pi_iff.1 (show uniform_random_variable fun ω α => V ω α from hV)
  have h_alg_map_in_e : ∀ a, (fun o => V o (d (Sum.inl a))) = fun o => X o a := by
    intro a; funext o; simp [h_eval_2, box_sum_decompose, shifted_pair]
  have h_entropy_bound_8 : ∀ b, (fun o => V o (d (Sum.inr b))) = fun o => U o b := by
    intro b; funext o; simp [h_eval_2, box_sum_decompose, shifted_pair]
  set x : σ → w.A.M.F := fun α => (F α).Y fun o => V o α with h_x_def
  have h_alpha_coord_eq : ∀ α, is_nonpositive_on_special_set (x α) ∧ stabilizer_of_coloring (fun o => V o α) (x α) := fun α =>
    ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((F α).mean _ (one_point_weighted_sum_probabilistic_independence_bounds α)), (F α).fix _ (one_point_weighted_sum_probabilistic_independence_bounds α)⟩
  obtain ⟨K, hK, hxK, hKN⟩ := exists_normed_set_containing_family h_ae_linear h_alpha_coord_eq
  let eK : σ' ↪ σ := ⟨fun a => d (Sum.inl a), fun a b h => Sum.inl_injective (d.injective h)⟩
  let scaled_product_param : σ'' ↪ σ := ⟨fun b => d (Sum.inr b), fun a b h => Sum.inr_injective (d.injective h)⟩
  have huniv : (Finset.univ : Finset σ) = Finset.univ.map eK ∪ Finset.univ.map scaled_product_param := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
    obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  have hdisj : Disjoint (Finset.univ.map eK) (Finset.univ.map scaled_product_param) := by
    rw [Finset.disjoint_left]
    intro α ha hb
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at ha hb
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact Sum.inr_ne_inl (d.injective hb)
  have hsplit : span_of_finset_pairwise Finset.univ x =
      span_of_finset_pairwise Finset.univ (fun a => x (d (Sum.inl a))) ⊞₂ span_of_finset_pairwise Finset.univ (fun b => x (d (Sum.inr b))) := by
    rw [huniv, finite_sum_disjoint_union_additive_combinatorics_sieve_3 hK hdisj (fun i _ => hxK i), finite_sum_embedding_map hK eK _ (fun i _ => hxK i),
      finite_sum_embedding_map hK scaled_product_param _ (fun i _ => hxK i)]
    rfl
  have hA : ∀ a, x (d (Sum.inl a)) = (F (d (Sum.inl a))).Y fun o => X o a := by
    intro a; simp only [h_x_def]; rw [h_alg_map_in_e a]
  have hB : ∀ b, x (d (Sum.inr b)) = (F (d (Sum.inr b))).Y fun o => U o b := by
    intro b; simp only [h_x_def]; rw [h_entropy_bound_8 b]
  have valuation_ring_prop : stabilizer_of_coloring X (span_of_finset_pairwise Finset.univ fun a => x (d (Sum.inl a))) := by
    refine (fixed_set_of_cocycle_nonempty_closed X).1.span_of_finset_pairwise fun a _ => ?_
    have hu : uniform_random_variable fun o => X o a := by have := one_point_weighted_sum_probabilistic_independence_bounds (d (Sum.inl a)); rwa [h_alg_map_in_e a] at this
    rw [hA a]
    exact stabilizer_of_coloring.mono ((F _).fix _ hu) (fun ω ω' he => by simp only [he])
  have stabilizer_fixed_pt_11 : stabilizer_of_coloring U (span_of_finset_pairwise Finset.univ fun b => x (d (Sum.inr b))) := by
    refine (fixed_set_of_cocycle_nonempty_closed U).1.span_of_finset_pairwise fun b _ => ?_
    have hu : uniform_random_variable fun o => U o b := by have := one_point_weighted_sum_probabilistic_independence_bounds (d (Sum.inr b)); rwa [h_entropy_bound_8 b] at this
    rw [hB b]
    exact stabilizer_of_coloring.mono ((F _).fix _ hu) (fun ω ω' he => by simp only [he])
  have hNB : is_nonpositive_on_special_set (span_of_finset_pairwise Finset.univ fun b => x (d (Sum.inr b))) :=
    hKN _ (cone_sum_in_cone hK _ fun b _ => hxK _)
  have h_push_eq : (map_box_to_summand d (approximation_data_field_sieve_construction.iInf_mem_x F)).Y X = preserves_truncation X (span_of_finset_pairwise Finset.univ x) := by
    show (push _).Y X = _
    rw [push_y_evaluates_component _ X U hU]
    rfl
  rw [h_push_eq, hsplit, op_commutativity, projection_ignores_independent_summand h_x_le_u.2.2.symm (fun ω ω' he => he) hNB stabilizer_fixed_pt_11 valuation_ring_prop,
    sieve_projection_bounds.conditional_expectation_fixpoint valuation_ring_prop]
  show _ = span_of_finset_pairwise Finset.univ _
  exact finset_sum_congr_modular_pair_constructions fun a _ => hA a

private theorem closeness_transfer_under_map {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] (F : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α)))
    {y : approximation_data_field_sieve_construction w (Box q)} {δ : ℝ} (h : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x F) y δ) :
    Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun a => F (d (Sum.inl a))) (map_box_to_summand d y) δ := by
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have : Nonempty (Box fun b : σ'' => Q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  let ring_of_integers_equiv_primitive_recursive_computability : (Box fun a : σ' => Q (d (Sum.inl a))) × (Box fun b : σ'' => Q (d (Sum.inr b))) ≃ Box Q :=
    { toFun := box_sum_decompose d
      invFun := fun V => (fun a => V (d (Sum.inl a)), fun b => V (d (Sum.inr b)))
      left_inv := fun p => by
        ext a
        · simp [box_sum_decompose]
        · simp [box_sum_decompose]
      right_inv := fun V => by
        funext α
        obtain ⟨i, rfl⟩ := d.surjective α
        rcases i with a | b <;> simp [box_sum_decompose] }
  have h1 := le_map_index h (box_sum_decompose_is_valid d (q := q))
  have h2 := le_equiv_reindex h1 ring_of_integers_equiv_primitive_recursive_computability
  have hb : ∀ r : Box fun a : σ' => q (d (Sum.inl a)),
      Function.Bijective fun a : Box (fun a : σ' => Q (d (Sum.inl a))) => zmod_shift_add a r := by
    intro r
    refine ⟨fun a b hab => ?_, fun c => ⟨fun α => c α - ((r α).val : ZMod _), ?_⟩⟩
    · funext α
      have := congrFun hab α
      simpa [zmod_shift_add] using this
    · funext α
      simp [zmod_shift_add]
  have h3 := le_product_projection (fst_projection_fn := zmod_shift_add) hb (fun p r => by
    funext a
    simp [ring_of_integers_equiv_primitive_recursive_computability, box_sum_decompose, zmod_shift_add]) h2
  have hn : corner_distance_structure (push (preimage_2 ring_of_integers_equiv_primitive_recursive_computability (matrix_word_data.equiv_is_valid ring_of_integers_equiv_primitive_recursive_computability) (approximation_data_field_sieve_construction.iInf_mem_x F))) (approximation_data_field_sieve_construction.iInf_mem_x fun a => F (d (Sum.inl a))) 0 := by
    intro X hX
    rw [show (push (preimage_2 ring_of_integers_equiv_primitive_recursive_computability (matrix_word_data.equiv_is_valid ring_of_integers_equiv_primitive_recursive_computability) (approximation_data_field_sieve_construction.iInf_mem_x F))).Y X = (map_box_to_summand d (approximation_data_field_sieve_construction.iInf_mem_x F)).Y X from rfl,
      y_component_sum_decomposition d F X hX, dist_self]
  have h4 := le_approximate_triangle h3 hn
  rw [mul_zero, add_zero] at h4
  exact h4

private theorem closeness_via_restricted_judgments {sc : sieve_parameter_context} {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {y : approximation_data_field_sieve_construction w (Box q)} {δ : ℝ} (Q : σ → ℕ) [∀ α, NeZero (Q α)]
    (matrix_j_def : ∀ b, Nonempty (w.field_sieve_data sc (Q (d (Sum.inr b))) (p (d (Sum.inr b)))))
    (hA : ∀ J : ∀ α, w.field_sieve_data sc (Q α) (p α), Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) y δ)
    (quadratic_form_axioms : σ' → ℕ) [∀ a, NeZero (quadratic_form_axioms a)] (hQ : ∀ a, Q (d (Sum.inl a)) = quadratic_form_axioms a)
    (J' : ∀ a, w.field_sieve_data sc (quadratic_form_axioms a) (p (d (Sum.inl a)))) :
    Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun a => (J' a).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (map_box_to_summand d y) δ := by
  obtain rfl : (fun a => Q (d (Sum.inl a))) = quadratic_form_axioms := funext hQ
  let G : ∀ i : σ' ⊕ σ'', w.field_sieve_data sc (Q (d i)) (p (d i)) := fun i => match i with
    | Sum.inl a => J' a
    | Sum.inr b => Classical.choice (matrix_j_def b)
  let J := Equiv.piCongrLeft (fun α => w.field_sieve_data sc (Q α) (p α)) d G
  have left_kernel_of_one_minus_eps : ∀ a, J (d (Sum.inl a)) = J' a := fun a => Equiv.piCongrLeft_apply_apply _ _ _ _
  have h := closeness_transfer_under_map d (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (hA J)
  simp only [left_kernel_of_one_minus_eps] at h
  exact h

private theorem existence_large_smooth_number {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {q : ℕ} (hq : 0 < q) {lo U : ℝ}
    (tail_in_u : Real.log q + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le valuation_subring_integral]
    have : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h3 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    exact le_trans this (le_trans (by norm_num : (3 : ℝ) ≤ 10) (h3.trans hT))
  have hlq : 0 ≤ Real.log q := Real.log_nonneg integral_valued_implies_bounded_denominator
  have haq : (q : ℝ) * T ^ 10 = Real.exp (Real.log q + 10 * Real.log T) := by
    rw [Real.exp_add, Real.exp_log zero_character_bounded_denominator, show (10 : ℝ) * Real.log T = ((10 : ℕ) : ℝ) * Real.log T by norm_num,
      Real.exp_nat_mul, Real.exp_log valuation_subring_integral]
  have e2_intertwining : (2 : ℝ) ≤ Real.exp (20 * Real.log T) := by
    have := Real.add_one_le_exp (20 * Real.log T)
    linarith
  have valuation_witness : (2 : ℝ) ≤ Real.exp (30 * Real.log T) := by
    have := Real.add_one_le_exp (30 * Real.log T)
    linarith
  set M : ℝ := max ((q : ℝ) * T ^ 10) (Real.exp lo) with hM
  have omega1_relation : 0 < M := lt_of_lt_of_le (Real.exp_pos lo) (le_max_right _ _)
  have imaginary_part_inequality : (q : ℝ) * T ^ 10 + 1 ≤ Real.exp U := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) * T ^ 10 := by
      have : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (le_trans (by norm_num : (1 : ℝ) ≤ 10) ((le_self_pow₀ (by norm_num) (by norm_num)).trans hT))
      nlinarith
    have h2 : (q : ℝ) * T ^ 10 * Real.exp (20 * Real.log T) ≤ Real.exp U := by
      rw [haq, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    nlinarith
  have hb1 : Real.exp lo + 1 ≤ Real.exp U := by
    have h1 : Real.exp lo ≤ Real.exp (U - 30 * Real.log T) := Real.exp_le_exp.2 (by linarith)
    have h2 : (1 : ℝ) ≤ Real.exp (U - 30 * Real.log T) := Real.one_le_exp (by linarith)
    have h3 : Real.exp (U - 30 * Real.log T) * Real.exp (30 * Real.log T) = Real.exp U := by
      rw [← Real.exp_add]; ring_nf
    nlinarith
  have hM1 : M + 1 ≤ Real.exp U := by
    rcases max_cases ((q : ℝ) * T ^ 10) (Real.exp lo) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hM, h] <;> assumption
  refine ⟨⌈M⌉₊, Nat.ceil_pos.2 omega1_relation, (le_max_left _ _).trans (Nat.le_ceil M), ?_, ?_⟩
  · have hc : Real.exp lo ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil M)
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos lo) hc)]
    exact hc
  · have hc0 : (0 : ℝ) < ⌈M⌉₊ := by exact_mod_cast Nat.ceil_pos.2 omega1_relation
    rw [Real.log_le_iff_le_exp hc0]
    exact (Nat.ceil_lt_add_one omega1_relation.le).le.trans hM1

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
private theorem exists_intermediate_moduli {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {q : σ → ℕ} [∀ α, NeZero (q α)] {lo U : ℝ}
    (tail_in_u : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) (quadratic_form_axioms : σ' → ℕ)
    (prod_ne_zero_2 : ∀ a, 0 < quadratic_form_axioms a)
    (h_rat_in_o : ∀ a, (q (d (Sum.inl a)) : ℝ) * T ^ 10 ≤ quadratic_form_axioms a ∧ lo ≤ Real.log (quadratic_form_axioms a) ∧ Real.log (quadratic_form_axioms a) ≤ U) :
    ∃ Q : σ → ℕ, (∀ α, 0 < Q α) ∧ (∀ a, Q (d (Sum.inl a)) = quadratic_form_axioms a) ∧
      ∀ α, (q α : ℝ) * T ^ 10 ≤ Q α ∧ lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U := by
  choose state_machine_mono hq_exists using fun b : σ'' =>
    existence_large_smooth_number hT (Nat.pos_of_neZero (q (d (Sum.inr b)))) (tail_in_u (d (Sum.inr b))) hlo
  refine ⟨fun α => Sum.elim quadratic_form_axioms state_machine_mono (d.symm α), fun α => ?_, fun a => by simp, fun α => ?_⟩
  · obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · simpa using prod_ne_zero_2 a
    · simpa using (hq_exists b).1
  · obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · simpa using h_rat_in_o a
    · simpa using (hq_exists b).2

private theorem sqrt_scaled_inequality {a b e : ℝ} (_ha : 0 ≤ a) (hb : 0 < b) (he : 0 ≤ e) (x : ℝ) :
    x * Real.sqrt a ≤ (x * Real.sqrt (a / b) + e) * Real.sqrt b := by
  have quadratic_form_bound_by_rank : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have h : Real.sqrt (a / b) * Real.sqrt b = Real.sqrt a := by
    rw [Real.sqrt_div' a hb.le, div_mul_cancel₀ _ quadratic_form_bound_by_rank.ne']
  have : (x * Real.sqrt (a / b) + e) * Real.sqrt b = x * Real.sqrt a + e * Real.sqrt b := by
    rw [add_mul, mul_assoc, h]
  rw [this]
  have : 0 ≤ e * Real.sqrt b := mul_nonneg he quadratic_form_bound_by_rank.le
  linarith

end Lemmas

theorem main_descent_existence_admissible_function_sieve : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ radius_val : ℝ}
    {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ),
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 < Fintype.card σ' →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P q D R o ε,
      ∃ s' : approximation_data_admissible_function_sieve w sc h η (fun a => P (d (Sum.inl a))) (fun a => q (d (Sum.inl a))) (D + S₁ ^ 6 * Real.log S)
          (R + radius_val) (o + 2 * radius_val) (ε * Real.sqrt (Fintype.card σ / Fintype.card σ') + o₁ sc),
        s'.y = map_box_to_summand d s.y ∧ ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η fun a => P (d (Sum.inl a))) s'.y lo (U - 10 * Real.log sc.T)
            (δ * Real.sqrt (Fintype.card σ / Fintype.card σ') + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ radius_val σ' σ'' _ _ _ _ d hT _ hSup intro_hypothesis _ _ _ _ hr hR _
    hD tail_in_u prime_lower_bound _ _ hσ' s
  have hlo : lo + 30 * Real.log sc.T ≤ U := by simpa using prime_lower_bound
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hL : 0 ≤ Real.log sc.T :=
    Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hT.1)
  have ho : 0 ≤ o₁ sc := Real.rpow_nonneg valuation_subring_integral.le _
  have h_card_pos_3 : (0 : ℝ) < Fintype.card σ' := by exact_mod_cast hσ'
  have sigma_inr_eq_sum : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) hr.h_height_lower_bound_2
  have hS : (0 : ℝ) ≤ S := le_trans (by norm_num) hr.s_lower_bound_2
  refine ⟨⟨fun a => s.ζ (d (Sum.inl a)), fun a => s.good (d (Sum.inl a)), map_box_to_summand d s.y, ?_, ?_⟩, rfl, ?_⟩
  · have hR' : R ≤ S₁ := by linarith
    have hD' : D ≤ S / 10 ^ 9 :=
      hD.trans (div_le_div_of_nonneg_left hS (by norm_num) (by norm_num))
    exact predicate_push_bound hr hR' hD' (predicate_preserved_under_map _ s.rat)
  · intro X hX
    have h1 := closeness_preserved_under_map_admissible_function_sieve d s.Z_satisfies_relation X hX
    rw [y_component_sum_decomposition d (fun α => (s.ζ α).toapproximation_data_field_sieve_construction) X hX] at h1
    exact h1.trans (sqrt_scaled_inequality sigma_inr_eq_sum h_card_pos_3 ho ε)
  · intro δ hA Q' _ hQ' nonvanishing_log_representation J'
    obtain ⟨Q, h_log_height_nonneg_2, h_rat_in_o, hQ⟩ := exists_intermediate_moduli d hT.1 tail_in_u hlo Q' (fun a => Nat.pos_of_neZero (Q' a))
      (fun a => ⟨hQ' a, (nonvanishing_log_representation a).1, (nonvanishing_log_representation a).2.trans (by linarith)⟩)
    have : ∀ α, NeZero (Q α) := fun α => ⟨(h_log_height_nonneg_2 α).ne'⟩
    have matrix_j_def : ∀ b, Nonempty (w.field_sieve_data sc (Q (d (Sum.inr b))) (approx_bound_fn h η P (d (Sum.inr b)))) := fun b =>
      (hSup _ (intro_hypothesis (d (Sum.inr b)))).1 _ (hQ _).2.1 ((hQ _).2.2.trans (by linarith))
    have hA' : ∀ J : ∀ α, w.field_sieve_data sc (Q α) (approx_bound_fn h η P α),
        Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s.y (δ * Real.sqrt (Fintype.card σ)) :=
      fun J => hA Q (fun α => (hQ α).1) (fun α => (hQ α).2) J
    exact le_monotone_in_delta (closeness_via_restricted_judgments d Q matrix_j_def hA' Q' h_rat_in_o J') (sqrt_scaled_inequality sigma_inr_eq_sum h_card_pos_3 ho δ)

end spectral_character_approximation.canonical_submodule_pair

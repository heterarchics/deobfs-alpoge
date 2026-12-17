import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (separates_points_by_algebra_maps)
open bounded_height_framework_2.G (partition_block dimension_parameters)

namespace all_frame_structures_hold
variable {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n)

theorem row_empty_eq_one (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [growth_data_sorting_network_permutation_bounds.row, K.h_mon_empty_eq_one]

theorem single_pair {σ : Type} [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ] (α γ : σ) :
    K.row_at_label σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [growth_data_sorting_network_permutation_bounds.row_at_label]
  split_ifs <;> simp [row_empty_eq_one]

theorem sum_expansion_scaled_phase_map_valuation_shift {σ : Type} [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ] (α : σ) (v : σ × K.C → ℤ) :
    eval_2 (K.row_at_label σ) α v = ∑ I, K.row (has_int_sieve_bilinear_intersection_axioms_2.int α) I * (v (α, I) : A.computable_with_exp_bound) := by
  simp only [eval_2, growth_data_sorting_network_permutation_bounds.row_at_label, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp

theorem true_case {σ : Type} [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ] {α : σ}
    (h : has_int_sieve_bilinear_intersection_axioms_2.int α = true) (v : σ × K.C → ℤ) : eval_2 (K.row_at_label σ) α v = v (α, ∅) := by
  simp [sum_expansion_scaled_phase_map_valuation_shift, growth_data_sorting_network_permutation_bounds.row, h]

theorem decomposition_scaled_phase_map_valuation_shift {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    eval_2 (modified_weights top bot e w) α v = eval_2 w α v + ∑ β with top β = α, e β * eval_2 w (bot β) v := by
  simp only [eval_2, modified_weights, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem identity_when_top_ne {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : reduced_valuation top bot c v l = v l := by
  simp [reduced_valuation, h]

theorem compose_add {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    reduced_valuation top bot c' (reduced_valuation top bot c v) = reduced_valuation top bot (c + c') v := by
  funext l
  simp only [reduced_valuation, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem shift_zero_is_identity_scaled_phase_map_valuation_shift {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : reduced_valuation top bot 0 v = v := by
  funext l
  simp [reduced_valuation]

theorem shift_preserves_property_scaled_phase_map_valuation_shift {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : surjective_pair_condition (reduced_valuation top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨reduced_valuation top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [reduced_valuation, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [compose_add h, neg_add_cancel, shift_zero_is_identity_scaled_phase_map_valuation_shift]

theorem top_bot_disjoint {σ B : Type} [has_int_sieve_bilinear_intersection_axioms_2 σ] {top bot : B → σ}
    (hk : ∀ β, has_int_sieve_bilinear_intersection_axioms_2.int (top β) = false ∧ has_int_sieve_bilinear_intersection_axioms_2.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h

variable {σ : Type} [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ] {B : Type} [Fintype B]

theorem shift_coefficient_update {top bot : B → σ}
    (hk : ∀ β, has_int_sieve_bilinear_intersection_axioms_2.int (top β) = false ∧ has_int_sieve_bilinear_intersection_axioms_2.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : eval_2 (K.row_at_label σ) α (reduced_valuation top bot c v) =
      eval_2 (K.row_at_label σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.computable_with_exp_bound) := by
  rw [sum_expansion_scaled_phase_map_valuation_shift, sum_expansion_scaled_phase_map_valuation_shift]
  simp only [reduced_valuation, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [growth_data_sorting_network_permutation_bounds.val, Finset.sum_mul, growth_data_sorting_network_permutation_bounds.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem shift_additive_relation {top bot : B → σ}
    (hk : ∀ β, has_int_sieve_bilinear_intersection_axioms_2.int (top β) = false ∧ has_int_sieve_bilinear_intersection_axioms_2.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.computable_with_exp_bound) : compatible_weight_transfer (reduced_valuation top bot c) (modified_weights top bot e (K.row_at_label σ))
      (modified_weights top bot (fun β => e β + K.val (c β)) (K.row_at_label σ)) := by
  refine ⟨shift_preserves_property_scaled_phase_map_valuation_shift (top_bot_disjoint hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), eval_2 (K.row_at_label σ) (bot β) u = u (bot β, ∅) :=
    fun β u => true_case K (hk β).2 u
  have hs : ∀ β, reduced_valuation top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    identity_when_top_ne top bot c v fun β' => top_bot_disjoint hk β' β
  rw [decomposition_scaled_phase_map_valuation_shift, decomposition_scaled_phase_map_valuation_shift, shift_coefficient_update K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ] in
theorem linear_independence_criterion_scaled_phase_map_valuation_shift {𝒜 : Type} (P : A.homogeneous_prime_annihilator) (w : σ → 𝒜 → A.computable_with_exp_bound)
    (h : ∀ g : σ → entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    matrix_nonsingularity_mod_p P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l

theorem constant_frame_preservation {σ : Type} [Finite σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ] {top bot : B → σ}
    (hk : ∀ β, has_int_sieve_bilinear_intersection_axioms_2.int (top β) = false ∧ has_int_sieve_bilinear_intersection_axioms_2.int (bot β) = true) (e : B → A.computable_with_exp_bound) (P : A.homogeneous_prime_annihilator) :
    matrix_nonsingularity_mod_p P (modified_weights top bot e (K.row_at_label σ)) := by
  have hbot : ∀ (β : B) (γ : σ), has_int_sieve_bilinear_intersection_axioms_2.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), has_int_sieve_bilinear_intersection_axioms_2.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine linear_independence_criterion_scaled_phase_map_valuation_shift P _ fun g hg => ?_
  have h1 : ∀ γ, has_int_sieve_bilinear_intersection_axioms_2.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [modified_weights, single_pair, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : has_int_sieve_bilinear_intersection_axioms_2.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [modified_weights, single_pair, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : has_int_sieve_bilinear_intersection_axioms_2.int α
    · simp [h1 α hα']
    · simp [modified_weights, single_pair, Ne.symm hα, htop _ α hα']
  · simp

theorem frame_instance_construction : good_frame_structure_sieve_bilinear_intersection_axioms K σ where
  frame P := by
    refine linear_independence_criterion_scaled_phase_map_valuation_shift P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [single_pair, Ne.symm hα]) (by simp)] at this
    simpa [single_pair] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change eval_2 (K.row_at_label σ) (f β) v = _
    rw [sum_expansion_scaled_phase_map_valuation_shift, sum_expansion_scaled_phase_map_valuation_shift, hk]
    rfl
  add α γ u kernel_nonzero hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨reindex_valuation (elementary_row_update α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [reindex_valuation, elementary_row_update, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [reindex_valuation, elementary_row_update, Function.update_apply, kernel_nonzero.symm]
      · simp [reindex_valuation, elementary_row_update, Function.update_apply, h1]
    · simp only [decomposition_scaled_phase_map_valuation_shift, sum_expansion_scaled_phase_map_valuation_shift]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, reindex_valuation, elementary_row_update,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          add_right_inj]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [reindex_valuation, elementary_row_update, hβ, Ne.symm hβ]
  shear_map top bot c hsep := by
    refine ⟨fun v => ?_, shift_preserves_property_scaled_phase_map_valuation_shift (fun β β' => hsep.2 β β') c, fun hk e => shift_additive_relation K hk c e⟩
    rw [compose_add (fun β β' => hsep.2 β β'), add_neg_cancel, shift_zero_is_identity_scaled_phase_map_valuation_shift]

variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)

theorem dep_shift_representation (z : ι → K.C → ℤ) : evaluate_z_on_dep K dep z = modified_weights (fun β : partition_block dep => ((β, false) : dimension_parameters dep))
    (fun β => (β, true)) (fun β => K.val (z (bounded_height_framework_2.G.partition_block.fst_2 β))) (K.row_at_label (dimension_parameters dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [evaluate_z_on_dep, bounded_height_framework_2.G.adjugate_matrix_from_b, modified_weights]

theorem valuation_additive_height_bound_algebraic_independence (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [growth_data_sorting_network_permutation_bounds.val, add_mul, Finset.sum_add_distrib]

end all_frame_structures_hold

open all_frame_structures_hold in
theorem instance_main_estimates_and_descent_4 : prop_e_sieve_bilinear_intersection_axioms := by
  intro A n K
  refine ⟨fun σ _ _ _ => frame_instance_construction K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : partition_block dep, has_int_sieve_bilinear_intersection_axioms_2.int (((β, false) : dimension_parameters dep)) = false ∧
      has_int_sieve_bilinear_intersection_axioms_2.int (((β, true) : dimension_parameters dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := top_bot_disjoint hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, dep_shift_representation K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [evaluate_z_on_dep, bounded_height_framework_2.G.adjugate_matrix_from_b, growth_data_sorting_network_permutation_bounds.val]
  · funext v l
    simp [lift_z_with_pair, reduced_valuation]
  · simp only [lift_z_with_pair]
    rw [compose_add hsep]
    have h0 : ((fun β : partition_block dep => z (bounded_height_framework_2.G.partition_block.fst_2 β)) + fun β => (-z) (bounded_height_framework_2.G.partition_block.fst_2 β)) = 0 := by
      funext β I
      simp
    rw [h0, shift_zero_is_identity_scaled_phase_map_valuation_shift]
  · have he : (fun β : partition_block dep => K.val ((z' + z) (bounded_height_framework_2.G.partition_block.fst_2 β))) =
        fun β => K.val (z' (bounded_height_framework_2.G.partition_block.fst_2 β)) + K.val (z (bounded_height_framework_2.G.partition_block.fst_2 β)) := by
      funext β
      rw [Pi.add_apply, valuation_additive_height_bound_algebraic_independence]
    rw [dep_shift_representation, dep_shift_representation, he]
    exact shift_additive_relation K hk _ _
  · rw [dep_shift_representation]
    exact constant_frame_preservation K hk _ P

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions

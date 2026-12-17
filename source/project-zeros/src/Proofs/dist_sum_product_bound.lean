module
public import Proofs.scalar_pair_distance
public import Proofs.scaled_convex_hull
public import Proofs.shear_matrix_equidistribution
public import Proofs.box_projection_surjective
public import Proofs.family_independence_lemmas
public import Proofs.cone_eval_mod_p
public import Proofs.gaussian_factor_summation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}

theorem dist_sum_product_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] (L : 𝔅 → tensor_parameter_structure p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (ℓ : OnePoint (ZMod p) → option_int_type) (hℓ : ∀ v, (ℓ v).mk_word p = v)
    (hhi : ∀ b j μ, μ ∉ large_mu_set (L b).a → (L b).b j μ = 0 ∧ (L b).c j μ = 0)
    {E : product_finite_type → 𝔅 × Fin (r + 1) → ZMod (p ^ n)} (hE : uniform_random_variable E) (s : option_int_type) :
    dist (fibonacci_map_zmod_p p N (fun v => span_of_finset_pairwise Finset.univ fun b =>
        cone_family_by_option_int S n ((L b).a • weight_function_linear r (L b).b (L b).c) (fun o l => E o (b, l)) (ℓ v)) (s.mk_word p))
      (span_of_finset_pairwise Finset.univ fun b => cone_family_by_option_int S n (tensor_entry_construction r (L b).a (L b).b (L b).c) (fun o l => E o (b, l)) s) ≤
      (Fintype.card 𝔅 : ℝ) * Real.sqrt (log_bound_expression_lattice_approximation_constructions p r n) := by
  classical
  have hX : ∀ b, all_satisfy_predicate n ((L b).a • weight_function_linear r (L b).b (L b).c) := fun b => by
    have hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (L b).b := by
      obtain ⟨hm, hB, ha, hz⟩ := (L b).valuation_growth_b
      exact ⟨hm, hB, ha, fun m hm' => hz m ((L b).valuation_le_n.trans hm')⟩
    have hc : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (L b).c := by
      obtain ⟨hm, hB, ha, hz⟩ := (L b).truncated_sequence_prop
      exact ⟨hm, hB, ha, fun m hm' => hz m ((L b).valuation_le_n.trans hm')⟩
    exact spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_convex_hull_decomposition.scaled_convex_hull_membership (L b).a hb hc
  have h_combined_conditions : ∀ b, uniform_random_variable (fun o (i : Fin (r + 1)) => E o (b, i)) := fun b => by
    let φ : (𝔅 × Fin (r + 1) → ZMod (p ^ n)) →+ (Fin (r + 1) → ZMod (p ^ n)) :=
      { toFun := fun x i => x (b, i)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hφ : Function.Surjective φ := fun y => ⟨fun x => if x.1 = b then y x.2 else 0, by
      funext i
      simp [φ]⟩
    exact spectral_character_approximation.matrix_word_data.composition_preserves_property_predicate_height_bounds (spectral_character_approximation.global_zeta_properties.partition_equidistribution.surjective_product_map_surjective φ hφ) E hE
  have h_eisenstein_data := ((indep_pi_iff (E := fun x o => E o x)).1 hE).2
  have key : ∀ l : List 𝔅, l.Nodup →
      dist (fibonacci_map_zmod_p p N (fun v => (l.map fun b =>
          cone_family_by_option_int S n ((L b).a • weight_function_linear r (L b).b (L b).c) (fun o i => E o (b, i)) (ℓ v)).foldr (· ⊞₂ ·) 0) (s.mk_word p))
        ((l.map fun b => cone_family_by_option_int S n (tensor_entry_construction r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s).foldr (· ⊞₂ ·) 0) ≤
        (l.length : ℝ) * Real.sqrt (log_bound_expression_lattice_approximation_constructions p r n) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
      rw [entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function.vanishing_of_constant_function, dist_self]
    | cons b l ih =>
      intro hl
      have hbl : b ∉ l := (List.nodup_cons.1 hl).1
      have ih' := ih (List.nodup_cons.1 hl).2
      set Z' : product_finite_type → 𝔅 × Fin (r + 1) → ZMod (p ^ n) := fun o x => if x.1 = b then 0 else E o x with hZ'
      have h_tau_fixes_beta : ∀ β ∈ l, ∀ v, stabilizer_of_coloring Z' (cone_family_by_option_int S n ((L β).a • weight_function_linear r (L β).b (L β).c) (fun o i => E o (β, i)) v) := by
        intro β hβ v
        have kernel_nonzero_2 : β ≠ b := fun h => hbl (h ▸ hβ)
        refine stabilizer_of_coloring.mono (cone_eval_is_nonneg S (hX β) (h_combined_conditions β) v) fun o o' h => ?_
        funext i
        have := congrFun h (β, i)
        simpa [hZ', kernel_nonzero_2] using this
      have h_foldr_zero : ∀ (l' : List 𝔅) (g : 𝔅 → W.M.F), (∀ β ∈ l', stabilizer_of_coloring Z' (g β)) →
          stabilizer_of_coloring Z' ((l'.map g).foldr (· ⊞₂ ·) 0) := by
        intro l' g
        induction l' with
        | nil => intro _; exact fun g' _ => smul_zero_eq_zero_indexed_family_kernel_3 g'
        | cons β l' ih2 =>
          intro hg
          have h1 := hg β (List.mem_cons_self ..)
          have h2 := ih2 fun γ hγ => hg γ (List.mem_cons_of_mem _ hγ)
          exact fun g' hg' => by
            show g' • (g β ⊞₂ (l'.map g).foldr (· ⊞₂ ·) 0) = g β ⊞₂ (l'.map g).foldr (· ⊞₂ ·) 0
            rw [smul_add_distributive, h1 g' hg', h2 g' hg']
      set y : OnePoint (ZMod p) → W.M.F := fun v => (l.map fun β =>
        cone_family_by_option_int S n ((L β).a • weight_function_linear r (L β).b (L β).c) (fun o i => E o (β, i)) (ℓ v)).foldr (· ⊞₂ ·) 0 with hy
      have h_height_bound_3 : ∀ v ∈ N, stabilizer_of_coloring Z' (y v) := fun v _ => h_foldr_zero l _ fun β hβ => h_tau_fixes_beta β hβ (ℓ v)
      have hind : Indep (fun o (i : Fin (r + 1)) => E o (b, i)) Z' := by
        have hT := additive_combinatorics_sieve.independence_of_independent_families h_eisenstein_data
          (A := fun x o => if x.1 = b then E o x else (0 : ZMod (p ^ n)))
          (B := fun x o => if x.1 = b then (0 : ZMod (p ^ n)) else E o x)
          (fun x o o' h => by simp only [h])
          (fun x o o' h => by simp only [h])
          (fun x => by
            by_cases hx : x.1 = b
            · simp only [hx, if_true]
              exact (additive_combinatorics_sieve.indep_trivial 0 (h_eisenstein_data.1 x)).symm
            · simp only [hx, if_false]
              exact additive_combinatorics_sieve.indep_trivial 0 (h_eisenstein_data.1 x))
        refine hT.mono ?_ ?_
        · intro o o' h
          funext i
          have := congrFun h (b, i)
          simpa using this
        · intro o o' h
          exact h
      have hH := distance_bound_sieve_approximation S hW hn hp hrp (L b) hN ℓ hℓ h_height_bound_3 (h_combined_conditions b) hind (hhi b) s
      have moller_column_decomposition : dist (convolution_mixture S (L b) r N ℓ y (fun o i => E o (b, i)) s)
          (cone_family_by_option_int S n (tensor_entry_construction r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂ fibonacci_map_zmod_p p N y (s.mk_word p)) ≤
          Real.sqrt (log_bound_expression_lattice_approximation_constructions p r n) := by
        have := Real.abs_le_sqrt hH
        rwa [abs_of_nonneg dist_nonneg] at this
      have modular_difference_expression_derivative : dist (cone_family_by_option_int S n (tensor_entry_construction r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂ fibonacci_map_zmod_p p N y (s.mk_word p))
          (cone_family_by_option_int S n (tensor_entry_construction r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂
            (l.map fun β => cone_family_by_option_int S n (tensor_entry_construction r (L β).a (L β).b (L β).c) (fun o i => E o (β, i)) s).foldr (· ⊞₂ ·) 0) ≤
          (l.length : ℝ) * Real.sqrt (log_bound_expression_lattice_approximation_constructions p r n) := by
        refine (op_lipschitz _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact ih'
      show dist (convolution_mixture S (L b) r N ℓ y (fun o i => E o (b, i)) s)
          (cone_family_by_option_int S n (tensor_entry_construction r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂
            (l.map fun β => cone_family_by_option_int S n (tensor_entry_construction r (L β).a (L β).b (L β).c) (fun o i => E o (β, i)) s).foldr (· ⊞₂ ·) 0) ≤
          ((b :: l).length : ℝ) * Real.sqrt (log_bound_expression_lattice_approximation_constructions p r n)
      calc _ ≤ Real.sqrt (log_bound_expression_lattice_approximation_constructions p r n) + (l.length : ℝ) * Real.sqrt (log_bound_expression_lattice_approximation_constructions p r n) :=
            (dist_triangle _ _ _).trans (add_le_add moller_column_decomposition modular_difference_expression_derivative)
        _ = ((b :: l).length : ℝ) * Real.sqrt (log_bound_expression_lattice_approximation_constructions p r n) := by
            rw [List.length_cons, Nat.cast_succ]
            ring
  have h := key (Finset.univ : Finset 𝔅).toList (Finset.nodup_toList _)
  rw [Finset.length_toList, Finset.card_univ] at h
  exact h

end spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds

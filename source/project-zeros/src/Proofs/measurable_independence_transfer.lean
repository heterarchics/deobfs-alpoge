module

public import Proofs.shear_matrix_equidistribution
public import Proofs.tower_map_additivity
public import Proofs.uniform_random_extension

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace matrix_word_data

namespace measurable_independence

theorem measurable_transfer_via_injection {hp_decomp h_witness_76 : Type} {Z : product_finite_type → hp_decomp} {Z' : product_finite_type → h_witness_76}
    (h : ∀ ω ω', Z' ω = Z' ω' → Z ω = Z ω') {u : w.A.M.F} (hu : probabilistic_independence_bounds.stabilizer_of_coloring Z u) : probabilistic_independence_bounds.stabilizer_of_coloring Z' u := by
  intro g hg
  apply hu g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem indep_group_action {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : product_finite_type → Γ} {X : product_finite_type → Δ}
    (h : uniform_random_variable fun o => (A o, X o)) : uniform_random_variable fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact uniform_random_variable.comp h (equiv_is_valid (Equiv.ofBijective _ hg))

theorem filtered_measure_bound {Θ : Type} [Fintype Θ] {T : product_finite_type → Θ} (hT : uniform_random_variable T) (P : Θ → Prop)
    [DecidablePred P] {τ : ℝ} (h_tau0_nonneg : 0 ≤ τ)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ τ * Fintype.card Θ) : probability_x (fun o => P (T o)) ≤ τ := by
  classical
  rw [independent_family_measure.probability_of_preimage hT P, gl_index_type.probability_x]
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact h_tau0_nonneg
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    convert h using 3
    ext x
    simp only [Finset.mem_filter]

theorem block_2 {hp_decomp h_witness_76 : Type} {Z₁ : product_finite_type → hp_decomp} {Z₂ : product_finite_type → h_witness_76} (hi : probabilistic_independence_bounds.Indep Z₁ Z₂) {a p v : w.A.M.F}
    (ha : probabilistic_independence_bounds.stabilizer_of_coloring Z₁ a) (hp : probabilistic_independence_bounds.stabilizer_of_coloring Z₁ p) (boolean_component_weight : probabilistic_independence_bounds.stabilizer_of_coloring Z₂ v) (ha0 : a.step_mean = 0) (hp0 : p.step_mean = 0) :
    (a ⊞₂ v) ⊞₂ p = (a ⊞₂ p) ⊞₂ v := by
  have hap : (a ⊞₂ p).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ha0, hp0, add_zero]
  have h := (pythagorean_indep_families hi (zero_implies_vanishing_under_hypothesis w.A.prod ha0) (zero_implies_vanishing_under_hypothesis w.A.prod hp0)
    (zero_implies_vanishing_under_hypothesis w.A.prod hap) ha hp boolean_component_weight (fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g)).2.2
  rwa [op_zero_right, op_zero_right] at h

end measurable_independence

variable {valuation_and_derivative_properties Γ Γ' Δ : Type} [Fintype valuation_and_derivative_properties] [Fintype Γ] [Fintype Γ'] [Fintype Δ] [Nonempty valuation_and_derivative_properties]

open Classical in
theorem action_transfer_le_property {act : Γ → Δ → Γ} {act' : Γ' → Δ → Γ'} (h_act_def : ∀ d, Function.Bijective fun b => act' b d)
    {j : valuation_and_derivative_properties × Γ' → Γ} (hj : uniform_fiber_cardinality j) (ρ : ℝ≥0) {ξ : approximation_data_field_sieve_construction w Γ} {index_map_x : approximation_data_field_sieve_construction w Γ'} {y : approximation_data_field_sieve_construction w Δ}
    {δ e e' S Λ τ : ℝ}
    (hn : corner_distance_structure (perturbed_element_construction ρ Prod.fst (preimage_2 j hj ξ)) (perturbed_element_construction ρ Prod.fst (preimage_2 Prod.snd prod_snd_is_valid index_map_x)) e)
    (hM : valuation_ordering_property ξ S Λ e') (h_tau0_nonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : valuation_and_derivative_properties × Γ' × Δ =>
        act (j (p.1, p.2.1)) p.2.2 ≠ j (p.1, act' p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card valuation_and_derivative_properties * Fintype.card Γ' * Fintype.card Δ))
    (h : Le act ξ y δ) : Le act' index_map_x y (δ + 2 * e + e' + Λ * sqrt_three_tau_power_plus_tau_h τ S) := by
  refine ⟨h_act_def, fun B X hBX => ?_⟩
  obtain ⟨U, hT⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2.extension_of_property (Θ := valuation_and_derivative_properties) (fun o => (B o, X o)) hBX
  have hT₂ : uniform_random_variable fun o => ((U o, B o), X o) := by
    let eq : (Γ' × Δ) × valuation_and_derivative_properties ≃ (valuation_and_derivative_properties × Γ') × Δ :=
      { toFun := fun p => ((p.2, p.1.1), p.1.2), invFun := fun q => ((q.1.2, q.2), q.1.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact uniform_random_variable.comp hT (equiv_is_valid eq)
  have hT₃ : uniform_random_variable fun o => (U o, B o, X o) := uniform_random_variable.comp hT₂ (equiv_is_valid (Equiv.prodAssoc _ _ _))
  have hT₄ : uniform_random_variable fun o => ((U o, act' (B o) (X o)), X o) := by
    have hg : Function.Bijective fun p : (valuation_and_derivative_properties × Γ') × Δ => ((p.1.1, act' p.1.2 p.2), p.2) := by
      constructor
      · rintro ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩ he
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨rfl, h1⟩, rfl⟩ := he
        rw [(h_act_def d).1 h1]
      · rintro ⟨⟨a, c⟩, d⟩
        obtain ⟨b, hb⟩ := (h_act_def d).2 c
        exact ⟨((a, b), d), by simp only at hb ⊢; rw [hb]⟩
    exact uniform_random_variable.comp hT₂ (equiv_is_valid (Equiv.ofBijective _ hg))
  obtain ⟨h_dep, hX, h_prob_bound_4⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hT₂
  obtain ⟨h_indep_pair_21, -, h_indep_bound⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hT₄
  obtain ⟨-, hU, hiV⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hT
  obtain ⟨hB, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hBX
  obtain ⟨-, hB₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_indep_pair_21
  have hV₂ : uniform_random_variable fun o => (act' (B o) (X o), X o) := measurable_independence.indep_group_action h_act_def hBX
  have hA : uniform_random_variable fun o => j (U o, B o) := uniform_random_variable.comp h_dep hj
  have hA₂ : uniform_random_variable fun o => j (U o, act' (B o) (X o)) := uniform_random_variable.comp h_indep_pair_21 hj
  have h_mul_le_16 : uniform_random_variable fun o => (j (U o, B o), X o) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, hX, h_prob_bound_4.mono (fun _ _ h => congrArg j h) (fun _ _ h => h)⟩
  have hA₁ : uniform_random_variable fun o => act (j (U o, B o)) (X o) := (indep_pair_iff_probabilistic_independence_bounds_3.1 (measurable_independence.indep_group_action h.1 h_mul_le_16)).1
  have hδ : dist (ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X)
      (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ≤ δ := h.2 _ X h_mul_le_16
  have hpr : probability_x (fun o => act (j (U o, B o)) (X o) ≠ j (U o, act' (B o) (X o))) ≤ τ :=
    measurable_independence.filtered_measure_bound hT₃
      (fun p : valuation_and_derivative_properties × Γ' × Δ => act (j (p.1, p.2.1)) p.2.2 ≠ j (p.1, act' p.2.1 p.2.2)) h_tau0_nonneg
      (by rw [Fintype.card_prod, Fintype.card_prod]; push_cast; convert hτ using 1; ring)
  have infimum_related_value : dist (ξ.Y fun o => act (j (U o, B o)) (X o)) (ξ.Y fun o => j (U o, act' (B o) (X o))) ≤
      e' + Λ * sqrt_three_tau_power_plus_tau_h τ S := hM _ _ hA₁ hA₂ τ h_tau0_nonneg hτ₁ hpr
  have hn₁ : dist (ξ.Y (fun o => j (U o, B o)) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U)
      (index_map_x.Y B ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) ≤ e := hn _ h_dep
  have hn₂ : dist (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U)
      (index_map_x.Y (fun o => act' (B o) (X o)) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) ≤ e := hn _ h_indep_pair_21
  have hF₁ : probabilistic_independence_bounds.stabilizer_of_coloring (fun o => (U o, B o)) (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) ∧
      (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U).step_mean = 0 := by
    have hf := perturbed_fixes_X ρ Prod.fst (zero_2 : approximation_data_field_sieve_construction w (valuation_and_derivative_properties × Γ')) _ h_dep
    have hm := perturbed_mean_is_zero ρ Prod.fst (zero_2 : approximation_data_field_sieve_construction w (valuation_and_derivative_properties × Γ')) _ h_dep
    simp only [zero_2, midpoint_zero_left] at hf hm
    exact ⟨hf, hm⟩
  have hF₂ : probabilistic_independence_bounds.stabilizer_of_coloring (fun o => (U o, act' (B o) (X o))) (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) := by
    have hf := perturbed_fixes_X ρ Prod.fst (zero_2 : approximation_data_field_sieve_construction w (valuation_and_derivative_properties × Γ')) _ h_indep_pair_21
    simp only [zero_2, midpoint_zero_left] at hf
    exact hf
  have h_main_8 : probabilistic_independence_bounds.stabilizer_of_coloring U (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) := fun g hg => by
    rw [smul_comm, W_Z_satisfies_predicate (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (indep_pair_iff_probabilistic_independence_bounds_3.1 h_dep).1.1 g hg]
  have boolean_component_weight := y.fix X hX
  have r₀ := measurable_independence.block_2 h_prob_bound_4 (measurable_independence.measurable_transfer_via_injection (fun _ _ h => congrArg Prod.snd h) (index_map_x.fix B hB))
    hF₁.1 boolean_component_weight (index_map_x.mean B hB) hF₁.2
  have r₁ := measurable_independence.block_2 h_prob_bound_4 (measurable_independence.measurable_transfer_via_injection (fun _ _ h => congrArg j h) (ξ.fix _ hA))
    hF₁.1 boolean_component_weight (ξ.mean _ hA) hF₁.2
  have r₂ := measurable_independence.block_2 h_indep_bound (measurable_independence.measurable_transfer_via_injection (fun _ _ h => congrArg j h) (ξ.fix _ hA₂))
    hF₂ boolean_component_weight (ξ.mean _ hA₂) hF₁.2
  have r₃ := measurable_independence.block_2 h_indep_bound
    (measurable_independence.measurable_transfer_via_injection (fun _ _ h => congrArg Prod.snd h) (index_map_x.fix _ hB₂)) hF₂ boolean_component_weight (index_map_x.mean _ hB₂) hF₁.2
  have inl_in_full_range := (approximation_data_field_sieve_construction.box index_map_x y).fix _ hBX
  have size_bound := measurable_independence.measurable_transfer_via_injection (Z := fun o => (act' (B o) (X o), X o)) (Z' := fun o => (B o, X o))
    (fun _ _ h => by simp only [Prod.mk.injEq] at h ⊢; rw [h.1, h.2]; exact ⟨rfl, rfl⟩) ((approximation_data_field_sieve_construction.box index_map_x y).fix _ hV₂)
  have iso := dist_independent_shift hBX.1 hU.1 hiV inl_in_full_range size_bound h_main_8 ((approximation_data_field_sieve_construction.box index_map_x y).mean _ hBX)
    ((approximation_data_field_sieve_construction.box index_map_x y).mean _ hV₂) hF₁.2
  simp only [approximation_data_field_sieve_construction.box, approximation_data_field_sieve_construction.pair_apply_x] at iso
  rw [← iso]
  have t₁ := op_lipschitz (index_map_x.Y B ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) (y.Y X)
    (ξ.Y (fun o => j (U o, B o)) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) (y.Y X)
  have t₂ := op_lipschitz (ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U)
    (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U)
  have t₃ := op_lipschitz (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U)
    (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U)
  have t3_applied := op_lipschitz (ξ.Y (fun o => act (j (U o, B o)) (X o))) (y.Y X)
    (ξ.Y (fun o => j (U o, act' (B o) (X o)))) (y.Y X)
  have t₄ := op_lipschitz (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) (y.Y X)
    (index_map_x.Y (fun o => act' (B o) (X o)) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) (y.Y X)
  rw [dist_self, add_zero] at t₁ t₂ t₃ t3_applied t₄
  rw [dist_comm] at hn₁
  calc _ ≤ dist ((index_map_x.Y B ⊞₂ y.Y X) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U)
          ((ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) +
        dist ((ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U)
          ((ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) +
        dist ((ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U)
          ((ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) +
        dist ((ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U)
          ((index_map_x.Y (fun o => act' (B o) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) :=
        (dist_triangle _ _ _).trans (add_le_add (dist_triangle4 _ _ _ _) le_rfl)
    _ ≤ e + δ + (e' + Λ * sqrt_three_tau_power_plus_tau_h τ S) + e := by
        rw [← r₀, ← r₁] at t₁
        rw [← r₂, ← r₃] at t₄
        linarith
    _ = δ + 2 * e + e' + Λ * sqrt_three_tau_power_plus_tau_h τ S := by ring

end matrix_word_data

end spectral_character_approximation

module
public import Proofs.zmod_tuple_bijections
public import Proofs.shifted_convolution_bound
public import Proofs.weighted_integral_cone
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.admissible_density_projection
public import Proofs.independent_family_props
public import Proofs.coordinate_dependence_reindex
public import Proofs.uniform_random_var_equiv
public import Proofs.kernel_equivariance_local
public import Proofs.conditional_expectation
public import Proofs.good_regime_eventual_bounds
public import Proofs.finset_sum_cone_lemmas
public import Proofs.fiber_partition_decomp
public import Proofs.convex_finsum_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.valid_modular_assignment

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

section Split

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} {Γ : Type} [Fintype Γ]

def split_product_equiv (α : σ) : ((∀ β, ZMod (q β)) × Γ) ≃ ((∀ β : {β // β ≠ α}, ZMod (q β)) × (ZMod (q α) × Γ)) where
  toFun p := (fun β => p.1 β.1, (p.1 α, p.2))
  invFun r := (fun β => if h : β = α then h ▸ r.2.1 else r.1 ⟨β, h⟩, r.2.2)
  left_inv p := by
    ext β
    · by_cases h : β = α
      · subst h; simp
      · simp [h]
    · rfl
  right_inv r := by
    ext β
    · simp [β.2]
    · simp
    · rfl

end Split

section Step

variable {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
  {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

private theorem product_split_at_element {𝒦 : Set w.A.M.F} (cone_indep_bounds : convex_hull_like_set 𝒦) (α : σ) (u : σ → w.A.M.F)
    (hu : ∀ β, u β ∈ 𝒦) : span_of_finset_pairwise Finset.univ u = u α ⊞₂ span_of_finset_pairwise (Finset.univ.erase α) u := by
  rw [← Finset.insert_erase (Finset.mem_univ α)]
  rw [independent_sum_insert cone_indep_bounds (Finset.notMem_erase α _) (fun i _ => hu i)]
  rw [Finset.insert_erase (Finset.mem_univ α)]

omit [Fintype σ] in
private theorem finite_set_preserves_vanishing {𝒦 : Set w.A.M.F} (cone_indep_bounds : convex_hull_like_set 𝒦) {Δ : Type} {Z : product_finite_type → Δ} (s : Finset σ)
    (u : σ → w.A.M.F) (hu : ∀ β, u β ∈ 𝒦) (hf : ∀ β ∈ s, stabilizer_of_coloring Z (u β)) : stabilizer_of_coloring Z (span_of_finset_pairwise s u) := by
  induction s using Finset.induction_on with
  | empty => rw [finsum_empty_is_zero]; exact filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z
  | insert a s ha ih =>
    rw [independent_sum_insert cone_indep_bounds ha (fun i _ => hu i)]
    exact sieve_projection_bounds.indep_add_mem (hf a (Finset.mem_insert_self a s)) (ih fun β hβ => hf β (Finset.mem_insert_of_mem hβ))

omit [Fintype σ] [DecidableEq σ] in
private theorem finite_sum_preserves_property_sieve_main_bound {𝒦 : Set w.A.M.F} (cone_indep_bounds : convex_hull_like_set 𝒦) (hN : ∀ y ∈ 𝒦, is_nonpositive_on_special_set y) (s : Finset σ)
    (u : σ → w.A.M.F) (hu : ∀ β, u β ∈ 𝒦) : is_nonpositive_on_special_set (span_of_finset_pairwise s u) :=
  hN _ (convex_hull_like_set.finsum_mem_cone cone_indep_bounds fun i _ => hu i)

theorem cone_level_step_bound (K : ∀ α, approximation_data_field_sieve_construction w (ZMod (q α))) (α : σ) {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc (q α) a)
    (hK : (K α).Y = J.Y) (c : Γ → Θ) (hcard : (Fintype.card Θ : ℝ) ≤ Real.exp sc.T) (κ : Θ → ℤ)
    {U U' : product_finite_type → ∀ β, ZMod (q β)} {X : product_finite_type → Γ} (hUX : uniform_random_variable (shifted_pair U X)) (h_shifted_pair_data_2 : uniform_random_variable (shifted_pair U' X))
    (h_c_prime : ∀ o β, β ≠ α → U' o β = U o β) {p : ℝ} (hp : p ≤ 1 / 4)
    (h_apply : probability_x (fun o => lift_vec_to_O (fun o => U' o α) o ≠
      lift_vec_to_O (fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α))) o) ≤ p)
    (h_discrepancy_bound : probability_x (fun o => lift_vec_to_O (fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α))) o ≠
      κ (c (X o)) + lift_vec_to_O (fun o => U o α) o) ≤ sc.τ / 4) :
    dist ((approximation_data_field_sieve_construction.iInf_mem_x K).Y U ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => c (X o)))
      ((approximation_data_field_sieve_construction.iInf_mem_x K).Y U' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => c (X o))) ≤
      50 * sc.e + (20 * sc.e + 20 * entropy_growth_bound (2 * p + 2 * sc.τ) sc.T) := by
  classical
  set V : product_finite_type → ZMod (q α) := fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α)) with h_eval_2
  set F : w.A.M.F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => c (X o)) with h_theta_zero_linear
  obtain ⟨hU, hX, independence_bound_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hUX
  obtain ⟨hU', -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_shifted_pair_data_2
  obtain ⟨hUc, h_indep_subset⟩ := (indep_pi_iff (E := fun β o => U o β)).1 hU
  obtain ⟨h_indep_pi_family_3, h_indep_iff⟩ := (indep_pi_iff (E := fun β o => U' o β)).1 hU'
  have h_proper_shifted : uniform_random_variable (shifted_pair (fun o => U o α) X) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hUc α, hX, independence_bound_2.mono (fun _ _ h => by rw [h]) (fun _ _ h => h)⟩
  have hV : uniform_random_variable V := uniform_random_variable.fst_2 (uniform_random_variable.add_shift h_proper_shifted (fun x => ((κ (c x) : ℤ) : ZMod (q α))))
  set Z : product_finite_type → ∀ β : {β // β ≠ α}, ZMod (q β) := fun o β => U o β.1 with z_def_4
  set Z' : product_finite_type → ZMod (q α) × Γ := shifted_pair (fun o => U o α) X with h_fn
  have h_sets_eq : Indep Z Z' := by
    have h := uniform_random_variable.comp hUX (equiv_is_valid (split_product_equiv (q := q) (Γ := Γ) α))
    exact (indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.2
  have h_continuous_lift_exists : Loc fun o => c (X o) := Loc.comp hX.1 c
  have stabilizer_fixed_point_4 : stabilizer_of_coloring Z' F := stabilizer_of_coloring.mono (W_Z_satisfies_predicate h_continuous_lift_exists) (fun o o' h => by
    simp only [h_fn, shifted_pair, Prod.mk.injEq] at h; simp only [h.2])
  have h_encard_le : stabilizer_of_coloring Z' (J.Y fun o => U o α) := stabilizer_of_coloring.mono (J.fix _ (hUc α)) (fun o o' h => by
    simp only [h_fn, shifted_pair, Prod.mk.injEq] at h; exact h.1)
  have j_le_vj : stabilizer_of_coloring Z' (J.Y V) := stabilizer_of_coloring.mono (J.fix _ hV) (fun o o' h => by
    simp only [h_fn, shifted_pair, Prod.mk.injEq] at h; simp only [h_eval_2, h.1, h.2])
  obtain ⟨𝒦, cone_indep_bounds, hmem, hN⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_indep_subset
    (x := fun β => (K β).Y fun o => U o β) fun β =>
      ⟨zero_norm_implies_special_property ((K β).mean _ (hUc β)), (K β).fix _ (hUc β)⟩
  obtain ⟨h_filtration_4, cone_indep_bounds_2, tau_maps_into_o, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_indep_iff
    (x := fun β => (K β).Y fun o => U' o β) fun β =>
      ⟨zero_norm_implies_special_property ((K β).mean _ (h_indep_pi_family_3 β)), (K β).fix _ (h_indep_pi_family_3 β)⟩
  set shift_erase : w.A.M.F := span_of_finset_pairwise (Finset.univ.erase α) (fun β => (K β).Y fun o => U o β) with h_prod_bound
  have h_fun_eq_3 : span_of_finset_pairwise (Finset.univ.erase α) (fun β => (K β).Y fun o => U' o β) = shift_erase := by
    refine finset_sum_congr_modular_pair_constructions fun β hβ => ?_
    have kernel_nonzero_2 : β ≠ α := Finset.ne_of_mem_erase hβ
    simp only [h_c_prime _ β kernel_nonzero_2]
  have h_nonpos_on_special_2 : is_nonpositive_on_special_set shift_erase := finite_sum_preserves_property_sieve_main_bound cone_indep_bounds hN _ _ hmem
  have h_stabilizer_finite : stabilizer_of_coloring Z shift_erase := finite_set_preserves_vanishing cone_indep_bounds _ _ hmem fun β hβ =>
    stabilizer_of_coloring.mono ((K β).fix _ (hUc β)) (fun o o' h => by
      have := congrFun h ⟨β, Finset.ne_of_mem_erase hβ⟩
      simpa [z_def_4] using this)
  have h_product_bound_3 : (approximation_data_field_sieve_construction.iInf_mem_x K).Y U = (J.Y fun o => U o α) ⊞₂ shift_erase := by
    show span_of_finset_pairwise Finset.univ (fun β => (K β).Y fun o => U o β) = _
    rw [product_split_at_element cone_indep_bounds α _ hmem, hK]
  have h_extend_scheme : (approximation_data_field_sieve_construction.iInf_mem_x K).Y U' = (J.Y fun o => U' o α) ⊞₂ shift_erase := by
    show span_of_finset_pairwise Finset.univ (fun β => (K β).Y fun o => U' o β) = _
    rw [product_split_at_element cone_indep_bounds_2 α _ tau_maps_into_o, hK, h_fun_eq_3]
  have hunit : dist (J.Y V ⊞₂ F) (J.Y (fun o => U o α) ⊞₂ F) ≤ 50 * sc.e := by
    refine spectral_character_approximation.jacobian_chart_compatibility_lifting.shifted_convolution_distance_bound_zeta_approximation_and_discrepancy w J J (ceiling_of_N := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      h_continuous_lift_exists hcard (hUc α) ?_ κ hV ?_
    · exact (independence_bound_2.mono (fun _ _ h => by rw [h]) (fun o o' h => by simp only [h])).symm.symm
    · simpa using h_discrepancy_bound
  have h_integrable_15 : dist (J.Y fun o => U' o α) (J.Y V) ≤ 20 * sc.e + 20 * entropy_growth_bound (2 * p + 2 * sc.τ) sc.T :=
    main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement w J J (h_indep_pi_family_3 α) hV hp h_apply
  have hA := (dist_add_indep_eq (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_sets_eq h_nonpos_on_special_2 h_stabilizer_finite h_encard_le stabilizer_fixed_point_4).2
  have hB := (dist_add_indep_eq (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_sets_eq h_nonpos_on_special_2 h_stabilizer_finite j_le_vj stabilizer_fixed_point_4).2
  have hC := (dist_add_indep_eq (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_sets_eq h_nonpos_on_special_2 h_stabilizer_finite (sieve_projection_bounds.indep_add_mem j_le_vj stabilizer_fixed_point_4)
    (sieve_projection_bounds.indep_add_mem h_encard_le stabilizer_fixed_point_4)).1
  rw [h_product_bound_3, h_extend_scheme]
  calc dist ((J.Y fun o => U o α) ⊞₂ shift_erase ⊞₂ F) ((J.Y fun o => U' o α) ⊞₂ shift_erase ⊞₂ F)
      ≤ dist ((J.Y fun o => U o α) ⊞₂ shift_erase ⊞₂ F) (J.Y V ⊞₂ shift_erase ⊞₂ F) +
        dist (J.Y V ⊞₂ shift_erase ⊞₂ F) ((J.Y fun o => U' o α) ⊞₂ shift_erase ⊞₂ F) := dist_triangle _ _ _
    _ ≤ 50 * sc.e + (20 * sc.e + 20 * entropy_growth_bound (2 * p + 2 * sc.τ) sc.T) := by
      gcongr
      · rw [op_commutativity (J.Y fun o => U o α), op_commutativity (J.Y V), ← hA, ← hB, dist_comm, hC]
        exact hunit
      · refine (op_lipschitz _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        refine (op_lipschitz _ _ _ _).trans ?_
        rw [dist_self, add_zero, dist_comm]
        exact h_integrable_15

end Step

section section_local_2

variable {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q' : σ → ℕ} [∀ α, NeZero (q' α)]
  {Γ₀ Γ Θ tiling_type : Type} [Fintype Γ₀] [Fintype Γ] [Fintype Θ]

def partial_action_rewrite (f : Γ₀ → ∀ α, ZMod (q' α)) (act : Γ₀ → Γ → Γ₀) (S : Finset σ) (a : Γ₀) (x : Γ) :
    ∀ α, ZMod (q' α) :=
  fun α => if α ∈ S then f (act a x) α else f a α

theorem multi_coordinate_perturbation_bound (f : Γ₀ → ∀ α, ZMod (q' α)) (h_u_exists_4 : uniform_fiber_cardinality f) (card_eq_fintype : Fintype.card Γ₀ = Fintype.card (∀ α, ZMod (q' α)))
    (act : Γ₀ → Γ → Γ₀) (hact : ∀ x, Function.Bijective fun a => act a x)
    (L : Finset σ) (K : ∀ α, approximation_data_field_sieve_construction w (ZMod (q' α))) (hK0 : ∀ α ∉ L, K α = matrix_word_data.zero_2)
    (a : σ → ℕ → ℝ → ℝ≥0) (J : ∀ α, w.field_sieve_data sc (q' α) (a α)) (k_j_eq_j : ∀ α ∈ L, (K α).Y = (J α).Y)
    (g : Γ → tiling_type) (c : Γ → Θ) (alg_elem_in_bot_over_alg_closed : ∀ x x', g x = g x' ↔ c x = c x')
    (hcard : (Fintype.card Θ : ℝ) ≤ Real.exp sc.T) (κ : σ → Θ → ℤ) {p : ℝ} (hp : p ≤ 1 / 4)
    (hinj : ∀ (S : Finset σ) x, Function.Injective fun a => partial_action_rewrite f act S a x)
    (h_apply : ∀ (A : product_finite_type → Γ₀) (X : product_finite_type → Γ), uniform_random_variable (shifted_pair A X) → ∀ α ∈ L,
      probability_x (fun o => lift_vec_to_O (fun o => f (act (A o) (X o)) α) o ≠
        lift_vec_to_O (fun o => f (A o) α + ((κ α (c (X o)) : ℤ) : ZMod (q' α))) o) ≤ p)
    (h_discrepancy_bound : ∀ (A : product_finite_type → Γ₀) (X : product_finite_type → Γ), uniform_random_variable (shifted_pair A X) → ∀ α ∈ L,
      probability_x (fun o => lift_vec_to_O (fun o => f (A o) α + ((κ α (c (X o)) : ℤ) : ZMod (q' α))) o ≠
        κ α (c (X o)) + lift_vec_to_O (fun o => f (A o) α) o) ≤ sc.τ / 4) :
    Le act (matrix_word_data.preimage_2 f h_u_exists_4 (approximation_data_field_sieve_construction.iInf_mem_x K)) (fiber_indicator_fiber_partition_decomposition 1 g)
      (L.card * (50 * sc.e + (20 * sc.e + 20 * entropy_growth_bound (2 * p + 2 * sc.τ) sc.T))) := by
  classical
  refine ⟨hact, fun A X h_mul_le_16 => ?_⟩
  set δ₁ : ℝ := 50 * sc.e + (20 * sc.e + 20 * entropy_growth_bound (2 * p + 2 * sc.τ) sc.T) with hδ₁
  have h_f_eq_enreal : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => g (X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => c (X o)) :=
    W_eq_of_mutual_equiv (fun o o' h => (alg_elem_in_bot_over_alg_closed _ _).2 h) (fun o o' h => (alg_elem_in_bot_over_alg_closed _ _).1 h)
  have p_minus_y_bound : (fiber_indicator_fiber_partition_decomposition (w := w) 1 g).Y X = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => c (X o)) := by
    rw [fiber_indicator_y_eval, one_smul, h_f_eq_enreal]
  have partial_action_data : ∀ S : Finset σ, uniform_random_variable (shifted_pair (fun o => partial_action_rewrite f act S (A o) (X o)) X) := by
    intro S
    have hi : Function.Injective fun p : Γ₀ × Γ => (partial_action_rewrite f act S p.1 p.2, p.2) := by
      rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext (hinj S x₁ h1) rfl
    have hb : Function.Bijective fun p : Γ₀ × Γ => (partial_action_rewrite f act S p.1 p.2, p.2) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hi, ?_⟩
      simp only [Fintype.card_prod, card_eq_fintype]
    exact uniform_random_variable.comp h_mul_le_16 (equiv_is_valid (Equiv.ofBijective _ hb))
  have reduce_polynomial_identity_to_S : ∀ S ⊆ L, dist ((approximation_data_field_sieve_construction.iInf_mem_x K).Y (fun o => partial_action_rewrite f act ∅ (A o) (X o)) ⊞₂
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => c (X o)))
      ((approximation_data_field_sieve_construction.iInf_mem_x K).Y (fun o => partial_action_rewrite f act S (A o) (X o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => c (X o))) ≤
      S.card * δ₁ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert α S hα ih =>
      intro sl_condition
      have top_val_lt_top : α ∈ L := sl_condition (Finset.mem_insert_self α S)
      have h1 := ih (fun β hβ => sl_condition (Finset.mem_insert_of_mem hβ))
      have h2 := cone_level_step_bound (sc := sc) K α (J α) (k_j_eq_j α top_val_lt_top) c hcard (κ α) (partial_action_data S) (partial_action_data (insert α S))
        (fun o β hβ => by simp [partial_action_rewrite, Finset.mem_insert, hβ]) hp
        (by
          have := h_apply A X h_mul_le_16 α top_val_lt_top
          simpa [partial_action_rewrite, hα] using this)
        (by
          have := h_discrepancy_bound A X h_mul_le_16 α top_val_lt_top
          simpa [partial_action_rewrite, hα] using this)
      rw [Finset.card_insert_of_notMem hα, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have h0 : (fun o => partial_action_rewrite f act ∅ (A o) (X o)) = fun o => f (A o) := by
    funext o α; simp [partial_action_rewrite]
  have hL : (approximation_data_field_sieve_construction.iInf_mem_x K).Y (fun o => partial_action_rewrite f act L (A o) (X o)) = (approximation_data_field_sieve_construction.iInf_mem_x K).Y (fun o => f (act (A o) (X o))) := by
    show span_of_finset_pairwise Finset.univ _ = span_of_finset_pairwise Finset.univ _
    refine finset_sum_congr_modular_pair_constructions fun β _ => ?_
    by_cases hβ : β ∈ L
    · simp only [partial_action_rewrite, hβ, ite_true]
    · rw [hK0 β hβ]; rfl
  have log_bound_8 := reduce_polynomial_identity_to_S L le_rfl
  rw [h0, hL] at log_bound_8
  show dist ((approximation_data_field_sieve_construction.iInf_mem_x K).Y (fun o => f (A o)) ⊞₂ (fiber_indicator_fiber_partition_decomposition (w := w) 1 g).Y X)
    ((approximation_data_field_sieve_construction.iInf_mem_x K).Y (fun o => f (act (A o) (X o))) ⊞₂ (fiber_indicator_fiber_partition_decomposition (w := w) 1 g).Y X) ≤ _
  rw [p_minus_y_bound]
  exact log_bound_8

end section_local_2

section binomial_reindexing_identity

theorem separation_implies_equality {𝒦 : Set w.A.M.F} {u v : w.A.M.F} (hu : u ∈ 𝒦) (boolean_component_weight : v ∈ 𝒦)
    (h : ∀ z ∈ 𝒦, inner_product_form z u = inner_product_form z v) : u = v := by
  have h1 := h u hu
  have h2 := h v boolean_component_weight
  have hd := dist_sq_expansion_normed_cone_structure u v
  rw [← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm] at hd
  have hc : inner_product_form v u = inner_product_form u v := inner_symm_normed_cone_structure v u
  have : dist u v ^ 2 = 0 := by rw [hd]; linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

variable {κ m : ℕ} {q : Fin κ × Fin (m + 1) → ℕ} [∀ α, NeZero (q α)]

def truncation_to_index (K : ∀ α : Fin κ × Fin (m + 1), approximation_data_field_sieve_construction w (ZMod (q α))) (i' : ℕ) : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)) :=
  approximation_data_field_sieve_construction.iInf_mem_x fun α => if (α.2 : ℕ) ≤ i' then K α else matrix_word_data.zero_2

theorem iterate_equals_finset_sum {Γ : Type} [Fintype Γ] {𝒦 : Set w.A.M.F} (cone_indep_bounds : convex_hull_like_set 𝒦) (t : ℕ → approximation_data_field_sieve_construction w Γ)
    (X : product_finite_type → Γ) (n : ℕ) (hu : ∀ i < n, (t i).Y X ∈ 𝒦) :
    (Z_F_property t n).Y X = span_of_finset_pairwise (Finset.range n) fun i => (t i).Y X := by
  induction n with
  | zero => rw [Finset.range_zero, finsum_empty_is_zero]; rfl
  | succ n ih =>
    have hmem : ∀ i ∈ insert n (Finset.range n), (t i).Y X ∈ 𝒦 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi
      exact hu i (by omega)
    rw [Finset.range_add_one, independent_sum_insert cone_indep_bounds (by simp) hmem]
    show (Z_F_property t n).Y X ⊞₂ (t n).Y X = _
    rw [ih (fun i hi => hu i (by omega)), op_commutativity]

theorem smul_truncation_identity (K : ∀ α : Fin κ × Fin (m + 1), approximation_data_field_sieve_construction w (ZMod (q α))) :
    matrix_word_data.corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul ((m : ℝ≥0) - (α.2 : ℕ)) (K α)) (Z_F_property (truncation_to_index K) m) 0 := by
  classical
  intro X hX
  obtain ⟨h_analytic_at_2, h_not_in_ideal_3⟩ := (indep_pi_iff (E := fun α o => X o α)).1 hX
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_not_in_ideal_3
    (x := fun α => (K α).Y fun o => X o α) fun α =>
      ⟨zero_norm_implies_special_property ((K α).mean _ (h_analytic_at_2 α)), (K α).fix _ (h_analytic_at_2 α)⟩
  have ideal_restriction_norm_bound : ∀ i' α, (if (α.2 : ℕ) ≤ i' then K α else matrix_word_data.zero_2).Y (fun o => X o α) =
      if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0 := by
    intro i' α
    split_ifs <;> rfl
  have h_mem_k : ∀ i' α, (if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0) ∈ 𝒦 := by
    intro i' α
    split_ifs
    · exact hmem α
    · exact cone_indep_bounds.zero
  have hpi : ∀ i', (truncation_to_index K i').Y X =
      span_of_finset_pairwise Finset.univ fun α => if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0 := by
    intro i'
    show span_of_finset_pairwise Finset.univ (fun α => (if (α.2 : ℕ) ≤ i' then K α else matrix_word_data.zero_2).Y fun o => X o α) = _
    exact finset_sum_congr_modular_pair_constructions fun α _ => ideal_restriction_norm_bound i' α
  have truncation_in_family : ∀ i', (truncation_to_index K i').Y X ∈ 𝒦 := fun i' => by
    rw [hpi]; exact convex_hull_like_set.finsum_mem_cone cone_indep_bounds fun α _ => h_mem_k i' α
  rw [iterate_equals_finset_sum cone_indep_bounds _ X m fun i _ => truncation_in_family i]
  have hL : (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul ((m : ℝ≥0) - (α.2 : ℕ)) (K α)).Y X =
      span_of_finset_pairwise Finset.univ fun α => ((m : ℝ≥0) - (α.2 : ℕ)) • (K α).Y (fun o => X o α) := rfl
  rw [hL]
  have h_support_finite_3 : (span_of_finset_pairwise Finset.univ fun α => ((m : ℝ≥0) - (α.2 : ℕ)) • (K α).Y (fun o => X o α)) ∈ 𝒦 :=
    convex_hull_like_set.finsum_mem_cone cone_indep_bounds fun α _ => cone_indep_bounds.smul _ _ (hmem α)
  have quadratic_fourier_bound : (span_of_finset_pairwise (Finset.range m) fun i => (truncation_to_index K i).Y X) ∈ 𝒦 :=
    convex_hull_like_set.finsum_mem_cone cone_indep_bounds fun i _ => truncation_in_family i
  rw [separation_implies_equality h_support_finite_3 quadratic_fourier_bound ?_, dist_self]
  intro z hz
  rw [convex_finset_sum_and_digit_independence.pairing_with_sum cone_indep_bounds hz (fun α _ => cone_indep_bounds.smul _ _ (hmem α)),
    convex_finset_sum_and_digit_independence.pairing_with_sum cone_indep_bounds hz (fun i _ => truncation_in_family i)]
  simp_rw [hpi, convex_finset_sum_and_digit_independence.pairing_with_sum cone_indep_bounds hz (fun α _ => h_mem_k _ α), inner_smul_right_normed_cone_structure]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  have fiber_count_indexed : ∑ i ∈ Finset.range m, inner_product_form z (if (α.2 : ℕ) ≤ i then (K α).Y (fun o => X o α) else 0) =
      ((Finset.range m).filter fun i => (α.2 : ℕ) ≤ i).card * inner_product_form z ((K α).Y fun o => X o α) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [fiber_count_indexed]
  have h_filter_eq : (Finset.range m).filter (fun i => (α.2 : ℕ) ≤ i) = Finset.Ico (α.2 : ℕ) m := by
    ext i; simp [Finset.mem_Ico]; omega
  rw [h_filter_eq, Nat.card_Ico]
  have hle : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.1 α.2.2
  congr 1
  rw [NNReal.coe_sub (by exact_mod_cast hle)]
  push_cast [hle]
  ring

end binomial_reindexing_identity

end spectral_character_approximation.valid_modular_assignment

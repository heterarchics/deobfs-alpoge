module

public import Proofs.diophantine_approximation_stability
public import Proofs.empty_module_18
public import Proofs.sieve_transcendence_existence
public import Proofs.frobenius_embedding_identities
public import Proofs.bounded_shift_congruence
public import Proofs.diophantine_approximation_data
public import Proofs.galois_field_decomposition
public import Proofs.power_decay_existence
public import Proofs.indexed_set_disjointness
public import Proofs.spectral_approximation_bounds_2
public import Proofs.index_cast_independence
public import Proofs.product_decomposition
public import Proofs.sieve_swap_estimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_major_arc_estimate
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem single_step (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.bounded_increment_path m r₁ F → E.bounded_increment_path m r₂ F' → E.distinct_indexed_pairs (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.good_norm_condition m (r₁ + r₂) Q →
      E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 2) → E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, is_admissible_packing E.w E.sc m (q z)) → E.family_independence X → j₁ < E.alg_closure_zmod_p_unitary_approximation_setup → j₂ < E.alg_closure_zmod_p_unitary_approximation_setup →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => (1 : 𝓞 L) * E.w.twisted_module_map 1 (X y) o)))) ≤
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y) q X)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hC⟩ := sup_norm_and_distance_estimates.core_construction (L := L) κ k
  obtain ⟨c₂, main_result_ref⟩ := power_decay_existence (L := L) hH k'
  obtain ⟨c₄, hA⟩ := approximation_extension_fiber_decomposition.good_norm_gives_coverage (L := L)
  refine ⟨max (max c₁ c₂) c₄, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hι hm1 witt_map_eq hmn hr hch h_second_component_11 _ hxy htx h_bound_104 hle hQ
    hS hS2 alg_dep_matroid_closure q_pair hqz hadm left_kernel_of_one_minus_eps _ _ _ h_scaled_product_cont _
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono ((le_max_left _ _).trans (le_max_left _ _))
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono ((le_max_right _ _).trans (le_max_left _ _))
  have h_e4_ne_zero : E.valid_encoding_structure_conditional_midpoint_protocol c₄ := hE.mono (le_max_right _ _)
  obtain ⟨e, rfl⟩ := hQ
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hyx : y ≠ x := hxy.symm
  have hP : 1 < E.P := by
    have := E.lower_bound_on_M
    show 1 < (E.p.1.P : ℕ)
    omega
  have hasFDeriv_re_of_hasDerivAt : r₁ + r₂ ≤ e := by
    by_contra hc
    push_neg at hc
    have h1 : E.P ^ e < E.P ^ (r₁ + r₂) := Nat.pow_lt_pow_right hP hc
    have h2 : E.P ^ (r₁ + r₂) ≤ E.P ^ (r₁ + r₂) * E.Υ ^ 2 :=
      Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)
    exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans hS.2.1))
  have h_germ_basis : ∀ l, l ≤ r₁ → E.filtration_data_field_galois_approximation m l (F l) := fun l hl =>
    ⟨F, ⟨hch.1, fun i' hi' => hch.2.1 i' (by omega), fun i' hi' => hch.2.2 i' (by omega)⟩, rfl⟩
  have h_chain : ∀ l, l ≤ r₂ → E.filtration_data_field_galois_approximation m l (F' l) := fun l hl =>
    ⟨F', ⟨h_second_component_11.1, fun i' hi' => h_second_component_11.2.1 i' (by omega), fun i' hi' => h_second_component_11.2.2 i' (by omega)⟩, rfl⟩
  have h_closeness : ∀ l, l ≤ r₁ → E.closeness_condition m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.mk_word (F l)) := fun l hl =>
    closeness_condition.mono le_rfl (by omega) le_rfl (main_result_ref E h_prob_indep_bound_5 m l (F l) hm1 witt_map_eq hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (h_germ_basis l hl))
  have h_closeness_condition_2 : ∀ l, l ≤ r₂ → E.closeness_condition m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.mk_word (F' l)) := fun l hl =>
    closeness_condition.mono le_rfl (by omega) le_rfl (main_result_ref E h_prob_indep_bound_5 m l (F' l) hm1 witt_map_eq hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (h_chain l hl))
  have h_param_size_constraints : ∀ l, l ≤ r₁ → ∀ n, is_admissible_packing E.w E.sc m n → E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F l)) n := fun l hl n hn =>
    ⟨hm1, hmn, witt_map_eq, indexed_set_covering_construction.construction_preserves_property_indexed_set_covering_construction E (h_germ_basis l hl), hn⟩
  have good_seq_param : ∀ l, l ≤ r₂ → ∀ n, is_admissible_packing E.w E.sc m n → E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F' l)) n := fun l hl n hn =>
    ⟨hm1, hmn, witt_map_eq, indexed_set_covering_construction.construction_preserves_property_indexed_set_covering_construction E (h_chain l hl), hn⟩
  have hAx : is_admissible_packing E.w E.sc m (E.P ^ e * E.Υ ^ 2) := by
    rw [← q_pair]
    exact hadm x
  have is_integral_y : is_admissible_packing E.w E.sc m (E.P ^ e) := by
    rw [← hqz y hyx]
    exact hadm y
  have h_det_eq : ∀ z : subtype_ne_two_elements_diophantine_approximation_main_10 x y, is_admissible_packing E.w E.sc m (E.P ^ e) := fun z => by
    rw [← hqz z.1 z.2.1]
    exact hadm z.1
  have homogeneous_ideal_mem : is_admissible_packing E.w E.sc m (E.P ^ e * E.Υ ^ 4) := hA E h_e4_ne_zero m (r₁ + r₂) _ hm1 witt_map_eq hmn hr alg_dep_matroid_closure
  have h_param_constraints_6 : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F (t z).1)) (q z) := fun z => h_param_size_constraints _ (hle z).1 _ (hadm z)
  have h_param_constraints_4 : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F' (t z).2)) (q z) := fun z => good_seq_param _ (hle z).2 _ (hadm z)
  have h_param_bounds_2 : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y z) (q z) := by
    intro z
    simp only [swap_two_indices]
    split_ifs
    · exact good_seq_param _ (hle y).2 _ (hadm z)
    · exact good_seq_param _ (hle x).2 _ (hadm z)
    · exact good_seq_param _ (hle z).2 _ (hadm z)
  have cross_product_proportionality := product_decomposition_two_indices.product_construction_decomposition_two_indices E hxy (fun z => E.mk_word (F (t z).1)) m q X q_pair hqz left_kernel_of_one_minus_eps h_param_constraints_6
  have graded_eigenvector_fixed := index_cast_equidistribution.height_decomposition_two_indices E hxy (fun z => E.mk_word (F' (t z).2)) m q X
    (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => (1 : 𝓞 L) * E.w.twisted_module_map 1 (X y) o)) q_pair hqz left_kernel_of_one_minus_eps h_param_constraints_4
    (by
      rw [Function.update_self]
      exact index_cast_equidistribution.bilinear_via_tensor_identity E (X x) (X y))
    (fun z hz => Function.update_of_ne hz _ _)
  have divisibility := product_decomposition_two_indices.product_construction_decomposition_two_indices E hxy (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y) m q X q_pair hqz left_kernel_of_one_minus_eps
    h_param_bounds_2
  have hsx : swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y x = E.mk_word (F' (t y).2) := by simp [swap_two_indices]
  have hsy : swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y y = E.mk_word (F' (t x).2) := by simp [swap_two_indices, hyx]
  have log_height_upper_bound_height_bounds_and_monotonicity : (fun z : subtype_ne_two_elements_diophantine_approximation_main_10 x y => swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y z.1) =
      fun z => E.mk_word (F' (t z.1).2) := by
    funext z
    simp [swap_two_indices, z.2.1, z.2.2]
  rw [hsx, hsy, log_height_upper_bound_height_bounds_and_monotonicity] at divisibility
  rw [cross_product_proportionality, graded_eigenvector_fixed, divisibility]
  beta_reduce
  have hax : (t x).2 = j + 1 := by rw [htx]
  have hay : (t y).2 = j := by rw [h_bound_104]
  have hs : ∀ τ₀ k₀ μ, E.mk_word (F' (t y).2) τ₀ k₀ μ ≤ E.mk_word (F' (t x).2) τ₀ k₀ μ := by
    rw [hax, hay]
    exact fun τ₀ k₀ μ => index_cast_equidistribution.ultraproduct_monotone E (fun τ₁ j₃ => by
      rw [h_scaled_product_cont]
      by_cases h1 : τ₁ = τ'
      · subst h1
        simp only [Function.update_self, Function.update_apply]
        split_ifs with h2 <;> (try subst h2) <;> omega
      · rw [Function.update_of_ne h1]) τ₀ k₀ μ
  have hfin := hC E h_approx_condition m (r₁ + r₂) e (E.mk_word (F (t x).1)) (E.mk_word (F (t y).1)) (E.mk_word (F' (t x).2))
    (E.mk_word (F' (t y).2)) (fun z => E.mk_word (F (t z.1).1)) (fun z => E.mk_word (F' (t z.1).2)) (index_cast_equidistribution.cast_family_by_index_equality q_pair (X x))
    (index_cast_equidistribution.cast_family_by_index_equality (hqz y hxy.symm) (X y)) (fun z => index_cast_equidistribution.cast_family_by_index_equality (hqz z.1 z.2.1) (X z.1))
    (le_trans (Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective)) hι) hr hasFDeriv_re_of_hasDerivAt hs
    (h_param_size_constraints _ (hle x).1 _ hAx) (h_param_size_constraints _ (hle y).1 _ is_integral_y) (h_param_size_constraints _ (hle y).1 _ homogeneous_ideal_mem)
    (good_seq_param _ (hle y).2 _ is_integral_y) (good_seq_param _ (hle y).2 _ hAx) (good_seq_param _ (hle x).2 _ is_integral_y)
    (good_seq_param _ (hle x).2 _ hAx) (good_seq_param _ (hle x).2 _ homogeneous_ideal_mem)
    (fun z => h_param_size_constraints _ (hle z.1).1 _ (h_det_eq z)) (fun z => good_seq_param _ (hle z.1).2 _ (h_det_eq z))
    (h_closeness _ (hle x).1) (h_closeness _ (hle y).1) (h_closeness_condition_2 _ (hle y).2) (h_closeness_condition_2 _ (hle x).2)
    (fun z => h_closeness _ (hle z.1).1) (fun z => h_closeness_condition_2 _ (hle z.1).2) hS hS2 alg_dep_matroid_closure
    (index_cast_equidistribution.split_preserves_property E hxy q X q_pair hqz left_kernel_of_one_minus_eps)
  exact hfin

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_major_arc_estimate

end

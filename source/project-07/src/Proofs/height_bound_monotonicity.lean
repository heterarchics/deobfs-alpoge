module
public import Proofs.height_bound_descent
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_framework_2
open Fintype (card)

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : main_estimates_and_descent e P) :
    main_estimates_and_descent e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨P, hP, hb, hz⟩ := ht
  exact ⟨P, hP, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

private theorem poly_height_nonneg_iterate_growth_and_height_nonneg (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem structure_degree_bound_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} (h : g ≤ g') (hX : X.size_bound_class g) : X.size_bound_class g' := by
  have hX' : basis_structure g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h, fun j => eval_vanishes_monotone h (hX'.size.1 j),
    fun l => eval_vanishes_monotone h (hX'.size.2.1 l), fun i => eval_vanishes_monotone h (hX'.size.2.2 i)⟩

private theorem property_monotone_nullstellensatz_lift_framework_4 {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (left_kernel_of_one_minus_eps : 0 ≤ J) (hX : X.height_bound_embedding_conditions_and_enumeration g J) :
    X.height_bound_embedding_conditions_and_enumeration g' J := by
  have gj_nonneg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) left_kernel_of_one_minus_eps
  exact ⟨fun l => (hX.1 l).trans gj_nonneg, fun i => (hX.2 i).trans gj_nonneg⟩

private theorem antitone_in_N_height_bound_descent_and_lift {X : filtration_data_structure_submodule_filtration_floor_decomposition} {N N' : ℕ} {J : ℝ} (h : N ≤ N') (hX : X.height_bound_algebraic_independence N' J) : X.height_bound_algebraic_independence N J :=
  ⟨le_trans (by exact_mod_cast h) hX.1, fun k =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (poly_height_nonneg_iterate_growth_and_height_nonneg _)) (hX.2 k)⟩

private theorem combined_monotone_in_degree_and_bound {X : filtration_data_structure_submodule_filtration_floor_decomposition} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.local_approximation e r) :
    X.local_approximation e' r' := by
  rcases h with h | ⟨P, hP, total_coeff_degree, hc, hz⟩
  · exact Or.inl (eval_vanishes_monotone he h)
  · exact Or.inr ⟨P, hP, total_coeff_degree.trans he, fun α => (hc α).trans hr, hz⟩

private theorem monotone_in_params_height_bound_descent_and_lift {G : ℕ → ℕ} {X : filtration_data_structure_submodule_filtration_floor_decomposition} {τ : Type} {ω : τ → ℚ} {g g₀ e e₀ : ℕ} {J : ℝ}
    (hg : g ≤ g₀) (he : e₀ ≤ e) (h : X.exists_bounded_extension_embedding_conditions_and_enumeration G ω g₀ e₀ J) : X.exists_bounded_extension_embedding_conditions_and_enumeration G ω g e J := by
  obtain ⟨X', ε, g₁, hA, h₁, h₂, hD⟩ := h
  exact ⟨X', ε, g₁, hA, hg.trans h₁, h₂.trans he, hD⟩

private theorem iterate_bound_4b_plus_4 {H : ℕ → ℕ} (hH : good_function_structure_probabilistic_independence_bounds H) (b : ℕ) : 4 * b + 4 ≤ H^[99] b := by
  have h₁ : (b + 2) ^ 2 ≤ H b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hH.2 b)
  have h₂ : H b ≤ H^[99] b := by simpa using hH.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (j := 99) (by norm_num) (le_refl b)
  nlinarith

private def trivial_filtration_instance (X : filtration_data_structure_submodule_filtration_floor_decomposition) (τ : Type) [Fintype τ] : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ) where
  γ := Fin X.m
  U := Finset.univ
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem bounded_index_construction_exists (X : filtration_data_structure_submodule_filtration_floor_decomposition) (τ : Type) [Fintype τ] {g : ℕ} (h : X.m ≤ g) :
    (trivial_filtration_instance X τ).size_bound_class g :=
  ⟨by rw [Fintype.card_eq_nat_card]; simpa [trivial_filtration_instance] using h, fun _ => ⟨by simp [trivial_filtration_instance], by simp [trivial_filtration_instance]⟩,
    fun _ => ⟨by simp [trivial_filtration_instance], by simp [trivial_filtration_instance]⟩⟩

private theorem valuation_weighted_sum_holds (X : filtration_data_structure_submodule_filtration_floor_decomposition) {τ : Type} [Fintype τ] (ω : τ → ℚ) :
    rational_pair_above_threshold X ω (trivial_filtration_instance X τ) fun k => X.z.val (X.c (X.j k)) :=
  ⟨⟨⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ boolean_component_weight _ => funext fun l => boolean_component_weight l (Finset.mem_univ l)⟩,
      ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ boolean_component_weight _ => funext fun l => boolean_component_weight l (Finset.mem_univ l)⟩⟩,
    fun _ => Finset.mem_univ _, ⟨Function.Embedding.refl _, fun _ => ⟨Finset.mem_univ _, rfl⟩⟩⟩

theorem main_result_42 : iteration_implies_main_result := by
  intro G H G' left_kernel_of_one_minus_eps level X g J τ _ ω hτ hω hD
  have hH := left_kernel_of_one_minus_eps.1
  have iterated_bound : ∀ b, iterated_99_composition H b ≤ G' b := fun b => by simpa using left_kernel_of_one_minus_eps.2 b
  obtain ⟨hX, hT, g', hg', hS, hE⟩ := hD
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (Nat.cast_nonneg _) hS.1
  have hcard : X.m + X.s ≤ g := by
    have hc := (show basis_structure g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w from hX).card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  obtain ⟨E, h_e_def_2⟩ : ∃ E, E = g' + H^[2 * g + 1] g := ⟨_, rfl⟩
  have h_witt_in_filter : ∀ d ≤ 2 * g, ∀ k, H^[d] g ≤ H^[k] E := fun d hd k =>
    ((hH.iterate_monotone_in_exponent_height_bounds_transfer (by omega) le_rfl : H^[d] g ≤ H^[2 * g + 1] g).trans (by omega)).trans (hH.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg k E)
  have h_iterate_grow : ∀ k, g' ≤ H^[k] E := fun k => (show g' ≤ E by omega).trans (hH.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg k E)
  have hsize : ∀ d ≤ 2 * g, H (H^[d] g) ≤ G' g := fun d hd => by
    rw [← Function.iterate_succ_apply' H d g]
    exact (hH.iterate_le_bounded_iterate (by have := iterate_bound_4b_plus_4 hH g; omega)).trans (iterated_bound g)
  have h_ratio_in_oval : ∀ k ≤ 2 * g, H (H^[k] E) ≤ G' g' := fun k hk => by
    have h₁ : E ≤ H^[2 * g + 1 + 1] g' :=
      h_e_def_2 ▸ hH.c_plus_8_le_C (hH.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg _ _) (hH.iterate_monotone_in_exponent_height_bounds_transfer le_rfl hg')
    rw [← Function.iterate_succ_apply' H k E]
    refine (hH.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 (k + 1) h₁).trans ((hH.iterate_le_bounded_iterate ?_).trans (iterated_bound g'))
    have := iterate_bound_4b_plus_4 hH g'
    omega
  have key : ∀ (k d : ℕ) (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (c : S.γ → ℚ), S.T.card ≤ k → d + k ≤ 2 * g →
      S.size_bound_class (H^[d] g) → rational_pair_above_threshold X ω S c → (∀ j, (H (H^[k] E) : ℝ) * ht (c j) ≤ J) →
      X.exists_bounded_extension_embedding_conditions_and_enumeration G ω g (G' g) J := by
    intro k
    induction k with
    | zero =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg d g
      rcases level X (H^[d] g) (H^[0] E) J τ ω S c (structure_degree_bound_monotone hgd hX) (property_monotone_nullstellensatz_lift_framework_4 hgd j_squared_eq_neg_one hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) j_squared_eq_neg_one)) hSd hA
          (h_witt_in_filter d (by omega) 0) (antitone_in_N_height_bound_descent_and_lift (h_ratio_in_oval 0 (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', -, -, -, hlt⟩
      · refine absurd (combined_monotone_in_degree_and_bound (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left j_squared_eq_neg_one (by positivity) (by exact_mod_cast Nat.add_le_add_right (h_iterate_grow 0) 1)
      · exact monotone_in_params_height_bound_descent_and_lift hgd (hsize d (by omega)) hA'
      · omega
    | succ k ih =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg d g
      rcases level X (H^[d] g) (H^[k + 1] E) J τ ω S c (structure_degree_bound_monotone hgd hX) (property_monotone_nullstellensatz_lift_framework_4 hgd j_squared_eq_neg_one hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) j_squared_eq_neg_one)) hSd hA
          (h_witt_in_filter d (by omega) (k + 1)) (antitone_in_N_height_bound_descent_and_lift (h_ratio_in_oval (k + 1) (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', hS', hA', hc', hlt⟩
      · refine absurd (combined_monotone_in_degree_and_bound (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left j_squared_eq_neg_one (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (h_iterate_grow (k + 1)) 1)
      · exact monotone_in_params_height_bound_descent_and_lift hgd (hsize d (by omega)) hA'
      · refine ih (d + 1) S' c' (by omega) (by omega) (by rw [Function.iterate_succ_apply']; exact hS') hA' ?_
        intro j
        rw [← Function.iterate_succ_apply' H k E]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (poly_height_nonneg_iterate_growth_and_height_nonneg _)) (hc' j)
        linarith
  refine key (X.s + card τ) 0 (trivial_filtration_instance X τ) (fun k => X.z.val (X.c (X.j k)))
    (by simp [trivial_filtration_instance]) (by omega) (bounded_index_construction_exists X τ (by simpa using (show X.m ≤ g by omega)))
    (valuation_weighted_sum_holds X ω) fun j => ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (poly_height_nonneg_iterate_growth_and_height_nonneg _)) (hS.2 (X.j j))
  exact_mod_cast h_ratio_in_oval _ (by omega)

end bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain

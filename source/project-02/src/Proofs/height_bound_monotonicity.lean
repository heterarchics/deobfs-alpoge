module
public import Proofs.height_bound_descent
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_framework_2
open Fintype (card)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : bounded_height_number_field_structure e P) :
    bounded_height_number_field_structure e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨P, hP, hb, hz⟩ := ht
  exact ⟨P, hP, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private theorem nonneg_cone_fundamental_theory (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem size_monotone_inductive_step_arithmetic {X : reduction_problem_data} {g g' : ℕ} (h : g ≤ g') (hX : X.has_nat_size g) : X.has_nat_size g' := by
  have hX' : field_extension_data g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h, fun j => eval_vanishes_monotone h (hX'.size.1 j),
    fun l => eval_vanishes_monotone h (hX'.size.2.1 l), fun i => eval_vanishes_monotone h (hX'.size.2.2 i)⟩

private theorem property_monotone_nullstellensatz_lift_framework_4 {X : reduction_problem_data} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (left_kernel_of_one_minus_eps : 0 ≤ J) (hX : X.height_bound_embedding_conditions_and_enumeration g J) :
    X.height_bound_embedding_conditions_and_enumeration g' J := by
  have gj_nonneg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) left_kernel_of_one_minus_eps
  exact ⟨fun l => (hX.1 l).trans gj_nonneg, fun i => (hX.2 i).trans gj_nonneg⟩

private theorem predicate_monotone_in_k {X : reduction_problem_data} {N N' : ℕ} {J : ℝ} (h : N ≤ N') (hX : X.height_bound_algebraic_independence N' J) : X.height_bound_algebraic_independence N J :=
  ⟨le_trans (by exact_mod_cast h) hX.1, fun k =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (nonneg_cone_fundamental_theory _)) (hX.2 k)⟩

private theorem combined_monotone_in_degree_and_bound {X : reduction_problem_data} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.local_approximation e r) :
    X.local_approximation e' r' := by
  rcases h with h | ⟨P, hP, total_coeff_degree, hc, hz⟩
  · exact Or.inl (eval_vanishes_monotone he h)
  · exact Or.inr ⟨P, hP, total_coeff_degree.trans he, fun α => (hc α).trans hr, hz⟩

private theorem monotone_in_params_height_bound_descent_and_lift {G : ℕ → ℕ} {X : reduction_problem_data} {τ : Type} {ω : τ → ℚ} {g g₀ e e₀ : ℕ} {J : ℝ}
    (hg : g ≤ g₀) (he : e₀ ≤ e) (h : X.exists_bounded_extension_embedding_conditions_and_enumeration G ω g₀ e₀ J) : X.exists_bounded_extension_embedding_conditions_and_enumeration G ω g e J := by
  obtain ⟨X', ε, g₁, hA, h₁, h₂, hD⟩ := h
  exact ⟨X', ε, g₁, hA, hg.trans h₁, h₂.trans he, hD⟩

private theorem iterate_bound_4b_plus_4 {H : ℕ → ℕ} (hH : good_function_structure_probabilistic_independence_bounds H) (b : ℕ) : 4 * b + 4 ≤ H^[99] b := by
  have h₁ : (b + 2) ^ 2 ≤ H b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hH.2 b)
  have h₂ : H b ≤ H^[99] b := by simpa using hH.lift_iterate_monotone (i := 1) (j := 99) (by norm_num) (le_refl b)
  nlinarith

private def trivial_filtration_instance (X : reduction_problem_data) (τ : Type) [Fintype τ] : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ) where
  γ := Fin X.m
  U := Finset.univ
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem bounded_index_construction_exists (X : reduction_problem_data) (τ : Type) [Fintype τ] {g : ℕ} (h : X.m ≤ g) :
    (trivial_filtration_instance X τ).has_nat_size g :=
  ⟨by rw [Fintype.card_eq_nat_card]; simpa [trivial_filtration_instance] using h, fun _ => ⟨by simp [trivial_filtration_instance], by simp [trivial_filtration_instance]⟩,
    fun _ => ⟨by simp [trivial_filtration_instance], by simp [trivial_filtration_instance]⟩⟩

private theorem valuation_weighted_sum_holds (X : reduction_problem_data) {τ : Type} [Fintype τ] (ω : τ → ℚ) :
    weighted_homogeneous_support_condition X ω (trivial_filtration_instance X τ) fun k => X.z.val (X.c (X.j k)) :=
  ⟨⟨⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ frame_derivative_formula _ => funext fun l => frame_derivative_formula l (Finset.mem_univ l)⟩,
      ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ frame_derivative_formula _ => funext fun l => frame_derivative_formula l (Finset.mem_univ l)⟩⟩,
    fun _ => Finset.mem_univ _, ⟨Function.Embedding.refl _, fun _ => ⟨Finset.mem_univ _, rfl⟩⟩⟩

theorem main_result_221 : iteration_implies_main_result := by
  intro G H G' left_kernel_of_one_minus_eps level X g J τ _ ω hτ hω hD
  have hH := left_kernel_of_one_minus_eps.1
  have iterated_bound : ∀ b, iterated_99_composition H b ≤ G' b := fun b => by simpa using left_kernel_of_one_minus_eps.2 b
  obtain ⟨hX, hT, g', hg', hS, hE⟩ := hD
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (Nat.cast_nonneg _) hS.1
  have hcard : X.m + X.s ≤ g := by
    have hc := (show field_extension_data g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w from hX).card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  obtain ⟨E, h_e_def_2⟩ : ∃ E, E = g' + H^[2 * g + 1] g := ⟨_, rfl⟩
  have h_witt_in_filter : ∀ d ≤ 2 * g, ∀ k, H^[d] g ≤ H^[k] E := fun d hd k =>
    ((hH.lift_iterate_monotone (by omega) le_rfl : H^[d] g ≤ H^[2 * g + 1] g).trans (by omega)).trans (hH.le_iterate_self k E)
  have h_iterate_grow : ∀ k, g' ≤ H^[k] E := fun k => (show g' ≤ E by omega).trans (hH.le_iterate_self k E)
  have hsize : ∀ d ≤ 2 * g, H (H^[d] g) ≤ G' g := fun d hd => by
    rw [← Function.iterate_succ_apply' H d g]
    exact (hH.iterate_le_bounded_iterate (by have := iterate_bound_4b_plus_4 hH g; omega)).trans (iterated_bound g)
  have h_ratio_in_oval : ∀ k ≤ 2 * g, H (H^[k] E) ≤ G' g' := fun k hk => by
    have h₁ : E ≤ H^[2 * g + 1 + 1] g' :=
      h_e_def_2 ▸ hH.c_plus_8_le_C (hH.le_iterate_self _ _) (hH.lift_iterate_monotone le_rfl hg')
    rw [← Function.iterate_succ_apply' H k E]
    refine (hH.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 (k + 1) h₁).trans ((hH.iterate_le_bounded_iterate ?_).trans (iterated_bound g'))
    have := iterate_bound_4b_plus_4 hH g'
    omega
  have key : ∀ (k d : ℕ) (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (c : S.γ → ℚ), S.T.card ≤ k → d + k ≤ 2 * g →
      S.has_nat_size (H^[d] g) → weighted_homogeneous_support_condition X ω S c → (∀ j, (H (H^[k] E) : ℝ) * ht (c j) ≤ J) →
      X.exists_bounded_extension_embedding_conditions_and_enumeration G ω g (G' g) J := by
    intro k
    induction k with
    | zero =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.le_iterate_self d g
      rcases level X (H^[d] g) (H^[0] E) J τ ω S c (size_monotone_inductive_step_arithmetic hgd hX) (property_monotone_nullstellensatz_lift_framework_4 hgd j_squared_eq_neg_one hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) j_squared_eq_neg_one)) hSd hA
          (h_witt_in_filter d (by omega) 0) (predicate_monotone_in_k (h_ratio_in_oval 0 (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', -, -, -, hlt⟩
      · refine absurd (combined_monotone_in_degree_and_bound (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left j_squared_eq_neg_one (by positivity) (by exact_mod_cast Nat.add_le_add_right (h_iterate_grow 0) 1)
      · exact monotone_in_params_height_bound_descent_and_lift hgd (hsize d (by omega)) hA'
      · omega
    | succ k ih =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.le_iterate_self d g
      rcases level X (H^[d] g) (H^[k + 1] E) J τ ω S c (size_monotone_inductive_step_arithmetic hgd hX) (property_monotone_nullstellensatz_lift_framework_4 hgd j_squared_eq_neg_one hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) j_squared_eq_neg_one)) hSd hA
          (h_witt_in_filter d (by omega) (k + 1)) (predicate_monotone_in_k (h_ratio_in_oval (k + 1) (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', hS', hA', hc', hlt⟩
      · refine absurd (combined_monotone_in_degree_and_bound (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left j_squared_eq_neg_one (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (h_iterate_grow (k + 1)) 1)
      · exact monotone_in_params_height_bound_descent_and_lift hgd (hsize d (by omega)) hA'
      · refine ih (d + 1) S' c' (by omega) (by omega) (by rw [Function.iterate_succ_apply']; exact hS') hA' ?_
        intro j
        rw [← Function.iterate_succ_apply' H k E]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (nonneg_cone_fundamental_theory _)) (hc' j)
        linarith
  refine key (X.s + card τ) 0 (trivial_filtration_instance X τ) (fun k => X.z.val (X.c (X.j k)))
    (by simp [trivial_filtration_instance]) (by omega) (bounded_index_construction_exists X τ (by simpa using (show X.m ≤ g by omega)))
    (valuation_weighted_sum_holds X ω) fun j => ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (nonneg_cone_fundamental_theory _)) (hS.2 (X.j j))
  exact_mod_cast h_ratio_in_oval _ (by omega)

end bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain

import Proofs.witt_vector_term_submodule
import Proofs.parametric_integral_rename
import Proofs.witt_vector_filtration

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace axiom_distance_monotone

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem weight_monotone_finset {T T' : Finset ι} (h : T ⊆ T') (l : ι) : indicator_function_graded_ideal_witt_constructions T l ≤ indicator_function_graded_ideal_witt_constructions T' l := by
  unfold indicator_function_graded_ideal_witt_constructions
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem weight_function_monotone {dep : ι → ℕ} {y : tree_lift_data p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l)
    {θ : ℝ} :
    comap_submodule_graded_ideal_witt_constructions dep K y ω θ ≤ comap_submodule_graded_ideal_witt_constructions dep K y ω' θ :=
  fun _ hQ => mem_open_superlevel_iff.2 fun a ha => lt_of_lt_of_le (mem_open_superlevel_iff.1 hQ a ha) (weighted_sum_monotone_in_weights h a)

theorem coeff_agreement_invariant [Fintype ι] {dep : ι → ℕ} {y y' : tree_lift_data p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    comap_submodule_graded_ideal_witt_constructions dep K y (indicator_function_graded_ideal_witt_constructions T) θ = comap_submodule_graded_ideal_witt_constructions dep K y' (indicator_function_graded_ideal_witt_constructions T) θ := by
  refine ideal_eq_under_truncation_agreement fun l hl => variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [indicator_function_graded_ideal_witt_constructions, h'])

end axiom_distance_monotone

open axiom_distance_monotone in
theorem comap_submodule_monotone_in_data : axiom_distance_monotone := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [coeff_agreement_invariant h]
  exact weight_function_monotone (weight_monotone_finset hT)

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial hilbert_nullstellensatz_core

namespace degree_membership_lemma
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem eval2_witt_vector_bound [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type}
    {u : σ → WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled
        (graded_ideal_generator p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T) γ m (u i))
    {P : MvPolynomial σ (witt_vector_over_Zp p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T) (e * γ) m
        (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun a ha => ?_
  have H_product_rule : ∀ s : Finset σ, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using valuation_weight_filtration.coeff_in_filter_scaled.one_2
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).approx_eq_gamma (by push_cast; ring)
  have hc : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T) 0 m
      (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _
  refine (hc.mul (H_product_rule a.support)).mono (witt_filtration_valuation_bound.filtration_F_is_monotone (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem ev_monomial_degree_bound_witt_eval_divisibility_bound {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : grid_index_type (fun _ : κ => n)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (wit_vector_polynomial_eval p n ρ) (monomial B 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k * degree_2 p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (m + 1) Finset.univ) 1 m
      (teichm_ller_lift p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) := fun l => by
    have h := graded_ideal_coefficient_property (p := p) (dep := fun _ : ι => m + 1) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ)
      ((k : ℕ) : ℤ) m
      (wit_vector_polynomial_eval p (m + 1) ρ c) := fun c => by
    have h := eval2_witt_vector_bound zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
      (degree_2 p 1 B) := by
    refine mem_closed_sublevel_iff.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact witt_filtration_valuation_bound.ev_general_bound (fun _ => le_rfl) hz hA

end degree_membership_lemma

theorem witt_vector_main_result_witt_vector_submodule_bounds : degree_membership_lemma := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact maps_into_target_set (total_degree_polynomial_in_filtered_set hn _ h1)
  · intro B
    exact maps_into_target_set (degree_membership_lemma.ev_monomial_degree_bound_witt_eval_divisibility_bound ρ hρ hn B)

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

namespace over_decomposition_step

theorem approximation_set_list_membership {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → witt_vector_over_Zp p} {q : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N} (x₀ : boolean_formula (move_type ι V))
    (l : List (boolean_formula (move_type ι V)))
    (h0 : q ∈ term_to_submodule p dep N y x₀) (hl : ∀ w ∈ l, q ∈ term_to_submodule p dep N y w) :
        q ∈ term_to_submodule p dep N y (boolean_formula.supList x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ term_to_submodule p dep N y a ⊓ term_to_submodule p dep N y (boolean_formula.supList x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw =>
        hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem count_bound_by_m_plus_one : ∀ t : diagram_energy_bounds ι κ Unit s, node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold node_weight_hilbert_nullstellensatz_core
  split <;> omega

theorem coeff_of_shifted_witt_vector [Fintype ι] [Fintype κ] (i : Fin s) (y : tree_lift_data p (diagram_energy_bounds ι κ Unit s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (prefix_filter_set κ i) y) (-1) m
      (difference_reindexing_map_def (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := coeff_neg_pow_eval (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := m + 1)
      (prefix_filter_set κ i)
    y (.inl l : diagram_energy_bounds ι κ Unit s) (show m < node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := coeff_neg_pow_eval (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := m + 1)
      (prefix_filter_set κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : diagram_energy_bounds ι κ Unit s)
    (show m < node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [witt_vector_filter_evaluation.inl_mem_predecessor_set, witt_vector_filter_evaluation.inr_inr_inr_inl_mem_index_set, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) =
      -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : difference_reindexing_map_def (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl l) -
          tree_lift_data.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s)) y (.inl l)) -
        (teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inr (.inr (.inl (i, l))))) -
          tree_lift_data.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [difference_reindexing_map_def, reindex_family_via_expansion_def, tree_lift_data.map, hy]
    abel
  rw [key]
  exact witt_vector_filter_evaluation.filter_add_closed_sub hm hc

theorem index_injection_equality [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → witt_vector_over_Zp p)
    (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (block_count_from_fintype ι n s k + 1)) (l : ι) :
    dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [dual_truncated_witt_component, tree_lift_data.iterated_frobenius, truncated_witt_component, node_weight_hilbert_nullstellensatz_core]

end over_decomposition_step

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open MvPolynomial NumberField height_bound_monomial_system

namespace house_support_cardinality

variable {F : Type} [Field F] [NumberField F]

theorem house_bound_by_exp {Q : ℕ} {J : ℝ} {c : 𝓞 F} (hQ : 0 < Q) (h : (Q : ℝ) * log_house c ≤ J) :
    house (c : F) ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : log_house c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (log_house c)]
  have h2 : (0 : ℝ) < max 1 (house (c : F)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc house (c : F) ≤ max 1 (house (c : F)) := le_max_right _ _
    _ = Real.exp (log_house c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1

theorem house_of_nat_is_self (n : ℕ) : house (n : F) = n := by
  have h := house_intCast (K := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  simp

theorem support_card_le_pow_height {R ι : Type} [CommSemiring R] [Fintype ι] {k : ℕ} (ρ : MvPolynomial ι R)
    (hι : Fintype.card ι ≤ k) (hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k) : ρ.support.card ≤
        (k + 1) ^ k := by
  classical
  calc ρ.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
              (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι

end house_support_cardinality

open house_support_cardinality in
theorem support_cardinality_bound_reexport : house_support_cardinality := by
  intro F _ _ ι _ k Q B J ρ x hι hQ hx hS
  obtain ⟨total_coeff_degree, hc⟩ := hS
  have left_kernel_of_one_minus_eps : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (height_bound_monomial_system.nonneg_height_bound_monomial_system_2 _)) (hc 0)
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ ρ.support, ((∏ i, x i ^ d i : ℕ) : ℝ) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    push_cast
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hx i
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := support_card_le_pow_height ρ hι hsum
  have boolean_component_weight : house ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) ≤
      ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    have he : ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) =
        ∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)) := by
      rw [eval_eq']
      push_cast
      rfl
    rw [he]
    calc house (∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)))
        ≤ ∑ d ∈ ρ.support, house (((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F))) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ d ∈ ρ.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          refine (house_mul_le _ _).trans ?_
          rw [house_of_nat_is_self]
          exact mul_le_mul (house_bound_by_exp hQ (hc d)) (hmono d hd) (Nat.cast_nonneg _)
              (Real.exp_pos _).le
      _ = (ρ.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg left_kernel_of_one_minus_eps (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have nonvanishing_log_representation : log_house (eval (fun m => (x m : 𝓞 F)) ρ) ≤
      Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold log_house
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 boolean_component_weight)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have shift_two : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have h_pow_ne_zero_3 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 shift_two
  have degree_triple : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul h_pow_ne_zero_3 degree_triple, Real.log_mul n1 shift_two, Real.log_pow, Real.log_pow, Real.log_exp] at nonvanishing_log_representation
  have square_cubic_bound : ((B : ℝ) + 2) ≠ 0 := by positivity
  have triple_product_cubic_bound : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul square_cubic_bound triple_product_cubic_bound]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg transition_matrix_existence (sub_nonneg.2 lc), la, lb, lc]

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core

namespace witt_vector_frobenius_scalar

theorem pow_prod_reindex_identity {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ)
    (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

theorem prime_is_unit_in_witt_ring_over_prime {p : ℕ} [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    IsUnit (q : witt_vector_over_Zp p) := by
  have : CharP (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (q : witt_vector_over_Zp p).coeff 0 = (q : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
    map_natCast (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) q
  rw [h0, Ne, CharP.cast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h)

theorem frobenius_commutes_with_scalar_mul {p : ℕ} [Fact p.Prime] (q a m : ℕ) (x : witt_vector_over_Zp p) :
    (q : witt_vector_over_Zp p) ^ a * (⇑(WittVector.frobenius (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))^[m] x =
      (⇑(WittVector.frobenius (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))^[m] ((q : witt_vector_over_Zp p) ^ a * x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul,
                   map_pow, map_natCast]

theorem eval_mapped_poly_vanishes_mod_p {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : ℕ}
    [Fact p.Prime]
    (σ : 𝓞 F →+* witt_vector_over_Zp p) (q : ℕ) (hq : IsUnit (q : witt_vector_over_Zp p)) (zero_character_bounded_denominator : (q : F) ≠ 0) (y : ι → 𝓞 F)
    (e : ι → ℕ)
    (z : ι → witt_vector_over_Zp p) (P : MvPolynomial ι (𝓞 F))
    (hP : aeval (fun l => (y l : F) / (q : F) ^ e l) P = 0)
    (hz : ∀ l, (q : witt_vector_over_Zp p) ^ e l * z l = σ (y l)) : eval z (MvPolynomial.map σ P) = 0 := by
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with hd_def
  set N : 𝓞 F := ∑ d ∈ P.support, P.coeff d *
      ((q : 𝓞 F) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with card_def_2
  have hN : N = 0 := by
    have h1 : algebraMap (𝓞 F) F N = (q : F) ^ D * aeval
        (fun l => (y l : F) / (q : F) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, card_def_2, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_left_comm ((q : F) ^ D), pow_prod_reindex_identity (q : F) e d _ D (hW d hd)]
      have hy : ∀ i, (q : F) ^ e i * ((y i : F) / (q : F) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ zero_character_bounded_denominator)
      simp only [hy, map_mul, map_pow, map_natCast, map_prod, RingOfIntegers.coe_eq_algebraMap]
    have h2 : algebraMap (𝓞 F) F N = 0 := by rw [h1, hP, mul_zero]
    exact RingOfIntegers.coe_eq_zero_iff.mp h2
  have hσ : (q : witt_vector_over_Zp p) ^ D * eval z (MvPolynomial.map σ P) = σ N := by
    rw [eval_map, eval₂_eq', Finset.mul_sum, card_def_2, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_left_comm ((q : witt_vector_over_Zp p) ^ D), pow_prod_reindex_identity (q : witt_vector_over_Zp p) e d z D (hW d hd)]
    simp only [hz, map_mul, map_pow, map_natCast, map_prod]
  rw [hN, map_zero] at hσ
  exact ((hq.pow D).mul_right_eq_zero).mp hσ

theorem eval_commutes_with_ring_hom_map_witt_vector_frobenius_scalar {R S ι : Type} [CommRing R] [CommRing S] (σ : R →+* S) (g : ι → ℕ)
    (P : MvPolynomial ι R) :
    eval (fun m => (g m : S)) (MvPolynomial.map σ P) = σ (eval (fun m => (g m : R)) P) := by
  rw [eval_map]
  have h := eval₂_comp_left σ (RingHom.id R) (fun m => (g m : R)) P
  simp only [RingHom.comp_id, Function.comp_def, map_natCast] at h
  exact h.symm

end witt_vector_frobenius_scalar

open witt_vector_frobenius_scalar in
theorem witt_frobenius_compatibility_main_result : witt_vector_frobenius_scalar := by
  intro F _ _ ι κ _ _ n s k p _ σ q pl y e ρ z hq hpq hρ hz
  have zero_character_bounded_denominator : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun v l => ?_, fun c => eval_mapped_poly_vanishes_mod_p σ q (prime_is_unit_in_witt_ring_over_prime hq hpq) zero_character_bounded_denominator y e z (ρ c)
      (hρ c) hz⟩
  rw [dual_truncated_witt_component, tree_lift_data.iterated_frobenius, frobenius_commutes_with_scalar_mul]
  congr 1
  rcases v with _ | i | ⟨i, g⟩
  · simp [truncated_witt_component, truncated_oval_component, truncated_exponent_component]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [truncated_witt_component, truncated_oval_component, truncated_exponent_component]
    · exact hz _
    · simp only [truncated_witt_component, truncated_oval_component, truncated_exponent_component]
      split_ifs
      · exact hz m
      · simp
    · simp [truncated_witt_component, truncated_oval_component, truncated_exponent_component]
  · simp only [truncated_exponent_component, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;>
      simp [truncated_witt_component, truncated_oval_component, apply_ite σ, -eval_map, eval_commutes_with_ring_hom_map_witt_vector_frobenius_scalar]

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

end

end

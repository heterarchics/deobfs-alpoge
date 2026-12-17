import Proofs.height_divisor_axioms
import Proofs.valuation_norm_properties
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem convex_seq_first_step_bound (d : ℕ → ℝ) (s C : ℝ) (h : ∀ j, 2 * d (j + 1) ≤ d j + d (j + 2)) (hb : ∀ j, d j ≤ j * s + C) :
    d 1 - d 0 ≤ s := by
  have h1 : ∀ j, d 1 - d 0 ≤ d (j + 1) - d j := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => linarith [h j]
  have h2 : ∀ j : ℕ, d 0 + j * (d 1 - d 0) ≤ d j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [h1 j]
  by_contra hn
  push Not at hn
  obtain ⟨j, hj⟩ := exists_nat_gt ((C - d 0) / (d 1 - d 0 - s))
  rw [div_lt_iff₀ (by linarith)] at hj
  linarith [h2 j, hb j]

theorem hypothesis_implies_opaque_result2_holds : hypothesis_to_opaque_result_2 := by
  intro height_with_unity_prepended height_hypothesis h_intro_var_50 h_eval_formulas L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ _ Λ N hT l D a hl hm hP hH
  have := hx.closed
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨_, p, hp⟩ := hT.adjusted_value
  have hF := height_with_unity_prepended L Ω K t x ht hx B hB
  set A := norm_of_finset K ({1, u} : Finset F) with hA
  have eA : algebraic_independence_bounding L Ω A := integral_closure_is_integral_valuation_module_main_theorems (finset_pair_satisfies_predicate u)
  have analytic_apply_shift : list_norm_sum K [u] = A := by simp [list_norm_sum, hA]
  rw [analytic_apply_shift] at hH
  let E : ℕ → lattice_integral_closure K := fun j => D + (j : ℚ) • A
  have weighted_finsupp_sum_def : ∀ j, E (j + 1) = E j + A := fun j => by simp only [E]; push_cast; module
  have hpos : ∀ j i, nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 L t y B (N i + E j) := fun j i => by
    have e : N i + E j = N i + D + (j : ℚ) • A := (add_assoc _ _ _).symm
    refine ⟨e ▸ (hP i).1.add ((integral_closure_is_integral_element (finset_pair_satisfies_predicate u)).nat_smul j), (hP i).2.trans ?_⟩
    have := hF.2.2.2.2 _ (bounded_nsmul_valuation_module_main_theorems (q := j) (by positivity) eA)
    rw [e, scaled_finrank_bilinear_form, scaled_finrank_bilinear_form, map_add _ (N i + D)]
    gcongr; linarith
  let r : ℕ → ℝ := fun j => ∑ i, threshold_count t y B (N i + E j)
  have hr : ∀ j, r j + r (j + 2) = 2 * r (j + 1) := fun j => by
    simp only [r, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [weighted_finsupp_sum_def, threshold_count, scaled_finrank_bilinear_form, map_add]; ring
  let S : ℕ → Set ℝ := fun j => {z | ∃ (ν : ring_hom_data L t → Y → ℝ≥0) (U : Submodule Ω Y), bounded_to_subring (Λ (E j)) ν U ∧
    (finrank Ω U : ℝ) = r j ∧ volume_of_submodule ν U = z}
  choose C hC using fun i => h_eval_formulas L Ω K t x ht hx B hB F y hy (N i + D) u (hP i) hm
  have hb : ∀ j, ∀ z ∈ S j, z ≤ j * (∑ i, scaled_finrank_bilinear_form Ω y B (N i + D) A) + ∑ i, C i := by
    rintro j _ ⟨ν, U, h1, h2, rfl⟩
    obtain ⟨ν', U', -, e, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := h_intro_var_50 L Ω K t x ht hx B hB F y hy Y ι _ p _ ν U (hp (E j)) h1
    rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => hC i j _ _ ?_ ?_
    · rw [add_assoc]; exact (ceiling_quotient_formula i).1
    · rw [add_assoc]; exact (degree_formula_local_embedding_approximation (hpos j)).2 h2 i
  have hs : ∀ j, ∀ z ∈ S (j + 1), ∃ z₀ ∈ S j, ∃ z₂ ∈ S (j + 2), z₀ + z₂ = 2 * z := by
    rintro j _ ⟨ν, U, h1, h2, rfl⟩
    obtain ⟨w_measure, ν₂, U₀, U₂, a₀, a₂, e1, e2, k₀, k₂⟩ := height_hypothesis L Ω t ht Y ν U
      ((LinearMap.lsmul F Y u).restrictScalars Ω) h1.1
    have i₀ : bounded_to_subring (Λ (E j)) w_measure U₀ := ⟨a₀, fun b V hV φ hφ hn => by
      obtain ⟨m1, double_poly_map, implication_chain_7, galois_division_valuation⟩ := k₀ b φ hφ hn
      have n1 := h1.2 b V hV _ m1 double_poly_map
      have shift_two_2 := h1.2 b V hV _ implication_chain_7 galois_division_valuation
      rw [weighted_finsupp_sum_def] at n1 shift_two_2
      exact hT.down _ u V φ n1 shift_two_2⟩
    have i₂ : bounded_to_subring (Λ (E (j + 2))) ν₂ U₂ := ⟨a₂, fun b V hV φ hφ hn => by
      obtain ⟨ψ, m1, χ, double_poly_map, implication_chain_7, galois_division_valuation, rfl⟩ := k₂ b φ hφ hn
      rw [weighted_finsupp_sum_def]
      exact hT.up _ u V ψ (h1.2 b V hV _ m1 implication_chain_7) χ (h1.2 b V hV _ double_poly_map galois_division_valuation)⟩
    obtain ⟨_, _, -, -, -, k⟩ := h_intro_var_50 L Ω K t x ht hx B hB F y hy Y ι _ p _ w_measure U₀ (hp _) i₀
    obtain ⟨_, _, -, -, -, k'⟩ := h_intro_var_50 L Ω K t x ht hx B hB F y hy Y ι _ p _ ν₂ U₂ (hp _) i₂
    have b₀ : (finrank Ω U₀ : ℝ) ≤ r j := (k (hpos j)).1
    have b₂ : (finrank Ω U₂ : ℝ) ≤ r (j + 2) := (k' (hpos _)).1
    have h_finrank_sum_eq : (finrank Ω U₀ : ℝ) + finrank Ω U₂ = 2 * finrank Ω U := by exact_mod_cast e1
    exact ⟨_, ⟨w_measure, U₀, i₀, by linarith [hr j], rfl⟩, _, ⟨ν₂, U₂, i₂, by linarith [hr j], rfl⟩, e2⟩
  obtain ⟨ν, U, h1, h2, h3⟩ := hH
  have e1 : E 1 = D + A := by simp [E]
  have e0 : E 0 = D := by simp [E]
  have m1 : volume_of_submodule ν U ∈ S 1 := ⟨ν, U, e1 ▸ h1, by simp only [r, e1]; exact h2, rfl⟩
  have nat_cast_ne_zero_char_zero : ∀ j, (S (j + 1)).Nonempty := fun j => by
    induction j with
    | zero => exact ⟨_, m1⟩
    | succ j ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨_, -, z₂, h, -⟩ := hs j z hz
      exact ⟨z₂, h⟩
  have ne : ∀ j, (S j).Nonempty := fun j => by
    obtain ⟨z, hz⟩ := nat_cast_ne_zero_char_zero j
    obtain ⟨z₀, h, -⟩ := hs j z hz
    exact ⟨z₀, h⟩
  have build_step_result : ∀ j, BddAbove (S j) := fun j => ⟨_, hb j⟩
  have key := convex_seq_first_step_bound (fun j => sSup (S j)) _ _ (fun j => by
    have : sSup (S (j + 1)) ≤ (sSup (S j) + sSup (S (j + 2))) / 2 := csSup_le (ne _) fun z hz => by
      obtain ⟨z₀, h₀, z₂, h₂, e⟩ := hs j z hz
      linarith [le_csSup (build_step_result _) h₀, le_csSup (build_step_result _) h₂]
    linarith) fun j => csSup_le (ne j) (hb j)
  obtain ⟨_, ⟨w_measure, U₀, i₀, r₀, rfl⟩, hz⟩ := exists_lt_of_lt_csSup (ne 0) (sub_one_lt (sSup (S 0)))
  refine ⟨w_measure, U₀, e0 ▸ i₀, by simpa only [r, e0] using r₀, ?_⟩
  have h4 := le_csSup (build_step_result 1) m1
  have h5 : ∑ i, scaled_finrank_bilinear_form Ω y B (N i + D) (N i + D) / 2 + ∑ i, scaled_finrank_bilinear_form Ω y B (N i + D) A ≤
      ∑ i, scaled_finrank_bilinear_form Ω y B (N i + (D + A)) (N i + (D + A)) / 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank Ω⟮y⟯ F)) (valuation_nonneg_on_bounded_set hB (finset_pair_satisfies_predicate u) eA)
    rw [← add_assoc]
    generalize N i + D = M
    simp only [scaled_finrank_bilinear_form, map_add, LinearMap.add_apply, hB.symm A M]
    linarith
  simp only [List.length_singleton, Nat.cast_one] at key ⊢
  linarith

theorem opaque_implication_chain_b_established : hypothesis_to_opaque_result_3 := by
  intro height_with_unity_prepended h_intro_40 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ _ Λ N hT l
  have := hx.closed
  have hF := height_with_unity_prepended L Ω K t x ht hx B hB
  induction l with
  | nil => intro D a _ _ _ h; simpa [valuation_list_nil_zero] using h
  | cons u l ih =>
    intro D a _ hm hP h
    rw [valuation_list_cons, ← add_assoc] at h
    have h1 := ih _ a trivial (fun v frame_derivative_formula => hm v (by simp [frame_derivative_formula])) (fun i => by
      rw [← add_assoc]
      refine ⟨(hP i).1.add (integral_closure_is_integral_element (finset_pair_satisfies_predicate u)), (hP i).2.trans ?_⟩
      have := hF.2.2.2.2 _ (integral_closure_is_integral_valuation_module_main_theorems (finset_pair_satisfies_predicate u))
      rw [scaled_finrank_bilinear_form, scaled_finrank_bilinear_form, map_add _ (N i + D)]
      gcongr; linarith) h
    have h2 := h_intro_40 L Ω K t x ht hx B hB F y hy Y ι Λ N hT [u] D (a + l.length) rfl
      (fun v frame_derivative_formula => hm v (by simp [List.mem_singleton.mp frame_derivative_formula])) hP (by simpa [list_norm_sum] using h1)
    simpa [add_assoc] using h2

end bounded_height_framework.scheme_height_bounds.integral_element_structure

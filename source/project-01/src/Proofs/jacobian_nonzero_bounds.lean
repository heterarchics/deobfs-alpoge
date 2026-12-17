module
public import Proofs.bounding_exponent_conditions

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.One
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework_2.height_bound_implications.Core (cone_data_transcendence_cone_existence)
open bounded_height_framework_2.V.integral_over_ideal (kernel_eval_hom)
open Fintype (card)

namespace main_implication_11

private theorem poly_degree_monotone_algebraic_independence_bounding {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : bounded_height_number_field_conditions g P) (hg : g ≤ g') :
    bounded_height_number_field_conditions g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem aeval_split_sum_elim {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq c x P = aeval (Sum.elim c x) P := by
  simp [ring_hom_from_pq, aeval_def, algebraMap_int_eq]

private theorem aeval_subst_composition {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = ring_hom_from_pq c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = ring_hom_from_pq c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ring_hom_from_pq]
    · rintro (k | l) <;> simp [ring_hom_from_pq]
  exact RingHom.congr_fun h P

private theorem pderiv_subst_commute_jacobian_degree_bounds {γ ι : Type} (c : γ → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (Sum.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : pderiv l (subst c (X i)) = subst c (pderiv (Sum.inr l) (X i : MvPolynomial (γ ⊕ ι) ℤ)) := by
      rcases i with k | m
      · simp [subst, pderiv_X]
      · by_cases h : m = l
        · subst h
          simp [subst, pderiv_X]
        · simp [subst, pderiv_X, h]
    simp only [subst] at hp hX ⊢
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]

private theorem jacobian_determinant_nonzero_jacobian_nonzero_bounds {σ γ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} (c : γ → ℚ) (e : Fin s ↪ σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (y : σ → ℚ) (h : jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) (fun i => subst c (R i)) y) :
    (Matrix.of fun i j => if i ∈ Finset.univ.map e then (if i = j then (1 : ℚ) else 0)
      else ring_hom_from_pq c y (pderiv (.inr j) (R i))).det ≠ 0 := by
  intro h0
  obtain ⟨v, ratio_le_sum_cross, h_eval_property⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply ratio_le_sum_cross
  apply h.2 v
  · intro l hl
    have hl' : ∃ a, e a = l := by simpa using hl
    have := congrFun h_eval_property l
    simpa [Matrix.mulVec, dotProduct, hl'] using this
  · intro i hi
    have := congrFun h_eval_property i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [pderiv_subst_commute_jacobian_degree_bounds, aeval_subst_composition, mul_comm]

private theorem transformed_matrix_det_nonzero_jacobian_nonzero_bounds {σ ι : Type} [Fintype σ] [DecidableEq σ] {s s' r' : ℕ} (ε : Fin s → σ)
    (x : σ ⊕ ι → ℚ) (hx : ∀ l, x l ≠ 0) (V : Matrix σ (σ ⊕ ι) ℚ) (A : Matrix (Fin s') (σ ⊕ ι) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ ι) ℚ) (span : σ → Fin s' ⊕ Fin r')
    (h : (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j)).det ≠ 0) :
    (Matrix.of fun i j => Sum.elim ((build_normalized_data ε x V A ν).A (.inl i)) ((build_normalized_data ε x V A ν).ν (.inl i))
      (span j)).det ≠ 0 := by
  have hM : (Matrix.of fun i j => Sum.elim ((build_normalized_data ε x V A ν).A (.inl i)) ((build_normalized_data ε x V A ν).ν (.inl i))
      (span j)) = Matrix.of fun i j => (x (.inl i))⁻¹ *
        Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j) := by
    ext i j
    simp only [Matrix.of_apply]
    rcases span j with a | b <;> simp [build_normalized_data, div_eq_inv_mul]
  have hd := Matrix.det_mul_column (fun i => (x (.inl i))⁻¹)
    (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j))
  simp only [Matrix.of_apply] at hd
  rw [hM, hd]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)) h

private theorem map_commutes_with_extract {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : matrix_data_bundle ι s s' r' S)
    (k : extended_index_type_height_bound_main_4 ι s s' r') : build_triple (z.map f) k = f (build_triple z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem map_id_on_fixed_points {ι S : Type} {s s' r' : ℕ} (f : S → S) (z : matrix_data_bundle ι s s' r' S)
    (hf : ∀ k, f (build_triple z k) = build_triple z k) : z.map f = z := by
  cases z
  simp only [matrix_data_bundle.map, matrix_data_bundle.mk.injEq]
  exact ⟨funext fun l => hf (.inl l), funext fun l => funext fun a => hf (.inr (.inl (l, a))),
    funext fun l => funext fun a => hf (.inr (.inr (.inl (l, a)))),
    funext fun l => funext fun a => hf (.inr (.inr (.inr (l, a))))⟩

section refined_local_solution_data
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : refined_local_solution_data σ s s' r)

omit [Fintype σ] [DecidableEq σ] in
private theorem kappa_coefficient_binary (i : ℕ) : κ.kind_one_indicator i = 0 ∨ κ.kind_one_indicator i = 1 := by
  unfold refined_local_solution_data.kind_one_indicator
  split_ifs <;> simp

omit [Fintype σ] in
private theorem nonzero_component_under_condition {W : ℕ} (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.analytic_extension_into_cone z W) (i : extended_variable_index (σ ⊕ Fin r) r' r) : (κ.indicator_map z i).2.1 ≠ 0 := by
  obtain ⟨-, hb, hp⟩ := hκ
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
    simp [refined_local_solution_data.indicator_map, hx, hb.ne_zero, (hp _).ne_zero]
  split_ifs <;> simp [(hp _).ne_zero]

private theorem nonzero_pair_under_condition {D W l' : ℕ} (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.analytic_extension_into_cone z W) : (κ.modified_energy_functional z D W l').1 ≠ 0 ∧ (κ.modified_energy_functional z D W l').2.1 ≠ 0 := by
  obtain ⟨-, -, hp⟩ := hκ
  simp [refined_local_solution_data.modified_energy_functional, Finset.prod_ne_zero_iff, hx, (hp _).ne_zero]

omit [Fintype σ] in
private theorem kappa_nat_abs_sum_bound_jacobian_nonzero_bounds_2 {W : ℕ} {S : Type} [CommRing S] (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' S)
    (hL : κ.monomial_kind_bounded W) (i : extended_variable_index (σ ⊕ Fin r) r' r) :
    (κ.indicator_map z i).2.2.1.natAbs + (κ.indicator_map z i).2.2.2.natAbs ≤ W + 2 := by
  have he := hL.1
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;> simp only [refined_local_solution_data.indicator_map, refined_local_solution_data.kind_one_indicator] <;>
    (try have := he l) <;> (try split_ifs) <;> (try simp) <;> omega

private theorem kappa_nat_abs_sum_bound_jacobian_nonzero_bounds_3 {D W l' : ℕ} {S : Type} [CommRing S] (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' S)
    (hL : κ.monomial_kind_bounded W) (hD : D ≤ W) :
    (κ.modified_energy_functional z D W l').2.2.1.natAbs + (κ.modified_energy_functional z D W l').2.2.2.natAbs ≤ 4 * (W + 1) * (D + l' + (card σ + r) + 2) := by
  have hS : ∑ l, (κ.e l).natAbs ≤ (card σ + r) * W := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun l => (κ.e l).natAbs) W fun l _ => hL.1 l
    simpa [Fintype.card_sum] using this
  have degree_bound_eq_3 : κ.valuation_log_sup D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
    unfold refined_local_solution_data.valuation_log_sup
    generalize κ.kind = k
    fin_cases k <;> simp; omega
  have h_bound_14 : (card σ + r) * D ≤ (card σ + r) * W := Nat.mul_le_mul_left _ hD
  have h1 : (κ.modified_energy_functional z D W l').2.2.1.natAbs ≤ l' + κ.valuation_log_sup D W := by
    simp only [refined_local_solution_data.modified_energy_functional]
    rcases kappa_coefficient_binary κ (s + r) with h | h <;> rcases kappa_coefficient_binary κ s with h' | h' <;> simp [h, h'] <;> omega
  have h2 : (κ.modified_energy_functional z D W l').2.2.2.natAbs = (card σ + r) * (D + 1) := by
    simp only [refined_local_solution_data.modified_energy_functional, Int.natAbs_neg, Int.natAbs_natCast, Fintype.card_sum, Fintype.card_fin]
  rw [h2]
  nlinarith
end refined_local_solution_data

private theorem card_bound_sigma_sum_fin {σ : Type} [Fintype σ] {r r' : ℕ} (hr' : r' ≤ card σ) :
    card (extended_variable_index (σ ⊕ Fin r) r' r) ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [extended_variable_index, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith

private theorem real_inequality_scaling {K K' g : ℕ} {h S Λ Y : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hY : 0 ≤ Y) (hS : S ≤ g * Λ)
    (hK : K * (g + 1) ≤ K') : (K : ℝ) * (h + S + Y) ≤ K' * (h + Λ + Y) := by
  have hK' : (K : ℝ) * (g + 1) ≤ K' := by exact_mod_cast hK
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : h + S + Y ≤ (g + 1) * (h + Λ + Y) := by nlinarith
  calc (K : ℝ) * (h + S + Y) ≤ K * ((g + 1) * (h + Λ + Y)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
    _ = K * (g + 1) * (h + Λ + Y) := by ring
    _ ≤ K' * (h + Λ + Y) := mul_le_mul_of_nonneg_right hK' (by linarith)

private theorem function_growth_bounds (hF : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) {a : ℕ} {G G' : ℕ → ℕ} (hS : four_distinct_indices.matrix_reduction_relation a G G') {g g₀ : ℕ}
    (h₀ : g₀ ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g) : g₀ ≤ G' g ∧ G g₀ ≤ G' g ∧ G g₀ * (g + 1) ≤ G' g := by
  obtain ⟨h_growth_axioms, h_sub_ne_zero⟩ := hS
  obtain ⟨-, -, analyticity_hyp_2⟩ := hF a
  obtain ⟨hmono, -, hsum, -⟩ := analyticity_hyp_2 G h_growth_axioms
  have h1 : g₀ ≤ G^[1] g := h₀.trans (h_growth_axioms.2 g)
  have h2 : G g₀ ≤ G^[2] g := (hsum 1 g g₀ g₀ h1 h1).2
  have hg : g ≤ G^[2] g := hmono 0 2 g g (by norm_num) le_rfl
  have h3 := (hsum 2 g (G g₀) g h2 hg).1
  have hto : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi => (hmono i 9 g g hi le_rfl).trans (h_sub_ne_zero g)
  refine ⟨h1.trans (hto 1 (by norm_num)), h2.trans (hto 2 (by norm_num)), ?_⟩
  refine le_trans ?_ (h3.trans (hto 3 (by norm_num)))
  nlinarith

private theorem degree_monotonicity_jacobian_nonzero_bounds {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : cone_data_transcendence_cone_existence γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : good_hypotheses g 𝓜 I) (hg : g ≤ g') : good_hypotheses g' 𝓜 I := by
  obtain ⟨h1, h2, hc, hdl, hW, slope_eq_lambda, hP⟩ := h
  exact ⟨h1, h2, hc.trans hg, poly_degree_monotone_algebraic_independence_bounding hdl hg, ⟨hW.1.trans hg, fun k => poly_degree_monotone_algebraic_independence_bounding (hW.2 k) hg⟩,
    fun f => ⟨(slope_eq_lambda f).1.trans hg, fun k => poly_degree_monotone_algebraic_independence_bounding ((slope_eq_lambda f).2 k) hg⟩, fun β => poly_degree_monotone_algebraic_independence_bounding (hP β) hg⟩

private theorem height_bound_exists_jacobian_nonzero_bounds {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : height_bound_exists_diophantine_approximation_framework_2 e r t) (he : e ≤ e') (hr : r ≤ r') : height_bound_exists_diophantine_approximation_framework_2 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem pi_single_natAbs_bound (p q : Bool × Bool) (a c : ℤ) (j : Bool × Bool) :
    ((Pi.single p a + Pi.single q c : Bool × Bool → ℤ) j).natAbs ≤ a.natAbs + c.natAbs := by
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> (try simp); omega

private theorem linear_bound_product (W D l' N : ℕ) : W + 2 ≤ 4 * (W + 1) * (D + l' + N + 2) := by
  nlinarith

end main_implication_11

open main_implication_11 in
theorem main_result_139 : main_implication_11 := by
  intro hC prime_lift hSB h_local_bound_2 adjoin_le_sup h_extra_18 hB hF a G G' matrix_reduction_2 hM σ γ' _ _ _ s r r' δ g D W l' 𝓛 ε c' x V A ν Λ h0 hsr hr'
    hl' hD hW hsize hγ' hc' total_coeff_degree h_extra_37 hN hν
  classical
  have hσ : card σ = s := by simpa using (Fintype.card_congr ε).symm
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hb1, hb2, h_growth_bound_12, h_vanishing_lift, w_lower_bound_2, h_last_component_28⟩ := h_extra_18 a g (card σ + r) 𝓛.s W D l' (by omega) (by omega) hW hD hl'
  set g₀ := bounding_exponent a g
  obtain ⟨hg₀, h_growth_rate_2, h_growth_rate⟩ := function_growth_bounds hF matrix_reduction_2 h_last_component_28
  have hΛ : 0 ≤ Λ := by
    obtain ⟨m₀, m₁, hm₀, hm₁, nonvanishing_log_representation, -⟩ := hN.2.2
    refine le_trans (Real.log_nonneg ?_) nonvanishing_log_representation
    have h₀ : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
    have h₁ : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
    have h₂ : (1 : ℝ) ≤ (m₀ : ℝ) * m₁ := one_le_mul_of_one_le_of_one_le h₀ h₁
    exact_mod_cast h₂
  have h_approx_bound_13 : ∀ y : ℚ, 0 ≤ diophantine_approximation_height_bounds.ht y := fun y =>
    div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
  have h_log_height_sum : 0 ≤ 𝓛.conductor_sum := by
    unfold system_data.conductor_sum
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h_approx_bound_13 (𝓛.c k)
    linarith
  have hsum : 1 + ∑ k, diophantine_approximation_height_bounds.ht (Sum.elim 𝓛.c c' k) = 𝓛.conductor_sum + ∑ k, diophantine_approximation_height_bounds.ht (c' k) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, system_data.conductor_sum]
    ring
  have height_sum_bound_6 : ∑ k, diophantine_approximation_height_bounds.ht (c' k) ≤ g * Λ :=
    calc ∑ k, diophantine_approximation_height_bounds.ht (c' k) ≤ (Finset.univ : Finset γ').card • Λ :=
          Finset.sum_le_card_nsmul _ _ _ fun k _ => hc' k
      _ = card γ' * Λ := by rw [Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ') hΛ
  obtain ⟨span, h_deformation⟩ := hSB σ 𝓛.s r' (fun a i => A a (.inl i)) (fun b i => ν b (.inl i)) fun w => by
    obtain ⟨y, y', h⟩ := hN.2.1 w
    exact ⟨y, y', funext h⟩
  obtain ⟨h_triple_component, h_second_6, triple_2⟩ :=
    prime_lift hB σ γ' s r r' g D W l' 𝓛 ε c' x V A ν span hsize h_extra_37 (by omega) hν
  set P := bad_set_definition_height_bound_main_4 𝓛 ε W D l' x V A ν span
  let fintype_instance : Fintype P := h_triple_component.fintype
  have card_bound_6 : card P ≤ bad_set_cardinality_bound (card σ + r) 𝓛.s W := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact h_second_6
  have hq : ∀ f : P, ∃ n d : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ,
      bounded_height_number_field_conditions (height_bound_expression_height_bound_main_4 (card σ + r) g W D l') n ∧ bounded_height_number_field_conditions (height_bound_expression_height_bound_main_4 (card σ + r) g W D l') d ∧
        ring_hom_from_pq (Sum.elim 𝓛.c c') x d ≠ 0 ∧
          ring_hom_from_pq (Sum.elim 𝓛.c c') x d * f = ring_hom_from_pq (Sum.elim 𝓛.c c') x n := by
    intro f
    obtain ⟨n, d, hn, hd, moller_character_formula, hnd⟩ := triple_2 f.1 f.2
    exact ⟨n, d, hn, hd, by rwa [aeval_split_sum_elim], by rw [aeval_split_sum_elim, aeval_split_sum_elim]; exact hnd⟩
  choose num den hnum hden h_denom_witness hnd using hq
  have h_eval_ne_zero_5 : ∀ f : P, ring_hom_from_pq (Sum.elim 𝓛.c c') x (num f) ≠ 0 := fun f => by
    rw [← hnd f]
    exact mul_ne_zero (h_denom_witness f) f.2.1
  have derivation_comb_zero := hC σ γ' r g 𝓛 c' x V A hsize h_extra_37
  have hm_applied := hM g₀ 𝓛.s ℚ (𝓛.γ ⊕ γ') (σ ⊕ Fin r) P (Sum.elim 𝓛.c c') (𝓛.e.trans Function.Embedding.inl)
    (extended_polynomial_rename 𝓛 γ') num den x h0 (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by have := hsize.1; simp only [Fintype.card_sum]; omega) (fun i => poly_degree_monotone_algebraic_independence_bounding (derivation_comb_zero.1 i) (by omega))
    derivation_comb_zero.2 h_extra_37.ne_zero (fun f => ⟨poly_degree_monotone_algebraic_independence_bounding (hnum f) hb2, poly_degree_monotone_algebraic_independence_bounding (hden f) hb2, h_eval_ne_zero_5 f, h_denom_witness f⟩)
  rcases hm_applied with hrel | ⟨term_bdssgy, Φ, h_witness_64, matrix_intertwining, 𝓜, integer_matrix_to_complex, h_matrix_2, ϑ, v, co, sym, h_sym, auxiliary_inequality_main_result, h_bound_61, co_intertwining, h_intertwining_5, cubic_diophantine_bound_for_helper_fn⟩
  · left
    refine height_bound_exists_jacobian_nonzero_bounds hrel h_growth_rate_2 ?_
    rw [hsum]
    simpa only [add_zero] using real_inequality_scaling (K := G g₀) (K' := G' g) (Y := 0) h_log_height_sum hΛ le_rfl height_sum_bound_6 h_growth_rate
  right
  have h_t_mem_invariant : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (kernel_eval_hom integer_matrix_to_complex) integer_matrix_to_complex := fun p hp => RingHom.mem_ker.1 hp
  obtain ⟨-, hquot, -⟩ := cubic_diophantine_bound_for_helper_fn ℚ integer_matrix_to_complex _ ϑ v h_t_mem_invariant h_bound_61
  have ratio_le_sum_cross : ∀ f : P, v (sym f) = f := by
    intro f
    have h := (hquot f).2
    rw [h_sym.1, co_intertwining] at h
    apply mul_left_cancel₀ (h_denom_witness f)
    rw [mul_comm, h, hnd f]
  let z := build_normalized_data ε x V A ν
  have hx : ∀ l, z.x l ≠ 0 := h_extra_37.ne_zero
  let decode_node : ℚ → Option Φ := fun y => if h : y ∈ P then some (sym ⟨y, h⟩) else none
  have bound_holds : ∀ k, (decode_node (build_triple z k)).elim 0 v = build_triple z k := by
    intro k
    by_cases hk : build_triple z k ∈ P
    · simp only [decode_node, dite_eq_left hk, Option.elim_some]
      exact ratio_le_sum_cross ⟨_, hk⟩
    · simp only [decode_node, dite_eq_right hk, Option.elim_none]
      by_contra kernel_nonzero
      exact hk ⟨Ne.symm kernel_nonzero, Or.inl ⟨k, rfl⟩⟩
  have hmem : ∀ κ : refined_local_solution_data σ s 𝓛.s r, κ.analytic_extension_into_cone z W → ∀ y : ℚ, y ≠ 0 →
      (y = κ.lift_to_extended_index z ∨ (∃ i, y = κ.reduction_leading_minor z i) ∨ y = (κ.modified_energy_functional z D W l').1 / (κ.modified_energy_functional z D W l').2.1 ∨
        ∃ i, y = (κ.indicator_map z i).1 / (κ.indicator_map z i).2.1) → y ∈ P :=
    fun κ hκ y hy h => ⟨hy, Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, hκ, h⟩)))⟩
  have good_place_finite : {κ : refined_local_solution_data σ s 𝓛.s r | κ.analytic_extension_into_cone z W}.Finite :=
    (h_local_bound_2 σ s 𝓛.s r W).1.subset fun κ hκ => hκ.1
  let ψ := ↥{κ : refined_local_solution_data σ s 𝓛.s r | κ.analytic_extension_into_cone z W}
  let psi_fintype : Fintype ψ := good_place_finite.fintype
  have hgmem : ∀ κ : ψ, (κ.1.modified_energy_functional z D W l').1 / (κ.1.modified_energy_functional z D W l').2.1 ∈ P := fun κ =>
    hmem κ.1 κ.2 _ (div_ne_zero (nonzero_pair_under_condition (D := D) (l' := l') κ.1 z hx κ.2).1
      (nonzero_pair_under_condition (D := D) (l' := l') κ.1 z hx κ.2).2) (Or.inr (Or.inr (Or.inl rfl)))
  have indicator_ratio_in_p : ∀ (κ : ψ) i, (κ.1.indicator_map z i).1 ≠ 0 → (κ.1.indicator_map z i).1 / (κ.1.indicator_map z i).2.1 ∈ P :=
    fun κ i h => hmem κ.1 κ.2 _ (div_ne_zero h (nonzero_component_under_condition κ.1 z hx κ.2 i)) (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  let 𝒞 : computation_structure Φ (Bool × Bool) ψ (extended_variable_index (σ ⊕ Fin r) r' r) :=
    ⟨fun κ => (sym ⟨_, hgmem κ⟩, Pi.single (false, κ.1.real) (κ.1.modified_energy_functional z D W l').2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.modified_energy_functional z D W l').2.2.2),
      fun κ i => if h : (κ.1.indicator_map z i).1 = 0 then none else
        some (sym ⟨_, indicator_ratio_in_p κ i h⟩, Pi.single (false, κ.1.real) (κ.1.indicator_map z i).2.2.1 +
          Pi.single (true, κ.1.real) (κ.1.indicator_map z i).2.2.2)⟩
  let 𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ := ⟨ε, z.map decode_node, span, fun κ => κ.1, 𝒞⟩
  have hz : ∀ (κ : ψ) i, (κ.1.indicator_map z i).1 = 0 → 𝒩.classes.z κ i = none := fun κ i h => dite_eq_left h
  have hz' : ∀ (κ : ψ) i (h : (κ.1.indicator_map z i).1 ≠ 0), 𝒩.classes.z κ i =
      some (sym ⟨_, indicator_ratio_in_p κ i h⟩, Pi.single (false, κ.1.real) (κ.1.indicator_map z i).2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.indicator_map z i).2.2.2) := fun κ i h => dite_eq_right h
  have h_matrix_eq_3 : 𝒩.name.map (fun o => o.elim 0 v) = build_normalized_data ε x V A ν :=
    map_id_on_fixed_points (fun y => (decode_node y).elim 0 v) z bound_holds
  have h_witt : lifting_data_height_bound_main_4 𝓛 𝒩 δ g W D l' x V A ν v (Sum.elim co sym) :=
    { size := hsize
      degree := total_coeff_degree
      point := h_extra_37
      normal := hN.1
      names := h_matrix_eq_3
      named := by
        intro k φ hk
        have hk' : decode_node (build_triple z k) = some φ := (map_commutes_with_extract decode_node z k).symm.trans hk
        by_cases h : build_triple z k ∈ P
        · rw [show decode_node (build_triple z k) = some (sym ⟨_, h⟩) from dite_eq_left h] at hk'
          obtain rfl := Option.some.inj hk'
          exact ⟨.inr _, rfl⟩
        · rw [show decode_node (build_triple z k) = none from dite_eq_right h] at hk'
          cases hk'
      jacobian := ⟨.inr ⟨_, h_extra_37.h_det_ne_zero_14, Or.inr (Or.inl rfl)⟩, ratio_le_sum_cross _⟩
      etale := ⟨.inr ⟨_, jacobian_determinant_nonzero_jacobian_nonzero_bounds 𝓛.c 𝓛.e 𝓛.R _ h_extra_37.etale, Or.inr (Or.inr (Or.inl rfl))⟩, ratio_le_sum_cross _⟩
      span := ⟨.inr ⟨_, transformed_matrix_det_nonzero_jacobian_nonzero_bounds ε x h_extra_37.ne_zero V A ν span h_deformation,
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, ratio_le_sum_cross _⟩
      branch_shift := fun κ => κ.2.1
      submatrix_det := fun κ => ⟨⟨.inr ⟨_, hmem κ.1 κ.2 _ κ.2.2.1.ne_zero (Or.inl rfl)⟩, ratio_le_sum_cross _⟩,
        fun i => ⟨.inr ⟨_, hmem κ.1 κ.2 _ (κ.2.2.2 i).ne_zero (Or.inr (Or.inl ⟨i, rfl⟩))⟩, ratio_le_sum_cross _⟩⟩
      classes := by
        intro κ
        refine ⟨⟨.inr _, rfl⟩, fun i μ hμ => ?_⟩
        by_cases h : (κ.1.indicator_map z i).1 = 0
        · rw [hz κ i h] at hμ
          cases hμ
        · rw [hz' κ i h] at hμ
          obtain rfl := Option.some.inj hμ
          exact ⟨.inr _, rfl⟩
      polarization_condition_dual_rational_subgroup := by
        intro κ
        have hg := nonzero_pair_under_condition (D := D) (l' := l') κ.1 z hx κ.2
        refine ⟨⟨?_, rfl⟩, fun i => ?_⟩
        · change (κ.1.modified_energy_functional z D W l').2.1 * v (sym ⟨_, hgmem κ⟩) = (κ.1.modified_energy_functional z D W l').1
          rw [ratio_le_sum_cross]
          exact mul_div_cancel₀ _ hg.2
        · by_cases h : (κ.1.indicator_map z i).1 = 0
          · rw [hz κ i h]
            exact h
          · rw [hz' κ i h]
            refine ⟨?_, rfl⟩
            change (κ.1.indicator_map z i).2.1 * v (sym ⟨_, indicator_ratio_in_p κ i h⟩) = (κ.1.indicator_map z i).1
            rw [ratio_le_sum_cross]
            exact mul_div_cancel₀ _ (nonzero_component_under_condition κ.1 z hx κ.2 i) }
  refine ⟨term_bdssgy, Φ, ψ, h_witness_64, matrix_intertwining, psi_fintype, 𝓜, kernel_eval_hom integer_matrix_to_complex, integer_matrix_to_complex, h_matrix_2 ∘ Sum.inl, 𝒩, ϑ, v, degree_monotonicity_jacobian_nonzero_bounds auxiliary_inequality_main_result h_growth_rate_2, ?_, h_t_mem_invariant,
    ?_, ?_, h_bound_61, ?_, h_matrix_eq_3, fun κ hκ => ⟨⟨κ, hκ⟩, rfl⟩⟩
  ·
    refine ⟨?_, fun κ j => ⟨?_, fun i μ hμ => ?_⟩⟩
    · have hψ : card ψ ≤ degree_bound_formula_height_bound_main_4 (card σ + r) 𝓛.s W := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        exact (Set.ncard_le_ncard (fun κ hκ => hκ.1) (h_local_bound_2 σ s 𝓛.s r W).1).trans (h_local_bound_2 σ s 𝓛.s r W).2
      have hE := card_bound_sigma_sum_fin (σ := σ) (r := r) (r' := r') (by omega)
      simp only [Fintype.card_prod, Fintype.card_bool]
      linarith only [hψ, hE, h_vanishing_lift, hg₀]
    · exact (pi_single_natAbs_bound _ _ _ _ j).trans ((kappa_nat_abs_sum_bound_jacobian_nonzero_bounds_3 κ.1 z κ.2.1 hD).trans (w_lower_bound_2.trans hg₀))
    · by_cases h : (κ.1.indicator_map z i).1 = 0
      · rw [hz κ i h] at hμ
        cases hμ
      · rw [hz' κ i h] at hμ
        obtain rfl := Option.some.inj hμ
        exact (pi_single_natAbs_bound _ _ _ _ j).trans ((kappa_nat_abs_sum_bound_jacobian_nonzero_bounds_2 κ.1 z κ.2.1 i).trans
          ((linear_bound_product W D l' (card σ + r)).trans (w_lower_bound_2.trans hg₀)))
  ·
    intro k
    refine (h_sym.2.2 k).trans ?_
    rw [hsum]
    simpa only [add_zero] using real_inequality_scaling (K := G g₀) (K' := G' g) (Y := 0) h_log_height_sum hΛ le_rfl height_sum_bound_6 h_growth_rate
  ·
    intro S _ c'' T Θ v' h_witness_19 h_witt_cond
    obtain ⟨hT, hq', h_cubic_bound_9⟩ := cubic_diophantine_bound_for_helper_fn S c'' T Θ v' h_witness_19 h_witt_cond
    have hbound : 2 * (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l' + 1) * (card P * height_bound_expression_height_bound_main_4 (card σ + r) g W D l' + 1) ≤ g₀ :=
      le_trans (by gcongr) h_growth_bound_12
    exact adjoin_le_sup σ γ' term_bdssgy Φ ψ P s r r' δ g (height_bound_expression_height_bound_main_4 (card σ + r) g W D l') W D l' 𝓛 𝒩 𝓜 (kernel_eval_hom integer_matrix_to_complex) c' h_matrix_2 x V A ν
      v num den co sym auxiliary_inequality_main_result.1 co_intertwining h_witt (fun f => ⟨hnum f, hden f, h_denom_witness f, by rw [ratio_le_sum_cross]; exact hnd f⟩)
      S c'' T Θ v' h_witness_19 h_witt_cond (fun i => congrFun hT i) hq' (fun h hh h0 => h_cubic_bound_9 h (poly_degree_monotone_algebraic_independence_bounding hh hbound) h0)
  ·
    intro f
    refine (h_intertwining_5 f).trans ?_
    rw [hsum]
    exact real_inequality_scaling h_log_height_sum hΛ (Finset.sum_nonneg fun l _ => h_approx_bound_13 (x l)) height_sum_bound_6 h_growth_rate
end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.matrix_word_data

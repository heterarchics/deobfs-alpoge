import Proofs.symbol_valuation_estimates

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality.cone_replacement_property
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem mv_poly_eval_mem_filtered {ω : ι → ℝ} {c : ℝ} {F : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {δ : ℕ} (hF : F.IsHomogeneous δ)
    {x y : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι} (hx : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω c) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω c) :
    aeval ![x, y] F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (δ * c) :=
  unit_ball_power_bound ω c δ (homogeneous_polynomial_eval_in_submodule_power hF hx hy)

theorem aeval_total_degree_in_scaled_ball {σ : Type} {ω : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (x : σ → combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι)
    (hx : ∀ i, x i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω c) (F : MvPolynomial σ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    aeval x F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (F.totalDegree * c) := by
  have h1 : (1 : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω 0 := by
    rw [mem_closed_sublevel_iff]; intro a ha
    rw [← C_1, C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; simp [degree_2]
  have H_product_rule : ∀ (d : σ →₀ ℕ) (s : Finset σ), ∏ i ∈ s, x i ^ d i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (∑ i ∈ s, (d i : ℝ) * c) := by
    classical
    intro d s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s map_6 ih =>
      rw [Finset.prod_insert map_6, Finset.sum_insert map_6]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hx a) _) ih
  have hsum : aeval x F = ∑ d ∈ F.support, aeval x (monomial d (F.coeff d)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (weighted_sublevel_set_monotone ?_ (H_product_rule d d.support))
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have := le_totalDegree hd
  exact_mod_cast (show ∑ i ∈ d.support, d i ≤ F.totalDegree from this)

theorem integer_poly_map_in_ball (g : MvPolynomial ι ℤ) : def_witt_coeff_power p 2 g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 g.totalDegree := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := aeval_total_degree_in_scaled_ball (p := p) (ω := 1) zero_le_one
    (fun l : ι => (teichm_ller_lift p (fun _ : ι => 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff 0 ^ p ^ (2 - 1)) (fun l => by
      simp only [teichm_ller_lift, WittVector.coeff_mk, Nat.ofNat_pos, dite_true, Nat.add_one_sub_one, pow_one]
      exact witt_variable_power_in_set _ p (le_of_eq (by simp only [monomial_weight, Pi.one_apply, one_mul]; field_simp; ring)))
    (map (Int.castRingHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) g)
  refine weighted_sublevel_set_monotone ?_ h
  rw [mul_one]
  exact_mod_cast Finset.sup_mono (support_map_subset _ _)

variable {r : ℕ} (f : combinatorial_data_structure r)

def MainHypothesis (x : WittVector p (combinatorial_structure_probabilistic_independence_bounds_2 p 2 (move_type r))) : Prop :=
  x.coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 / p) ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (masked_perturbed_ratio_flat_main_constructions r l : ℝ)) (1 / p) ∧
    x.coeff 1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (masked_perturbed_ratio_flat_main_constructions r l : ℝ)) 1

theorem X_s (l : move_type r) (hl : masked_perturbed_ratio_flat_main_constructions r l = 1) : MainHypothesis (p := p) (symbol p 2 (X l)) := by
  have hX : ∀ {ω : move_type r → ℝ} {γ : ℝ} (v : tree_node_tree_pullback_submodule fun _ : move_type r => 2), ω v.1.1 * monomial_weight p v ≤ γ →
      (X v : combinatorial_structure_probabilistic_independence_bounds_2 p 2 (move_type r)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ := fun v h => by
    simpa using witt_variable_power_in_set (p := p) v 1 (by simpa using h)
  rw [MainHypothesis, symbol_coeff_zero_X, symbol_coeff_one_X]
  refine ⟨⟨hX _ ?_, hX _ ?_⟩, ⟨hX _ ?_, hX _ ?_⟩⟩ <;> simp only [hl, Pi.one_apply, Nat.cast_one, one_mul] <;>
    first | exact le_of_eq (at_level_zero _ rfl) | exact le_of_eq (constant_poly_eval_eq_one _ rfl)

theorem val_lt_one_add (hs : flat_witt_polynomial_identities) (hp : p ≠ 2) {x y : WittVector p (combinatorial_structure_probabilistic_independence_bounds_2 p 2 (move_type r))} (hx : MainHypothesis x)
    (hy : MainHypothesis y) : MainHypothesis (x + y) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : ∀ ω : move_type r → ℝ, x.coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (1 / p) → y.coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (1 / p) →
      aeval ![x.coeff 0, y.coeff 0] (fermat_quotient_sum p) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω 1 := fun ω h₁ h₂ => by
    have := mv_poly_eval_mem_filtered (hs p hp).1 h₁ h₂
    rwa [mul_one_div_cancel hp0] at this
  refine ⟨?_, ?_⟩
  · rw [WittVector.add_coeff_zero]; exact add_mem hx.1 hy.1
  · rw [witt_add_coeff_one_root_height_bounds_3 hs hp]
    exact add_mem (add_mem hx.2 hy.2) ⟨hc _ hx.1.1 hy.1.1, hc _ hx.1.2 hy.1.2⟩

theorem symbol_of_f_components_small_coefficients (hs : flat_witt_polynomial_identities) (hp : p ≠ 2) (g : MvPolynomial (move_type r) ℤ)
    (hg : g = f.fst_3 ∨ g = f.snd) : MainHypothesis (symbol p 2 g) := by
  have ha := X_s (p := p) (Sum.inl 0 : move_type r) rfl
  have hb := X_s (p := p) (Sum.inl 1 : move_type r) rfl
  have hab : MainHypothesis (p := p) (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (move_type r) ℤ)) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (move_type r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _]
    exact val_lt_one_add hs hp ha hb
  rcases hg with rfl | rfl
  · simp only [combinatorial_data_structure.fst_3]
    generalize f.build_frame = i
    fin_cases i
    · exact ha
    · exact hb
    · exact hab
  · simp only [combinatorial_data_structure.snd]
    generalize f.build_frame = i
    fin_cases i
    · exact hb
    · exact ha
    · exact ha

theorem bilinear_form_in_ball_3 (hs : flat_witt_polynomial_identities) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hh : degree_constraint B A) :
    witt_bilinear_form B A (symbol p 2 f.fst_3) (symbol p 2 f.snd) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 3 := by
  obtain ⟨δ, hB, hA, -, h2⟩ := hh
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx := symbol_of_f_components_small_coefficients f hs hp _ (Or.inl rfl)
  have hy := symbol_of_f_components_small_coefficients f hs hp _ (Or.inr rfl)
  have hpp : (p : ℝ) * (1 / p) = 1 := by field_simp
  have hδ : (δ : ℝ) * (1 / p) ≤ 1 := by
    rw [mul_one_div, div_le_one hp0]; exact_mod_cast (by omega : δ ≤ p)
  have hW : witt_cross_product (symbol p 2 f.fst_3) (symbol p 2 f.snd) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 2 :=
    sub_mem (weighted_sublevel_set_monotone (by rw [hpp]; norm_num) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx.1.1 p) hy.2.1))
      (weighted_sublevel_set_monotone (by rw [hpp]; norm_num) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hy.1.1 p) hx.2.1))
  rw [witt_bilinear_form]
  refine add_mem (weighted_sublevel_set_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mv_poly_eval_mem_filtered hB hx.1.1 hy.1.1) hW))
    (weighted_sublevel_set_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx.1.1 p) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hy.1.1 p)) (mv_poly_eval_mem_filtered hA hx.1.1 hy.1.1)))
  · linarith
  · rw [hpp]; linarith

theorem lead_times_bilinear_form_in_ball (hs : flat_witt_polynomial_identities) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hh : degree_constraint B A) :
    def_witt_coeff_power p 2 f.lead * witt_bilinear_form B A (symbol p 2 f.fst_3) (symbol p 2 f.snd) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (flat_degree_bound r) := by
  have hX : ∀ l : move_type r, (X l : MvPolynomial (move_type r) ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have hfst : f.fst_3.totalDegree ≤ 1 := by
    simp only [combinatorial_data_structure.fst_3]; generalize f.build_frame = i
    fin_cases i
    · exact hX _
    · exact hX _
    · exact (totalDegree_add _ _).trans (max_le (hX _) (hX _))
  have hsnd : f.snd.totalDegree ≤ 1 := by
    simp only [combinatorial_data_structure.snd]; generalize f.build_frame = i
    fin_cases i <;> exact hX _
  have hunit : f.stdBasis_x.totalDegree ≤ 1 := by
    simp only [combinatorial_data_structure.stdBasis_x]; split_ifs
    · exact hX _
    · simp
  have htop : f.top.totalDegree ≤ 2 := by
    simp only [combinatorial_data_structure.top]; split_ifs
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_
      · have := hX (Sum.inr (f, 3)); simp only [combinatorial_data_structure.var_inr]; omega
      · have := hX (Sum.inr (f, 4)); simp only [combinatorial_data_structure.var_inr]; omega
    · omega
  have hlead : f.lead.totalDegree ≤ 3 * f.e := by
    have h2 : (f.var_inr 2).totalDegree ≤ 1 := hX _
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)))
      (totalDegree_pow _ _)).trans ?_
    have := Nat.mul_le_mul_left 2 hunit
    have := Nat.mul_le_mul_left f.e h2
    have := Nat.mul_le_mul_left (f.e - 1) htop
    have : 1 ≤ f.e := by rcases f with x | x <;> simp [combinatorial_data_structure.e]
    zify [this] at *
    nlinarith
  have he : f.e ≤ r ^ 2 + 1 := by
    rcases f with x | x
    · simp only [combinatorial_data_structure.e, Sum.elim_inl]; have := x.2.2.1.isLt; omega
    · simp [combinatorial_data_structure.e]
  have reduce_polynomial_identity_to_S : 3 * f.e + 3 ≤ flat_degree_bound r := by
    have h3 : 3 * (r ^ 2 + 1) + 3 ≤ 8 * (r + 1) ^ 3 := by
      ring_nf; nlinarith [Nat.zero_le (r ^ 3), Nat.zero_le r, Nat.zero_le (r ^ 2)]
    simp only [flat_degree_bound]; omega
  refine weighted_sublevel_set_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (integer_poly_map_in_ball f.lead) (bilinear_form_in_ball_3 f hs hp hh))
  have : (f.lead.totalDegree : ℝ) + 3 ≤ flat_degree_bound r := by exact_mod_cast (by omega : f.lead.totalDegree + 3 ≤ flat_degree_bound r)
  exact this

end bounded_height_framework.Flat.paired_orthogonality.cone_replacement_property

namespace bounded_height_framework.Flat.paired_orthogonality

theorem homogeneity_implies_witt_ideal_flat_main_constructions_3 : height_power_bounds := by
  intro hs p _ r f 𝒲 o G B A hp he hh hg
  exact ⟨cone_replacement_property.bilinear_form_in_ball_3 f hs hp hh, cone_replacement_property.lead_times_bilinear_form_in_ball f hs hp hh,
    flat_symbol_identities.main_conclusion_flat_symbol_identities f hs hp he hh hg⟩

end bounded_height_framework.Flat.paired_orthogonality

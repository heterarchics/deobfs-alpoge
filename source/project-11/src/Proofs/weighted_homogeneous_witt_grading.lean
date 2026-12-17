import Proofs.witt_vector_conjecture
import Proofs.graded_ideal_witt_constructions
import Auxiliary.witt_teichmuller_twist

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem aeval_preserves_weighted_homogeneity_height_and_lattice_definitions {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

variable (K) in
private def weighted_homogeneous_grading (w : σ → ℤ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem mem_weighted_homogeneous_grading_iff {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (weighted_homogeneous_grading K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def p_power_weight_height_and_lattice_definitions (p : ℕ) {ι : Type} {dep : ι → ℕ} : tree_node_tree_pullback_submodule dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private theorem witt_vector_polynomial_coefficient_identity (m N : ℕ) (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    matrix_witt_vector_eval p K m N galois_orbit_finiteness_2 = valuation_weight_filtration.base_tag_true galois_orbit_finiteness_2 (teichm_ller_lift p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [matrix_witt_vector_eval, valuation_weight_filtration.base_tag_true, Matrix.mulVec, dotProduct, Matrix.map_apply, valuation_weight_filtration.card_le_pow_self, algebraMap_eq]

private theorem witt_coeff_weighted_homogeneous (m N : ℕ) (l : Fin N) :
    valuation_weight_filtration.coeff_in_filter_scaled (weighted_homogeneous_grading K (p_power_weight_height_and_lattice_definitions p (dep := fun _ : Fin N => m + 1))) 1 m
        (teichm_ller_lift p (fun _ : Fin N => m + 1) K l) := by
  intro j hj
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_weighted_homogeneous_grading_iff, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem coeff_is_weighted_homogeneous (m N : ℕ)
    (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K))
    (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) :
    ((matrix_witt_vector_eval p K m N galois_orbit_finiteness_2 v.1.1).coeff v.1.2).IsWeightedHomogeneous (p_power_weight_height_and_lattice_definitions p) (p_power_weight_height_and_lattice_definitions p v) := by
  have h := valuation_weight_filtration.coeff_in_filter_scaled.base_tag_true (Φ := weighted_homogeneous_grading K (p_power_weight_height_and_lattice_definitions p)) (k := K)
      (fun c => isWeightedHomogeneous_C _ c) galois_orbit_finiteness_2
    (fun l => witt_coeff_weighted_homogeneous m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_weighted_homogeneous_grading_iff, one_mul] at h
  rw [witt_vector_polynomial_coefficient_identity]
  exact h
end Frames

section Count
variable {N m : ℕ}

private def fin_prod_succ_equiv : Fin N × Fin (m + 1) ≃ tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1) where
  toFun x := ⟨(x.1, x.2.1), x.2.2⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem fin_prod_equiv_apply (x : Fin N × Fin (m + 1)) : fin_prod_succ_equiv x = ⟨(x.1, x.2.1), x.2.2⟩ := rfl

private def finsupp_equiv_nat_function : grid_index_type (fun _ : Fin N => m + 1) ≃ (Fin N → Fin (m + 1) → ℕ) :=
  Finsupp.equivFunOnFinite.trans
    { toFun := fun f k j => f (fin_prod_succ_equiv (k, j))
      invFun := fun α v => α (fin_prod_succ_equiv.symm v).1 (fin_prod_succ_equiv.symm v).2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem weight_eq_sum_2 {R : Type} [AddCommMonoid R] (w : tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1) → R)
    (a : grid_index_type fun _ : Fin N => m + 1) :
    Finsupp.weight w a = ∑ k : Fin N, ∑ j : Fin (m + 1), finsupp_equiv_nat_function a k j • w (fin_prod_succ_equiv (k, j)) := by
  calc Finsupp.weight w a = ∑ v, a v • w v := by
        rw [Finsupp.weight_apply]
        exact Finsupp.sum_fintype _ _ fun _ => zero_smul _ _
    _ = ∑ x : Fin N × Fin (m + 1), finsupp_equiv_nat_function a x.1 x.2 • w (fin_prod_succ_equiv (x.1, x.2)) :=
        (Fintype.sum_equiv fin_prod_succ_equiv _ _ fun _ => rfl).symm
    _ = _ := Fintype.sum_prod_type' (fun k j => finsupp_equiv_nat_function a k j • w (fin_prod_succ_equiv (k, j)))

variable {p : ℕ} [Fact p.Prime]

private theorem finsupp_weight_as_integer_sum_witt_vector_filtration_2 (a : grid_index_type fun _ : Fin N => m + 1) :
    Finsupp.weight (p_power_weight_height_and_lattice_definitions p) a = ((∑ k, base_p_expansion p (finsupp_equiv_nat_function a k) : ℕ) : ℤ) := by
  rw [weight_eq_sum_2]
  simp only [base_p_expansion, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp [p_power_weight_height_and_lattice_definitions, fin_prod_equiv_apply, mul_comm]

private theorem weighted_sum_formula_witt_vector_filtration_2 (ω : Fin N → ℝ) (a : grid_index_type fun _ : Fin N => m + 1) :
    field_extension_degree p ω a = (∑ k, ω k * (base_p_expansion p (finsupp_equiv_nat_function a k) : ℝ)) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [field_extension_degree, weight_eq_sum_2, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [base_p_expansion, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [monomial_weight, fin_prod_equiv_apply, nsmul_eq_mul, pow_succ]
  field_simp

private theorem single_index_weighted_sum (i : Fin N) (a : grid_index_type fun _ : Fin N => m + 1) :
    field_extension_degree p (indicator_function_graded_ideal_witt_constructions {i}) a = (base_p_expansion p (finsupp_equiv_nat_function a i) : ℝ) / (p : ℝ) ^ m := by
  rw [weighted_sum_formula_witt_vector_filtration_2]
  congr 1
  simp [indicator_function_graded_ideal_witt_constructions]
end Count

theorem pigeonhole_implies_main_witt_vector : pigeonhole_digit_sum_implies_main_witt_vector := by
  classical
  intro h_total_deg_zero p _ K _ _ N q b X m θ galois_orbit_finiteness_2 hN hb hX hm hθ
  obtain ⟨S, hS, h_factorization_4⟩ := h_total_deg_zero p N q b X m θ (Fact.out : p.Prime).two_le hN hb hX hm hθ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hfin : {a : Fin N → Fin (m + 1) → ℕ | ∑ k, base_p_expansion p (a k) = S}.Finite :=
    Set.finite_of_ncard_pos (lt_of_le_of_lt (Nat.zero_le _) h_factorization_4)
  have bilinear_form_sub_left : ∀ i : Fin N, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, base_p_expansion p (a k) = S ∧
      (base_p_expansion p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m}.Finite := fun i =>
    hfin.subset fun a ha => by
      simp only [Set.mem_setOf_eq] at ha ⊢
      exact ha.1
  obtain ⟨homogeneous_approximation, b_le_approximation, h_finite_set⟩ : ∃ homogeneous_approximation : Finset (grid_index_type fun _ : Fin N => m + 1),
      (∀ a, a ∈ homogeneous_approximation ↔ ∑ k, base_p_expansion p (finsupp_equiv_nat_function a k) = S) ∧
      homogeneous_approximation.card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, base_p_expansion p (a k) = S} :=
    ⟨hfin.toFinset.map finsupp_equiv_nat_function.symm.toEmbedding, fun a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ hfin]⟩
  obtain ⟨cost_structure, local_smoothness, cost_structure_2⟩ : ∃ cost_structure : Fin N → Finset (grid_index_type fun _ : Fin N => m + 1),
      (∀ i a, a ∈ cost_structure i ↔ ∑ k, base_p_expansion p (finsupp_equiv_nat_function a k) = S ∧
        (base_p_expansion p (finsupp_equiv_nat_function a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m) ∧
      ∀ i, (cost_structure i).card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, base_p_expansion p (a k) = S ∧
        (base_p_expansion p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} :=
    ⟨fun i => (bilinear_form_sub_left i).toFinset.map finsupp_equiv_nat_function.symm.toEmbedding, fun i a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      fun i => by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ (bilinear_form_sub_left i)]⟩
  have hlt : q * ∑ i, (cost_structure i).card < homogeneous_approximation.card := by
    rw [h_finite_set]
    simp only [cost_structure_2]
    exact h_factorization_4
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ({a // a ∈ homogeneous_approximation} → K) →ₗ[K] computable_with_exp_bound K fun _ : Fin N => m + 1,
      ∀ c, Φ c = ∑ a, c a • monomial (a : grid_index_type fun _ : Fin N => m + 1) (1 : K) :=
    ⟨Fintype.linearCombination K fun a => monomial (a : grid_index_type fun _ : Fin N => m + 1) (1 : K),
        fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ({a // a ∈ homogeneous_approximation} → K) →ₗ[K] ((Σ x : Fin q × Fin N, {a // a ∈ cost_structure x.2}) → K),
      ∀ c j, L c j = (ev K (fun _ : Fin N => m + 1) (matrix_witt_vector_eval p K m N (galois_orbit_finiteness_2 j.1.1)) (Φ c)).coeff
        (j.2 : grid_index_type fun _ : Fin N => m + 1) :=
    ⟨LinearMap.pi fun j => (lcoeff K (j.2 : grid_index_type fun _ : Fin N => m + 1)).comp
      ((ev K (fun _ : Fin N => m + 1) (matrix_witt_vector_eval p K m N (galois_orbit_finiteness_2 j.1.1))).toLinearMap.comp Φ),
          fun _ _ => rfl⟩
  have left_kernel_of_one_minus_eps : Fintype.card (Σ x : Fin q × Fin N, {a // a ∈ cost_structure x.2}) = q * ∑ i, (cost_structure i).card := by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]
    simp only [Fintype.card_coe, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrank : Module.finrank K ((Σ x : Fin q × Fin N, {a // a ∈ cost_structure x.2}) → K) <
      Module.finrank K ({a // a ∈ homogeneous_approximation} → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, left_kernel_of_one_minus_eps,
        Fintype.card_coe]
    exact hlt
  obtain ⟨c, hc, hc0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hrank)
  rw [LinearMap.mem_ker] at hc
  have hcoeff : ∀ a, (Φ c).coeff a = if h : a ∈ homogeneous_approximation then c ⟨a, h⟩ else 0 := by
    intro a
    rw [hΦ, coeff_sum]
    simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem ⟨a, h⟩ (Finset.mem_univ _) fun b _ hb =>
        if_neg fun e => hb (Subtype.ext e)]
      exact if_pos rfl
    · exact Finset.sum_eq_zero fun b _ => if_neg fun e => h (by rw [← e]; exact b.2)
  have hsupp : ∀ a ∈ (Φ c).support, a ∈ homogeneous_approximation := fun a ha => by
    by_contra h
    rw [mem_support_iff, hcoeff, dif_neg h] at ha
    exact ha rfl
  have hP0 : Φ c ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hc0
    intro h
    have h' := hcoeff a.1
    rw [h, dif_pos a.2] at h'
    exact ha (by simpa using h'.symm)
  have hhom : (Φ c).IsWeightedHomogeneous (p_power_weight_height_and_lattice_definitions p) (S : ℤ) := fun a ha => by
    rw [finsupp_weight_as_integer_sum_witt_vector_filtration_2, (b_le_approximation a).1 (hsupp a (mem_support_iff.2 ha))]
  refine ⟨Φ c, (S : ℝ) / (p : ℝ) ^ m, hP0, ?_, (div_le_iff₀ hq).2 hS, fun f i => ?_⟩
  · refine mem_valuation_set_iff_val_eq.2 fun a ha => ?_
    rw [weighted_sum_formula_witt_vector_filtration_2]
    simp only [Pi.one_apply, one_mul]
    rw [← Nat.cast_sum, (b_le_approximation a).1 (hsupp a ha)]
  · refine mem_closed_superlevel_iff.2 fun a ha => ?_
    have hQ := aeval_preserves_weighted_homogeneity_height_and_lattice_definitions (coeff_is_weighted_homogeneous m N (galois_orbit_finiteness_2 f)) hhom
    have hw : Finsupp.weight (p_power_weight_height_and_lattice_definitions p) a = (S : ℤ) := hQ (mem_support_iff.1 ha)
    rw [finsupp_weight_as_integer_sum_witt_vector_filtration_2, Nat.cast_inj] at hw
    by_contra aeval_homogeneous_scaling_span_integrality_transcendence
    have hlt' : (base_p_expansion p (finsupp_equiv_nat_function a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m := by
      rw [← div_lt_iff₀ hq, ← single_index_weighted_sum i a]
      exact not_le.1 aeval_homogeneous_scaling_span_integrality_transcendence
    have h0 := congrFun hc ⟨(f, i), ⟨a, (local_smoothness i a).2 ⟨hw, hlt'⟩⟩⟩
    rw [hL, Pi.zero_apply] at h0
    exact (mem_support_iff.1 ha) h0

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2

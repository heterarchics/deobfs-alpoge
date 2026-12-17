import Proofs.roth_theorem_height_bound
import Proofs.size_tower_growth_bounds
import Proofs.polynomial_height_bounds_6
import Proofs.height_exponential_bounds
import Proofs.poly_eval_vanishing

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (mv_polynomial_coefficient_sum_abs)
open Fintype (card)

namespace iterated_map_implication

theorem pderiv_zero_outside_vars {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) {l : β} (hl : ∀ k, f k ≠ l) :
    pderiv l (rename f P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, hl k]

theorem rename_preserves_total_degree_degree_and_derivative_bounds {α β : Type} {f : α → β} (hf : Function.Injective f) (P : MvPolynomial α ℤ) :
    mv_polynomial_coefficient_sum_abs (rename f P) = mv_polynomial_coefficient_sum_abs P := by
  classical
  unfold mv_polynomial_coefficient_sum_abs
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

theorem poly_degree_monotone_algebraic_independence_bounding {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : bounded_height_number_field_conditions g P) (hg : g ≤ g') : bounded_height_number_field_conditions g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 {τ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial τ ℤ)} (h : bounded_univariate_poly_of_mv g P)
    (hg : g ≤ g') : bounded_univariate_poly_of_mv g' P :=
  ⟨h.1.trans hg, fun k => poly_degree_monotone_algebraic_independence_bounding (h.2 k) hg⟩

theorem nonvanishing_derivative_under_seminormative_condition {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_nat_degree_bound_3 : W.Monic) (h_w_nonneg : poly_eval_via_split_hom c T ϑ W = 0)
    (exists_orthogonal_nilpotent_element : bounded_height_framework_2.V.integral_over_ideal.separable_polynomial_condition c T ϑ W) : poly_eval_via_split_hom c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have implies_sum_bounds : W = 1 := h_nat_degree_bound_3.natDegree_eq_zero.1 (by omega)
    subst implies_sum_bounds
    simp [poly_eval_via_split_hom] at h_w_nonneg
  have := exists_orthogonal_nilpotent_element _ (Polynomial.degree_derivative_lt h_nat_degree_bound_3.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, h_nat_degree_bound_3.coeff_natDegree, one_mul] at this
  simp only [ring_hom_from_pq, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem cardinality_bound_jacobian_image {ι : Type} [Fintype ι] (φ : ι → MvPolynomial ι ℤ) {a D : ℕ} (hι : card ι ≤ a) (h_a_le_d : a ≤ D)
    (hD : ∀ o, (φ o).totalDegree ≤ D) : card (polynomial_height_and_tower_bounds.sigma_support_type φ) ≤ (D + 1) ^ (a + 1) := by
  classical
  rw [Fintype.card_sigma]
  calc ∑ o, card (φ o).support ≤ ∑ _o : ι, (D + 1) ^ a := Finset.sum_le_sum fun o _ => by
        rw [Fintype.card_coe]
        exact (polynomial_height_and_tower_bounds.multivariate_polynomial_support_card_bound _ (hD o)).trans (Nat.pow_le_pow_right (Nat.succ_pos D) hι)
    _ = card ι * (D + 1) ^ a := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (D + 1) * (D + 1) ^ a := Nat.mul_le_mul_right _ (by omega)
    _ = (D + 1) ^ (a + 1) := by ring

theorem ht_subst_coeff_bound {τ : Type} {X D : ℕ} (hX : 1 ≤ X) {P : MvPolynomial τ ℤ} (hP : mv_polynomial_coefficient_sum_abs P ≤ X ^ D) (m : τ →₀ ℕ) :
    diophantine_approximation_height_bounds.ht ((P.coeff m : ℤ) : ℚ) ≤ D * Real.log X := by
  have h1 : (P.coeff m).natAbs ≤ X ^ D := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hP
    · simp [notMem_support_iff.mp hm]
  have := height_exponential_and_tower_bounds.height_int_le _ (X ^ D) (Nat.one_le_pow _ _ (by omega)) h1
  rwa [Nat.cast_pow, Real.log_pow] at this

theorem iterated_inequality_size_bound (h_growth_axioms : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (a L D g : ℕ) (hD : D = size (L + threshold_power a 2))
    (hg : g = (D + 1) ^ (a + 1) * 2 ^ (a + 2)) : (tower_growth_function_number_field_approximation_and_witt_vectors a)^[729] g * (g * D + 2) ≤ size (L + 2 * threshold_power a 2) := by
  have hD0 : D ≤ 2 ^ 2 ^ (L + threshold_power a 2) := le_of_eq hD
  have hD1 : D + 1 ≤ 2 ^ 2 ^ (L + threshold_power a 2 + 1) := polynomial_height_and_tower_bounds.sum_le_tower_two_succ hD0 Nat.one_le_two_pow
  have algebra_map_prod : (D + 1) ^ (a + 1) ≤ 2 ^ 2 ^ (L + threshold_power a 2 + 1 + (a + 1)) :=
    polynomial_height_and_tower_bounds.pow_bounded_by_double_tower hD1 Nat.lt_two_pow_self.le
  have h_abs_bound_3 : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + threshold_power a 2 + a + 2) :=
    (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le).trans (polynomial_height_and_tower_bounds.f_h_monotone (by omega))
  have hg1 : g ≤ 2 ^ 2 ^ (L + threshold_power a 2 + a + 2 + 1) := by
    rw [hg]; exact polynomial_height_and_tower_bounds.kappa_multiplicative (algebra_map_prod.trans (polynomial_height_and_tower_bounds.f_h_monotone (by omega))) h_abs_bound_3
  have h_valuation_bound_5 : D ≤ 2 ^ 2 ^ (L + threshold_power a 2 + a + 2 + 1) := hD0.trans (polynomial_height_and_tower_bounds.f_h_monotone (by omega))
  have h_g_d_bound : g * D ≤ 2 ^ 2 ^ (L + threshold_power a 2 + a + 2 + 1 + 1) := polynomial_height_and_tower_bounds.kappa_multiplicative hg1 h_valuation_bound_5
  have h2 : 2 ≤ 2 ^ 2 ^ (L + threshold_power a 2 + a + 2 + 1 + 1) :=
    (polynomial_height_and_tower_bounds.n_le_opaque_fn 2).trans (polynomial_height_and_tower_bounds.f_h_monotone (by omega))
  have h_sum_le_tower_2 : g * D + 2 ≤ 2 ^ 2 ^ (L + threshold_power a 2 + a + 2 + 1 + 1 + 1) := polynomial_height_and_tower_bounds.sum_le_tower_two_succ h_g_d_bound h2
  have ha : a ≤ 2 ^ 2 ^ (L + threshold_power a 2 + a + 2 + 1) :=
    (polynomial_height_and_tower_bounds.n_le_opaque_fn a).trans (polynomial_height_and_tower_bounds.f_h_monotone (by omega))
  have h_sum_le_tower : a + g ≤ 2 ^ 2 ^ (L + threshold_power a 2 + a + 2 + 1 + 1) := polynomial_height_and_tower_bounds.sum_le_tower_two_succ ha hg1
  have tower_bound_inequality : a + g + 2 ≤ 2 ^ 2 ^ (L + threshold_power a 2 + a + 2 + 1 + 1 + 1) := polynomial_height_and_tower_bounds.sum_le_tower_two_succ h_sum_le_tower h2
  have exp_nilpotent_intertiner : (a + 11) ^ (2 * 729) ≤ 2 ^ ((a + 4) * 1458) := by
    rw [show 2 * 729 = 1458 by norm_num, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have : a < 2 ^ a := Nat.lt_two_pow_self
    have h : 2 ^ (a + 4) = 16 * 2 ^ a := by rw [pow_add]; ring
    omega
  have is_match_at : (tower_growth_function_number_field_approximation_and_witt_vectors a)^[729] g ≤ 2 ^ 2 ^ (L + threshold_power a 2 + a + 2 + 1 + 1 + 1 + (a + 4) * 1458) :=
    ((h_growth_axioms a).2.1 729 g).trans (polynomial_height_and_tower_bounds.pow_bounded_by_double_tower tower_bound_inequality exp_nilpotent_intertiner)
  have hfin := polynomial_height_and_tower_bounds.kappa_multiplicative is_match_at (h_sum_le_tower_2.trans (polynomial_height_and_tower_bounds.f_h_monotone (by omega)))
  refine hfin.trans (polynomial_height_and_tower_bounds.f_h_monotone ?_)
  have hc : threshold_power a 2 = (1000 * (a + 1)) ^ 2 := rfl
  have key : 1459 * a + 5838 ≤ threshold_power a 2 := by rw [hc]; nlinarith
  omega

end iterated_map_implication

open iterated_map_implication in
theorem iterated_map_implication_main : iterated_map_implication := by
  classical
  intro h_growth_axioms hgen hreg not_indep_x embed_extended_into_augmented F σ _ _ _ _ 𝒢 a X L s r e j ξ hR hU hξ
  have hX : 2 ≤ X := hR.2.2.1
  have hsa : 𝒢.s ≤ a := hR.1
  have h_a_le_l : a ≤ L := hR.2.1
  obtain ⟨-, h_reg_2, hsum, -⟩ := hreg F 𝒢 a X L
  let y : Fin s → 𝒢.K := 𝒢.T ∘ j
  have hind : AlgebraicIndependent ℚ y := 𝒢.basis.1.comp j j.injective
  have valuation_cond_all : ∀ b, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (y b) := fun b => (h_reg_2 hX).2 _
  have fderiv_of_smooth_map_differentiable : ∀ f : 𝒢.K, ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0 := by
    intro f d hd
    have h0 : ∀ i, d (𝒢.T i) = 0 := fun i => by simpa [y] using hd (j.symm i)
    rw [hsum d]
    simp [h0]
  choose P hPs hP0 h_divides_2 using fun l : σ ⊕ Fin r =>
    (not_indep_x F 𝒢 (Fin s) y).2 a X L (ξ l) hR hind valuation_cond_all (hU.2 l).1 (fderiv_of_smooth_map_differentiable (ξ l))
  let v : σ ⊕ Fin r → Option (Fin s) → σ ⊕ Fin r := fun l o => o.elim l fun b => Sum.inl (e b)
  have h_compose_elim : ∀ l, ξ ∘ v l = fun o : Option (Fin s) => o.elim (ξ l) y := by
    intro l; funext o
    rcases o with _ | b
    · rfl
    · exact congrFun hξ b
  let e' : Fin s ↪ σ ⊕ Fin r := ⟨fun b => Sum.inl (e b), fun b b' h => e.injective (Sum.inl_injective h)⟩
  have hxe : ξ ∘ e' = 𝒢.T ∘ j := funext fun b => congrFun hξ b
  let T : Finset (σ ⊕ Fin r) := Finset.univ.map e'
  have v_injective : ∀ l, l ∉ T → Function.Injective (v l) := by
    intro l hl o o' h
    have hl' : ∀ b, Sum.inl (e b) ≠ l := fun b hb => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, hb⟩)
    rcases o with _ | b <;> rcases o' with _ | b'
    · rfl
    · exact (hl' b' h.symm).elim
    · exact (hl' b h).elim
    · exact congrArg some (e.injective (Sum.inl_injective h))
  let φ : σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ := fun l => if l ∈ T then 0 else rename (v l) (P l)
  have hφ : ∀ l, l ∉ T → φ l = rename (v l) (P l) := fun l hl => if_neg hl
  have hcast : ∀ (Q : MvPolynomial (σ ⊕ Fin r) ℤ), aeval ξ (map (Int.castRingHom ℚ) Q) = aeval ξ Q := by
    intro Q; rw [← algebraMap_int_eq, aeval_map_algebraMap]
  have h_z_nonzero : ∀ l, l ∉ T → aeval ξ (φ l) = 0 := fun l hl => by
    rw [hφ l hl, aeval_rename, h_compose_elim l]; exact hP0 l
  have pderiv_nonzero : ∀ l, l ∉ T → aeval ξ (pderiv l (φ l)) ≠ 0 := by
    intro l hl h0
    have key : pderiv l (rename (v l) (P l)) = rename (v l) (pderiv none (P l)) := pderiv_rename (v_injective l hl) none (P l)
    rw [hφ l hl, key, aeval_rename, h_compose_elim l] at h0
    apply h_divides_2 l
    have hmem : ∀ o : Option (Fin s), o.elim (ξ l) y ∈ 𝒢.z.A := by
      rintro (_ | b)
      · exact (hU.2 l).1.1
      · exact 𝒢.mem _
    have := (val_phi_aeval 𝒢.z (fun o : Option (Fin s) => o.elim (ξ l) y) hmem (pderiv none (P l))).2
    rw [h0, val_zero_eq_zero_cost_monotonicity_and_valuation_properties] at this
    exact this.symm
  have h_pderiv_zero_2 : ∀ i, i ∉ T → ∀ l, l ≠ i → l ∉ T → pderiv l (φ i) = 0 := by
    intro i hi l hli hl
    rw [hφ i hi]
    refine pderiv_zero_outside_vars _ _ fun o => ?_
    rcases o with _ | b
    · exact Ne.symm hli
    · exact fun h => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, h⟩)
  have jacobian_nondegenerate : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => map (Int.castRingHom ℚ) (φ i)) ξ := by
    refine ⟨fun i hi => ?_, fun w hw hrel => ?_⟩
    · dsimp only
      rw [hcast]; exact h_z_nonzero i hi
    · funext l
      by_cases hl : l ∈ T
      · exact hw l hl
      · have h := hrel l hl
        dsimp only at h
        rw [Finset.sum_eq_single l] at h
        · rw [pderiv_map, hcast] at h
          exact (mul_eq_zero.1 h).resolve_right (pderiv_nonzero l hl)
        · intro l' _ hl'
          by_cases h_l_in_t : l' ∈ T
          · rw [hw l' h_l_in_t, zero_mul]
          · rw [pderiv_map, hcast, h_pderiv_zero_2 l hl l' hl' h_l_in_t, map_zero, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ l) h'
  obtain ⟨D, hD⟩ : ∃ D, D = size (L + threshold_power a 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (D + 1) ^ (a + 1) * 2 ^ (a + 2) := ⟨_, rfl⟩
  have hι : card (σ ⊕ Fin r) ≤ a := hU.1
  have h_a_le_d : a ≤ D := h_a_le_l.trans ((L_le_size_L L).trans (by rw [hD]; exact size_monotone_inductive_step_arithmetic (by omega)))
  have total_coeff_degree : ∀ o, (φ o).totalDegree ≤ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho]
    · rw [hφ o ho]; exact (totalDegree_rename_le _ _).trans ((hPs o).1.trans hD.symm.le)
  have hnorm : ∀ o, mv_polynomial_coefficient_sum_abs (φ o) ≤ X ^ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho, mv_polynomial_coefficient_sum_abs]
    · rw [hφ o ho, rename_preserves_total_degree_degree_and_derivative_bounds (v_injective o ho), hD]; exact (hPs o).2
  have hcard : card (polynomial_height_and_tower_bounds.sigma_support_type φ) ≤ g :=
    (cardinality_bound_jacobian_image φ hι h_a_le_d total_coeff_degree).trans (by rw [hg]; exact Nat.le_mul_of_pos_right _ (by positivity))
  have h_card_bound_9 : card (σ ⊕ Fin r) ≤ 2 ^ (a + 2) :=
    hι.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ o, bounded_height_number_field_conditions g (polynomial_height_and_tower_bounds.build_monic_poly φ o) := fun o =>
    poly_degree_monotone_algebraic_independence_bounding (polynomial_height_and_tower_bounds.decompose_encodable φ a D h_card_bound_9 o (total_coeff_degree o))
      (by rw [hg]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
  have h_jacobian : jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e')
      (fun i => subst (fun k => (polynomial_height_and_tower_bounds.fst_divisor_height φ k : ℚ)) (polynomial_height_and_tower_bounds.build_monic_poly φ i)) ξ := by
    simp only [polynomial_height_and_tower_bounds.subst_lifted_eq_map]; exact jacobian_nondegenerate
  have alg_indep_xi_comp_e : AlgebraicIndependent ℚ (ξ ∘ e') := by rw [hxe]; exact hind
  obtain ⟨γ', hγ', c', pair_element, θ, W, B, A, h_bound_126, hθ, h_bound_108, h_extra_bound_3, prod_in_weight_submodule, h_nat_degree_bound_3, hlast⟩ :=
    hgen a g s ℚ 𝒢.K (polynomial_height_and_tower_bounds.sigma_support_type φ) (σ ⊕ Fin r) (fun k => (polynomial_height_and_tower_bounds.fst_divisor_height φ k : ℚ)) e'
      (fun l => polynomial_height_and_tower_bounds.build_monic_poly φ l) ξ hι hcard homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_jacobian alg_indep_xi_comp_e
  obtain ⟨h_w_nonneg, exists_orthogonal_nilpotent_element, hB0, hAx⟩ := hlast
  generalize hG : (tower_growth_function_number_field_approximation_and_witt_vectors a)^[729] g = G at h_bound_126 hθ h_bound_108 h_extra_bound_3 prod_in_weight_submodule
  have size_bound_3 := iterated_inequality_size_bound h_growth_axioms a L D g hD hg
  rw [hG] at size_bound_3
  have hN : G ≤ size (L + 2 * threshold_power a 2) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) size_bound_3
  have h_poly_eval_zero_2 : poly_eval_via_split_hom (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (ring_hom_from_pq (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W = 0 := by
    rw [← hxe]; exact h_w_nonneg
  have sep_poly_cond : bounded_height_framework_2.V.integral_over_ideal.separable_polynomial_condition (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (ring_hom_from_pq (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W := by
    rw [← hxe]; exact exists_orthogonal_nilpotent_element
  have poly_eval_nonzero_2 : poly_eval_via_split_hom (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (ring_hom_from_pq (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B ≠ 0 := by
    rw [← hxe]; exact hB0
  have h_poly_eval_split : ∀ l, poly_eval_via_split_hom (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (ring_hom_from_pq (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B * ξ l =
      poly_eval_via_split_hom (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (ring_hom_from_pq (algebraMap ℚ 𝒢.K ∘ c') ξ θ) (A l) := by
    rw [← hxe]; exact hAx
  have h_log_x_ge_one : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have h_log_nonneg_19 : 0 ≤ Real.log X := by linarith
  have height_sum_bound_5 : ∑ k, diophantine_approximation_height_bounds.ht ((polynomial_height_and_tower_bounds.fst_divisor_height φ k : ℤ) : ℚ) ≤ g * D * Real.log X := by
    calc ∑ k, diophantine_approximation_height_bounds.ht ((polynomial_height_and_tower_bounds.fst_divisor_height φ k : ℤ) : ℚ) ≤ ∑ _k : polynomial_height_and_tower_bounds.sigma_support_type φ, (D : ℝ) * Real.log X :=
          Finset.sum_le_sum fun k _ => ht_subst_coeff_bound (by omega) (hnorm k.1) k.2
      _ = card (polynomial_height_and_tower_bounds.sigma_support_type φ) * ((D : ℝ) * Real.log X) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((D : ℝ) * Real.log X) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (Nat.cast_nonneg _) h_log_nonneg_19)
      _ = g * D * Real.log X := by ring
  have h1 : 1 + ∑ k, diophantine_approximation_height_bounds.ht ((polynomial_height_and_tower_bounds.fst_divisor_height φ k : ℤ) : ℚ) ≤ ((g * D + 2 : ℕ) : ℝ) * Real.log X := by
    have e1 : ((g * D + 2 : ℕ) : ℝ) * Real.log X = g * D * Real.log X + 2 * Real.log X := by push_cast; ring
    rw [e1]; linarith
  have h2 : (G : ℝ) * (((g * D + 2 : ℕ) : ℝ) * Real.log X) ≤ (size (L + 2 * threshold_power a 2) : ℝ) * Real.log X := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast size_bound_3) h_log_nonneg_19
  have h_approx_bound_13 : ∀ k, diophantine_approximation_height_bounds.ht (c' k) ≤ (size (L + 2 * threshold_power a 2) : ℝ) * Real.log X := fun k =>
    (h_bound_126.2.2 k).trans (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2)
  have h_valuation_conditions_2 : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 3 * threshold_power a 2) (ring_hom_from_pq (algebraMap ℚ 𝒢.K ∘ c') ξ θ) := by
    have h := embed_extended_into_augmented F γ' (σ ⊕ Fin r) 𝒢 a X (L + 2 * threshold_power a 2) c' ξ θ hsa (by omega) hX (by omega)
      (h_bound_126.2.1.trans hN) h_approx_bound_13 (fun l => 𝒢.germ_monotone_in_L (by omega) le_rfl (by omega) (hU.2 l).1) (poly_degree_monotone_algebraic_independence_bounding hθ hN)
    rwa [show L + 2 * threshold_power a 2 + threshold_power a 2 = L + 3 * threshold_power a 2 by ring] at h
  have xi_ne_zero : ∀ l, ξ l ≠ 0 := fun l h => (hU.2 l).2 (by rw [h]; exact val_zero_eq_zero_cost_monotonicity_and_valuation_properties 𝒢.z)
  have hypothesis_name : ∀ l, structure_submodule_embedding_data.coeff_in_W_of_sum_mem (⟨W, B, A, h_nat_degree_bound_3⟩ : structure_submodule_embedding_data γ' s (σ ⊕ Fin r)) (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (ring_hom_from_pq (algebraMap ℚ 𝒢.K ∘ c') ξ θ) l = ξ l := fun l => by
    show poly_eval_via_split_hom _ _ _ (A l) / poly_eval_via_split_hom _ _ _ B = ξ l
    rw [← h_poly_eval_split l, mul_div_cancel_left₀ _ poly_eval_nonzero_2]
  refine ⟨γ', hγ', ⟨W, B, A, h_nat_degree_bound_3⟩, c', ring_hom_from_pq (algebraMap ℚ 𝒢.K ∘ c') ξ θ,
    ⟨h_bound_126.2.1.trans hN, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 h_bound_108 hN, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 h_extra_bound_3 hN, fun l => poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (prod_in_weight_submodule l) hN,
      fun _ => ⟨by simp, by simp⟩⟩, h_approx_bound_13, h_valuation_conditions_2,
    ⟨hind, sep_poly_cond, ⟨h_poly_eval_zero_2, nonvanishing_derivative_under_seminormative_condition _ _ _ h_nat_degree_bound_3 h_poly_eval_zero_2 sep_poly_cond, fun l => by rw [hypothesis_name l]; exact xi_ne_zero l⟩,
      funext hypothesis_name⟩, fun ρ hρ => polynomial_eval_vanishing_transfer.main_vanishing_result_polynomial_eval_vanishing_transfer _ ρ c' e ξ _ alg_indep_xi_comp_e exists_orthogonal_nilpotent_element h_w_nonneg hB0 hAx hρ⟩

end bounded_height_framework_2.V.height_bound_roth_theorem

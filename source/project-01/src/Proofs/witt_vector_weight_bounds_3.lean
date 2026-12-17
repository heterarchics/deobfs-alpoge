import Proofs.witt_vector_coefficient

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V

private theorem finsupp_weight_mono {ι : Type} {w w' : ι → ℕ} (h : ∀ v, w v ≤ w' v) (f : ι →₀ ℕ) :
    Finsupp.weight w f ≤ Finsupp.weight w' f := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

private theorem finsupp_weight_add_mul {ι : Type} (w w' : ι → ℕ) (c : ℕ) (f : ι →₀ ℕ) :
    Finsupp.weight (fun v => w v + c * w' v) f = Finsupp.weight w f + c * Finsupp.weight w' f := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

private theorem sum_coeff_weight_identity {p m N : ℕ} (c : Fin N × Fin N → ℕ)
    (I : spanning_communicator_condition fun _ : Fin N × Fin N => m + 1) :
    ∑ q, c q * iterated_power_tower_bounded_height_finiteness p I q = Finsupp.weight (fun v => c v.1.1 * p ^ v.1.2) I := by
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private theorem witt_vector_pow_coeff_zero_witt_filtration_predicates {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (v : WittVector p S) (n : ℕ) : (v ^ n).coeff 0 = v.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private theorem set_monotone_in_radius_gauss_norm_submodule {p : ℕ} {K : Type} [Field K] {n : ℕ} {η S : Type}
    [CommRing S] [Algebra K S] (x : η → WittVector p S) {c d : ℝ} (h : c ≤ d) :
    abelian_variety_data.witt_filter_submodule p K n x c ≤ abelian_variety_data.witt_filter_submodule p K n x d := by
  unfold abelian_variety_data.witt_filter_submodule weight_le_submodule_graded_ideal_witt_constructions_2
  refine Submodule.map_mono fun P hP => ?_
  rw [mem_restrictSupport_iff] at hP ⊢
  exact fun a ha => le_trans (hP ha) h

theorem implies_combinatorial_to_ev_witt_vector_valuation_filtration_3_3 : implies_combinatorial_to_ev_witt_vector_valuation_filtration_3_2 := by
  intro h_bound_14 hSM p _ m N j T y G s K S _ _ _ _ a b v σ I ratio_le_sum_cross hab ideal_restriction_norm_bound hσ hI2 height_bound_bilinear hcol h_ih_result_6 h_sum_log_bound_2
  by_cases hbelow : ∃ q ∈ I.support, q.1.1.2 < q.1.1.1
  · obtain ⟨q, hq, hlt⟩ := hbelow
    have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    have hu : IsUnit (v ^ σ q.1.1.2) := (WittVector.isUnit_of_coeff_zero_ne_zero v ratio_le_sum_cross).pow _
    have ha : a q.1.1 = 0 := by
      have h := hab q.1.1
      rw [ideal_restriction_norm_bound q.1.1 hlt] at h
      exact hu.mul_left_eq_zero.1 h
    have aeval_homogeneous_scaling_independence_valuation : ev K _ a (monomial I (1 : K)) = 0 := by
      simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_eq_zero hq ?_
      rw [ha, WittVector.zero_coeff]
      exact zero_pow (Finsupp.mem_support_iff.1 hq)
    rw [aeval_homogeneous_scaling_independence_valuation, mul_zero]
    exact Submodule.zero_mem _
  push Not at hbelow
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  set e := (T - 2 * y - 1) * p ^ m with he
  have hdiag := h_bound_14 p m N j T y I hbelow hI2 height_bound_bilinear hcol h_ih_result_6
  let dg : Fin N → tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 := fun i => ⟨((i, i), 0), Nat.succ_pos m⟩
  have main_theorem_assembly_3 : Function.Injective dg := fun i i' h => by
    simpa [dg] using congrArg (fun w : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => w.1.1.1) h
  let D : spanning_communicator_condition fun _ : Fin N × Fin N => m + 1 := ∑ i : Fin N with j ≤ i.val, Finsupp.single (dg i) e
  have h_mem_ideal_3 : D ≤ I := by
    refine Finsupp.le_def.2 fun q => ?_
    simp only [D, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    by_cases h : ∃ i, j ≤ i.val ∧ dg i = q
    · obtain ⟨i, hi, rfl⟩ := h
      rw [Finset.sum_eq_single i]
      · simpa using hdiag i hi
      · intro i' _ kernel_nonzero
        exact ite_eq_right_iff.2 fun h' => absurd (main_theorem_assembly_3 h') kernel_nonzero
      · intro h'
        simp [hi] at h'
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro i hi
        exact ite_eq_right_iff.2 fun h' => absurd ⟨i, (Finset.mem_filter.1 hi).2, h'⟩ h
  set J := I - D with def_j_eq
  have hIJ : I = D + J := (add_tsub_cancel_of_le h_mem_ideal_3).symm
  have hw : ∀ w : (tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1) → ℕ,
      Finsupp.weight w I = Finsupp.weight w D + Finsupp.weight w J := fun w => by
    conv_lhs => rw [hIJ]
    exact map_add _ _ _
  have h_witness_81 : ∀ w : (tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1) → ℕ,
      Finsupp.weight w D = ∑ i : Fin N with j ≤ i.val, e * w (dg i) := fun w => by
    simp only [D, map_sum, Finsupp.weight_single, smul_eq_mul]
  have h_sum_eq_15 : ∑ k, σ k * ∑ i, iterated_power_tower_bounded_height_finiteness p I (i, k) =
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2) I := by
    rw [← sum_coeff_weight_identity (fun q => σ q.2) I, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.mul_sum]
  have h_finsupp_weight : Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2) D
      = e * ∑ i : Fin N with j ≤ i.val, σ i := by
    rw [h_witness_81, Finset.mul_sum]
    simp [dg]
  have h_span_annihilated : Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => p ^ v.1.2) I ≤
      N * T * p ^ m := by
    have h := sum_coeff_weight_identity (p := p) (fun _ => 1) I
    simp only [one_mul] at h
    rw [← h, Fintype.sum_prod_type]
    calc ∑ i, ∑ k, iterated_power_tower_bounded_height_finiteness p I (i, k) ≤ ∑ _i : Fin N, T * p ^ m := Finset.sum_le_sum fun i _ => height_bound_bilinear i
      _ = N * T * p ^ m := by simp [mul_assoc]
  have f1 : Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 =>
        σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2) J +
        s * Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => q.1.2 * p ^ q.1.2) J := by
    rw [← finsupp_weight_add_mul]
    refine finsupp_weight_mono (fun q => ?_) J
    have h := Nat.mul_le_mul_right (q.1.2 * p ^ q.1.2) (hσ q.1.1.2)
    calc σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2
        = σ q.1.1.2 * p ^ q.1.2 + σ q.1.1.2 * (q.1.2 * p ^ q.1.2) := by ring
      _ ≤ _ := Nat.add_le_add_left h _
  have f2 : s * Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => q.1.2 * p ^ q.1.2) J ≤
      s * p ^ m := by
    refine Nat.mul_le_mul_left _ ?_
    have := hw (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => q.1.2 * p ^ q.1.2)
    omega
  have pair_three_eq_not := hw (fun v : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2)
  have pair_four_eq_and := hw (fun v : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => p ^ v.1.2)
  rw [h_sum_eq_15] at h_sum_log_bound_2
  set E := G * p ^ m - e * ∑ i : Fin N with j ≤ i.val, σ i with hE
  have hGE : G * p ^ m = E + e * ∑ i : Fin N with j ≤ i.val, σ i := by omega
  have scaled_lambda_bound_2 : Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 =>
      σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤ E := by omega
  have h_prod_bound := hSM p m N K S a b v σ J E ratio_le_sum_cross hab scaled_lambda_bound_2
  have total_coeff_degree : ((E + Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => p ^ q.1.2) J : ℕ)
      / p ^ m : ℝ) ≤ (G + N * T : ℕ) := by
    rw [div_le_iff₀ (pow_pos (Nat.cast_pos.2 hpos) m)]
    have h : E + Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => p ^ q.1.2) J ≤
        (G + N * T) * p ^ m := by
      rw [add_mul]
      omega
    exact_mod_cast h
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ q, (a q).coeff 0 * v.coeff 0 ^ σ q.2 = (b q).coeff 0 := fun q => by
    rw [← hab q, WittVector.mul_coeff_zero, witt_vector_pow_coeff_zero_witt_filtration_predicates]
  have h_nat_degree_bound_3 : monomial I (1 : K) = monomial D 1 * monomial J 1 := by
    rw [monomial_mul_monomial, one_mul, ← hIJ]
  have h_main_claim_3 :
      ev K _ a (monomial D (1 : K)) = ∏ i : Fin N with j ≤ i.val, (a (i, i)).coeff 0 ^ e := by
    simp only [D, monomial_sum_one, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← X_pow_eq_monomial, map_pow]
    congr 1
    exact aeval_X _ _
  have H_product_rule : (∏ i : Fin N with j ≤ i.val, (b (i, i)).coeff 0) ^ e =
      (∏ i : Fin N with j ≤ i.val, (a (i, i)).coeff 0 ^ e) *
        v.coeff 0 ^ (e * ∑ i : Fin N with j ≤ i.val, σ i) := by
    rw [← Finset.prod_pow, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← house_zero_eq_zero_house_function_and_theta_polynomials (i, i)]
    ring
  have v_le_bound_expr : v.coeff 0 ^ (G * p ^ m) * ev K _ a (monomial I (1 : K)) =
      (∏ i : Fin N with j ≤ i.val, (b (i, i)).coeff 0) ^ e *
        (v.coeff 0 ^ E * ev K _ a (monomial J (1 : K))) := by
    rw [h_nat_degree_bound_3, map_mul, h_main_claim_3, H_product_rule, hGE]
    ring
  rw [v_le_bound_expr]
  exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (set_monotone_in_radius_gauss_norm_submodule _ total_coeff_degree h_prod_bound)

end bounded_height_framework_2.witt_vector_valuation_filtration

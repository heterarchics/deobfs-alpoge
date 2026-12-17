module
public import Proofs.weight_submodule_inclusions

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem bound_graded_ideal_witt_constructions (l : Fin 7) : special_index_seq (m + 1) l ≤ m + 1 := by unfold special_index_seq; split_ifs <;> omega

theorem degree_function_positivity (l : Fin 7) : 0 < special_index_seq (m + 1) l := by unfold special_index_seq; split_ifs <;> omega

def complex_multiplication_real_imaginary_parts (m : ℕ) (l : Fin 7) : tree_node_tree_pullback_submodule (special_index_seq (m + 1)) := ⟨(l, 0), degree_function_positivity l⟩

omit [Fact p.Prime] in
theorem witt_coeff_zero_evaluation (l : Fin 7) : (teichm_ller_lift p (special_index_seq (m + 1)) K l).coeff 0 = X (complex_multiplication_real_imaginary_parts m l) := by
  simp [teichm_ller_lift, complex_multiplication_real_imaginary_parts, degree_function_positivity l]

omit [Fact p.Prime] in
theorem frobenius_image_of_variable_weight_submodule_polynomial_decomposition (i : Fin 2) : pair_shift p K m (conjugate_tau p _ K (X i)) = X (complex_multiplication_real_imaginary_parts m (i.castLE (by norm_num))) ^ p ^ m := by
  have hb : conjugate_tau p (const_fin_fun 2 (m + 1)) K (X i) = X ⟨(i, 0), Nat.succ_pos m⟩ ^ p ^ m := by
    simp [conjugate_tau, teichm_ller_lift]
  rw [hb, map_pow]
  congr 1
  rw [pair_shift, ev]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  fin_cases i <;> exact witt_coeff_zero_evaluation _

theorem evaluation_additive_on_variable (z : Fin 7 → ℤ) (l : Fin 7) :
    transpose_2 _ K (int_to_witt_vector p K z) (X (complex_multiplication_real_imaginary_parts m l)) = (z l : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) + X (complex_multiplication_real_imaginary_parts m l) := by
  rw [transpose_2, ev]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  show ((triplet_structure.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) (int_to_witt_vector p K z) + teichm_ller_lift p (special_index_seq (m + 1)) K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, witt_coeff_zero_evaluation]
  congr 1
  show C (WittVector.constantCoeff (z l : WittVector p K)) = _
  rw [map_intCast, map_intCast]

theorem evaluation_additive_on_variable_power [CharP K p] (z : Fin 7 → ℤ) (l : Fin 7) :
    transpose_2 _ K (int_to_witt_vector p K z) (X (complex_multiplication_real_imaginary_parts m l) ^ p ^ m) = (z l : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) + X (complex_multiplication_real_imaginary_parts m l) ^ p ^ m := by
  rw [map_pow, evaluation_additive_on_variable, add_pow_char_pow]
  congr 1
  have h := congrArg (ZMod.castHom (dvd_refl p) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))))
    (ZMod.pow_card_pow (p := p) (n := m) (z l : ZMod p))
  simpa only [map_pow, map_intCast] using h

private theorem power_of_variable_in_ideal {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule dep) (k : ℕ) :
    (X v ^ k : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_eq_submodule p dep K ω (k * (ω v.1.1 * dvd_map p v)) := by
  rw [X_pow_eq_monomial, mem_gr_bner_basis_criterion]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [degree_2, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem valuation_set_downward_closed {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ θ : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (h : Q ∈ weight_eq_submodule p dep K ω γ) (ht : θ < γ) : Q ∈ weight_gt_submodule p dep K ω θ :=
  mem_open_superlevel_iff.2 fun a ha => by rw [mem_gr_bner_basis_criterion.1 h a ha]; exact ht

private theorem valuation_set_upward_closed {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ δ : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (h : Q ∈ weight_eq_submodule p dep K ω γ) (hγ : γ ≤ δ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω δ :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_gr_bner_basis_criterion.1 h a ha).le.trans hγ

private theorem aeval_preserves_valuation_bound_weight_submodule_polynomial_decomposition {σ ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} (g : σ → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (w : σ → ℝ)
    (hg : ∀ s, g s ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (w s)) {P : MvPolynomial σ K} {γ : ℝ}
    (hP : ∀ a ∈ P.support, (a.sum fun s c => (c : ℝ) * w s) ≤ γ) : aeval g P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  classical
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ (mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 ?_ b hb).trans (hP a ha))
  simp only [Finsupp.prod, Finsupp.sum]
  induction a.support using Finset.induction_on with
  | empty => simpa using mem_set_mul_pow_grade (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0
  | insert s t hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact mem_set_mul_add_grade (mem_set_mul_pow_grade (hg s) _) ih

private theorem variable_power_in_valuation_arbitrary_weight (ω : Fin 7 → ℝ) {l : Fin 7} (hl : l ≠ 6) :
    (X (complex_multiplication_real_imaginary_parts m l) ^ p ^ m : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) ∈ weight_eq_submodule p _ K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := power_of_variable_in_ideal (p := p) (K := K) ω (complex_multiplication_real_imaginary_parts m l) (p ^ m)
  have key : ((p ^ m : ℕ) : ℝ) * (ω (complex_multiplication_real_imaginary_parts m l).1.1 * dvd_map p (complex_multiplication_real_imaginary_parts m l)) = ω l := by
    simp only [complex_multiplication_real_imaginary_parts, dvd_map, special_index_seq, hl, ↓reduceIte, zero_add, Nat.cast_pow]
    field_simp
    ring
  rwa [key] at h

theorem variable_power_in_unit_valuation {l : Fin 7} (hl : l ≠ 6) : (X (complex_multiplication_real_imaginary_parts m l) ^ p ^ m : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) ∈ weight_eq_submodule p _ K 1 1 :=
  variable_power_in_valuation_arbitrary_weight 1 hl

theorem homogeneous_frobenius_valuation_bound {f : MvPolynomial (Fin 2) K} {δ : ℕ} (hf : f.IsHomogeneous δ) {ω : Fin 7 → ℝ} {τ : ℝ}
    (h0 : ω 0 ≤ τ) (h1 : ω 1 ≤ τ) : pair_shift p K m (conjugate_tau p _ K f) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (τ * δ) := by
  have e := congrArg (· f) (aeval_unique ((pair_shift p K m).comp (conjugate_tau p (const_fin_fun 2 (m + 1)) K)))
  simp only [AlgHom.comp_apply] at e
  rw [e]
  refine aeval_preserves_valuation_bound_weight_submodule_polynomial_decomposition _ (fun _ => τ) (fun i => ?_) fun a ha => ?_
  · show pair_shift p K m (conjugate_tau p _ K (X i)) ∈ _
    rw [frobenius_image_of_variable_weight_submodule_polynomial_decomposition]
    have hl : i.castLE (by norm_num : 2 ≤ 7) ≠ 6 := by fin_cases i <;> decide
    refine valuation_set_upward_closed (variable_power_in_valuation_arbitrary_weight ω hl) ?_
    fin_cases i
    · exact h0
    · exact h1
  · have hd := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hd
    rw [← hd, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem eval_preserves_membership_gamma {γ : ℝ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))} (h : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) : pair_shift p K m P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ := by
  rw [pair_shift, ev]
  refine aeval_preserves_valuation_bound_weight_submodule_polynomial_decomposition _ (fun v => dvd_map p v) (fun v => ?_) fun a ha => ?_
  · obtain ⟨⟨i, j⟩, hj⟩ := v
    have hd : special_index_seq (m + 1) (i.castLE (by norm_num : 2 ≤ 7)) = m + 1 := by fin_cases i <;> rfl
    have hj' : j < special_index_seq (m + 1) (i.castLE (by norm_num : 2 ≤ 7)) := by rw [hd]; exact hj
    have hu : ![teichm_ller_lift p (special_index_seq (m + 1)) K 0, teichm_ller_lift p (special_index_seq (m + 1)) K 1] i =
        teichm_ller_lift p (special_index_seq (m + 1)) K (i.castLE (by norm_num)) := by fin_cases i <;> rfl
    have h := power_of_variable_in_ideal (p := p) (K := K) (1 : Fin 7 → ℝ) ⟨(i.castLE (by norm_num : 2 ≤ 7), j), hj'⟩ 1
    rw [pow_one, Nat.cast_one, Pi.one_apply, one_mul, one_mul] at h
    refine valuation_set_upward_closed (γ := dvd_map p (⟨(i.castLE (by norm_num : 2 ≤ 7), j), hj'⟩ : tree_node_tree_pullback_submodule (special_index_seq (m + 1)))) ?_ (le_of_eq ?_)
    · show (![teichm_ller_lift p (special_index_seq (m + 1)) K 0, teichm_ller_lift p (special_index_seq (m + 1)) K 1] i).coeff j ∈ _
      rw [hu]
      simpa only [teichm_ller_lift, WittVector.coeff_mk, hj', ↓reduceDIte] using h
    · simp only [dvd_map, hd, const_fin_fun]
  · simpa [degree_2, Finsupp.weight_apply] using mem_closed_sublevel_iff.1 h a ha

theorem monomial_in_weighted_set_weight_submodule_polynomial_decomposition {ω : Fin 7 → ℝ} (h : ω 6 = 1) : (X (complex_multiplication_real_imaginary_parts m 6) : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) ∈ weight_eq_submodule p _ K ω 1 := by
  have hx := power_of_variable_in_ideal (p := p) (K := K) ω (complex_multiplication_real_imaginary_parts m 6) 1
  have key : ((1 : ℕ) : ℝ) * (ω (complex_multiplication_real_imaginary_parts m 6).1.1 * dvd_map p (complex_multiplication_real_imaginary_parts m 6)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    simp only [complex_multiplication_real_imaginary_parts, dvd_map, special_index_seq, ↓reduceIte, h, zero_add, pow_one, Nat.cast_one, one_mul]
    exact div_self hp
  rwa [key, pow_one] at hx

variable (p K m) in
def t_pow_r_eq (v : Fin 3) : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1)) := pair_shift p K m (conjugate_tau p _ K (![X 0, X 1, X 0 + X 1] v)) - X (complex_multiplication_real_imaginary_parts m 6)

theorem difference_in_unit_ball (v : Fin 3) : t_pow_r_eq p K m v ∈ weight_eq_submodule p _ K 1 1 := by
  have reduction_coordinate_height_dichotomy : (X (complex_multiplication_real_imaginary_parts m 6) : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) ∈ weight_eq_submodule p _ K 1 1 := monomial_in_weighted_set_weight_submodule_polynomial_decomposition rfl
  have hx : ∀ i : Fin 2, pair_shift p K m (conjugate_tau p _ K (X i)) ∈ weight_eq_submodule p _ K 1 1 := fun i => by
    rw [frobenius_image_of_variable_weight_submodule_polynomial_decomposition]
    exact variable_power_in_unit_valuation (by fin_cases i <;> decide)
  fin_cases v
  · exact Submodule.sub_mem _ (hx 0) reduction_coordinate_height_dichotomy
  · exact Submodule.sub_mem _ (hx 1) reduction_coordinate_height_dichotomy
  · refine Submodule.sub_mem _ ?_ reduction_coordinate_height_dichotomy
    show pair_shift p K m (conjugate_tau p _ K (X 0 + X 1)) ∈ _
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hx 0) (hx 1)

theorem frobenius_fixes_difference [CharP K p] (v : Fin 3) (z : Fin 2 → ℤ) :
    transpose_2 _ K (int_to_witt_vector p K (element_construction_module_map_teichmuller v z)) (t_pow_r_eq p K m v) = t_pow_r_eq p K m v := by
  have hx : ∀ i : Fin 2, transpose_2 _ K (int_to_witt_vector p K (element_construction_module_map_teichmuller v z)) (pair_shift p K m (conjugate_tau p _ K (X i))) =
      ((z i : ℤ) : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) + pair_shift p K m (conjugate_tau p _ K (X i)) := fun i => by
    rw [frobenius_image_of_variable_weight_submodule_polynomial_decomposition, evaluation_additive_on_variable_power]
    congr 2
    fin_cases i <;> fin_cases v <;> rfl
  have reduction_coordinate_height_dichotomy : transpose_2 _ K (int_to_witt_vector p K (element_construction_module_map_teichmuller v z)) (X (complex_multiplication_real_imaginary_parts m 6)) =
      ((![z 0, z 1, z 0 + z 1] v : ℤ) : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) + X (complex_multiplication_real_imaginary_parts m 6) := evaluation_additive_on_variable _ 6
  unfold t_pow_r_eq
  rw [map_sub, reduction_coordinate_height_dichotomy]
  fin_cases v <;> simp at hx ⊢
  all_goals simp [hx]
  all_goals ring

theorem power_in_theta_set [CharP K p] (v : Fin 3) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    t_pow_r_eq p K m v ^ i ∈ submodule_inf_two_index p K m v θ := by
  have h1 : (coefficients_small_mod_p (Finset.univ : Finset (Fin 7)) : Fin 7 → ℝ) = 1 := funext fun l => by simp [coefficients_small_mod_p]
  rw [submodule_inf_two_index]
  refine (Submodule.mem_iInf _).2 fun z => ?_
  show transpose_2 _ K (int_to_witt_vector p K (element_construction_module_map_teichmuller v z)) (t_pow_r_eq p K m v ^ i) ∈ weight_gt_submodule p _ K (coefficients_small_mod_p Finset.univ) θ
  rw [map_pow, frobenius_fixes_difference, h1]
  exact valuation_set_downward_closed (by simpa using mem_set5_mul_pow_grade (difference_in_unit_ball (p := p) (K := K) (m := m) v) i) hi

theorem theta_set_closed_under_multiplication {v : Fin 3} {θ : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))} (h : Q ∈ submodule_inf_two_index p K m v θ)
    (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) : Q * R ∈ submodule_inf_two_index p K m v θ := by
  rw [submodule_inf_two_index] at h ⊢
  exact (Submodule.mem_iInf _).2 fun z =>
    weighted_ideal_mul_right (weight_nonneg_graded_ideal_witt_constructions _) ((Submodule.mem_iInf _).1 h z) R

theorem product_decomposition_bound_weight_submodule_polynomial_decomposition [CharP K p] (v : Fin 3) {G : ℕ} {θ g σ N : ℝ} (hg : g + θ < G) (hN : G + σ ≤ N)
    {W : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))} (hW : W ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p _ K 1 σ) :
    pair_shift p K m (conjugate_tau p _ K (![X 0, X 1, X 0 + X 1] v)) ^ G * W ∈
      (submodule_inf_two_index p K m v θ ⊓ forall_D_t_T_o_m_x_R p _ K N) ⊔ (weight_gt_submodule p _ K (coefficients_small_mod_p {6}) g ⊓ forall_D_t_T_o_m_x_R p _ K N) := by
  have hL : pair_shift p K m (conjugate_tau p _ K (![X 0, X 1, X 0 + X 1] v)) = t_pow_r_eq p K m v + X (complex_multiplication_real_imaginary_parts m 6) := by
    rw [t_pow_r_eq, sub_add_cancel]
  have reduction_coordinate_height_dichotomy : (X (complex_multiplication_real_imaginary_parts m 6) : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) ∈ weight_eq_submodule p _ K 1 1 := monomial_in_weighted_set_weight_submodule_polynomial_decomposition rfl
  have a6_ne_zero : (X (complex_multiplication_real_imaginary_parts m 6) : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) ∈ weight_eq_submodule p _ K (coefficients_small_mod_p {6}) 1 := monomial_in_weighted_set_weight_submodule_polynomial_decomposition (by simp [coefficients_small_mod_p])
  rw [hL, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have h_nth_injective : i ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show t_pow_r_eq p K m v ^ i * X (complex_multiplication_real_imaginary_parts m 6) ^ (G - i) * (G.choose i : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) * W =
    G.choose i • (t_pow_r_eq p K m v ^ i * (X (complex_multiplication_real_imaginary_parts m 6) ^ (G - i) * W)) by rw [nsmul_eq_mul]; ring]
  refine nsmul_mem ?_ _
  have hT : t_pow_r_eq p K m v ^ i * (X (complex_multiplication_real_imaginary_parts m 6) ^ (G - i) * W) ∈ forall_D_t_T_o_m_x_R p _ K N := by
    have h1 := mem_set2_mul_add_grade (valuation_set_upward_closed (mem_set5_mul_pow_grade (difference_in_unit_ball (p := p) (K := K) (m := m) v) i) le_rfl)
      (mem_set2_mul_add_grade (valuation_set_upward_closed (mem_set5_mul_pow_grade reduction_coordinate_height_dichotomy (G - i)) le_rfl) hW)
    refine mem_open_sublevel_iff.2 fun a ha => (mem_open_sublevel_iff.1 h1 a ha).trans_le ?_
    rw [Nat.cast_sub h_nth_injective]
    linarith
  by_cases hθ : θ < i
  · exact Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨theta_set_closed_under_multiplication (power_in_theta_set v hθ) _, hT⟩)
  ·
    replace hθ := not_lt.1 hθ
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨?_, hT⟩)
    rw [mul_left_comm]
    have hg' : g < ((G - i : ℕ) : ℝ) * 1 := by
      rw [Nat.cast_sub h_nth_injective]
      linarith
    have hR : t_pow_r_eq p K m v ^ i * W ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K (coefficients_small_mod_p {6}) 0 :=
      mem_closed_superlevel_iff.2 fun a _ => weighted_sum_nonneg_graded_ideal_witt_constructions (weight_nonneg_graded_ideal_witt_constructions _) a
    have h := mem_set4_mul_add_grade (valuation_set_downward_closed (mem_set5_mul_pow_grade a6_ne_zero (G - i)) hg') hR
    rwa [add_zero] at h

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition

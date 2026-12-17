module
public import Proofs.perturbed_variable_systems
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.derivation_interpolation_setup.derivation_interpolation_data
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : derivation_interpolation_data r p γ K)

def global_bound_constant (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[40] g

abbrev index_type_triple : Type := Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1))

open Classical in
def generating_finset (shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : Finset K :=
  Finset.univ.image X.W ∪ Finset.univ.image (fun i => (X.W i)⁻¹) ∪
    Finset.univ.image (fun β : X.index_type_triple => bounded_height_framework.V.wronskian_determinant_diophantine_approximation_framework_2_2 (fun a => shift_deriv a) (X.param_matrix β.1 β.2.1 β.2.2)) ∪
    Finset.univ.image X.f ∪ {(X.f none)⁻¹}

def degree_submodule (hX : X.valid_induction_hypothesis g) (shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) :
    Fin ((X.shifted_pair hX shift_deriv).n + 1) → (X.shifted_pair hX shift_deriv).K :=
  Fin.cons 1 fun i => Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none)
    ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

section Helpers
variable {X} {G : ℕ → ℕ}

private abbrev mk_indep_data (hX : X.valid_induction_hypothesis g) : alg_indep_data_algebraic_independence_bounding := ⟨K, X.U ⊕ X.T, X.v, hX.indep⟩

private theorem v_factors_through_W (a : X.U ⊕ X.T) : X.v a = X.W (Sum.map Subtype.val Subtype.val a) := by
  cases a <;> rfl

private theorem card_sum_le_g (hX : X.valid_induction_hypothesis g) : Fintype.card (X.U ⊕ X.T) ≤ g := by
  have h1 := hX.card_le
  have h2 : X.U.card ≤ Fintype.card γ := Finset.card_le_univ _
  have h3 : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  simp only [Fintype.card_sum, Fintype.card_coe]
  omega

private theorem card_T_leq_g (hX : X.valid_induction_hypothesis g) : Fintype.card X.T ≤ g := by
  have h1 := hX.card_le
  have h3 : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  simp only [Fintype.card_coe]
  omega

private theorem card_sum_fin_le_bound (hX : X.valid_induction_hypothesis g) : Fintype.card (γ ⊕ Fin (r + 1)) ≤ g := by
  have := hX.card_le
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

private theorem membership_monotone_in_iterate (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) {x : K}
    (h : bounded_dependence_with_constant (G^[i] g) X.v x) : bounded_dependence_with_constant (G^[j] g) X.v x :=
  bounded_dependence_with_constant.mono (hG.lift_iterate_monotone hij le_rfl) h

private theorem base_elements_in_set (hG : good_function_structure_probabilistic_independence_bounds G) (hX : X.valid_induction_hypothesis g) (k : ℕ) (i : γ ⊕ Fin (r + 1)) :
    bounded_dependence_with_constant (G^[k] g) X.v (X.W i) :=
  membership_monotone_in_iterate hG (Nat.zero_le k) (hX.size i)

private theorem small_integer (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    bounded_dependence_with_constant (G^[1] g) X.v (m : K) :=
  (hL.1 (mk_indep_data hX) g _ _ (hX.size (.inr X.o)) (hX.size (.inr X.o))).2.2.2.2.2 m hm

private theorem zero_one_in_set (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g) {x : K} (hx : x = 0 ∨ x = 1) :
    bounded_dependence_with_constant (G^[1] g) X.v x := by
  rcases hx with rfl | rfl
  · simpa using small_integer hL hX 0 (by simp)
  · simpa using small_integer hL hX 1 (by simpa using Nat.one_le_two_pow)

private theorem ring_ops_preserve_membership (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g) {k : ℕ} {x y : K}
    (hx : bounded_dependence_with_constant (G^[k] g) X.v x) (hy : bounded_dependence_with_constant (G^[k] g) X.v y) :
    bounded_dependence_with_constant (G^[k + 1] g) X.v (x + y) ∧ bounded_dependence_with_constant (G^[k + 1] g) X.v (x * y) ∧
      bounded_dependence_with_constant (G^[k + 1] g) X.v x⁻¹ := by
  obtain ⟨h1, h2, -, h4, -⟩ := hL.1 (mk_indep_data hX) _ x y hx hy
  rw [Function.iterate_succ_apply']
  exact ⟨h1, h2, h4⟩

private theorem matrix_det_preserve_membership (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g) {ι : Type} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (M : Matrix ι ι K) (hc : Fintype.card ι ≤ g)
    (hM : ∀ i j, bounded_dependence_with_constant (G^[k] g) X.v (M i j)) : bounded_dependence_with_constant (G^[k + 1] g) X.v M.det := by
  rw [Function.iterate_succ_apply']
  exact (hL.2.1 (mk_indep_data hX) _ ι).2 M (hc.trans (hG.le_iterate_self k g)) hM

private theorem limit_preserve_membership (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g) {ι : Type} {k : ℕ} (w : ι → K) {x : K}
    (hw : ∀ l, bounded_dependence_with_constant (G^[k] g) X.v (w l)) (hx : bounded_rational_expression (G^[k] g) w x) :
    bounded_dependence_with_constant (G^[k + 1] g) X.v x := by
  rw [Function.iterate_succ_apply']
  exact (hL.2.1 (mk_indep_data hX) _ ι).1 w x hw hx

private theorem derivation_preserve_membership (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g) (D : Derivation ℚ K K)
    (hD : ∀ a, D (X.v a) = 0 ∨ D (X.v a) = 1) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : bounded_dependence_with_constant (G^[k] g) X.v x) : bounded_dependence_with_constant (G^[k + 1] g) X.v (D x) := by
  have hg : g ≤ G^[k] g := hG.le_iterate_self k g
  have weighted_monomial_function : (mk_indep_data hX).good_tuple_structure_truncated_gauge_approximation (G^[k] g) fun a => D ((mk_indep_data hX).y a) :=
    ⟨(card_sum_le_g hX).trans hg, (card_sum_le_g hX).trans hg,
      fun a => membership_monotone_in_iterate hG hk (zero_one_in_set hL hX (hD a))⟩
  rw [Function.iterate_succ_apply']
  exact hL.2.2.2.2.2.2.2.1 (mk_indep_data hX) _ D x weighted_monomial_function hx

private theorem derivation_on_basis_elements (hX : X.valid_induction_hypothesis g) (t : X.T) (a : X.U ⊕ X.T) : X.D t (X.v a) = 0 ∨ X.D t (X.v a) = 1 := by
  rcases a with j | t'
  · exact Or.inl ((hX.dual t).1 j)
  · change X.D t (X.t_variable_eval t') = 0 ∨ X.D t (X.t_variable_eval t') = 1
    rw [(hX.dual t).2 t']
    split_ifs <;> simp

private theorem dual_basis_orthogonality (hX : X.valid_induction_hypothesis g) {shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (homogeneous_poly_deriv_at_zero : X.dual_basis_prop shift_deriv)
    (a c : X.U ⊕ X.T) : shift_deriv a (X.v c) = 0 ∨ shift_deriv a (X.v c) = 1 := by
  rcases a with j | t
  · rw [homogeneous_poly_deriv_at_zero.1 j c]
    split_ifs <;> simp
  · rw [homogeneous_poly_deriv_at_zero.2 t]
    exact derivation_on_basis_elements hX t c

private theorem in_set_iterate_2 (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g) (b l : Fin (r + 1)) :
    bounded_dependence_with_constant (G^[2] g) X.v (X.ratio_def b l) := by
  have hb : bounded_dependence_with_constant (G^[1] g) X.v (X.W (.inr b))⁻¹ :=
    (ring_ops_preserve_membership hL hX (base_elements_in_set hG hX 0 (.inr b)) (base_elements_in_set hG hX 0 (.inr b))).2.2
  rw [ratio_def, div_eq_mul_inv]
  exact (ring_ops_preserve_membership hL hX (base_elements_in_set hG hX 1 (.inr l)) hb).2.1

private theorem quotient_and_perturbed_ratio_dependence (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : bounded_dependence_with_constant (G^[3] g) X.v (X.perturbed_ratio b ε l) := by
  have h1 : bounded_dependence_with_constant (G^[2] g) X.v 1 :=
    membership_monotone_in_iterate hG (show 1 ≤ 2 by norm_num) (zero_one_in_set hL hX (Or.inr rfl))
  unfold perturbed_ratio
  split_ifs
  · exact (ring_ops_preserve_membership hL hX h1 (in_set_iterate_2 hG hL hX b l)).1
  · exact membership_monotone_in_iterate hG (show 2 ≤ 3 by norm_num) (in_set_iterate_2 hG hL hX b l)

private theorem in_set_iterate_3_perturbed_variable_systems_3 (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) (a : X.U ⊕ X.T) :
    bounded_dependence_with_constant (G^[3] g) X.v (X.param_matrix b ε φ a) := by
  rcases a with j | t
  · exact base_elements_in_set hG hX 3 _
  · exact quotient_and_perturbed_ratio_dependence hG hL hX b ε _

private theorem in_set_iterate_6 (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g)
    {shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (homogeneous_poly_deriv_at_zero : X.dual_basis_prop shift_deriv) {inst : DecidableEq (X.U ⊕ X.T)}
    (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    bounded_dependence_with_constant (G^[6] g) X.v (bounded_height_framework.V.wronskian_determinant_diophantine_approximation_framework_2_2 (fun a => shift_deriv a) (X.param_matrix b ε φ)) := by
  have h_p_divides : ∀ a i, bounded_dependence_with_constant (G^[5] g) X.v (shift_deriv a (X.param_matrix b ε φ i) / X.param_matrix b ε φ i) := by
    intro a i
    have hu := in_set_iterate_3_perturbed_variable_systems_3 hG hL hX b ε φ i
    have hd := derivation_preserve_membership hG hL hX (shift_deriv a) (dual_basis_orthogonality hX homogeneous_poly_deriv_at_zero a) (show 1 ≤ 3 by norm_num) hu
    have hi := (ring_ops_preserve_membership hL hX hu hu).2.2
    rw [div_eq_mul_inv]
    exact (ring_ops_preserve_membership hL hX hd hi).2.1
  unfold bounded_height_framework.V.wronskian_determinant_diophantine_approximation_framework_2_2
  exact matrix_det_preserve_membership hG hL hX _ (card_sum_le_g hX) fun a i => h_p_divides a i

private theorem in_set_iterate_3_perturbed_variable_systems_4 (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g) (i : Fin p) (t : X.T) :
    bounded_dependence_with_constant (G^[3] g) X.v (X.base_weighted_sum i t) := by
  have hD : ∀ l, bounded_dependence_with_constant (G^[2] g) X.v (X.D t (X.t_variable_eval l)) := fun l =>
    derivation_preserve_membership hG hL hX (X.D t) (derivation_on_basis_elements hX t) le_rfl (base_elements_in_set hG hX 1 (.inr l))
  refine limit_preserve_membership (k := 2) hL hX (Sum.elim X.W fun l => X.D t (X.t_variable_eval l)) ?_ ?_
  · rintro (j | l)
    · exact base_elements_in_set hG hX 2 j
    · exact hD l
  refine ⟨∑ l, rename Sum.inl (X.q i X.o l) * MvPolynomial.X (Sum.inr l), 1, ?_, one_is_approximable_at_every_degree _, by simp, ?_⟩
  · have hb : ∀ l ∈ (Finset.univ : Finset (Fin (r + 1))), bounded_height_number_field_structure (g + 1)
        (rename Sum.inl (X.q i X.o l) * MvPolynomial.X (Sum.inr l) :
          MvPolynomial ((γ ⊕ Fin (r + 1)) ⊕ Fin (r + 1)) ℤ) :=
      fun l _ => ((hX.bounded i X.o l).rename Sum.inl).mul (poly_variable_degree_bound _)
    refine (bounded_height_number_field_structure.finsum_x _ _ hb).mono ?_
    have h1 := hX.card_le
    have h2 : g + g ≤ G^[1] g := hG.c_plus_8_le_C (i := 0) le_rfl le_rfl
    have h3 : 1 ≤ G^[1] g := by have := hG.le_iterate_self 1 g; omega
    have h4 : g + g + 1 ≤ G^[2] g := hG.c_plus_8_le_C (i := 1) h2 h3
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · simp [base_weighted_sum, aeval_rename, map_sum]

private theorem base_case_fourth_iteration (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g) (s : Option X.T) :
    bounded_dependence_with_constant (G^[4] g) X.v (X.f s) :=
  matrix_det_preserve_membership hG hL hX _ (card_T_leq_g hX) fun t t' => in_set_iterate_3_perturbed_variable_systems_4 hG hL hX _ _

private theorem extended_degree (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g)
    (b : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1)) : bounded_dependence_with_constant (G^[1] g) X.v (X.pad_with_one b) := by
  induction b using Fin.cases with
  | zero => exact zero_one_in_set hL hX (Or.inr (by simp [schanuel_main_existence_2.cons_one_nonzero_or_one]))
  | succ b =>
    show bounded_dependence_with_constant _ _ (schanuel_main_existence_2.cons_one_nonzero_or_one X.W b.succ)
    rw [schanuel_main_existence_2.cons_one_nonzero_or_one, Fin.cons_succ]
    unfold schanuel_main_existence_2.nonzero_or_one_schanuel_main_existence
    split_ifs
    · exact zero_one_in_set hL hX (Or.inr rfl)
    · exact base_elements_in_set hG hX 1 _

private theorem inductive_step_iteration (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : bounded_dependence_with_constant (G^[k] g) X.v x) : bounded_rational_expression (G^[k + 1] g) X.pad_with_one x := by
  have hlt : g < G^[1] g := hG.lower_tail_sup g
  have h_bound_ratio : G^[1] g ≤ G^[k] g := hG.lift_iterate_monotone hk le_rfl
  have weighted_monomial_function : (mk_indep_data hX).good_tuple_structure_truncated_gauge_approximation (G^[k] g) X.pad_with_one :=
    ⟨(card_sum_le_g hX).trans (hG.le_iterate_self k g), by have := card_sum_fin_le_bound hX; simp only [Fintype.card_fin]; omega,
      fun b => membership_monotone_in_iterate hG hk (extended_degree hG hL hX b)⟩
  have htop : IntermediateField.adjoin ℚ (Set.range X.pad_with_one) = ⊤ :=
    (schanuel_main_existence_2.adjoin_cons_one_eq_gen X.W).trans hX.gen_well_defined
  have hmem : x ∈ gen X.pad_with_one := by
    show x ∈ IntermediateField.adjoin ℚ (Set.range X.pad_with_one)
    rw [htop]
    exact IntermediateField.mem_top
  rw [Function.iterate_succ_apply']
  exact hL.2.2.2.2.1 (mk_indep_data hX) _ _ X.pad_with_one x weighted_monomial_function hx hmem

private theorem index_value_agreement (hX : X.valid_induction_hypothesis g) (a : X.U ⊕ X.T) : X.pad_with_one (X.index a) = X.v a := by
  have h0 : X.v a ≠ 0 := hX.indep.ne_zero a
  rw [v_factors_through_W] at h0 ⊢
  simp [index, schanuel_main_existence_2.cons_one_nonzero_or_one, schanuel_main_existence_2.nonzero_or_one_schanuel_main_existence, h0]

private theorem predicate_equiv_reindex {τ τ' : Type} (e : τ ≃ τ') {y : τ → K} {x : K} {m : ℕ}
    (h : bounded_dependence_with_constant m y x) : bounded_dependence_with_constant m (y ∘ e.symm) x := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, hH⟩ := h
  refine ⟨rename (Option.map e) H, fun h0 => h_alg_indep_apply ?_, h_second_component_16.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.injective) (by rw [h0, map_zero])
  · have hc : (fun o : Option τ' => o.elim x (y ∘ e.symm)) ∘ Option.map e = fun o => o.elim x y := by
      funext o
      cases o <;> simp
    rw [aeval_rename, hc]
    exact hH

private theorem card_bound_third_iteration (hG : good_function_structure_probabilistic_independence_bounds G) (hX : X.valid_induction_hypothesis g) : Fintype.card X.index_type_triple ≤ G^[3] g := by
  have h1 := hX.card_le
  have hT : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  have hg : 1 ≤ g := by omega
  have hr : r + 1 ≤ g := by omega
  have hgg : g ^ g ≤ G^[1] g := hG.two_pow_q_le_C (i := 0) le_rfl le_rfl
  have house_pow_le_pow_house : (r + 1) ^ X.T.card ≤ G^[1] g :=
    (Nat.pow_le_pow_left hr _).trans ((Nat.pow_le_pow_right hg (hT.trans hr)).trans hgg)
  have h2g : 2 ^ g ≤ G^[1] g := hG.two_pow_leq_growth (i := 0) le_rfl
  have htwo : 2 ^ (r + 1) ≤ G^[1] g := (Nat.pow_le_pow_right (by norm_num) hr).trans h2g
  have H_product_rule : 2 ^ (r + 1) * (r + 1) ^ X.T.card ≤ G^[2] g := hG.entropy_subadditive htwo house_pow_le_pow_house
  have norm_inv_two_real_le_one : r + 1 ≤ G^[2] g := hr.trans (hG.le_iterate_self 2 g)
  have hc : Fintype.card X.index_type_triple = (r + 1) * (2 ^ (r + 1) * (r + 1) ^ X.T.card) := by
    simp [index_type_triple, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [hc]
  exact hG.entropy_subadditive norm_inv_two_real_le_one H_product_rule

private theorem union_image_card_bound {α ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {inst : DecidableEq α} (f₁ : ι₁ → α) (f₂ : ι₂ → α) (f₃ : ι₃ → α) (f₄ : ι₄ → α) (e : α) :
    (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃ ∪ Finset.univ.image f₄ ∪ {e}).card ≤
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ + Fintype.card ι₄ + 1 := by
  have c1 := Finset.card_union_le
    (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃ ∪ Finset.univ.image f₄) {e}
  have c2 := Finset.card_union_le (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃)
    (Finset.univ.image f₄)
  have matrix_divisibility_implies_subspace_preservation := Finset.card_union_le (Finset.univ.image f₁ ∪ Finset.univ.image f₂) (Finset.univ.image f₃)
  have four_element_fin_vector := Finset.card_union_le (Finset.univ.image f₁) (Finset.univ.image f₂)
  have d1 := Finset.card_image_le (s := Finset.univ) (f := f₁)
  have d2 := Finset.card_image_le (s := Finset.univ) (f := f₂)
  have d3 := Finset.card_image_le (s := Finset.univ) (f := f₃)
  have two_le_W3_two_pow_2 := Finset.card_image_le (s := Finset.univ) (f := f₄)
  simp only [Finset.card_singleton, Finset.card_univ] at c1 d1 d2 d3 two_le_W3_two_pow_2
  omega

end Helpers

variable {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (hX : X.valid_induction_hypothesis g)
  {shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (homogeneous_poly_deriv_at_zero : X.dual_basis_prop shift_deriv)
include hG hL hX homogeneous_poly_deriv_at_zero

theorem field_property_main : Field.bounded_family_operations (global_bound_constant G g) X.v (X.generating_finset shift_deriv) := by
  have h_bound_59 : ∀ {k}, k ≤ 40 → G^[k] g ≤ global_bound_constant G g := fun hk => hG.lift_iterate_monotone hk le_rfl
  refine And.intro ?_ fun x hx => bounded_dependence_with_constant.mono (h_bound_59 (show 6 ≤ 40 by norm_num)) ?_
  · have hF := card_bound_third_iteration hG hX
    have hV := card_sum_fin_le_bound hX
    have hT := card_T_leq_g hX
    have hg3 : g + 1 ≤ G^[3] g := by have : g < G^[1] g := hG.lower_tail_sup g; have := hG.lift_iterate_monotone (show 1 ≤ 3 by norm_num) (le_refl g); omega
    have h5 : 5 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.thousand_le_double_iterate g) (show 2 ≤ 3 by norm_num))
    have hm : 5 * G^[3] g ≤ G^[4] g := hG.entropy_subadditive h5 le_rfl
    have hc : (X.generating_finset shift_deriv).card ≤ Fintype.card (γ ⊕ Fin (r + 1)) + Fintype.card (γ ⊕ Fin (r + 1)) +
        Fintype.card X.index_type_triple + Fintype.card (Option X.T) + 1 := union_image_card_bound X.W (fun i => (X.W i)⁻¹)
      (fun β : X.index_type_triple => bounded_height_framework.V.wronskian_determinant_diophantine_approximation_framework_2_2 (fun a => shift_deriv a) (X.param_matrix β.1 β.2.1 β.2.2)) X.f (X.f none)⁻¹
    simp only [Fintype.card_option] at hc
    refine hc.trans (le_trans ?_ (h_bound_59 (show 4 ≤ 40 by norm_num)))
    omega
  · simp only [generating_finset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨β, rfl⟩) | ⟨s, rfl⟩) | rfl
    · exact base_elements_in_set hG hX 6 i
    · exact membership_monotone_in_iterate hG (show 1 ≤ 6 by norm_num)
        (ring_ops_preserve_membership hL hX (base_elements_in_set hG hX 0 i) (base_elements_in_set hG hX 0 i)).2.2
    · exact in_set_iterate_6 hG hL hX homogeneous_poly_deriv_at_zero _ _ _
    · exact membership_monotone_in_iterate hG (show 4 ≤ 6 by norm_num) (base_case_fourth_iteration hG hL hX s)
    · exact membership_monotone_in_iterate hG (show 5 ≤ 6 by norm_num)
        (ring_ops_preserve_membership hL hX (base_case_fourth_iteration hG hL hX none) (base_case_fourth_iteration hG hL hX none)).2.2

theorem derivation_property_indexed (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1))
    (i : Fin (X.shifted_pair hX shift_deriv).n) : bounded_rational_expression (global_bound_constant G g) (X.shifted_pair hX shift_deriv).x (X.perturbed_var_map_indexed_evaluation hX shift_deriv b ε φ i) :=
  bounded_rational_expression.mono (hG.lift_iterate_monotone (show 4 ≤ 40 by norm_num) le_rfl)
    (inductive_step_iteration hG hL hX (show 1 ≤ 3 by norm_num) (in_set_iterate_3_perturbed_variable_systems_3 hG hL hX b ε φ _))

theorem structural_property_main : pair_good_condition (global_bound_constant G g) (X.shifted_pair hX shift_deriv) (X.index_map_x hX shift_deriv) := by
  have hx : (X.shifted_pair hX shift_deriv).x ∘ X.index_map_x hX shift_deriv = X.v ∘ (Fintype.equivFin (X.U ⊕ X.T)).symm :=
    funext fun i => index_value_agreement hX _
  have h_iterate_bound_21 : G^[1] g ≤ global_bound_constant G g := hG.lift_iterate_monotone (show 1 ≤ 40 by norm_num) le_rfl
  refine And.intro ?_ (And.intro ?_ (And.intro (fun b => ?_) fun _ => one_is_approximable_at_every_degree _))
  · show Fintype.card (γ ⊕ Fin (r + 1)) + 1 ≤ global_bound_constant G g
    have := card_sum_fin_le_bound hX
    have : g < G^[1] g := hG.lower_tail_sup g
    omega
  · rw [hx]
    exact hX.indep.comp _ (Fintype.equivFin _).symm.injective
  · rw [hx]
    exact predicate_equiv_reindex _ (bounded_dependence_with_constant.mono h_iterate_bound_21 (extended_degree hG hL hX b))

theorem ratio_predicate_property (i : Fin ((X.shifted_pair hX shift_deriv).n + 1)) :
    bounded_rational_expression (global_bound_constant G g) (X.shifted_pair hX shift_deriv).x (X.degree_submodule hX shift_deriv i / X.degree_submodule hX shift_deriv 0) := by
  have h0 : X.degree_submodule hX shift_deriv 0 = 1 := by simp [degree_submodule]
  rw [h0, div_one]
  refine bounded_rational_expression.mono (hG.lift_iterate_monotone (show 7 ≤ 40 by norm_num) le_rfl)
    (inductive_step_iteration hG hL hX (show 1 ≤ 6 by norm_num) ?_)
  induction i using Fin.cases with
  | zero => exact membership_monotone_in_iterate hG (show 1 ≤ 6 by norm_num) (zero_one_in_set hL hX (Or.inr h0))
  | succ i =>
    simp only [degree_submodule, Fin.cons_succ]
    generalize (Fintype.equivFin (X.U ⊕ X.T)).symm i = a
    rcases a with j | s
    · exact base_elements_in_set hG hX 6 _
    · show bounded_dependence_with_constant _ _ (X.f (some s) / X.f none)
      have hi := (ring_ops_preserve_membership hL hX (base_case_fourth_iteration hG hL hX none) (base_case_fourth_iteration hG hL hX none)).2.2
      rw [div_eq_mul_inv]
      exact (ring_ops_preserve_membership hL hX (membership_monotone_in_iterate hG (show 4 ≤ 5 by norm_num) (base_case_fourth_iteration hG hL hX (some s))) hi).2.1

theorem card_bound_main : Fintype.card X.index_type_triple ≤ global_bound_constant G g :=
  (card_bound_third_iteration hG hX).trans (hG.lift_iterate_monotone (show 3 ≤ 40 by norm_num) le_rfl)

end valuation_height_bounds_4.derivation_height_main.derivation_interpolation_setup.derivation_interpolation_data

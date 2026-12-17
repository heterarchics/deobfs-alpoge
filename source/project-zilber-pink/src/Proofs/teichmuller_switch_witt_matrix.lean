import Proofs.fiber_degree_bound_chain_2
import Proofs.omega_element_zeta
import Proofs.witt_vector_row_invariance
import Proofs.bilinear_indicator_kernel

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.teichmuller_switch_bilinear_witt

section weighted_sum_construction_probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n}
  {κ : ℝ} {A : Type} [Fintype A] [DecidableEq A] (Z : A → saturation_set → ZMod (p ^ n)) (α γ : A) (j : Fin n)

def teichmuller_switch_fn : Unit × Bool → saturation_set → ZMod (p ^ n) := fun x => if x.2 then Z γ else Z α

variable {Z α γ j}

omit [Fact p.Prime] in
theorem teichmuller_switch_preserves_property (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (h : α ≠ γ) :
    proper_analytic_action_data (fun ω x => teichmuller_switch_fn Z α γ x ω) := by
  let f : (A → ZMod (p ^ n)) →+ (Unit × Bool → ZMod (p ^ n)) :=
    AddMonoidHom.pi fun x => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (if x.2 then γ else α)
  have hf : Function.Surjective f := fun c =>
    ⟨fun a => if a = α then c ((), false) else c ((), true), by
      funext x
      rcases x with ⟨⟨⟩, b⟩
      cases b <;> simp [f, Ne.symm h]⟩
  convert one_point_weighted_sum_probabilistic_independence_bounds.comp (surjective_add_hom_is_measurable f hf) using 1
  funext ω x
  rcases x with ⟨⟨⟩, b⟩
  cases b <;> simp [f, teichmuller_switch_fn]

omit [NeZero p] in
theorem matrix_witt_vector_property (h : α ≠ γ) (z : witt_vector_over_Zp p) : matrix_factorization_of_submodule (single_swap_matrix_update α γ z (1 : Matrix A A (witt_vector_over_Zp p))) := by
  have e : (fun a l => ((single_swap_matrix_update α γ z (1 : Matrix A A (witt_vector_over_Zp p))) a l).coeff 0) =
      Matrix.transvection α γ (z.coeff 0) := by
    funext a l
    simp only [single_swap_matrix_update, matrix_sum_elim_construction, Matrix.transvection, Finset.univ_unique, Finset.sum_singleton]
    rw [← WittVector.constantCoeff_apply]
    simp only [Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
    rw [map_add]
    split_ifs <;> simp_all [WittVector.constantCoeff_apply]
  unfold matrix_factorization_of_submodule
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (by rw [Matrix.det_transvection_of_ne _ _ h]; exact one_ne_zero)

def indicator_pair_teichmuller_switch_bilinear_witt (γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := fun x => if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

omit [NeZero p] in
theorem identity_matrix_nonvanishing : matrix_factorization_of_submodule (1 : Matrix A A (witt_vector_over_Zp p)) := by
  have e : (fun a l => ((1 : Matrix A A (witt_vector_over_Zp p)) a l).coeff 0) = (1 : Matrix A A (positive_valuation_set p)) := by
    funext a l
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  unfold matrix_factorization_of_submodule
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (by rw [Matrix.det_one]; exact one_ne_zero)

omit [NeZero p] in
theorem teichmuller_diag_property (z : witt_vector_over_Zp p) : matrix_factorization_of_submodule (single_entry_matrix_algebraic_number_theory_minkowski () z) := by
  unfold matrix_factorization_of_submodule
  rw [linearIndependent_unique_iff]
  intro e
  have := congrFun e ((), false)
  simp [single_entry_matrix_algebraic_number_theory_minkowski] at this

omit [Fintype A] in
theorem decompose_teichmuller_switch_bilinear_witt : indicator_pair_def α γ j = Pi.single (α, j) 1 + indicator_pair_teichmuller_switch_bilinear_witt γ j := by
  funext x
  rcases x with ⟨a, i⟩
  simp only [indicator_pair_def, indicator_pair_teichmuller_switch_bilinear_witt, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a = α ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp
  · simp only [h1, ↓reduceIte, zero_add]

theorem xi_additive_decomposition (fr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (h : α ≠ γ) (z : witt_vector_over_Zp p) :
    ξ Z (single_swap_matrix_update α γ z 1) (indicator_pair_def α γ j) =
      ξ (teichmuller_switch_fn Z α γ) (single_entry_matrix_algebraic_number_theory_minkowski () z) (Pi.single ((), j) 1) ⊞₂ ξ Z 1 (indicator_pair_teichmuller_switch_bilinear_witt γ j) := by
  have hw := matrix_witt_vector_property h z
  rw [decompose_teichmuller_switch_bilinear_witt, fr.add _ _ _ _ one_point_weighted_sum_probabilistic_independence_bounds hw]
  let unit_embedding : Unit ↪ A := ⟨fun _ => α, fun _ _ _ => rfl⟩
  let h_witness_54 : Unit ↪ A := ⟨fun _ => γ, fun _ _ _ => rfl⟩
  have const_2 : ∀ u, unit_embedding u = α := fun _ => rfl
  have h_eq_gamma : ∀ u, h_witness_54 u = γ := fun _ => rfl
  have s1 := fr.sub Z (single_swap_matrix_update α γ z 1) unit_embedding (Pi.single (α, j) 1) one_point_weighted_sum_probabilistic_independence_bounds hw fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have s2 := fr.sub Z (single_swap_matrix_update α γ z 1) h_witness_54 (indicator_pair_teichmuller_switch_bilinear_witt γ j) one_point_weighted_sum_probabilistic_independence_bounds hw fun q hq => by
    simp only [indicator_pair_teichmuller_switch_bilinear_witt]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  have cancellation_mod_three := fr.sub Z 1 h_witness_54 (indicator_pair_teichmuller_switch_bilinear_witt γ j) one_point_weighted_sum_probabilistic_independence_bounds identity_matrix_nonvanishing fun q hq => by
    simp only [indicator_pair_teichmuller_switch_bilinear_witt]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  let L : Matrix (Unit × Bool) A ℤ := fun x a => if a = (if x.2 then γ else α) then 1 else 0
  have hL : teichmuller_switch_fn Z α γ = fun x ω => ∑ β, (L x β : ZMod (p ^ n)) * Z β ω := by
    funext x ω
    rcases x with ⟨_, b⟩
    cases b <;> simp [L, teichmuller_switch_fn]
  have pl := fr.pull Z L (single_entry_matrix_algebraic_number_theory_minkowski () z) (Pi.single ((), j) 1) one_point_weighted_sum_probabilistic_independence_bounds (by
    convert teichmuller_switch_preserves_property one_point_weighted_sum_probabilistic_independence_bounds h using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) (teichmuller_diag_property z)
  rw [← hL] at pl
  rw [s1, s2, cancellation_mod_three, pl]
  congr 1
  · congr 1
    · funext u l
      simp [const_2, single_swap_matrix_update, matrix_sum_elim_construction, single_entry_matrix_algebraic_number_theory_minkowski, Matrix.mul_apply, L, Fintype.sum_prod_type, Matrix.one_apply,
        Matrix.map]
      by_cases hl : l = α
      · simp [hl, h, Ne.symm h]
      · by_cases hg : l = γ
        · simp [hg, h, Ne.symm h]
        · simp [hl, hg, Ne.symm hl, Ne.symm hg]
    · funext q
      rcases q with ⟨⟨⟩, i⟩
      simp [const_2, Pi.single_apply]
  · congr 1
    funext u l
    simp [h_eq_gamma, single_swap_matrix_update, matrix_sum_elim_construction, Matrix.one_apply, h]

omit [Fintype A] in
theorem norm_bound_shift (h : α ≠ γ) (m : ℕ) :
    measure_minkowski_constructions.tag_of (fun i => indicator_pair_def α γ j (α, i)) (m + 1) ≤ measure_minkowski_constructions.tag_of (fun i => indicator_pair_def α γ j (γ, i)) m := by
  have hα : ∀ i, indicator_pair_def α γ j (α, i) = if i = j then 1 else 0 := fun i => by simp [indicator_pair_def, h]
  have hγ : ∀ i, indicator_pair_def α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [indicator_pair_def, Ne.symm h]
  unfold measure_minkowski_constructions.tag_of
  simp only [hα, hγ]
  by_cases hm : m + 1 ≤ (j : ℕ)
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp only [hm, ↓reduceIte]
    have hj : (j : ℕ) - 1 < n := by omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin n => if m ≤ (i : ℕ) then
      (if (i : ℕ) + 1 = j then (1 : ℝ≥0) else 0) else 0) (fun _ _ => zero_le) (Finset.mem_univ ⟨(j : ℕ) - 1, hj⟩))
    simp only
    simp only [show m ≤ (j : ℕ) - 1 by omega, show (j : ℕ) - 1 + 1 = j by omega, ↓reduceIte, le_refl]
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact zero_le
    by_cases hi : i = j
    · subst hi
      simp [hm]
    · simp [hi]

theorem xi_teichmuller_coeff_zero (fr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (h : α ≠ γ) (z : witt_vector_over_Zp p) :
    ξ Z (single_swap_matrix_update α γ z 1) (indicator_pair_def α γ j) =
      ξ Z (single_swap_matrix_update α γ (WittVector.teichmuller p (z.coeff 0)) 1) (indicator_pair_def α γ j) := by
  set t := WittVector.teichmuller p (z.coeff 0)
  have existence_of_differentiable_determinant_function : z - t ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := positive_valuation_set p)) := by
    rw [RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simp [t]
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton'] at existence_of_differentiable_determinant_function
  obtain ⟨χ, hχ⟩ := existence_of_differentiable_determinant_function
  have e : single_swap_matrix_update α γ z (1 : Matrix A A (witt_vector_over_Zp p)) = (single_swap_matrix_update α γ t (1 : Matrix A A (witt_vector_over_Zp p))).updateRow α
      (single_swap_matrix_update α γ t (1 : Matrix A A (witt_vector_over_Zp p)) α + ((p : witt_vector_over_Zp p) ^ 1 * χ) • single_swap_matrix_update α γ t 1 γ) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [single_swap_matrix_update, matrix_sum_elim_construction, Matrix.updateRow_self, Matrix.one_apply, h]
      have hz : z = t + (p : witt_vector_over_Zp p) * χ := by linear_combination (-1 : witt_vector_over_Zp p) * hχ
      rw [hz]
      split_ifs <;> ring
    · simp [single_swap_matrix_update, matrix_sum_elim_construction, Matrix.updateRow_ne ha, Ne.symm ha]
  rw [e, fr.apply_equiv_x Z _ _ α γ 1 χ h one_point_weighted_sum_probabilistic_independence_bounds (matrix_witt_vector_property h t) (norm_bound_shift h)]

theorem xi_zeta_conversion (fr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (a : A) (i : Fin n) :
    ζ (fun _ : Unit => Z a) (Pi.single ((), i) 1) = ξ Z 1 (Pi.single (a, i) 1) := by
  have hu : proper_analytic_action_data (fun ω (_ : Unit) => Z a ω) :=
    one_point_weighted_sum_probabilistic_independence_bounds.comp (surjective_add_hom_is_measurable (AddMonoidHom.pi fun _ : Unit => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) a)
      fun c => ⟨fun _ => c (), rfl⟩)
  let L : Matrix Unit A ℤ := fun _ l => if l = a then 1 else 0
  have hL : (fun (_ : Unit) ω => Z a ω) = fun u ω => ∑ β, (L u β : ZMod (p ^ n)) * Z β ω := by
    funext u ω
    simp [L]
  let ia : Unit ↪ A := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have hia : ∀ u, ia u = a := fun _ => rfl
  have block_extract_lower_right := fr.sub Z 1 ia (Pi.single (a, i) 1) one_point_weighted_sum_probabilistic_independence_bounds identity_matrix_nonvanishing fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have pl := fr.pull Z L 1 (Pi.single ((), i) 1) one_point_weighted_sum_probabilistic_independence_bounds (by
    convert hu using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) identity_matrix_nonvanishing
  rw [← hL] at pl
  rw [← fr.base _ _ hu, pl, block_extract_lower_right]
  congr 1
  · funext u l
    simp [hia, Matrix.one_apply, L, Matrix.map, eq_comm]
  · funext q
    rcases q with ⟨⟨⟩, k⟩
    simp [hia, Pi.single_apply]

def swap_args (α γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := indicator_pair_def γ α j

omit [Fintype A] in
theorem indicator_zero_at_zero (a : A) (hj : (j : ℕ) = 0) : indicator_pair_teichmuller_switch_bilinear_witt a j = 0 := by
  funext x
  simp [indicator_pair_teichmuller_switch_bilinear_witt, hj]

omit [Fintype A] in
theorem indicator_succ_decompose (a : A) {k : ℕ} (hk : (j : ℕ) = k + 1) :
    indicator_pair_teichmuller_switch_bilinear_witt a j = Pi.single (a, ⟨k, by omega⟩) 1 := by
  funext x
  rcases x with ⟨l, i⟩
  simp only [indicator_pair_teichmuller_switch_bilinear_witt, Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, hk]
  congr 1
  simp only [eq_iff_iff, and_congr_right_iff]
  intro
  omega

theorem xi_zero_is_zero (fr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) : ξ Z 1 (0 : A × Fin n → ℝ≥0) = 0 := by
  have := fr.smul Z 1 0 (0 : A × Fin n → ℝ≥0) one_point_weighted_sum_probabilistic_independence_bounds identity_matrix_nonvanishing
  rwa [zero_smul, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] at this

def bilinear_form_witt (κ : ℝ) (a b : A × Fin n → ℝ≥0) : ℝ := ∑ x, ∑ y, (a x : ℝ) * inner_product_of_Z_up A n κ x y * b y

theorem bilinear_form_add_left_teichmuller_switch_bilinear_witt (a a' c : A × Fin n → ℝ≥0) : bilinear_form_witt κ (a + a') c = bilinear_form_witt κ a c + bilinear_form_witt κ a' c := by
  simp only [bilinear_form_witt, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem bilinear_form_add_right_teichmuller_switch_bilinear_witt (a c c' : A × Fin n → ℝ≥0) : bilinear_form_witt κ a (c + c') = bilinear_form_witt κ a c + bilinear_form_witt κ a c' := by
  simp only [bilinear_form_witt, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem bilinear_form_zero_left_teichmuller_switch_bilinear_witt (c : A × Fin n → ℝ≥0) : bilinear_form_witt κ 0 c = 0 := by simp [bilinear_form_witt]

theorem bilinear_form_zero_right_teichmuller_switch_bilinear_witt (a : A × Fin n → ℝ≥0) : bilinear_form_witt κ a 0 = 0 := by simp [bilinear_form_witt]

theorem bilinear_form_single_eval (x y : A × Fin n) : bilinear_form_witt κ (Pi.single x 1) (Pi.single y 1) = inner_product_of_Z_up A n κ x y := by
  simp only [bilinear_form_witt, Pi.single_apply, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem pairing_computation_single_vs_shift (fr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (h : α ≠ γ) :
    fin_sum_inclusion (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (indicator_pair_def α γ j)) = ((j : ℕ) + 1) * κ ∧
    fin_sum_inclusion (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (swap_args α γ j)) = (j : ℕ) * κ ∧
    p_adic_norm_formula (ξ Z 1 (indicator_pair_def α γ j)) ^ 2 = (2 * (j : ℕ) + 1) * κ := by
  rw [← norm_sq_eq_sq_norm, fr.gram _ _ _ _ one_point_weighted_sum_probabilistic_independence_bounds identity_matrix_nonvanishing, fr.gram _ _ _ _ one_point_weighted_sum_probabilistic_independence_bounds identity_matrix_nonvanishing, fr.gram _ _ _ _ one_point_weighted_sum_probabilistic_independence_bounds identity_matrix_nonvanishing]
  change bilinear_form_witt κ _ _ = _ ∧ bilinear_form_witt κ _ _ = _ ∧ bilinear_form_witt κ _ _ = _
  rw [swap_args, decompose_teichmuller_switch_bilinear_witt, decompose_teichmuller_switch_bilinear_witt]
  simp only [bilinear_form_add_left_teichmuller_switch_bilinear_witt, bilinear_form_add_right_teichmuller_switch_bilinear_witt, bilinear_form_single_eval]
  by_cases hj : (j : ℕ) = 0
  · simp only [indicator_zero_at_zero _ hj, bilinear_form_zero_left_teichmuller_switch_bilinear_witt, bilinear_form_zero_right_teichmuller_switch_bilinear_witt, inner_product_of_Z_up, hj]
    simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    simp only [indicator_succ_decompose _ hk, bilinear_form_single_eval, inner_product_of_Z_up, hk]
    simp [h, Ne.symm h]
    ring

def two_element_matrix (α γ : A) : Matrix Bool A (witt_vector_over_Zp p) := fun b l => (1 : Matrix A A (witt_vector_over_Zp p)) (if b then γ else α) l

def bool_embedding_to_pair (h : α ≠ γ) : Bool ↪ A :=
  ⟨fun b => if b then γ else α, fun b b' e => by cases b <;> cases b' <;> simp_all [Ne.symm h]⟩

omit [Fintype A] [DecidableEq A] in
theorem bool_embedding_apply (h : α ≠ γ) (b : Bool) : bool_embedding_to_pair h b = if b then γ else α := rfl

omit [NeZero p] [Fintype A] in
theorem witt_poly_submatrix_eq (h : α ≠ γ) (z : witt_vector_over_Zp p) :
    matrix_row_swap z (two_element_matrix α γ) = (single_swap_matrix_update α γ z (1 : Matrix A A (witt_vector_over_Zp p))).submatrix (bool_embedding_to_pair h) id := by
  funext b l
  cases b <;> simp [matrix_row_swap, single_swap_matrix_update, matrix_sum_elim_construction, two_element_matrix, bool_embedding_apply, Matrix.one_apply, h]

omit [NeZero p] in
theorem witt_poly_two_element_property (h : α ≠ γ) (z : witt_vector_over_Zp p) : matrix_factorization_of_submodule (matrix_row_swap z (two_element_matrix α γ)) := by
  rw [witt_poly_submatrix_eq h]
  exact (matrix_witt_vector_property h z).comp _ (bool_embedding_to_pair h).injective

theorem frobenius_lift_witt_poly_eq (fr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (h : α ≠ γ) (z : witt_vector_over_Zp p) :
    ξ Z (single_swap_matrix_update α γ z 1) (indicator_pair_def α γ j) = ξ Z (matrix_row_swap z (two_element_matrix α γ)) (indicator_pair_function j) := by
  rw [fr.sub Z _ (bool_embedding_to_pair h) _ one_point_weighted_sum_probabilistic_independence_bounds (matrix_witt_vector_property h z) fun q hq => ?_, witt_poly_submatrix_eq h]
  · congr 1
    funext q
    rcases q with ⟨b, i⟩
    cases b <;> simp [indicator_pair_def, indicator_pair_function, bool_embedding_apply, h, Ne.symm h]
  · have hα : q.1 ≠ α := fun e => hq ⟨false, by simp [bool_embedding_apply, e]⟩
    have hγ : q.1 ≠ γ := fun e => hq ⟨true, by simp [bool_embedding_apply, e]⟩
    simp [indicator_pair_def, hα, hγ]

theorem teichmuller_pairing_formula (fr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (h : α ≠ γ) {a b : positive_valuation_set p} (hab : a ≠ b) :
    fin_sum_inclusion (ξ Z (single_swap_matrix_update α γ (WittVector.teichmuller p a) 1) (indicator_pair_def α γ j))
      (ξ Z (single_swap_matrix_update α γ (WittVector.teichmuller p b) 1) (indicator_pair_def α γ j)) = 2 * (j : ℕ) * κ := by
  rw [frobenius_lift_witt_poly_eq fr one_point_weighted_sum_probabilistic_independence_bounds h, frobenius_lift_witt_poly_eq fr one_point_weighted_sum_probabilistic_independence_bounds h]
  set ta := WittVector.teichmuller p a
  set tb := WittVector.teichmuller p b
  have hu : IsUnit (ta - tb) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simpa [ta, tb, sub_eq_zero] using hab
  have hw : matrix_factorization_of_submodule (two_element_matrix α γ : Matrix Bool A (witt_vector_over_Zp p)) := identity_matrix_nonvanishing.comp _ (bool_embedding_to_pair h).injective
  have P := convolution_shift_property_instance p W n ζ ξ κ fr Z (two_element_matrix α γ) j ta tb ta one_point_weighted_sum_probabilistic_independence_bounds hw hu
  obtain ⟨G₁, G₂, -⟩ := quadratic_form_identities_main p W n ζ ξ κ fr Z (matrix_row_swap ta (two_element_matrix α γ)) j one_point_weighted_sum_probabilistic_independence_bounds (witt_poly_two_element_property h ta)
  have box := inner_product_identities.inner_op_left (ξ Z (matrix_row_swap ta (two_element_matrix α γ)) (indicator_pair_function j))
    (ξ Z (matrix_row_swap tb (two_element_matrix α γ)) (indicator_pair_function j))
  rw [P, G₂, G₁] at box
  linarith

omit [Fintype A] in
theorem quadratic_form_difference_at_alpha_gamma (h : α ≠ γ) :
    lift_sum_formula n κ (fun i => indicator_pair_def α γ j (α, i)) - lift_sum_formula n κ (fun i => indicator_pair_def α γ j (γ, i)) = κ := by
  have hα : ∀ i, indicator_pair_def α γ j (α, i) = if i = j then 1 else 0 := fun i => by simp [indicator_pair_def, h]
  have hγ : ∀ i, indicator_pair_def α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [indicator_pair_def, Ne.symm h]
  simp only [measure_minkowski_constructions.lift_sum_formula, hα, hγ]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero fun i _ => by simp; omega]
    simp [hj]
  · have hj' : (j : ℕ) - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, hj'⟩ (fun i _ hi => by
      have kernel_nonzero : ¬((i : ℕ) + 1 = j) := fun e => hi (Fin.ext (by simp; omega))
      simp [kernel_nonzero]) (by simp)]
    have e1 : (((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) + 1 = (j : ℕ)) := by simp only; omega
    simp only [e1, ↓reduceIte]
    have e2 : ((((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) : ℝ) + 1) = (j : ℕ) := by exact_mod_cast e1
    rw [e2]
    simp
    ring

variable (b : multi_block_zeta_structure ζ κ (fun _ : Unit => (j : ℕ)) (teichmuller_switch_fn Z α γ))

theorem frobenius_char_p_side_eq (fr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (side : Bool) :
    transported_element (b.theta_log_map ()) ((b.X ()).ζ (closure_transfer_across_spans ((p : ZMod (p ^ ((j : ℕ) + 1))) • single_finsupp_probabilistic_independence_bounds side.toNat))) =
      ξ Z 1 (indicator_pair_teichmuller_switch_bilinear_witt (if side then γ else α) j) := by
  by_cases hj : (j : ℕ) = 0
  · have hp0 : (p : ZMod (p ^ ((j : ℕ) + 1))) = 0 := by
      rw [hj, zero_add, pow_one]
      exact ZMod.natCast_self p
    rw [hp0, _root_.zero_smul, show closure_transfer_across_spans (0 : localization_at_prime_derivation_existence_localization p _) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl,
      (b.X ()).f_prime_additive.bot, indicator_zero_at_zero _ hj,
      xi_zero_is_zero fr one_point_weighted_sum_probabilistic_independence_bounds]
    exact finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation _ _
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have main_result_q_submodule_and_formal_series : k < n := by omega
    have hln : ∀ a : localization_at_prime_derivation_existence_localization p (j : ℕ), closure_transfer_across_spans ((p : ZMod (p ^ ((j : ℕ) + 1))) • a) = height_inv_real_le_two a ((⟨k, main_result_q_submodule_and_formal_series⟩ : Fin n) + 1) := by
      intro a
      simp only [module_map_teichmuller.height_inv_real_le_two, closure_transfer_across_spans]
      congr 2
      rw [show (j : ℕ) + 1 - ((k : ℕ) + 1) = 1 by omega, pow_one]
    rw [hln, indicator_succ_decompose _ hk]
    cases side
    · have e := b.h_index_le_j () 0 ⟨k, main_result_q_submodule_and_formal_series⟩ (by simp; omega)
      simp only [truncated_composition_in_kernel, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
      refine e.trans ?_
      exact xi_zeta_conversion fr one_point_weighted_sum_probabilistic_independence_bounds α _
    · have e := b.pair_element_is_X () ⟨k, main_result_q_submodule_and_formal_series⟩ (by simp; omega)
      refine e.trans ?_
      exact xi_zeta_conversion fr one_point_weighted_sum_probabilistic_independence_bounds γ _

theorem frobenius_char_p_gamma_eq (fr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) :
    transported_element (b.theta_log_map ()) ((b.X ()).ζ (closure_transfer_across_spans ((p : ZMod (p ^ ((j : ℕ) + 1))) • single_finsupp_probabilistic_independence_bounds 1))) = ξ Z 1 (indicator_pair_teichmuller_switch_bilinear_witt γ j) :=
  frobenius_char_p_side_eq b fr one_point_weighted_sum_probabilistic_independence_bounds true

theorem frobenius_twist_single_coeff (fr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) :
    transported_element (b.theta_log_map ()) ((b.X ()).ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0))) = ξ Z 1 (Pi.single (α, j) 1) := by
  have e := b.h_index_le_j () 0 j le_rfl
  simp only [truncated_composition_in_kernel, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
  have hln : closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p (j : ℕ)) = module_map_teichmuller.height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0) ((j : ℕ) + 1) := by
    simp [module_map_teichmuller.height_inv_real_le_two, closure_transfer_across_spans]
  rw [hln]
  exact e.trans (xi_zeta_conversion fr one_point_weighted_sum_probabilistic_independence_bounds α j)

theorem frobenius_twist_sum_coeff (fr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) :
    transported_element (b.theta_log_map ()) ((b.X ()).ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1)) ⊞₂ (b.X ()).ζ (closure_transfer_across_spans ((p : ZMod (p ^ ((j : ℕ) + 1))) • single_finsupp_probabilistic_independence_bounds 0))) =
      ξ Z 1 (swap_args α γ j) := by
  rw [transported_element, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation]
  have e := b.pair_element_is_X () j le_rfl
  have hln : closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p (j : ℕ)) = module_map_teichmuller.height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 1) ((j : ℕ) + 1) := by
    simp [module_map_teichmuller.height_inv_real_le_two, closure_transfer_across_spans]
  rw [hln, e, show ζ (fun _ : Unit => teichmuller_switch_fn Z α γ ((), true)) (Pi.single ((), j) 1) = ξ Z 1 (Pi.single (γ, j) 1)
    from xi_zeta_conversion fr one_point_weighted_sum_probabilistic_independence_bounds γ j]
  have low := frobenius_char_p_side_eq b fr one_point_weighted_sum_probabilistic_independence_bounds false
  simp only [Bool.toNat_false, Bool.false_eq_true, ite_false] at low
  rw [transported_element] at low
  rw [low, swap_args, decompose_teichmuller_switch_bilinear_witt, fr.add _ _ _ _ one_point_weighted_sum_probabilistic_independence_bounds identity_matrix_nonvanishing]
end weighted_sum_construction_probabilistic_independence_bounds
end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.teichmuller_switch_bilinear_witt

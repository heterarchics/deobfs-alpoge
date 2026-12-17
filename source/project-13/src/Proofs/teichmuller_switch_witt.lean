import Proofs.fiber_degree_base_case
import Proofs.omega_zeta_twist
import Proofs.witt_vector_row_invariance
import Proofs.matrix_row_update_split

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.teichmuller_switch_bilinear_witt

section taylor_expand_map
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n}
  {ξ : morphism_family_type W n}
  {κ : ℝ} {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (α γ : A) (j : Fin n)

def teichmuller_switch_fn : Unit × Bool → product_finite_type → ZMod (p ^ n) := fun x => if x.2 then Z γ else Z α

variable {Z α γ j}

omit [Fact p.Prime] in
theorem teichmuller_switch_preserves_property (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) (h : α ≠ γ) :
    uniform_random_variable (fun ω x => teichmuller_switch_fn Z α γ x ω) := by
  let f : (A → ZMod (p ^ n)) →+ (Unit × Bool → ZMod (p ^ n)) :=
    AddMonoidHom.pi fun x => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (if x.2 then γ else α)
  have hf : Function.Surjective f := fun c =>
    ⟨fun a => if a = α then c ((), false) else c ((), true), by
      funext x
      rcases x with ⟨⟨⟩, b⟩
      cases b <;> simp [f, Ne.symm h]⟩
  convert morphism_evaluation_at_points.comp (surj_hom_preserves_independence f hf) using 1
  funext ω x
  rcases x with ⟨⟨⟩, b⟩
  cases b <;> simp [f, teichmuller_switch_fn]

omit [NeZero p] in
theorem off_diagonal_entry_property (h : α ≠ γ) (z : witt_vector_over_Zp p) :
    matrix_submodule_retraction (single_swap_matrix_update α γ z (1 : Matrix A A (witt_vector_over_Zp p))) := by
  have e : (fun a l => ((single_swap_matrix_update α γ z (1 : Matrix A A (witt_vector_over_Zp p))) a l).coeff 0) =
      Matrix.transvection α γ (z.coeff 0) := by
    funext a l
    simp only [single_swap_matrix_update, matrix_row_update_add, Matrix.transvection, Finset.univ_unique, Finset.sum_singleton]
    rw [← WittVector.constantCoeff_apply]
    simp only [Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
    rw [map_add]
    split_ifs <;> simp_all [WittVector.constantCoeff_apply]
  unfold matrix_submodule_retraction
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero
      (by rw [Matrix.det_transvection_of_ne _ _ h]; exact one_ne_zero)

def single_entry_indicator (γ : A) (j : Fin n) : A × Fin n → ℝ≥0 :=
  fun x => if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

omit [NeZero p] in
theorem identity_matrix_nonvanishing : matrix_submodule_retraction (1 : Matrix A A (witt_vector_over_Zp p)) := by
  have e : (fun a l => ((1 : Matrix A A (witt_vector_over_Zp p)) a l).coeff 0) = (1 : Matrix A A (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
    funext a l
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  unfold matrix_submodule_retraction
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (by rw [Matrix.det_one]; exact one_ne_zero)

omit [NeZero p] in
theorem teichmuller_diag_property (z : witt_vector_over_Zp p) : matrix_submodule_retraction (single_entry_matrix_algebraic_number_theory_minkowski () z) := by
  unfold matrix_submodule_retraction
  rw [linearIndependent_unique_iff]
  intro e
  have := congrFun e ((), false)
  simp [single_entry_matrix_algebraic_number_theory_minkowski] at this

omit [Fintype A] in
theorem decompose_teichmuller_switch_bilinear_witt : indicator_pair_def α γ j = Pi.single (α, j) 1 + single_entry_indicator γ j := by
  funext x
  rcases x with ⟨a, i⟩
  simp only [indicator_pair_def, single_entry_indicator, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a = α ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp
  · simp only [h1, ↓reduceIte, zero_add]

theorem coefficient_decomposition_identity (fr : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : witt_vector_over_Zp p) :
    ξ Z (single_swap_matrix_update α γ z 1) (indicator_pair_def α γ j) =
      ξ (teichmuller_switch_fn Z α γ) (single_entry_matrix_algebraic_number_theory_minkowski () z) (Pi.single ((), j) 1) ⊞₂ ξ Z 1 (single_entry_indicator γ j) := by
  have hw := off_diagonal_entry_property h z
  rw [decompose_teichmuller_switch_bilinear_witt, fr.add _ _ _ _ morphism_evaluation_at_points hw]
  let unit_embedding : Unit ↪ A := ⟨fun _ => α, fun _ _ _ => rfl⟩
  let h_witness_24 : Unit ↪ A := ⟨fun _ => γ, fun _ _ _ => rfl⟩
  have const_2 : ∀ u, unit_embedding u = α := fun _ => rfl
  have h_eq_gamma : ∀ u, h_witness_24 u = γ := fun _ => rfl
  have s1 := fr.sub Z (single_swap_matrix_update α γ z 1) unit_embedding (Pi.single (α, j) 1) morphism_evaluation_at_points hw fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have s2 := fr.sub Z (single_swap_matrix_update α γ z 1) h_witness_24 (single_entry_indicator γ j) morphism_evaluation_at_points hw fun q hq => by
    simp only [single_entry_indicator]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  have main_theorem_chain_2_main_implication_chains := fr.sub Z 1 h_witness_24 (single_entry_indicator γ j) morphism_evaluation_at_points identity_matrix_nonvanishing fun q hq => by
    simp only [single_entry_indicator]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  let L : Matrix (Unit × Bool) A ℤ := fun x a => if a = (if x.2 then γ else α) then 1 else 0
  have hL : teichmuller_switch_fn Z α γ = fun x ω => ∑ β, (L x β : ZMod (p ^ n)) * Z β ω := by
    funext x ω
    rcases x with ⟨_, b⟩
    cases b <;> simp [L, teichmuller_switch_fn]
  have pl := fr.pull Z L (single_entry_matrix_algebraic_number_theory_minkowski () z) (Pi.single ((), j) 1) morphism_evaluation_at_points (by
    convert teichmuller_switch_preserves_property morphism_evaluation_at_points h using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) (teichmuller_diag_property z)
  rw [← hL] at pl
  rw [s1, s2, main_theorem_chain_2_main_implication_chains, pl]
  congr 1
  · congr 1
    · funext u l
      simp [const_2, single_swap_matrix_update, matrix_row_update_add, single_entry_matrix_algebraic_number_theory_minkowski, Matrix.mul_apply, L, Fintype.sum_prod_type,
          Matrix.one_apply,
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
    simp [h_eq_gamma, single_swap_matrix_update, matrix_row_update_add, Matrix.one_apply, h]

omit [Fintype A] in
theorem norm_shift_inequality (h : α ≠ γ) (m : ℕ) :
    measure_minkowski_constructions.tag_of (fun i => indicator_pair_def α γ j (α, i)) (m + 1) ≤
        measure_minkowski_constructions.tag_of (fun i => indicator_pair_def α γ j (γ, i)) m := by
  have hα : ∀ i, indicator_pair_def α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [indicator_pair_def, h]
  have hγ : ∀ i, indicator_pair_def α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [indicator_pair_def, Ne.symm h]
  unfold measure_minkowski_constructions.tag_of
  simp only [hα, hγ]
  by_cases hm : m + 1 ≤ (j : ℕ)
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp only [hm, ↓reduceIte]
    have hj : (j : ℕ) - 1 < n := by omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin n => if m ≤ (i : ℕ) then
      (if (i : ℕ) + 1 = j then (1 : ℝ≥0) else 0) else 0) (fun _ _ => zero_le)
          (Finset.mem_univ ⟨(j : ℕ) - 1, hj⟩))
    simp only
    simp only [show m ≤ (j : ℕ) - 1 by omega, show (j : ℕ) - 1 + 1 = j by omega, ↓reduceIte,
                                                                            le_refl]
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact zero_le
    by_cases hi : i = j
    · subst hi
      simp [hm]
    · simp [hi]

theorem teichmuller_coeff_zero_invariance (fr : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : witt_vector_over_Zp p) :
    ξ Z (single_swap_matrix_update α γ z 1) (indicator_pair_def α γ j) =
      ξ Z (single_swap_matrix_update α γ (WittVector.teichmuller p (z.coeff 0)) 1) (indicator_pair_def α γ j) := by
  set t := WittVector.teichmuller p (z.coeff 0)
  have existence_of_differentiable_determinant_function : z - t ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
    rw [RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simp [t]
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton'] at existence_of_differentiable_determinant_function
  obtain ⟨χ, hχ⟩ := existence_of_differentiable_determinant_function
  have e : single_swap_matrix_update α γ z (1 : Matrix A A (witt_vector_over_Zp p)) =
      (single_swap_matrix_update α γ t (1 : Matrix A A (witt_vector_over_Zp p))).updateRow α
      (single_swap_matrix_update α γ t (1 : Matrix A A (witt_vector_over_Zp p)) α +
          ((p : witt_vector_over_Zp p) ^ 1 * χ) • single_swap_matrix_update α γ t 1 γ) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [single_swap_matrix_update, matrix_row_update_add, Matrix.updateRow_self, Matrix.one_apply, h]
      have hz : z = t + (p : witt_vector_over_Zp p) * χ := by linear_combination (-1 : witt_vector_over_Zp p) * hχ
      rw [hz]
      split_ifs <;> ring
    · simp [single_swap_matrix_update, matrix_row_update_add, Matrix.updateRow_ne ha, Ne.symm ha]
  rw [e, fr.shear_map Z _ _ α γ 1 χ h morphism_evaluation_at_points (off_diagonal_entry_property h t) (norm_shift_inequality h)]

theorem zeta_single_decompose (fr : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) (a : A) (i : Fin n) :
    ζ (fun _ : Unit => Z a) (Pi.single ((), i) 1) = ξ Z 1 (Pi.single (a, i) 1) := by
  have hu : uniform_random_variable (fun ω (_ : Unit) => Z a ω) :=
    morphism_evaluation_at_points.comp (surj_hom_preserves_independence (AddMonoidHom.pi fun _ : Unit =>
        Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) a)
      fun c => ⟨fun _ => c (), rfl⟩)
  let L : Matrix Unit A ℤ := fun _ l => if l = a then 1 else 0
  have hL : (fun (_ : Unit) ω => Z a ω) = fun u ω => ∑ β, (L u β : ZMod (p ^ n)) * Z β ω := by
    funext u ω
    simp [L]
  let ia : Unit ↪ A := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have hia : ∀ u, ia u = a := fun _ => rfl
  have eval_sum_poly := fr.sub Z 1 ia (Pi.single (a, i) 1) morphism_evaluation_at_points identity_matrix_nonvanishing fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have pl := fr.pull Z L 1 (Pi.single ((), i) 1) morphism_evaluation_at_points (by
    convert hu using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) identity_matrix_nonvanishing
  rw [← hL] at pl
  rw [← fr.base _ _ hu, pl, eval_sum_poly]
  congr 1
  · funext u l
    simp [hia, Matrix.one_apply, L, Matrix.map, eq_comm]
  · funext q
    rcases q with ⟨⟨⟩, k⟩
    simp [hia, Pi.single_apply]

def swap_args (α γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := indicator_pair_def γ α j

omit [Fintype A] in
theorem indicator_zero_at_zero (a : A) (hj : (j : ℕ) = 0) : single_entry_indicator a j = 0 := by
  funext x
  simp [single_entry_indicator, hj]

omit [Fintype A] in
theorem indicator_succ_decompose (a : A) {k : ℕ} (hk : (j : ℕ) = k + 1) :
    single_entry_indicator a j = Pi.single (a, ⟨k, by omega⟩) 1 := by
  funext x
  rcases x with ⟨l, i⟩
  simp only [single_entry_indicator, Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, hk]
  congr 1
  simp only [eq_iff_iff, and_congr_right_iff]
  intro
  omega

theorem pairing_zero_is_zero (fr : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) :
    ξ Z 1 (0 : A × Fin n → ℝ≥0) = 0 := by
  have := fr.smul Z 1 0 (0 : A × Fin n → ℝ≥0) morphism_evaluation_at_points identity_matrix_nonvanishing
  rwa [zero_smul, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2] at this

def bilinear_form_witt (κ : ℝ) (a b : A × Fin n → ℝ≥0) : ℝ := ∑ x, ∑ y, (a x : ℝ) * inner_product_of_up_maps_formula A n κ x y * b y

theorem pairing_additive_in_first_arg (a a' c : A × Fin n → ℝ≥0) : bilinear_form_witt κ (a + a') c =
    bilinear_form_witt κ a c + bilinear_form_witt κ a' c := by
  simp only [bilinear_form_witt, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem pairing_additive_in_second_arg_teichmuller_switch_bilinear_witt (a c c' : A × Fin n → ℝ≥0) : bilinear_form_witt κ a (c + c') =
    bilinear_form_witt κ a c + bilinear_form_witt κ a c' := by
  simp only [bilinear_form_witt, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem bilinear_form_zero_left_teichmuller_switch_bilinear_witt (c : A × Fin n → ℝ≥0) : bilinear_form_witt κ 0 c = 0 := by simp [bilinear_form_witt]

theorem bilinear_form_zero_right_teichmuller_switch_bilinear_witt (a : A × Fin n → ℝ≥0) : bilinear_form_witt κ a 0 = 0 := by simp [bilinear_form_witt]

theorem pairing_single_elements_equals_kernel (x y : A × Fin n) : bilinear_form_witt κ (Pi.single x 1) (Pi.single y 1) =
    inner_product_of_up_maps_formula A n κ x y := by
  simp only [bilinear_form_witt, Pi.single_apply, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem pairing_values_for_alpha_gamma (fr : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) (h : α ≠ γ) :
    inner_product_form (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (indicator_pair_def α γ j)) = ((j : ℕ) + 1) * κ ∧
    inner_product_form (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (swap_args α γ j)) = (j : ℕ) * κ ∧
    norm_from_origin (ξ Z 1 (indicator_pair_def α γ j)) ^ 2 = (2 * (j : ℕ) + 1) * κ := by
  rw [← dist_self_eq_norm_sq, fr.gram _ _ _ _ morphism_evaluation_at_points identity_matrix_nonvanishing, fr.gram _ _ _ _ morphism_evaluation_at_points identity_matrix_nonvanishing,
      fr.gram _ _ _ _ morphism_evaluation_at_points identity_matrix_nonvanishing]
  change bilinear_form_witt κ _ _ = _ ∧ bilinear_form_witt κ _ _ = _ ∧ bilinear_form_witt κ _ _ = _
  rw [swap_args, decompose_teichmuller_switch_bilinear_witt, decompose_teichmuller_switch_bilinear_witt]
  simp only [pairing_additive_in_first_arg, pairing_additive_in_second_arg_teichmuller_switch_bilinear_witt, pairing_single_elements_equals_kernel]
  by_cases hj : (j : ℕ) = 0
  · simp only [indicator_zero_at_zero _ hj, bilinear_form_zero_left_teichmuller_switch_bilinear_witt, bilinear_form_zero_right_teichmuller_switch_bilinear_witt, inner_product_of_up_maps_formula, hj]
    simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    simp only [indicator_succ_decompose _ hk, pairing_single_elements_equals_kernel, inner_product_of_up_maps_formula, hk]
    simp [h, Ne.symm h]
    ring

def bool_matrix_swap (α γ : A) : Matrix Bool A (witt_vector_over_Zp p) :=
  fun b l => (1 : Matrix A A (witt_vector_over_Zp p)) (if b then γ else α) l

def bool_embedding_to_pair (h : α ≠ γ) : Bool ↪ A :=
  ⟨fun b => if b then γ else α, fun b b' e => by cases b <;> cases b' <;> simp_all [Ne.symm h]⟩

omit [Fintype A] [DecidableEq A] in
theorem bool_embedding_apply (h : α ≠ γ) (b : Bool) : bool_embedding_to_pair h b = if b then γ else α := rfl

omit [NeZero p] [Fintype A] in
theorem norm_submatrix_identity (h : α ≠ γ) (z : witt_vector_over_Zp p) :
    matrix_row_swap z (bool_matrix_swap α γ) = (single_swap_matrix_update α γ z (1 : Matrix A A (witt_vector_over_Zp p))).submatrix
        (bool_embedding_to_pair h) id := by
  funext b l
  cases b <;> simp [matrix_row_swap, single_swap_matrix_update, matrix_row_update_add, bool_matrix_swap, bool_embedding_apply, Matrix.one_apply, h]

omit [NeZero p] in
theorem matrix_weighted_preservation (h : α ≠ γ) (z : witt_vector_over_Zp p) : matrix_submodule_retraction (matrix_row_swap z (bool_matrix_swap α γ)) := by
  rw [norm_submatrix_identity h]
  exact (off_diagonal_entry_property h z).comp _ (bool_embedding_to_pair h).injective

theorem pairing_via_swap_matrix (fr : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : witt_vector_over_Zp p) :
    ξ Z (single_swap_matrix_update α γ z 1) (indicator_pair_def α γ j) =
        ξ Z (matrix_row_swap z (bool_matrix_swap α γ)) (indicator_pair_function j) := by
  rw [fr.sub Z _ (bool_embedding_to_pair h) _ morphism_evaluation_at_points (off_diagonal_entry_property h z) fun q hq => ?_, norm_submatrix_identity h]
  · congr 1
    funext q
    rcases q with ⟨b, i⟩
    cases b <;> simp [indicator_pair_def, indicator_pair_function, bool_embedding_apply, h, Ne.symm h]
  · have hα : q.1 ≠ α := fun e => hq ⟨false, by simp [bool_embedding_apply, e]⟩
    have hγ : q.1 ≠ γ := fun e => hq ⟨true, by simp [bool_embedding_apply, e]⟩
    simp [indicator_pair_def, hα, hγ]

theorem teichmuller_pairing_value (fr : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) (h : α ≠ γ) {a b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p}
    (hab : a ≠ b) :
    inner_product_form (ξ Z (single_swap_matrix_update α γ (WittVector.teichmuller p a) 1) (indicator_pair_def α γ j))
      (ξ Z (single_swap_matrix_update α γ (WittVector.teichmuller p b) 1) (indicator_pair_def α γ j)) =
          2 * (j : ℕ) * κ := by
  rw [pairing_via_swap_matrix fr morphism_evaluation_at_points h, pairing_via_swap_matrix fr morphism_evaluation_at_points h]
  set ta := WittVector.teichmuller p a
  set tb := WittVector.teichmuller p b
  have hu : IsUnit (ta - tb) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply]
    simpa [ta, tb, sub_eq_zero] using hab
  have hw : matrix_submodule_retraction (bool_matrix_swap α γ : Matrix Bool A (witt_vector_over_Zp p)) :=
      identity_matrix_nonvanishing.comp _ (bool_embedding_to_pair h).injective
  have P := convolution_shift_property_main p W n ζ ξ κ fr Z (bool_matrix_swap α γ) j ta tb ta morphism_evaluation_at_points hw hu
  obtain ⟨G₁, G₂, -⟩ := quadratic_form_identities_main p W n ζ ξ κ fr Z (matrix_row_swap ta (bool_matrix_swap α γ)) j morphism_evaluation_at_points
      (matrix_weighted_preservation h ta)
  have box := inner_product_identities.inner_infop_first_arg (ξ Z (matrix_row_swap ta (bool_matrix_swap α γ)) (indicator_pair_function j))
    (ξ Z (matrix_row_swap tb (bool_matrix_swap α γ)) (indicator_pair_function j))
  rw [P, G₂, G₁] at box
  linarith

omit [Fintype A] in
theorem norm_difference_equals_kappa (h : α ≠ γ) :
    top_val n κ (fun i => indicator_pair_def α γ j (α, i)) - top_val n κ
        (fun i => indicator_pair_def α γ j (γ, i)) = κ := by
  have hα : ∀ i, indicator_pair_def α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [indicator_pair_def, h]
  have hγ : ∀ i, indicator_pair_def α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [indicator_pair_def, Ne.symm h]
  simp only [measure_minkowski_constructions.top_val, hα, hγ]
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

theorem zeta_evaluation_side_bool (fr : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) (side : Bool) :
    map_field_element (b.log_cubed_bound ()) ((b.X ()).ζ (to_subspace_family ((p : ZMod (p ^ ((j : ℕ) + 1))) • single_finsupp_probabilistic_independence_bounds side.toNat))) =
      ξ Z 1 (single_entry_indicator (if side then γ else α) j) := by
  by_cases hj : (j : ℕ) = 0
  · have hp0 : (p : ZMod (p ^ ((j : ℕ) + 1))) = 0 := by
      rw [hj, zero_add, pow_one]
      exact ZMod.natCast_self p
    rw [hp0, _root_.zero_smul, show to_subspace_family (0 : finsupp_zmod_p_pow p _) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl,
      (b.X ()).f_is_additive.bot, indicator_zero_at_zero _ hj,
      pairing_zero_is_zero fr morphism_evaluation_at_points]
    exact finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation _ _
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have main_result_q_submodule_and_formal_series : k < n := by omega
    have hln : ∀ a : finsupp_zmod_p_pow p (j : ℕ), to_subspace_family ((p : ZMod (p ^ ((j : ℕ) + 1))) • a) =
        span_scaled_element a ((⟨k, main_result_q_submodule_and_formal_series⟩ : Fin n) + 1) := by
      intro a
      simp only [module_map_teichmuller.span_scaled_element, to_subspace_family]
      congr 2
      rw [show (j : ℕ) + 1 - ((k : ℕ) + 1) = 1 by omega, pow_one]
    rw [hln, indicator_succ_decompose _ hk]
    cases side
    · have e := b.h_index_le_j () 0 ⟨k, main_result_q_submodule_and_formal_series⟩ (by simp; omega)
      simp only [subgroup_map, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
      refine e.trans ?_
      exact zeta_single_decompose fr morphism_evaluation_at_points α _
    · have e := b.pair_element_is_X () ⟨k, main_result_q_submodule_and_formal_series⟩ (by simp; omega)
      refine e.trans ?_
      exact zeta_single_decompose fr morphism_evaluation_at_points γ _

theorem zeta_evaluation_gamma (fr : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) :
    map_field_element (b.log_cubed_bound ()) ((b.X ()).ζ (to_subspace_family ((p : ZMod (p ^ ((j : ℕ) + 1))) • single_finsupp_probabilistic_independence_bounds 1))) =
        ξ Z 1 (single_entry_indicator γ j) :=
  zeta_evaluation_side_bool b fr morphism_evaluation_at_points true

theorem frobenius_twist_single_coeff (fr : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) :
    map_field_element (b.log_cubed_bound ()) ((b.X ()).ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) = ξ Z 1 (Pi.single (α, j) 1) := by
  have e := b.h_index_le_j () 0 j le_rfl
  simp only [subgroup_map, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
  have hln : to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p (j : ℕ)) = module_map_teichmuller.span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) ((j : ℕ) + 1) := by
    simp [module_map_teichmuller.span_scaled_element, to_subspace_family]
  rw [hln]
  exact e.trans (zeta_single_decompose fr morphism_evaluation_at_points α j)

theorem zeta_sum_equals_gamma_alpha_vector (fr : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) :
    map_field_element (b.log_cubed_bound ()) ((b.X ()).ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 1)) ⊞₂ (b.X ()).ζ
        (to_subspace_family ((p : ZMod (p ^ ((j : ℕ) + 1))) • single_finsupp_probabilistic_independence_bounds 0))) =
      ξ Z 1 (swap_args α γ j) := by
  rw [map_field_element, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation]
  have e := b.pair_element_is_X () j le_rfl
  have hln : to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p (j : ℕ)) = module_map_teichmuller.span_scaled_element (single_finsupp_probabilistic_independence_bounds 1) ((j : ℕ) + 1) := by
    simp [module_map_teichmuller.span_scaled_element, to_subspace_family]
  rw [hln, e, show ζ (fun _ : Unit => teichmuller_switch_fn Z α γ ((), true)) (Pi.single ((), j) 1) =
      ξ Z 1 (Pi.single (γ, j) 1)
    from zeta_single_decompose fr morphism_evaluation_at_points γ j]
  have low := zeta_evaluation_side_bool b fr morphism_evaluation_at_points false
  simp only [Bool.toNat_false, Bool.false_eq_true, ite_false] at low
  rw [map_field_element] at low
  rw [low, swap_args, decompose_teichmuller_switch_bilinear_witt, fr.add _ _ _ _ morphism_evaluation_at_points identity_matrix_nonvanishing]
end taylor_expand_map
end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.teichmuller_switch_bilinear_witt

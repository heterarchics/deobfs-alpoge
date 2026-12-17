import Proofs.valuation_height_bounds_13
import Proofs.transcendence_basis_transfer_3
import Proofs.valuation_wronskian_bound
import Proofs.derivation_valuation_approx
set_option autoImplicit false

namespace valuation_height_framework.discriminant_valuation_bounds
open MvPolynomial IntermediateField Set transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J transcendence_bounded_freeness.Val reduction_valuation_roth derivation_approximation_framework derivation_approximation_framework.dvr_transcendence_basis_embedding
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m A : ℕ} {g : K}

theorem sigma_tendsto_at_top {ι : Type} [Fintype ι] (O : ValuationSubring K) {a : ι → K} (h : a ≠ 0) : ∃ l, a l ≠ 0 ∧ ∀ l', O.valuation (a l') ≤ O.valuation (a l) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have : Nonempty ι := ⟨i⟩
  obtain ⟨l, hl⟩ := Finite.exists_max fun l => O.valuation (a l)
  exact ⟨l, (Valuation.pos_iff _).1 (((Valuation.pos_iff O.valuation).2 (show a i ≠ 0 from hi)).trans_le (hl i)), hl⟩

section
variable {z u w : Fin n → K} {D : Fin n → Derivation k K K}

theorem linear_form_shift (h : normalized_jacobian_ratio D u ≠ 0) (j : Fin n) : u j ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero j fun a => by simp [e])

theorem j_invariant_like (h : ∀ j, u j ≠ 0) : wronskian_2x2 D u = (∏ j, u j) * normalized_jacobian_ratio D u := by
  rw [derivation_eq_valuation_lemmas]
  exact existence_of_distinguished_element.j_invariant_like h

theorem valuation_discriminant_eq_resultant_unit_components {O : ValuationSubring K} (h : ∀ j, O.valuation (u j) = 1) : O.valuation (normalized_jacobian_ratio D u) = O.valuation (wronskian_2x2 D u) := by
  rw [j_invariant_like fun j => (Valuation.pos_iff _).1 (one_pos.trans_eq (h j).symm), map_mul, map_prod, Finset.prod_eq_one fun j _ => h j, one_mul]

theorem single_embedding_main_theorem_framework {O : ValuationSubring K} (h : ∀ j, u j ∈ O) (h0 : wronskian_2x2 D u ≠ 0) :
    ∃ y : Fin n → K, normalized_jacobian_ratio D y ≠ 0 ∧ (∀ j, O.valuation (y j) = 1) ∧ O.valuation (normalized_jacobian_ratio D y) = O.valuation (wronskian_2x2 D u) := by
  have : ∀ j, ∃ y, O.valuation y = 1 ∧ ∀ a, D a y = D a (u j) := fun j => by
    rcases ((O.valuation_le_one_iff _).2 (h j)).lt_or_eq with l | l
    · exact ⟨1 + u j, O.valuation.map_one_add_of_lt l, fun a => by simp⟩
    · exact ⟨u j, l, fun _ => rfl⟩
  choose y parameter_y_at_least_one Y_function_D_at_s using this
  have e : wronskian_2x2 D y = wronskian_2x2 D u := congrArg Matrix.det (Matrix.ext fun a b => Y_function_D_at_s b a)
  have t : O.valuation (normalized_jacobian_ratio D y) = O.valuation (wronskian_2x2 D u) := (valuation_discriminant_eq_resultant_unit_components parameter_y_at_least_one).trans (congrArg _ e)
  exact ⟨y, (Valuation.pos_iff _).1 (((Valuation.pos_iff _).2 h0).trans_eq t.symm), parameter_y_at_least_one, t⟩

theorem exists_nonzero_resultant_in_valuation_subring (f : derivation_approximation_framework.tangent_space_structure z D) (O : ValuationSubring K) : ∃ u : Fin n → K, (∀ j, u j ∈ O) ∧ wronskian_2x2 D u ≠ 0 := by
  have : ∀ j, ∃ y, y ∈ O ∧ ∃ c : K, c ≠ 0 ∧ ∀ a, D a y = c * D a (z j) := fun j => by
    rcases O.mem_or_inv_mem (z j) with h | h
    · exact ⟨z j, h, 1, one_ne_zero, fun a => (one_mul _).symm⟩
    · exact ⟨(z j)⁻¹, h, -(z j)⁻¹ ^ 2, neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero (f.tb.1.ne_zero j))), fun a => by
        rw [Derivation.leibniz_inv, smul_eq_mul]⟩
  choose y measurable_option_wrap c c0 e using this
  refine ⟨y, measurable_option_wrap, ?_⟩
  have d : (Matrix.of fun a b => D a (y b)) = Matrix.diagonal c := Matrix.ext fun a b => by
    rw [Matrix.of_apply, e, f.dual, Matrix.diagonal_apply]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  rw [wronskian_2x2, d, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun j _ => c0 j

theorem valuation_log_sup (main_result_6_2 : dense_implies_nonempty_extension) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (div_valuation_eq_one : derivation_valuation_dichotomy_derivation_approximation_framework) (f : derivation_approximation_framework.tangent_space_structure z D) {V : ValuationSubring K} (height_data_distance : derivation_on_ideal_derivation_extension_algebraic k V) (w : Fin n → K) {y : K}
    (hy : 1 < V.valuation y) : tale_point_data D V 1 (normalized_jacobian_ratio D w) (V.valuation y) := by
  obtain h | ⟨u, i, adjugate_times_eval, un⟩ := div_valuation_eq_one k K f.fg _ z D f V height_data_distance
  · exact (h _).mono hy.le
  by_cases kronecker_delta_index : normalized_jacobian_ratio D w = 0
  · exact ⟨0, fun _ => zero_mem V, by rw [kronecker_delta_index, map_zero]; exact zero_le⟩
  obtain ⟨-, valuation_subring_from_family, -, -, j, -⟩ := valuation_extension_property_instance k K f.fg _ V u i adjugate_times_eval
  obtain ⟨E, d⟩ := (main_result_6_2 k K f.fg _ u adjugate_times_eval.1).1.exists
  have c : wronskian_2x2 D w = wronskian_2x2 D u * wronskian_2x2 E w := ((main_result_6_2 k K f.fg _ u adjugate_times_eval.1).2 z D f).2 E d w
  have l : V.valuation (wronskian_2x2 E w * u i) ≤ ∏ j, V.valuation (w j) := (j E d w).1
  have residual_vector : 0 < V.valuation y := one_pos.trans hy
  have t : 1 ≤ V.valuation y * V.valuation (u i) := by
    have s := un.2.2 y⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hy)
    rw [map_inv₀] at s
    exact (mul_inv_cancel₀ residual_vector.ne').symm.trans_le (mul_le_mul' le_rfl s)
  rw [← map_prod, map_mul] at l
  refine ⟨u, valuation_subring_from_family, le_of_mul_le_mul_left ?_ ((Valuation.pos_iff V.valuation).2 (Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) => linear_form_shift kronecker_delta_index j))⟩
  calc V.valuation (∏ j, w j) * V.valuation (normalized_jacobian_ratio D w) = V.valuation (wronskian_2x2 D u) * V.valuation (wronskian_2x2 E w) := by
        rw [← map_mul, ← j_invariant_like (linear_form_shift kronecker_delta_index), c, map_mul]
    _ ≤ V.valuation (wronskian_2x2 D u) * V.valuation (wronskian_2x2 E w) * (V.valuation y * V.valuation (u i)) := le_mul_of_one_le_right' t
    _ = V.valuation (wronskian_2x2 E w) * V.valuation (u i) * (V.valuation y * V.valuation (wronskian_2x2 D u) ^ 1) := by
        rw [pow_one]
        ac_rfl
    _ ≤ _ := mul_le_mul' l le_rfl

variable {ι α : Type} [Fintype ι] [Fintype α] {J : Set ι} {x : ι → K} {a : α → K} {j : ι}

omit [Fintype ι] in
theorem exists_smaller_valuation_component {V : ValuationSubring K} (hj : j ∈ J) (o : ¬ exists_nonvanishing_homogeneous J V.valuation x) : ∃ i, V.valuation (x j) < V.valuation (x i) := by
  by_contra! H
  exact o ⟨j, hj, H⟩

theorem gt_implies_trivial_gt (main_result_6_2 : dense_implies_nonempty_extension) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (div_valuation_eq_one : derivation_valuation_dichotomy_derivation_approximation_framework) (f : derivation_approximation_framework.tangent_space_structure z D) (hL : cone_bound_implication_chain D J x m a g) (hj : j ∈ J) (xj : x j ≠ 0) (l : α) :
    full_data_transcendence_bounded_freeness D m (fun V => derivation_approximation_framework.ht (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V ^ (m + 1)) (g / a l) := by
  intro V height_data_distance
  obtain ⟨l', w, unit_of_not_dvd, h⟩ := hL V height_data_distance.1 height_data_distance.2
  replace h : V.valuation g ≤ V.valuation (a l' * normalized_jacobian_ratio D w ^ m) := h
  have key : tale_point_data D V 1 (normalized_jacobian_ratio D w) (derivation_approximation_framework.ht (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V) := by
    by_cases o : exists_nonvanishing_homogeneous J V.valuation x
    · refine ⟨w, fun i => (V.valuation_le_one_iff _).1 (unit_of_not_dvd o i).le, ?_⟩
      rw [pow_one, valuation_discriminant_eq_resultant_unit_components (unit_of_not_dvd o)]
      exact le_mul_of_one_le_left' (height_one_le_derivation_approximation_framework _ _)
    · obtain ⟨i, hi⟩ := exists_smaller_valuation_component hj o
      refine (valuation_log_sup main_result_6_2 valuation_extension_property_instance div_valuation_eq_one f height_data_distance w (y := x i / x j) ?_).mono (valuation_le_height (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V (Sum.inl i))
      rwa [map_div₀, one_lt_div₀ ((Valuation.pos_iff _).2 xj)]
  obtain ⟨u, h_scaled_construction, e⟩ := key
  refine ⟨u, h_scaled_construction, ?_⟩
  rw [pow_one] at e
  calc V.valuation (g / a l) = V.valuation g * V.valuation (a l)⁻¹ := by rw [div_eq_mul_inv, map_mul]
    _ ≤ V.valuation (a l' * normalized_jacobian_ratio D w ^ m) * V.valuation (a l)⁻¹ := mul_le_mul' h le_rfl
    _ = V.valuation (a l' / a l) * V.valuation (normalized_jacobian_ratio D w) ^ m := by
        rw [div_eq_mul_inv, map_mul, map_mul, map_pow, mul_right_comm]
    _ ≤ _ * (_ * V.valuation (wronskian_2x2 D u)) ^ m :=
        mul_le_mul' (valuation_le_height (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V (Sum.inr l')) (pow_le_pow_left' e m)
    _ = _ := by rw [mul_pow, ← mul_assoc, ← pow_succ']

omit [Fintype ι] [Fintype α] in
theorem index_type_constructor {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ} {M : Γ} {V : ValuationSubring K} (height_data_distance : derivation_on_ideal_derivation_extension_algebraic k V)
    (e : V.valuation.IsEquiv ν) (h : ∀ w : Fin n → K, ∃ t, ν (wronskian_2x2 D w) = M * t ∧ t ≤ ν (∏ j, w j) ∧ ((∀ j, w j ∈ V) → t < 1))
    (hL : cone_bound_implication_chain D J x m a g) (hj : j ∈ J) (xj : x j ≠ 0) (g_at_base : g ≠ 0) (m0 : 0 < m) (e_two_arg_function : 0 < A) :
    ∃ l i, ν (g ^ A * x j) < M ^ (m * A) * ν (a l ^ A * x i) := by
  obtain ⟨l, w, unit_of_not_dvd, hw⟩ := hL V height_data_distance.1 height_data_distance.2
  replace hw : ν g ≤ ν (a l * normalized_jacobian_ratio D w ^ m) := (e _ _).1 hw
  have nz : a l * normalized_jacobian_ratio D w ^ m ≠ 0 := (Valuation.pos_iff ν).1 (((Valuation.pos_iff ν).2 g_at_base).trans_le hw)
  have al : 0 < ν (a l) := (Valuation.pos_iff ν).2 (left_ne_zero_of_mul nz)
  have lw : normalized_jacobian_ratio D w ≠ 0 := ne_zero_pow m0.ne' (right_ne_zero_of_mul nz)
  have integral_operator_analytic : 0 < ν (normalized_jacobian_ratio D w) := (Valuation.pos_iff ν).2 lw
  obtain ⟨t, t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := h w
  rw [j_invariant_like (linear_form_shift lw), map_mul] at t1
  have P0 : 0 < ν (∏ j, w j) := (Valuation.pos_iff ν).2 (Finset.prod_ne_zero_iff.2 fun j _ => linear_form_shift lw j)
  have le : ν (normalized_jacobian_ratio D w) ≤ M := le_of_mul_le_mul_left (t1.trans_le ((mul_le_mul' le_rfl t2).trans_eq (mul_comm _ _))) P0
  obtain ⟨i, hi⟩ : ∃ i, ν (normalized_jacobian_ratio D w) ^ (m * A) * ν (x j) < M ^ (m * A) * ν (x i) := by
    by_cases o : exists_nonvanishing_homogeneous J V.valuation x
    · have p1 : ν (∏ j, w j) = 1 := by
        rw [map_prod]
        exact Finset.prod_eq_one fun j _ => e.eq_one_iff_eq_one.1 (unit_of_not_dvd o j)
      rw [p1, one_mul] at t1
      have lt : ν (normalized_jacobian_ratio D w) < M := t1.trans_lt (mul_lt_of_lt_one_right (integral_operator_analytic.trans_le le) (bound_on_bind_one_pow_height_bound_parameters fun j => (V.valuation_le_one_iff _).1 (unit_of_not_dvd o j).le))
      exact ⟨j, mul_lt_mul_of_pos_right (pow_lt_pow_left₀ lt zero_le (mul_pos m0 e_two_arg_function).ne') ((Valuation.pos_iff ν).2 xj)⟩
    · obtain ⟨i, hi⟩ := exists_smaller_valuation_component hj o
      exact ⟨i, (mul_lt_mul_of_pos_left (e.lt_iff_lt.1 hi) (pow_pos integral_operator_analytic _)).trans_le (mul_le_mul' (pow_le_pow_left' le _) le_rfl)⟩
  refine ⟨l, i, ?_⟩
  calc ν (g ^ A * x j) = ν g ^ A * ν (x j) := by rw [map_mul, map_pow]
    _ ≤ ν (a l * normalized_jacobian_ratio D w ^ m) ^ A * ν (x j) := mul_le_mul' (pow_le_pow_left' hw A) le_rfl
    _ = ν (a l) ^ A * (ν (normalized_jacobian_ratio D w) ^ (m * A) * ν (x j)) := by rw [map_mul, map_pow, mul_pow, ← pow_mul, mul_assoc]
    _ < ν (a l) ^ A * (M ^ (m * A) * ν (x i)) := mul_lt_mul_of_pos_left hi (pow_pos al A)
    _ = _ := by rw [map_mul, map_pow, mul_left_comm]

end

theorem transfer_valuation_bound_to_base_field (main_result_6_2 : dense_implies_nonempty_extension) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : derivation_approximation_framework.tangent_space_structure z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a))
    (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0)
    (p : U.valuation (u 0) < 1) (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) :
    ∃ V : ValuationSubring K, derivation_on_ideal_derivation_extension_algebraic k V ∧ (∀ a b, V.valuation a ≤ V.valuation b ↔ U.valuation (algebraMap K L a) ≤ U.valuation (algebraMap K L b)) ∧
      ∀ w : Fin (n + 1) → K, ∃ t, U.valuation (algebraMap K L (wronskian_2x2 D w)) = U.valuation (det_valuation D' u) * t ∧
        t ≤ U.valuation (algebraMap K L (∏ j, w j)) ∧ ((∀ j, w j ∈ V) → t < 1) := by
  obtain ⟨R, rel_n_e_definable, right_mul_end⟩ : ∃ R : IntermediateField K L, FiniteDimensional K R ∧ ∀ i, u i ∈ R :=
    ⟨adjoin K (range u), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun i => subset_adjoin K _ ⟨i, rfl⟩⟩
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := R) (A := L) fun _ => rfl
  obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → R, IsScalarTower.toAlgHom k R L ∘ v = u := ⟨fun i => ⟨_, right_mul_end i⟩, rfl⟩
  have := fg_top_iff.1 f.fg
  have fg : field_extension_finitely_generated k R := fg_top_iff.2 (.comp k K R)
  have e := existence_of_distinguished_element.valuation_comap_is_equiv_valuation_power_discriminant_bounds (algebraMap R L) U
  have p' := (e.lt_one_iff_lt_one (x := v 0)).2 p
  obtain ⟨a, b⟩ := existence_of_distinguished_element.is_unit_of_is_unit_submodule (k := k) _ (fun h => u0 (congrArg Subtype.val h)) p' fun P h =>
    e.eq_one_iff_eq_one.2 ((congrArg _ (comp_aeval_apply _ (IsScalarTower.toAlgHom k R L) P)).trans (q P h))
  have tb := a.isTranscendenceBasis_of_trdeg_le_of_finite (f.tb.algebraMap_comp (A := R)).cardinalMk_eq_trdeg.ge
  obtain ⟨height_data_distance, -, -, -, j, -⟩ := valuation_extension_property_instance k R fg _ _ v 0 ⟨tb, p', b⟩
  obtain ⟨E, d⟩ := (main_result_6_2 k R fg _ v tb).1.exists
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  refine ⟨(U.comap (algebraMap R L)).comap (algebraMap K R), ⟨GT.dvr_derivations_transcendence.is_discrete_valuation_ring_of_valuation_powers (K := K) _ height_data_distance.1, fun c =>
      show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ height_data_distance.2 c⟩,
    fun a b => (existence_of_distinguished_element.valuation_comap_is_equiv_valuation_power_discriminant_bounds (algebraMap K R) (U.comap (algebraMap R L)) a b).trans (e (algebraMap K R a) (algebraMap K R b)),
    fun w => ⟨U.valuation (IsScalarTower.toAlgHom k R L (wronskian_2x2 E (algebraMap K R ∘ w) * v 0)), ?_, ?_,
      fun h_world => e.lt_one_iff_lt_one.1 ((j E d _).2 h_world)⟩⟩
  · rw [(wronskian_algebra_map_commute c w).symm.trans (wronskian_jacobian_factorization d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), existence_of_distinguished_element.j_invariant_like (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  · have r : (∏ i, (U.comap (algebraMap R L)).valuation ((algebraMap K R ∘ w) i)) =
        (U.comap (algebraMap R L)).valuation (algebraMap K R (∏ i, w i)) := by
      rw [map_prod, map_prod]
      rfl
    exact (e (wronskian_2x2 E (algebraMap K R ∘ w) * v 0) (algebraMap K R (∏ i, w i))).1 ((j E d (algebraMap K R ∘ w)).1.trans_eq r)

end valuation_height_framework.discriminant_valuation_bounds

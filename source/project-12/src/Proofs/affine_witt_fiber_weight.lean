module
public import Proofs.graded_weight_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors.Affine
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.graded_valuation_witt_vectors.mv_polynomial_weighted_filtration
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)

section affine
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s n : ℕ}

variable (p K s n) in
def affine_embedding_option_fin : main_hypothesis_structure_valuation_geometric_conditions_2 p (Option (Fin s)) (witt_mv_polynomial K n (Fin s)) := fun o => o.elim 1 (teichm_ller_lift p _ K)

variable (K s n) in
abbrev affine_space_type_affine_witt_filtration : Type := computable_with_exp_bound (witt_mv_polynomial K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
abbrev negation_map : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (affine_space_type_affine_witt_filtration K s n) := valuation_weight_filtration.weight_filtration_valuation_weight_filtration _ fun v => -weight_power_map p v

variable (p K s n) in
abbrev conditional_negation_map : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (affine_space_type_affine_witt_filtration K s n) :=
  filter_ideal_mv_poly K (weight_power_map p) fun v : tree_node_tree_pullback_submodule (fun _ : Option (Fin s) => n) =>
    if v.1.1 = none then 0 else weight_power_map p v

variable (K s) in
def specialized_aeval : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K := aeval fun o => o.elim 1 X

theorem weight_negation_affine_witt_filtration {ι : Type} {dep : ι → ℕ} (a : grid_index_type dep) :
    Finsupp.weight (fun v => -weight_power_map p v) a = -Finsupp.weight (weight_power_map p) a := by
  have h := weight_scaled_by_constant (-1) (weight_power_map p) a
  simp only [neg_one_mul] at h
  exact h

theorem negation_map_in_kernel (f : affine_space_type_affine_witt_filtration K s n) : f ∈ (negation_map p K s n).F 0 := by
  refine valuation_weight_filtration.weight_filtration_mem_iff.2 fun a _ => ?_
  rw [weight_negation_affine_witt_filtration]
  linarith [p_weight_nonneg (p := p) a]

theorem affine_fiber_weight_bound {f : affine_space_type_affine_witt_filtration K s n} {x : ℤ} (hf : f ∈ (negation_map p K s n).F x)
    {a : grid_index_type fun _ : Option (Fin s) => n} (ha : a ∈ f.support) : -x ≤ Finsupp.weight (weight_power_map p) a := by
  have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 hf a ha
  rw [weight_negation_affine_witt_filtration] at h1
  linarith

theorem algebra_map_in_affine_fiber_zero (c : K) : algebraMap K (affine_space_type_affine_witt_filtration K s n) c ∈ (negation_map p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _

theorem algebra_map_in_homogeneous_fiber_zero (c : K) : algebraMap K (affine_space_type_affine_witt_filtration K s n) c ∈ (conditional_negation_map p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact constant_in_filtered_subring (valuation_weight_filtration.constant_in_weight_filtration_zero _ _)

theorem affine_frobenius_none (o : Option (Fin s)) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (negation_map p K s n) (-1) m (teichm_ller_lift p (fun _ : Option (Fin s) => n) (witt_mv_polynomial K n (Fin s)) o) :=
  witt_poly_component_bound _ o m fun v _ => by
    rw [neg_one_mul]
    exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration _ v

theorem homogeneous_frobenius_none (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (conditional_negation_map p K s n) 0 m (teichm_ller_lift p (fun _ : Option (Fin s) => n) (witt_mv_polynomial K n (Fin s)) none) :=
  witt_poly_component_bound _ none m fun v boolean_component_weight => by
    have h := var_in_filtration_level (K := K) (wz := weight_power_map (dep := fun _ : Fin s => n) p)
      (ws := fun v : tree_node_tree_pullback_submodule (fun _ : Option (Fin s) => n) => if v.1.1 = none then 0 else weight_power_map p v) v
    simp only [boolean_component_weight, if_true] at h
    rw [zero_mul]
    exact h

theorem homogeneous_frobenius_some (l : Fin s) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (conditional_negation_map p K s n) 1 m (teichm_ller_lift p (fun _ : Option (Fin s) => n) (witt_mv_polynomial K n (Fin s)) (some l)) :=
  witt_poly_component_bound _ (some l) m fun v boolean_component_weight => by
    have h := var_in_filtration_level (K := K) (wz := weight_power_map (dep := fun _ : Fin s => n) p)
      (ws := fun v : tree_node_tree_pullback_submodule (fun _ : Option (Fin s) => n) => if v.1.1 = none then 0 else weight_power_map p v) v
    simp only [boolean_component_weight, reduceCtorEq, if_false] at h
    rw [one_mul]
    exact h

theorem affine_frobenius_map_witt (w : WittVector p (witt_mv_polynomial K n (Fin s))) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (negation_map p K s n) 0 m (WittVector.map (C : witt_mv_polynomial K n (Fin s) →+* affine_space_type_affine_witt_filtration K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _

theorem homogeneous_frobenius_map_teichmuller (l : Fin s) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (conditional_negation_map p K s n) 1 m
      (WittVector.map (C : witt_mv_polynomial K n (Fin s) →+* affine_space_type_affine_witt_filtration K s n) (teichm_ller_lift p (fun _ : Fin s => n) K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine constant_in_filtered_subring ?_
  by_cases hj : j < n
  · have hc : (teichm_ller_lift p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [teichm_ller_lift, hj]
    rw [hc]
    exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (weight_power_map p) _
  · have hc : (teichm_ller_lift p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [teichm_ller_lift, hj]
    rw [hc]
    exact zero_mem _

theorem ev_preserves_filtration_level_affine_witt_filtration_2 (hn : 0 < n) {A : witt_mv_polynomial K n (Option (Fin s))} {c : ℕ} (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c) :
    ev K _ (affine_embedding_option_fin p K s n) A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c := by
  refine mem_filtration_from_weight_bound hn ?_ le_rfl
  unfold ev
  refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight _ (valuation_weight_filtration.weight_filtration_monotone _) (fun a => ?_) (weight_power_map p) _ _ A (fun v _ => ?_)
    fun a ha => weight_bound_from_coeff hn (mem_closed_sublevel_iff.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      show (1 : WittVector p (witt_mv_polynomial K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact valuation_weight_filtration.weight_filtration_monotone _ (by simp [weight_power_map]) (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (weight_power_map p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      show (teichm_ller_lift p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (teichm_ller_lift p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [teichm_ller_lift, hj]
      rw [hc]
      exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (weight_power_map p) _

theorem ev_commutes_with_restriction (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (affine_embedding_option_fin p K s n) (map_stab p (fun _ : Option (Fin s) => n) K f) =
      map_stab p (fun _ : Fin s => n) K (specialized_aeval K s f) := by
  have h : (ev K _ (affine_embedding_option_fin p K s n)).comp (map_stab p (fun _ : Option (Fin s) => n) K) =
      (map_stab p (fun _ : Fin s => n) K).comp (specialized_aeval K s) := by
    refine algHom_ext fun o => ?_
    have boolean_component_weight : (teichm_ller_lift p (fun _ : Option (Fin s) => n) K o).coeff 0 = X (weighted_degree_support.app_bot (fun _ => hn) o) := by
      rw [← weighted_degree_support.coeff_variable_eq_X (p := p) (A := K) (weighted_degree_support.app_bot (fun _ => hn) o)]
      rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, map_stab, aeval_X, map_pow, boolean_component_weight, ev_X_eq_coeff]
    cases o with
    | none => simp [weighted_degree_support.app_bot, affine_embedding_option_fin, specialized_aeval]
    | some l => simp [weighted_degree_support.app_bot, affine_embedding_option_fin, specialized_aeval, map_stab]
  exact DFunLike.congr_fun h f

theorem restriction_as_aeval (f : MvPolynomial (Option (Fin s)) K) :
    specialized_aeval K s f = Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : specialized_aeval K s = ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars K).comp
      (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [specialized_aeval, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

theorem restriction_coefficient_formula (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (specialized_aeval K s f).coeff m = ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [restriction_as_aeval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

theorem weight_option_elim (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option,
    Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem restriction_nonzero_on_homogeneous {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) :
    specialized_aeval K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (specialized_aeval K s f).coeff a.some = 0 := by simp [hz]
  rw [restriction_coefficient_formula] at hc
  rw [Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra kernel_nonzero_3
    have h1 := hf kernel_nonzero_3
    have h2 := hf ha
    rw [← hae, weight_option_elim] at h2
    rw [weight_option_elim] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot] <;> simp

theorem restriction_total_degree_bound {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    (specialized_aeval K s f).totalDegree ≤ δ := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hc := mem_support_iff.1 hm
  rw [restriction_coefficient_formula] at hc
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have h1 := hf hi
  rw [weight_option_elim] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

theorem derivation_expansion_with_filtration {k N : ℕ} (hN : 0 < N) {Q : witt_mv_polynomial K n (Fin s)} {Qs : witt_mv_polynomial K n (Option (Fin s))}
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : grid_index_type fun _ : Option (Fin s) => n) (hI : Finsupp.weight (weight_power_map p) I < N) :
    ∃ (t : Finset (grid_index_type fun _ : Fin s => n)) (c : (grid_index_type fun _ : Fin s => n) → witt_mv_polynomial K n (Fin s)),
      ev K _ (affine_embedding_option_fin p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (weight_power_map p) J ≤ Finsupp.weight (weight_power_map p) I ∧
        c J ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (weight_power_map p)).F (Finsupp.weight (weight_power_map p) J) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : main_hypothesis_structure_valuation_geometric_conditions_2 p (Option (Fin s)) (affine_space_type_affine_witt_filtration K s n), e = teichm_ller_lift p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin s) (affine_space_type_affine_witt_filtration K s n), z = main_hypothesis_structure_valuation_geometric_conditions_2.map C (teichm_ller_lift p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (affine_space_type_affine_witt_filtration K s n), u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i :=
    ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (affine_space_type_affine_witt_filtration K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin s) (affine_space_type_affine_witt_filtration K s n), y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, existence_special_eigenvector⟩ : ∃ pt : main_hypothesis_structure_valuation_geometric_conditions_2 p (Option (Fin s)) (affine_space_type_affine_witt_filtration K s n), pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (negation_map p K s n).F := valuation_weight_filtration.weight_filtration_monotone _
  have he1 : ∀ o, valuation_weight_filtration.coeff_in_filter_scaled (negation_map p K s n) (-1) (n - 1) (e o) := fun o => by
    rw [he]; exact affine_frobenius_none o _
  have norm_nonneg_z : ∀ j, valuation_weight_filtration.coeff_in_filter_scaled (negation_map p K s n) 0 (n - 1) (z j) := fun j => by
    rw [hz]; exact affine_frobenius_map_witt _ _
  have h_coeff_in_filter_3 : valuation_weight_filtration.coeff_in_filter_scaled (conditional_negation_map p K s n) 0 (n - 1) (e none) := by
    rw [he]; exact homogeneous_frobenius_none _
  have h_coeff_in_filter : ∀ j, valuation_weight_filtration.coeff_in_filter_scaled (conditional_negation_map p K s n) 1 (n - 1) (e (some j)) := fun j => by
    rw [he]; exact homogeneous_frobenius_some j _
  have hzJ : ∀ j, valuation_weight_filtration.coeff_in_filter_scaled (conditional_negation_map p K s n) 1 (n - 1) (z j) := fun j => by
    rw [hz]; exact homogeneous_frobenius_map_teichmuller j _
  have hu1 : valuation_weight_filtration.coeff_in_filter_scaled (negation_map p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine valuation_weight_filtration.coeff_in_filter_scaled.derivation_finite_sum_bound fun i _ => valuation_weight_filtration.coeff_in_filter_scaled.mono m1 ((he1 none).val_le_neg.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : valuation_weight_filtration.coeff_in_filter_scaled (negation_map p K s n) 0 (n - 1) u := by
    have h := (valuation_weight_filtration.coeff_in_filter_scaled.one_2 (Φ := negation_map p K s n) (m := n - 1)).add (hu1.mono m1 (by norm_num))
    have h2 : (1 : WittVector p (affine_space_type_affine_witt_filtration K s n)) + (u - 1) = u := by ring
    rwa [h2] at h
  have u_in_recurrence : valuation_weight_filtration.coeff_in_filter_scaled (conditional_negation_map p K s n) 0 (n - 1) u := by
    rw [hu]
    exact valuation_weight_filtration.coeff_in_filter_scaled.derivation_finite_sum_bound fun i _ => (h_coeff_in_filter_3.val_le_neg.pow i).approx_eq_gamma (mul_zero _)
  have hxJ : valuation_weight_filtration.coeff_in_filter_scaled (conditional_negation_map p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (valuation_weight_filtration.coeff_in_filter_scaled.one_2 (Φ := conditional_negation_map p K s n) (m := n - 1)).add h_coeff_in_filter_3
  have eta_le_one_2 : ∀ j, valuation_weight_filtration.coeff_in_filter_scaled (negation_map p K s n) (-1) (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((norm_nonneg_z j).mul hu1).approx_eq_gamma (by norm_num)).add (((he1 (some j)).mul hu0).approx_eq_gamma (by norm_num))
  have h_eta_j : ∀ j, valuation_weight_filtration.coeff_in_filter_scaled (conditional_negation_map p K s n) 1 (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (h_coeff_in_filter j)).mul u_in_recurrence).approx_eq_gamma (add_zero _)).add (hzJ j).val_le_neg
  have h_geom_sum : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx]
    have h := geom_sum_mul_neg (-e none) (M + 1)
    rwa [sub_neg_eq_add] at h
  obtain ⟨d, hd⟩ : ∃ d : main_hypothesis_structure_valuation_geometric_conditions_2 p (Option (Fin s)) (affine_space_type_affine_witt_filtration K s n), d = main_hypothesis_structure_valuation_geometric_conditions_2.map C (affine_embedding_option_fin p K s n) + e - pt :=
    ⟨_, rfl⟩
  have h_d_in_ideal : ∀ o, valuation_weight_filtration.coeff_in_filter_scaled (negation_map p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    intro o
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, existence_special_eigenvector, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, main_hypothesis_structure_valuation_geometric_conditions_2.map, affine_embedding_option_fin, map_one]
        ring
      rw [h0]
      exact valuation_weight_filtration.coeff_in_filter_scaled.zero_2
    | some j =>
      have h_val_cj_eq_cprime : main_hypothesis_structure_valuation_geometric_conditions_2.map C (affine_embedding_option_fin p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, existence_special_eigenvector, Pi.sub_apply, Pi.add_apply, Option.elim_some, h_val_cj_eq_cprime, hy]
        linear_combination (-(z j + e (some j))) * h_geom_sum
      rw [h0]
      exact (((norm_nonneg_z j).add ((he1 (some j)).mono m1 (by norm_num))).mul ((he1 none).val_le_neg.pow (M + 1))).approx_eq_gamma
        (by push_cast; ring)
  have h1 : ev K _ (affine_embedding_option_fin p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = main_hypothesis_structure_valuation_geometric_conditions_2.map C (affine_embedding_option_fin p K s n) + e := by rw [hd]; abel
    rw [hs, he, ev_coeff_shifted_monomial]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have hs : (frobenius_composition p _ K Qs).support ⊆ insert 0 (frobenius_composition p _ K Qs).support := Finset.subset_insert _ _
    have eval_sum_result : ev K _ d (monomial (0 : grid_index_type fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev, aeval_monomial]
    rw [truncated_binomial_matrix pt d Qs hs, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), MvPolynomial.coeff_add, diameter_zero,
      Module.End.one_apply, eval_sum_result, mul_one]
    have hmem : (∑ J ∈ (insert 0 (frobenius_composition p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈ (negation_map p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J left_kernel_of_one_minus_eps => ?_
      have hm := eval_monomial_in_filter (negation_map p K s n) m1 algebra_map_in_affine_fiber_zero h_d_in_ideal J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (weight_power_map p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := p_weight_pos (p := p) (Finset.ne_of_mem_erase left_kernel_of_one_minus_eps)
        nlinarith
      have h := (negation_map p K s n).mul (negation_map_in_kernel (ev K _ pt (D p K J Qs))) (m1 hle hm)
      rwa [zero_add] at h
    have norm_nonneg_z : (∑ J ∈ (insert 0 (frobenius_composition p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)).coeff I = 0 := by
      by_contra kernel_nonzero_3
      have := affine_fiber_weight_bound hmem (mem_support_iff.2 kernel_nonzero_3)
      push_cast at this hI
      omega
    rw [norm_nonneg_z, add_zero]
  have h4 : ev K _ y Q = ∑ J ∈ (frobenius_composition p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    have hyz : y = z + (y - z) := by abel
    conv_lhs => rw [hyz]
    rw [truncated_binomial_matrix z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, ev_map_C_commutes, ev_teichmuller_id]
  refine ⟨(frobenius_composition p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, existence_special_eigenvector, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have term_uvyctm : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (conditional_negation_map p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (conditional_negation_map p K s n).F 0 := by
        have := hxJ 0 (Nat.zero_le _)
        rwa [zero_mul] at this
      have := valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.pow _ (valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.pow _ h0 (p ^ (n - 1))) (n * k)
      rwa [mul_zero, mul_zero] at this
    have h_nonneg_product_11 := eval_monomial_in_filter (conditional_negation_map p K s n) graded_valuation_monotone algebra_map_in_homogeneous_fiber_zero h_eta_j J
    have aux_hypothesis := eval_monomial_in_filter (negation_map p K s n) m1 algebra_map_in_affine_fiber_zero eta_le_one_2 J
    have h_fderiv_product := (conditional_negation_map p K s n).mul term_uvyctm h_nonneg_product_11
    have neg_mul_in_kernel := (negation_map p K s n).mul (negation_map_in_kernel ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) aux_hypothesis
    refine ⟨?_, ?_⟩
    · have := affine_fiber_weight_bound neg_mul_in_kernel (mem_support_iff.2 hc)
      linarith
    · have hc' := h_fderiv_product I
      refine valuation_weight_filtration.weight_filtration_monotone _ ?_ hc'
      have : 0 ≤ Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : Option (Fin s) => n) =>
          if v.1.1 = none then 0 else weight_power_map p v) I := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.sum_nonneg fun v _ => by
          split_ifs <;> simp only [weight_power_map, nsmul_eq_mul] <;> positivity
      linarith

end affine

end bounded_height_framework.V.graded_valuation_witt_vectors.Affine

namespace bounded_height_framework.V.graded_valuation_witt_vectors
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.graded_valuation_witt_vectors.mv_polynomial_weighted_filtration bounded_height_framework.V.graded_valuation_witt_vectors.Affine
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)

theorem implies_polynomial_decomposition_graded_valuation_witt_vectors_3 : implies_polynomial_decomposition_graded_valuation_witt_vectors_2 := by
  intro clear s n k hn
  obtain ⟨κ, hκ⟩ := main_degree_bound_existence_graded_ideal_witt_constructions ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q h_log_height_nonneg_2 h_top_le_preimage => ?_⟩
  classical
  obtain ⟨Qs, nonvanishing, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := clear p K (Fin s) n k Q hn h_top_le_preimage
  have h_alg_indep_ext : ev K _ (affine_embedding_option_fin p K s n) Qs = Q := by
    have h1 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (witt_mv_polynomial K n (Fin s)) 1 (teichm_ller_lift p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, ev_teichmuller_id] at h1
    exact h1
  have h_qs_ne_zero : Qs ≠ 0 := fun h => h_log_height_nonneg_2 (by rw [← h_alg_indep_ext, h, map_zero])
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hhom, height_discriminant, h_mem_ideal_3⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s))
    (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) h_qs_ne_zero nonvanishing le_rfl
  have h_deformation := filtration_membership_span_decomposition nonvanishing (algebra_map_homogeneous_degree_bound (fun _ => hn) hhom) h_mem_ideal_3
  obtain ⟨G, hG⟩ : ∃ G : Set (witt_mv_polynomial K n (Fin s)), G = {x | ∃ J : grid_index_type fun _ : Fin s => n,
      dual_vector_sum_formula p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} := ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : grid_index_type fun _ : Option (Fin s) => n, dual_vector_sum_formula p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (affine_embedding_option_fin p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    intro I hI A hA
    have hI' : dual_vector_sum_formula p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := weight_bound_from_coeff (p := p) hn hI'
    obtain ⟨t, c, exp_nilpotent_intertiner, hc⟩ := derivation_expansion_with_filtration (k := k) (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1)
      (Nat.succ_pos _) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat I (by push_cast at hw ⊢; linarith)
    rw [map_mul, exp_nilpotent_intertiner, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_extra_2 : c J = 0
    · rw [h_extra_2, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J h_extra_2
    have hA' : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (κ : ℝ) := mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hA a ha).trans (by exact_mod_cast height_discriminant)
    have h1 : c J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := mem_filtration_from_weight_bound hn hcF (hJI.trans hw)
    have h2 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 (ev_preserves_filtration_level_affine_witt_filtration_2 hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (coeff_bound_from_weight hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (affine_embedding_option_fin p K s n) A, mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (affine_embedding_option_fin p K s n) (map_stab p (fun _ : Option (Fin s) => n) K h) ∈ Submodule.span K G := by
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (affine_embedding_option_fin p K s n)).toLinearMap)).2 ?_ h_deformation
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [ev_commutes_with_restriction hn] at hσ
  subst hG
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : grid_index_type fun _ : Fin s => n, dual_vector_sum_formula p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : witt_mv_polynomial K n (Fin s)) = A * D p K J Q := by
    intro i
    exact (g i).2
  choose J left_kernel_of_one_minus_eps A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, specialized_aeval K s h, restriction_nonzero_on_homogeneous hhom height_bound_with_discriminant_height_and_lattice_definitions,
    (restriction_total_degree_bound hhom).trans (height_discriminant.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨left_kernel_of_one_minus_eps i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end bounded_height_framework.V.graded_valuation_witt_vectors

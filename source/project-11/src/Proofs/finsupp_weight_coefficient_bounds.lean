import Proofs.mv_polynomial_weight_filtration
import Proofs.hensel_lifting_norm

noncomputable section

namespace multivariate_polynomial_homogeneous.hensel_lifting_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open number_field_height_closure (witt_polynomial_ring algebraic_hypotheses)

section weights
variable {p : ℕ} [Fact p.Prime]

private theorem finsupp_weight_scalar_mul_hensel_lifting_filtration {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, mul_left_comm]

theorem weight_bound_from_coeff_sum {ι : Type} {n : ℕ} (hn : 0 < n) {a : grid_index_type fun _ : ι => n}
    {c : ℕ} (h : field_extension_degree p 1 a ≤ c) : Finsupp.weight (weight_of_element p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  exact_mod_cast (valuation_le_iff_scaled_le hn a c).1 h

theorem coeff_sum_bound_from_weight {ι : Type} {n : ℕ} (hn : 0 < n) {a : grid_index_type fun _ : ι => n}
    {c : ℕ} (h : Finsupp.weight (weight_of_element p) a ≤ c * (p : ℤ) ^ (n - 1)) : field_extension_degree p 1 a ≤ c :=
  (valuation_le_iff_scaled_le hn a c).2 (by exact_mod_cast h)

end weights

section affine
variable {p : ℕ} {K : Type} [Field K] {s n : ℕ}

variable (K s n) in
private abbrev option_fin_index_type : Type := computable_with_exp_bound (witt_polynomial_ring K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
private abbrev neg_weight_function : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (option_fin_index_type K s n) :=
  valuation_weight_filtration.weight_filtration_valuation_weight_filtration _ fun v => -weight_of_element p v

variable (p s n) in
private def conditional_weight_value (v : tree_node_tree_pullback_submodule fun _ : Option (Fin s) => n) : ℤ :=
  if v.1.1 = none then 0 else weight_of_element p v

variable (p K s n) in
private abbrev negative_weight_finsupp : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (option_fin_index_type K s n) :=
  filtration_from_ball (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (weight_of_element p)) (-Finsupp.weight (conditional_weight_value p s n))

variable (K s) in
def alg_hom_option_elim : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K :=
  aeval fun o => o.elim 1 X

private theorem weight_bound_in_filtration {f : option_fin_index_type K s n} {x : ℤ}
    (hf : f ∈ (neg_weight_function p K s n).F x) {a : grid_index_type fun _ : Option (Fin s) => n}
    (ha : a ∈ f.support) : -x ≤ Finsupp.weight (weight_of_element p) a := by
  have h := valuation_weight_filtration.weight_filtration_mem_iff.1 hf a ha
  have := finsupp_weight_scalar_mul_hensel_lifting_filtration (-1) (weight_of_element p) a
  simp only [neg_one_mul] at this
  rw [this] at h
  linarith

private theorem algebraMap_in_filtration_zero_hensel_lifting_filtration (c : K) :
    algebraMap K (option_fin_index_type K s n) c ∈ (neg_weight_function p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _

private theorem algebraMap_in_alt_filtration_zero (c : K) :
    algebraMap K (option_fin_index_type K s n) c ∈ (negative_weight_finsupp p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact transformed_filter_membership _ (valuation_weight_filtration.constant_in_weight_filtration_zero _ _)

private theorem weight_nonneg_hensel_lifting_filtration (a : grid_index_type fun _ : Option (Fin s) => n) :
    0 ≤ Finsupp.weight (conditional_weight_value p s n) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  unfold conditional_weight_value weight_of_element
  split_ifs <;> positivity

variable [Fact p.Prime]

variable (p K s n) in
def witt_map_option_elim : witt_vector_family p (Option (Fin s)) (witt_polynomial_ring K n (Fin s)) :=
    fun o => o.elim 1 (teichm_ller_lift p _ K)

omit [Fact p.Prime] in
private theorem frobenius_in_filtration_zero (f : option_fin_index_type K s n) :
    f ∈ (neg_weight_function p K s n).F 0 := by
  refine valuation_weight_filtration.weight_filtration_mem_iff.2 fun a _ => ?_
  have := finsupp_weight_scalar_mul_hensel_lifting_filtration (-1) (weight_of_element p) a
  simp only [neg_one_mul] at this
  rw [this]
  linarith [p_weight_nonneg (p := p) a]

omit [Fact p.Prime] in
private theorem vs_coeff_neg_one_option (o : Option (Fin s)) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (neg_weight_function p K s n) (-1) m (teichm_ller_lift p _ (witt_polynomial_ring K n (Fin s)) o) :=
  indicator_divisibility _ o m fun v _ => by
    rw [neg_one_mul]
    exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration _ v

omit [Fact p.Prime] in
private theorem vs_coeff_zero_none (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (negative_weight_finsupp p K s n) 0 m (teichm_ller_lift p _ (witt_polynomial_ring K n (Fin s)) none) :=
  indicator_divisibility _ none m fun v boolean_component_weight => transformed_filter_contains_scaled_element v (by simp [Finsupp.weight_single, conditional_weight_value, boolean_component_weight])

omit [Fact p.Prime] in
private theorem vs_coeff_one_some (l : Fin s) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (negative_weight_finsupp p K s n) 1 m (teichm_ller_lift p _ (witt_polynomial_ring K n (Fin s)) (some l)) :=
  indicator_divisibility _ (some l) m fun v boolean_component_weight => transformed_filter_contains_scaled_element v
    (by simp [Finsupp.weight_single, conditional_weight_value, boolean_component_weight, weight_of_element])

private theorem vs_coeff_zero_map_witt (w : WittVector p (witt_polynomial_ring K n (Fin s))) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (neg_weight_function p K s n) 0 m
      (WittVector.map (C : witt_polynomial_ring K n (Fin s) →+* option_fin_index_type K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _

private theorem vs_coeff_one_map_teichmuller (l : Fin s) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (negative_weight_finsupp p K s n) 1 m
      (WittVector.map (C : witt_polynomial_ring K n (Fin s) →+* option_fin_index_type K s n) (teichm_ller_lift p _ K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine transformed_filter_membership _ ?_
  by_cases hj : j < n
  · have hc : (teichm_ller_lift p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [teichm_ller_lift, hj]
    rw [hc]
    exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (weight_of_element p) _
  · have hc : (teichm_ller_lift p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [teichm_ller_lift, hj]
    rw [hc]
    exact zero_mem _

theorem ev_preserves_ghost_component (hn : 0 < n) {A : witt_polynomial_ring K n (Option (Fin s))} {c : ℕ}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c) : ev K _ (witt_map_option_elim p K s n) A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c := by
  refine filtration_membership_from_weight_bound hn ?_ le_rfl
  unfold ev
  refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight _ (valuation_weight_filtration.weight_filtration_monotone _) (fun a => ?_) (weight_of_element p) _ _ A (fun v _ => ?_)
    fun a ha => weight_bound_from_coeff_sum hn (mem_closed_sublevel_iff.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      change (1 : WittVector p (witt_polynomial_ring K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact valuation_weight_filtration.weight_filtration_monotone _ (by simp [weight_of_element]) (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (weight_of_element p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      change (teichm_ller_lift p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (teichm_ller_lift p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [teichm_ller_lift, hj]
      rw [hc]
      exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (weight_of_element p) _

theorem ev_commutes_with_artin_schreier (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (witt_map_option_elim p K s n) (map_stab p (fun _ : Option (Fin s) => n) K f) =
      map_stab p (fun _ : Fin s => n) K (alg_hom_option_elim K s f) := by
  have h : (ev K _ (witt_map_option_elim p K s n)).comp (map_stab p (fun _ : Option (Fin s) => n) K) =
      (map_stab p (fun _ : Fin s => n) K).comp (alg_hom_option_elim K s) := by
    refine algHom_ext fun o => ?_
    have boolean_component_weight : (teichm_ller_lift p (fun _ : Option (Fin s) => n) K o).coeff 0 =
        X (weighted_degree_support.app_bot (fun _ => hn) o) :=
      weighted_degree_support.coeff_of_witt_poly (p := p) (A := K) (weighted_degree_support.app_bot (fun _ => hn) o)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, map_stab, aeval_X, map_pow, boolean_component_weight, ev_witt_X_is_coeff]
    cases o <;> simp [weighted_degree_support.app_bot, witt_map_option_elim, alg_hom_option_elim, map_stab]
  exact DFunLike.congr_fun h f

private theorem option_elim_as_aeval (f : MvPolynomial (Option (Fin s)) K) :
    alg_hom_option_elim K s f =
      Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : alg_hom_option_elim K s =
      ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars
        K).comp (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [alg_hom_option_elim, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

private theorem poly_coeff_dehomogenize (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (alg_hom_option_elim K s f).coeff m =
      ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [option_elim_as_aeval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

private theorem finsupp_weight_option_elim (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fintype.sum_option, Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem homogeneous_nonzero_dehomogenization {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) : alg_hom_option_elim K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (alg_hom_option_elim K s f).coeff a.some = 0 := by simp [hz]
  rw [poly_coeff_dehomogenize, Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra kernel_nonzero
    have h1 := hf kernel_nonzero
    have h2 := hf ha
    rw [← hae, finsupp_weight_option_elim] at h2
    rw [finsupp_weight_option_elim] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot]
    simp

theorem dehomogenization_totalDegree_bound {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : (alg_hom_option_elim K s f).totalDegree ≤ δ := by
  classical
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (poly_coeff_dehomogenize f m ▸ mem_support_iff.1 hm)
  have h1 := hf hi
  rw [finsupp_weight_option_elim] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

theorem witt_vector_evaluation_decomposition_hensel_lifting_filtration {k : ℕ} {Q : witt_polynomial_ring K n (Fin s)}
    {Qs : witt_polynomial_ring K n (Option (Fin s))}
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : witt_vector_family p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs =
        (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : grid_index_type fun _ : Option (Fin s) => n) :
    ∃ (t : Finset (grid_index_type fun _ : Fin s => n))
      (c : (grid_index_type fun _ : Fin s => n) → witt_polynomial_ring K n (Fin s)),
      ev K _ (witt_map_option_elim p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (weight_of_element p) J ≤ Finsupp.weight (weight_of_element p) I ∧
        c J ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (weight_of_element p)).F (Finsupp.weight (weight_of_element p) J) := by
  classical
  obtain ⟨M, hI⟩ : ∃ M : ℕ, Finsupp.weight (weight_of_element p) I < M + 1 :=
    ⟨(Finsupp.weight (weight_of_element p) I).toNat, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : witt_vector_family p (Option (Fin s)) (option_fin_index_type K s n), e = teichm_ller_lift p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : witt_vector_family p (Fin s) (option_fin_index_type K s n), z = witt_vector_family.map C (teichm_ller_lift p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (option_fin_index_type K s n),
      u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (option_fin_index_type K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : witt_vector_family p (Fin s) (option_fin_index_type K s n),
      y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, existence_special_eigenvector⟩ : ∃ pt : witt_vector_family p (Option (Fin s)) (option_fin_index_type K s n),
      pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (neg_weight_function p K s n).F := valuation_weight_filtration.weight_filtration_monotone _
  have he1 (o) : valuation_weight_filtration.coeff_in_filter_scaled (neg_weight_function p K s n) (-1) (n - 1) (e o) := he ▸ vs_coeff_neg_one_option o _
  have norm_nonneg_z (j) : valuation_weight_filtration.coeff_in_filter_scaled (neg_weight_function p K s n) 0 (n - 1) (z j) := hz ▸ vs_coeff_zero_map_witt _ _
  have h_coeff_in_filter_4 : valuation_weight_filtration.coeff_in_filter_scaled (negative_weight_finsupp p K s n) 0 (n - 1) (e none) := he ▸ vs_coeff_zero_none _
  have h_coeff_in_filter (j) : valuation_weight_filtration.coeff_in_filter_scaled (negative_weight_finsupp p K s n) 1 (n - 1) (e (some j)) :=
    he ▸ vs_coeff_one_some j _
  have hzJ (j) : valuation_weight_filtration.coeff_in_filter_scaled (negative_weight_finsupp p K s n) 1 (n - 1) (z j) := hz ▸ vs_coeff_one_map_teichmuller j _
  have hu1 : valuation_weight_filtration.coeff_in_filter_scaled (neg_weight_function p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun i _ => valuation_weight_filtration.coeff_in_filter_scaled.mono m1 ((he1 none).tag_negate.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : valuation_weight_filtration.coeff_in_filter_scaled (neg_weight_function p K s n) 0 (n - 1) u := by
    have h := (valuation_weight_filtration.coeff_in_filter_scaled.one_2 (Φ := neg_weight_function p K s n) (m := n - 1)).add
      (hu1.mono m1 (by norm_num))
    rwa [add_sub_cancel] at h
  have u_in_recurrence : valuation_weight_filtration.coeff_in_filter_scaled (negative_weight_finsupp p K s n) 0 (n - 1) u := by
    rw [hu]
    exact valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun i _ => (h_coeff_in_filter_4.tag_negate.pow i).approx_eq_gamma (mul_zero _)
  have hxJ : valuation_weight_filtration.coeff_in_filter_scaled (negative_weight_finsupp p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (valuation_weight_filtration.coeff_in_filter_scaled.one_2 (Φ := negative_weight_finsupp p K s n) (m := n - 1)).add h_coeff_in_filter_4
  have eta_le_one (j) : valuation_weight_filtration.coeff_in_filter_scaled (neg_weight_function p K s n) (-1) (n - 1) ((y - z) j) := by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((norm_nonneg_z j).mul hu1).approx_eq_gamma (by norm_num)).add
      (((he1 (some j)).mul hu0).approx_eq_gamma (by norm_num))
  have h_eta_j (j) : valuation_weight_filtration.coeff_in_filter_scaled (negative_weight_finsupp p K s n) 1 (n - 1) ((y - z) j) := by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (h_coeff_in_filter j)).mul u_in_recurrence).approx_eq_gamma (add_zero _)).add (hzJ j).tag_negate
  have h_geom_sum : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx, ← sub_neg_eq_add 1 (e none)]
    exact geom_sum_mul_neg (-e none) (M + 1)
  obtain ⟨d, hd⟩ : ∃ d : witt_vector_family p (Option (Fin s)) (option_fin_index_type K s n),
      d = witt_vector_family.map C (witt_map_option_elim p K s n) + e - pt := ⟨_, rfl⟩
  have h_d_in_ideal (o) : valuation_weight_filtration.coeff_in_filter_scaled (neg_weight_function p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, existence_special_eigenvector, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, witt_vector_family.map,
          witt_map_option_elim, map_one]
        ring
      rw [h0]
      exact valuation_weight_filtration.coeff_in_filter_scaled.zero_2
    | some j =>
      have h_val_cj_eq_cprime : witt_vector_family.map C (witt_map_option_elim p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, existence_special_eigenvector, Pi.sub_apply, Pi.add_apply, Option.elim_some, h_val_cj_eq_cprime, hy]
        linear_combination (-(z j + e (some j))) * h_geom_sum
      rw [h0]
      exact (((norm_nonneg_z j).add ((he1 (some j)).mono m1 (by norm_num))).mul
        ((he1 none).tag_negate.pow (M + 1))).approx_eq_gamma (by push_cast; ring)
  have h1 : ev K _ (witt_map_option_elim p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = witt_vector_family.map C (witt_map_option_elim p K s n) + e := by rw [hd]; abel
    rw [hs, he, ev_coeff_shifted]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have eval_sum_result : ev K _ d (monomial (0 : grid_index_type fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev]
    rw [truncated_binomial_matrix pt d Qs (Finset.subset_insert 0 _),
      ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), diameter_zero,
      Module.End.one_apply, eval_sum_result, mul_one]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_eq_left]
    have hmem : (∑ J ∈ (insert 0 (frobenius_composition p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈
          (neg_weight_function p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J left_kernel_of_one_minus_eps => ?_
      have hm := eval_monomial_in_filter _ m1 algebraMap_in_filtration_zero_hensel_lifting_filtration h_d_in_ideal J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (weight_of_element p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := weight_positive_hensel_lifting_filtration (p := p) (Finset.ne_of_mem_erase left_kernel_of_one_minus_eps)
        nlinarith
      simpa using (neg_weight_function p K s n).mul
        (frobenius_in_filtration_zero (ev K _ pt (D p K J Qs))) (m1 hle hm)
    by_contra kernel_nonzero
    have := weight_bound_in_filtration hmem (mem_support_iff.2 kernel_nonzero)
    push_cast at this hI
    omega
  have h4 : ev K _ y Q =
      ∑ J ∈ (frobenius_composition p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    conv_lhs => rw [← add_sub_cancel z y]
    rw [truncated_binomial_matrix z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, ev_map_C_commute, ev_teichmuller_id]
  refine ⟨(frobenius_composition p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, existence_special_eigenvector, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have term_rmpaer : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (negative_weight_finsupp p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (negative_weight_finsupp p K s n).F 0 := by simpa using hxJ 0 (Nat.zero_le _)
      simpa using valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.pow _ (valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.pow _ h0 (p ^ (n - 1))) (n * k)
    have h_nonneg_product_8 := eval_monomial_in_filter _ (transformed_filter_monotone (valuation_weight_filtration.weight_filtration_monotone _) _)
      algebraMap_in_alt_filtration_zero h_eta_j J
    have aux_hypothesis := eval_monomial_in_filter _ m1 algebraMap_in_filtration_zero_hensel_lifting_filtration eta_le_one J
    have h_fderiv_product := (negative_weight_finsupp p K s n).mul term_rmpaer h_nonneg_product_8
    have neg_mul_in_kernel := (neg_weight_function p K s n).mul
      (frobenius_in_filtration_zero ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) aux_hypothesis
    refine ⟨by linarith [weight_bound_in_filtration neg_mul_in_kernel (mem_support_iff.2 hc)], ?_⟩
    refine valuation_weight_filtration.weight_filtration_monotone _ ?_ (graded_valuation_membership_iff.1 h_fderiv_product I)
    have := weight_nonneg_hensel_lifting_filtration (p := p) I
    simp only [AddMonoidHom.neg_apply]
    linarith

end affine

theorem schmidt_type_decomposition (wit_vector_main_result : algebraic_hypotheses) (s n k : ℕ) (hn : 0 < n) :
    ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : witt_polynomial_ring K n (Fin s)), Q ≠ 0 →
        Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
        ∃ (m : ℕ) (J : Fin m → grid_index_type fun _ : Fin s => n) (A : Fin m → witt_polynomial_ring K n (Fin s))
          (h : MvPolynomial (Fin s) K), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          map_stab p _ K h = ∑ i, A i * D p K (J i) Q ∧
          ∀ i, field_extension_degree p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 e := by
  obtain ⟨κ, hκ⟩ := main_degree_bound_existence_graded_ideal_witt_constructions ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q h_log_height_nonneg_2 h_top_le_preimage => ?_⟩
  classical
  obtain ⟨Qs, nonvanishing, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := witt_frobenius_like_map wit_vector_main_result p K (Fin s) n k Q hn h_top_le_preimage
  have h_alg_indep_ext : ev K _ (witt_map_option_elim p K s n) Qs = Q := by
    have h := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (witt_polynomial_ring K n (Fin s)) 1 (teichm_ller_lift p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, ev_teichmuller_id] at h
    exact h
  have h_qs_ne_zero : Qs ≠ 0 := fun h => h_log_height_nonneg_2 (by rw [← h_alg_indep_ext, h, map_zero])
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hhom, height_discriminant, h_mem_ideal_2⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K
    (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) h_qs_ne_zero nonvanishing le_rfl
  have h_deformation := filtration_membership_span_decomposition nonvanishing (algebra_map_homogeneous_degree_bound (fun _ => hn) hhom) h_mem_ideal_2
  set G : Set (witt_polynomial_ring K n (Fin s)) := {x | ∃ J : grid_index_type fun _ : Fin s => n,
      field_extension_degree p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q}
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le n 1)
  have key (I : grid_index_type fun _ : Option (Fin s) => n)
      (hI : field_extension_degree p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ)) (A)
      (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ)) :
      ev K _ (witt_map_option_elim p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    have hw := weight_bound_from_coeff_sum (p := p) (c := 2 * ((s + 1) * (n - 1))) hn (by exact_mod_cast hI)
    obtain ⟨t, c, exp_nilpotent_intertiner, hc⟩ := witt_vector_evaluation_decomposition_hensel_lifting_filtration (k := k) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat I
    rw [map_mul, exp_nilpotent_intertiner, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_extra_2 : c J = 0
    · simp [h_extra_2]
    obtain ⟨hJI, hcF⟩ := hc J h_extra_2
    have hA' : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (κ : ℝ) :=
      mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hA a ha).trans (by exact_mod_cast height_discriminant)
    have h2 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (filtration_membership_from_weight_bound hn hcF (hJI.trans hw)) (ev_preserves_ghost_component hn hA')
    refine Submodule.subset_span ⟨J, (coeff_sum_bound_from_weight hn (hJI.trans hw)).trans
      (by exact_mod_cast hc0), c J * ev K _ (witt_map_option_elim p K s n) A,
      mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : map_stab p (fun _ : Fin s => n) K (alg_hom_option_elim K s h) ∈ Submodule.span K G := by
    rw [← ev_commutes_with_artin_schreier hn]
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (witt_map_option_elim p K s n)).toLinearMap)).2 ?_ h_deformation
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  choose J left_kernel_of_one_minus_eps A hA hgA using fun i => (g i).2
  refine ⟨m, J, fun i => f i • A i, alg_hom_option_elim K s h, homogeneous_nonzero_dehomogenization hhom height_bound_with_discriminant_height_and_lattice_definitions,
    (dehomogenization_totalDegree_bound hhom).trans (height_discriminant.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨left_kernel_of_one_minus_eps i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  exact Finset.sum_congr rfl fun i _ => by rw [hgA i, smul_mul_assoc]

end multivariate_polynomial_homogeneous.hensel_lifting_filtration

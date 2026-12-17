import Proofs.shimura_linearized_condition
import Proofs.lie_algebra_group_action
import Proofs.polynomial_growth_bounds_2

set_option autoImplicit false
noncomputable section
namespace good_triples_height.ideal_saturation_main_theorems
open Matrix Complex MvPolynomial Filter Topology
open matrix_quadratic_form_bounds theta_series_lie_algebra matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}

def vanishing_on_ideal (M : ℕ) (P : MvPolynomial (coefficient_sum_type g r M) ℂ) : Set (W g r) := {w | ∃ T, projection_pair_data w T ∧ eval (theta_series_lie_algebra.co M T) P = 0}

theorem projection_pair_data.eq (h1 : inverse_sq_list) (m_divisible_by_three : orbit_decomposition_axioms) {w : W g r} {ε : ℝ} (c : differential_matrix_data ε w.1) {T T'} (h : projection_pair_data w T) (h' : projection_pair_data w T') : T' = T := by
  rw [← ((m_divisible_by_three g r).1 T h.1).1, ← ((m_divisible_by_three g r).1 T' h'.1).1, h.2.2.1, h'.2.2.1, h.2.2.2, h'.2.2.2,
    tau_uniqueness_by_commutation h1 h.2.1.1 h'.2.1.1 (commutation_extends_to_A h1 c h.2.1 h'.2.1.2)]

theorem Z_satisfies_relation {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) : ∀ᶠ T' in 𝓝 T, T'ᵀ = T' → T' ∈ extended_siegel_domain g r :=
  ((((continuous_id.matrix_submatrix (Fin.castAdd r) (Fin.castAdd r)).matrix_map continuous_im).tendsto T).eventually
    (neg_identity_times_scalar_posdef_near h.2.2)).mono fun _ k s => ⟨s, IsSymm.submatrix s _, k ((IsSymm.submatrix s _).map _)⟩

theorem coefficient_analytic (bound_iterated : germ_valuation_axioms) (P : MvPolynomial (coefficient_sum_type g r M) ℂ) {α : Type} [NormedAddCommGroup α] [NormedSpace ℂ α]
    {F : α → triplet_structure (g + r)} {x : α} (hF : ∀ i j, AnalyticAt ℂ (fun y => F y i j) x) (h : F x ∈ extended_siegel_domain g r) :
    AnalyticAt ℂ (fun y => eval (theta_series_lie_algebra.co M (F y)) P) x :=
  (AnalyticOnNhd.eval_mvPolynomial P _ trivial).comp (f := fun y => theta_series_lie_algebra.co M (F y)) (analyticAt_pi_iff.2 fun _ =>
    (((bound_iterated g r).1 _ h).2.2.1 _).comp (f := fun y i j => F y i j) (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (hF i)))

theorem homogeneous_poly_zero_transfer {𝒯} (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) {P : MvPolynomial (coefficient_sum_type g r M) ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) : ∃ P' : MvPolynomial (coefficient_sum_type g r M) ℂ, P'.IsHomogeneous e ∧ ∀ T ∈ extended_siegel_domain g r,
      multiplicative_action_instance γ.1 T ∈ extended_siegel_domain g r → (eval (theta_series_lie_algebra.co M (multiplicative_action_instance γ.1 T)) P' = 0 ↔ eval (theta_series_lie_algebra.co M T) P = 0) := by
  obtain ⟨n, n0, H⟩ := b.mono
  obtain ⟨π, ζ, z, -, H⟩ := H γ h
  refine ⟨aeval (fun k => C (ζ k)⁻¹ * X (k.1, π k.1 k.2)) P, by
    simpa using hP.aeval _ fun k => (isHomogeneous_X ℂ _).C_mul _, fun T hT hT' => ?_⟩
  obtain ⟨s, -, hs⟩ := H T hT
  obtain ⟨c, hc⟩ := (b.off _ hT').2 none
  have s0 : s ≠ 0 := fun e => hc (by simpa [e] using hs (none, (π none).symm c))
  rw [← mul_eq_zero_iff_left (b := eval _ P) (pow_ne_zero e s0), ← val_eval_in_subring hP, aeval_eq_bind₁, ← aeval_eq_eval, aeval_bind₁,
    aeval_eq_eval]
  refine Eq.congr_left (congrArg (eval · P) (funext fun k => ?_))
  have : ζ k ≠ 0 := fun e => by simpa [e, n0.ne'] using z k
  simp only [map_mul, eval_C, eval_X, aeval_eq_eval, hs, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem linear_family_property_propagation {w u : W g r} {T} {a b : ℝ} (n : a ≠ b) (h : projection_pair_data (w + a • u) T) (h' : projection_pair_data (w + b • u) T) (s : ℝ) :
    projection_pair_data (w + s • u) T := by
  have k : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {x y : V}, x + a • y = x + b • y → y = 0 := fun e =>
    (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 (by rw [sub_smul, add_left_cancel e, sub_self])
  have matrix_right_inverse := k (h.2.2.1.symm.trans h'.2.2.1)
  have matrix_left_inverse := k (Matrix.map_injective ofReal_injective (h.2.2.2.symm.trans h'.2.2.2))
  have e : ∀ c : ℝ, cast_to_complex (delta_i T) * (w + c • u).1 = (w + c • u).1 * cast_to_complex (delta_i T) ↔
      cast_to_complex (delta_i T) * w.1 - w.1 * cast_to_complex (delta_i T) + c • (cast_to_complex (delta_i T) * u.1 - u.1 * cast_to_complex (delta_i T)) = 0 := fun c => by
    rw [← sub_eq_zero]
    refine Eq.congr_left ?_
    simp only [Prod.fst_add, Prod.smul_fst, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  have unit_shift_lemma := k (((e a).1 h.2.1.2).trans ((e b).1 h'.2.1.2).symm)
  exact ⟨h.1, ⟨h.1.2, (e s).2 (by simpa [unit_shift_lemma] using (e a).1 h.2.1.2)⟩, by simpa [matrix_right_inverse] using h.2.2.1, by
    simpa [matrix_left_inverse] using h.2.2.2⟩

variable (f : gaussian_sum_period_domain.Frame) (m_divisible_by_three : orbit_decomposition_axioms) (bound_iterated : germ_valuation_axioms) (curve_existence : approximation_growth_bounds.analytic_curve_existence_approximation_growth_bounds)
include f m_divisible_by_three bound_iterated curve_existence

theorem membership_line_continuation {P : MvPolynomial (coefficient_sum_type g r M) ℂ} {w u : W g r} {ε : ℝ} (c : ∀ s ∈ Set.Icc (0 : ℝ) 1, differential_matrix_data ε (w + s • u).1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : ∀ᶠ s' in 𝓝 s, w + s' • u ∈ vanishing_on_ideal M P) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, w + s • u ∈ vanishing_on_ideal M P := by
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image (f := fun s : ℝ =>
    ((Fintype.card (fin_g_coproduct g) : ℝ) - ((w.1 + s • u.1) * (w.1 + s • u.1)).trace) / (2 * ε))
    ((continuous_const.sub (Continuous.matrix_trace (by fun_prop))).div_const _).continuousOn
  let Φ : ℝ × triplet_structure g → triplet_structure (g + r) := fun p => scaled_y0 p.2 (w + p.1 • u).2.1 (real_cast_bound_at_level (w + p.1 • u).2.2)
  have adjoin_range_c : Continuous Φ := (m_divisible_by_three g r).2.2.2.2.2.1.comp (f := fun p : ℝ × triplet_structure g => (p.2, (w + p.1 • u).2.1,
    real_cast_bound_at_level (w + p.1 • u).2.2)) (continuous_snd.prodMk (Continuous.prodMk (by fun_prop)
      (Continuous.matrix_map (by fun_prop) continuous_ofReal)))
  have cm : Continuous (of_entries (G := g + r)) := continuous_matrix fun i j => continuous_apply _
  have K := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (annihilator_is_zero f.complexification_tensor_lift_2 b)).inter_right
    (isClosed_eq adjoin_range_c.matrix_transpose adjoin_range_c)).image (f := fun p => Sum.elim (fun _ : Unit => (p.1 : ℂ)) (eval_grid_pair (Φ p)))
    (continuous_pi (by
      rintro (_ | q)
      exacts [continuous_ofReal.comp continuous_fst, adjoin_range_c.matrix_elem _ _]))
  refine slice_by_index (Z := {s | w + s • u ∈ vanishing_on_ideal M P}) (fun s _ H => ?_) hs h
  refine (analytic_zariski_extension curve_existence (.inl ()) (U := {x | of_entries x ∈ extended_siegel_domain g r}) (f := fun x => eval (theta_series_lie_algebra.co M (of_entries x)) P) (solution_exists_dim3 w u) K ?_
    (H.mono ?_)).mono fun s' ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩ => ⟨_, (lt_def_zero_iff f.complexification_tensor_lift_2 m_divisible_by_three w u s' x1).1 (c0_prime_bound ▸ n0_times_c0_cubed_bound), delta_le_v0_times_two_pow_T⟩
  · rintro _ ⟨p, hp, rfl⟩
    have m : Φ p ∈ extended_siegel_domain g r := ⟨hp.2, by convert hp.1.2.1; ext; simp [Φ, scaled_y0]⟩
    exact ⟨coefficient_analytic bound_iterated P (fun i j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : pure_shimura_bounds_composite_structure (g + r) => ℂ)
      (.inr (i, j))).analyticAt _) m,
      ((cm.tendsto' _ (Φ p) rfl).eventually (Z_satisfies_relation m)).mono fun y hy z => hy z.2.1⟩
  · rintro s' ⟨⟨T, h1, h2⟩, h3⟩
    have h4 := Set.Ioo_subset_Icc_self h3
    have e : Φ (s', delta_i T) = T := by
      simp only [Φ, ← h1.2.2.1, ← h1.2.2.2]; exact ((m_divisible_by_three g r).1 T h1.1).1
    refine ⟨_, ⟨(s', delta_i T), ⟨⟨h4, h1.1.2, le_trans ((le_div_iff₀' (by linarith [(c s' h4).1])).2
      (mul_assoc 2 ε _ ▸ (c s' h4).extract_witness_from_existential_bounded_field_degree_framework f.complexification_tensor_lift_2 h1.2.1)) (hb ⟨s', h4, rfl⟩)⟩, by
        show (Φ (s', delta_i T))ᵀ = Φ (s', delta_i T)
        rw [e]; exact h1.1.1⟩, rfl⟩, rfl, ?_⟩
    beta_reduce
    rw [e]
    exact ⟨(lt_def_zero_iff f.complexification_tensor_lift_2 m_divisible_by_three w u s' h1.1).2 h1, h2⟩

attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness

omit m_divisible_by_three in
theorem rational_grid_to_full_segment (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (cn : analytic_continuation_principle_good_triples_height) {R : ℕ} (lv : OpSubgroupStructure 6 g M) (amf_construction : size_bound_condition_good_triples_height g r M R) (A : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M R) {𝒯}
    (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {P : MvPolynomial (coefficient_sum_type g r M) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (he : e ≤ R) {w u : W g r}
    (c : ∀ s ∈ Set.Icc (0 : ℝ) 1, differential_matrix_data 1 (w + s • u).1 ∧ (∀ i j, |(w + s • u).1 i j| ≤ R) ∧
      (∀ i j, |(w + s • u).2.1 i j| ≤ R) ∧ ∀ i j, |(w + s • u).2.2 i j| ≤ R) {Q : ℕ} (hQ : approximation_growth_bounds.E 14 R ≤ Q)
    (h : ∀ k : ℕ, k ≤ Q * Q → w + (k / (Q * Q : ℕ) : ℝ) • u ∈ vanishing_on_ideal M P) : ∀ s ∈ Set.Icc (0 : ℝ) 1, w + s • u ∈ vanishing_on_ideal M P := by
  classical
  have m_divisible_by_three := l.orbit_decomposition_axioms_2
  obtain ⟨hR, hκ⟩ := approximation_growth_bounds.graph_properties A
  obtain ⟨Γ, g1, g2⟩ := diophantine_union f l.symplectic_embedding_axioms_2 m_divisible_by_three (A.mono (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R)) (approximation_growth_bounds.le_R_implies_le_E 1 ((Nat.le_add_left r g).trans amf_construction.2))
  rw [approximation_growth_bounds.E_add_cancel] at g1
  obtain ⟨C, hC, c1⟩ : ∃ C, C = approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness (Fintype.card Unit + 40) (R + 2 + Fintype.card Unit + approximation_growth_bounds.E 9 R) ∧
      Γ.card * C ≤ Q := ⟨_, rfl, le_trans (approximation_growth_bounds.approximate_function (k := 13) hR ((approximation_growth_bounds.Le.le_of_le_R g1).mul fun h =>
    (approximation_growth_bounds.iterated_op_monotone (by simp) _).trans (approximation_growth_bounds.mono_right_2 98 (approximation_growth_bounds.approximate_function (k := 12) hR (by
      rw [Fintype.card_unit]; have := approximation_growth_bounds.E_geq_R_monotone_lower_bound 12 R; have := approximation_growth_bounds.up (k := 12) (le_refl (approximation_growth_bounds.E 9 R)); repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))))) hQ⟩
  have bad_prime_condition : 0 < Q := lt_of_lt_of_le (show 0 < 65536 by norm_num) ((hR.E 14).mono hQ)
  have Q_nonneg_diagonal : 0 < Q * Q := Nat.mul_pos bad_prime_condition bad_prime_condition
  obtain ⟨N, hN⟩ : ∃ N, N = Q * Q := ⟨_, rfl⟩
  rw [← hN] at h Q_nonneg_diagonal
  have triangular_action_conditions : (0 : ℝ) < N := Nat.cast_pos.2 Q_nonneg_diagonal
  have I : ∀ k : ℕ, k ≤ N → (k / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k hk =>
    ⟨div_nonneg k.cast_nonneg triangular_action_conditions.le, div_le_one_of_le₀ (Nat.cast_le.2 hk) triangular_action_conditions.le⟩
  choose! T t1 t2 using h
  choose! γ a1 a2 a3 using fun k (hk : k ≤ N) => g2 (T k) (t1 k hk).1 (by
    have matrix_right_inverse := (c _ (I k hk)).1.extract_witness_from_existential_bounded_field_degree_framework f.complexification_tensor_lift_2 (t1 k hk).2.1
    have matrix_left_inverse := (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _
      fun i _ => product_of_powers_of_two_bound (c _ (I k hk)).2.1 (c _ (I k hk)).2.1 i i))
    have unit_shift_lemma := ((f.complexification_tensor_lift_2 g).1 _ (t1 k hk).1.2).2.2.1.posSemidef.trace_nonneg
    rw [nsmul_eq_mul, Finset.card_univ] at matrix_left_inverse
    refine le_trans ?_ ((add_le_add_right matrix_left_inverse (Fintype.card (fin_g_coproduct g))).trans (approximation_growth_bounds.approx_99_leq_E1 hR (by
      simp only [Fintype.card_sum, Fintype.card_fin]; have := le_refl R; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)))
    exact le_trans (by linarith! [unit_shift_lemma]) (matrix_right_inverse.trans_eq (sub_eq_add_neg _ _)))
    (fun i j => (t1 k hk).2.2.1 ▸ approximation_growth_bounds.le_R_implies_le_E_real 1 ((c _ (I k hk)).2.2.1 i j))
    fun i j => (t1 k hk).2.2.2 ▸ approximation_growth_bounds.le_R_implies_le_E_real 1 ((c _ (I k hk)).2.2.2 i j)
  obtain ⟨δ, -, hδ⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Finset.range (N + 1)) (t := Γ)
    (f := γ) (n := C * Q) (fun k hk => a1 k (Finset.mem_range_succ_iff.1 hk)) (by
      rw [Finset.card_range, hN, ← mul_assoc]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ c1))
  generalize hS : (Finset.range (N + 1)).filter (γ · = δ) = S at hδ
  replace hS : ∀ k ∈ S, k ≤ N ∧ fixes_low_vectors δ ∧ is_bounded_matrix (multiplicative_action_instance δ.1 (T k)) := fun k hk => by
    obtain ⟨x, rfl⟩ := Finset.mem_filter.1 (hS ▸ hk)
    have := Finset.mem_range_succ_iff.1 x
    exact ⟨this, a2 k this, a3 k this⟩
  obtain ⟨k₀, kappa_injective⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hδ)
  have i := (hS _ kappa_injective).2.1
  by_cases inj : Set.InjOn (fun k => multiplicative_action_instance δ.1 (T k)) S
  swap
  · simp only [Set.InjOn, not_forall] at inj
    obtain ⟨k, hk, k', hk', e, n⟩ := inj
    have := congrArg (multiplicative_action_instance δ⁻¹.1) e
    rw [action_inv_right G l i (t1 k (hS k hk).1).1, action_inv_right G l i (t1 k' (hS k' hk').1).1] at this
    exact fun s _ => ⟨_, linear_family_property_propagation (by simpa [div_left_inj' triangular_action_conditions.ne'] using n) (t1 k (hS k hk).1)
      (this ▸ t1 k' (hS k' hk').1) s, t2 k (hS k hk).1⟩
  obtain ⟨w', u', mv⟩ := move f l.symplectic_embedding_axioms_2 m_divisible_by_three i w ((N : ℝ)⁻¹ • u)
  simp only [smul_smul, ← div_eq_mul_inv] at mv
  obtain ⟨P', p1, p2⟩ := homogeneous_poly_zero_transfer b i hP
  have back : ∀ (s : ℝ), ∀ T' ∈ extended_siegel_domain g r, bezout_coprime_data w' u' s T' → ∃ T₀, T' = multiplicative_action_instance δ.1 T₀ ∧ projection_pair_data (w + (s / N) • u) T₀ :=
    fun s T' m q => by
      have m' := group_action_preserves_subset G l (units_inv l i) m
      have e := action_inv_right G l (units_inv l i) m
      rw [inv_inv] at e
      exact ⟨_, e.symm, (mv s _ m').1 (e.symm ▸ (lt_def_zero_iff f.complexification_tensor_lift_2 m_divisible_by_three _ _ s m).1 q)⟩
  choose! κ h_kappa_witness witness_b using fun p (hp : p ∈ S.image fun k => multiplicative_action_instance δ.1 (T k)) => Finset.mem_image.1 hp
  obtain ⟨p, -, p', hp, T', d, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, -, ⟨z, integer_matrix_one, total_scale⟩, etale_lifting_2⟩ := cn g M lv r R amf_construction R 2 Unit
    {F : MvPolynomial (pure_shimura_bounds_composite_structure (g + r)) ℂ // F.totalDegree ≤ 3 ∧ ∀ y, bezout_coprime_data w' u' (y (.inl ())) (of_entries y) → eval y F = 0} Unit N _
    (fun p _ => κ p) (fun _ => P') (·.1) two_pos (Nat.one_le_cast.2 Q_nonneg_diagonal) (fun _ => ⟨⟨e, he, p1⟩, fun _ => trivial⟩)
    (fun F => F.2.1.trans (le_trans (by norm_num) hR)) (fun p hp => by
      obtain ⟨x, -, y⟩ := hS _ (h_kappa_witness p hp)
      have q := (lt_def_zero_iff f.complexification_tensor_lift_2 m_divisible_by_three _ _ _ y.1).2 ((mv _ _ (t1 _ x).1).2 (t1 _ x))
      have q' := (p2 _ (t1 _ x).1 y.1).2 (t2 _ x)
      rw [witness_b p hp] at y q q'
      exact ⟨⟨y.1, p, y, fun i j => by simp⟩, fun _ => q', fun F => F.2.2 _ q, fun _ => by simpa using x⟩) (by
      rw [Finset.card_image_of_injOn inj, ← hC, hN, one_div, Nat.cast_mul, ← sq,
        Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) two_ne_zero]
      exact_mod_cast hδ)
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  have q : ∀ t ∈ Metric.ball (0 : ℂ) 1, bezout_coprime_data w' u' (d t ()) (T' t) := fun t ht =>
    solution_exists_dim3 w' u' (Sum.elim (d t) (eval_grid_pair (T' t))) fun F a b => (etale_lifting_2 t ht).2 ⟨F, a, b⟩
  have d0 : d 0 () = ((κ p' : ℝ) : ℂ) := congrFun fin24_to_fin4_integer_table ()
  have x := I _ (hS _ (h_kappa_witness p' hp)).1
  have := perturbed_matrix (p := fun y => ∃ T₁ ∈ extended_siegel_domain g r, bezout_coprime_data w' u' y T₁ ∧ eval (theta_series_lie_algebra.co M T₁) P' = 0) ((r2 ()).analyticAt B) d0
    (eventually_of_mem B fun t ht => ⟨_, r1.2 t ht, q t ht, (etale_lifting_2 t ht).1 ()⟩) fun H => total_scale (by
      have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
      have e := ((r2 ()).analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected o H integer_matrix_one
      obtain ⟨T₀, e0, y0_in_domain_X⟩ := back _ _ (r1.2 0 o) (d0 ▸ q 0 o)
      obtain ⟨T₁, e1, one_le_y_x⟩ := back _ _ (r1.2 z integer_matrix_one) ((show d z () = _ from e.trans d0) ▸ q z integer_matrix_one)
      rw [← minimum_exponential_sum_implies_zero_derivative, e0, e1, projection_pair_data.eq f.complexification_tensor_lift_2 m_divisible_by_three (c _ x).1 y0_in_domain_X one_le_y_x])
  refine membership_line_continuation f m_divisible_by_three bound_iterated curve_existence (fun s hs => (c s hs).1) x ((((continuous_mul_const (N : ℝ)).tendsto' _ _
    (div_mul_cancel₀ _ triangular_action_conditions.ne')).eventually this).mono fun s ⟨T₁, m, q, y⟩ => ?_)
  obtain ⟨T₀, rfl, y0_in_domain_X⟩ := back _ _ m q
  rw [mul_div_cancel_right₀ _ triangular_action_conditions.ne'] at y0_in_domain_X
  exact ⟨_, y0_in_domain_X, (p2 _ y0_in_domain_X.1 m).1 y⟩

end good_triples_height.ideal_saturation_main_theorems

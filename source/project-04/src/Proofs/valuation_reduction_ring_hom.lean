import Proofs.p_basis_jacobian_trace
import Proofs.int_poly_eval_fractional_pair
set_option autoImplicit false
noncomputable section
namespace transcendence_bounded_freeness.dual_pair_separation.galois_descent_valuation
open Filter Submodule

variable {F K L σ : Type} [Field F] [Field K] [Field L] [Fintype σ] [DecidableEq σ] {W : ValuationSubring K} {a b : K} {p : ℕ} {i : σ}
def threshold_count (W : ValuationSubring K) : W →+* residue_field_of_W W := IsLocalRing.residue W
theorem residue_of_mem (a : W) : reduction_mod_W W a = threshold_count W a := dif_pos a.2
theorem indicator_multiplicative_on_set (h : a ∈ W) (k : b ∈ W) : reduction_mod_W W (a * b) = reduction_mod_W W a * reduction_mod_W W b :=
  (residue_of_mem (⟨a, h⟩ * ⟨b, k⟩)).trans ((map_mul ..).trans (congrArg₂ _ (residue_of_mem _).symm (residue_of_mem _).symm))
theorem indicator_additive_on_set (h : a ∈ W) (k : b ∈ W) : reduction_mod_W W (a + b) = reduction_mod_W W a + reduction_mod_W W b :=
  (residue_of_mem (⟨a, h⟩ + ⟨b, k⟩)).trans ((map_add ..).trans (congrArg₂ _ (residue_of_mem _).symm (residue_of_mem _).symm))
theorem reduction_map_pow (h : a ∈ W) (n : ℕ) : reduction_mod_W W (a ^ n) = reduction_mod_W W a ^ n :=
  (residue_of_mem (⟨a, h⟩ ^ n)).trans ((map_pow ..).trans (congrArg (· ^ n) (residue_of_mem _).symm))
theorem indicator_of_zero_is_zero : reduction_mod_W W 0 = 0 := (residue_of_mem 0).trans (map_zero _)
theorem reduction_unit_nonzero (n : a ≠ 0) (h : a ∈ W) (k : a⁻¹ ∈ W) : reduction_mod_W W a ≠ 0 := left_ne_zero_of_mul_eq_one
  ((indicator_multiplicative_on_set h k).symm.trans ((congrArg _ (mul_inv_cancel₀ n)).trans ((residue_of_mem 1).trans (map_one _))))
theorem reduction_map_det {A : Matrix σ σ K} (h : ∀ i j, A i j ∈ W) : reduction_mod_W W A.det = (Matrix.of fun i j => reduction_mod_W W (A i j)).det := by
  have e : A.det = ((Matrix.of fun i j => (⟨_, h i j⟩ : W)).det : W) := (W.subtype.map_det (Matrix.of fun i j => ⟨_, h i j⟩)).symm
  rw [e, residue_of_mem, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i j => (residue_of_mem ⟨_, h i j⟩).symm)
theorem trivial_map_with_valuation [CharZero K] [CharZero L] [Algebra K L] (V : ValuationSubring ℚ) (W : ValuationSubring K) (W' : ValuationSubring L) [o : CompatibleResidueMapClass V W]
    [o' : CompatibleResidueMapClass V W'] [h_compat_residue : CompatibleResidueMapClass W W'] (c : residue_field_of_W V) : ∃ q : ℚ, (q : K) ∈ W ∧ (q : L) ∈ W' ∧ (∀ x : residue_field_of_W W', c • x = reduction_mod_W W' q * x ∧ c • x = reduction_mod_W W q • x) ∧
      ∀ u : σ → residue_field_of_W W, (reduction_mod_W W q, reduction_mod_W W q) ∈ set_indicator_representation u i := by
  obtain ⟨q, rfl⟩ : ∃ q, threshold_count V q = c := IsLocalRing.residue_surjective c
  have e : o'.β (threshold_count V q) = reduction_mod_W W' q.1 := residue_of_mem q ▸ o'.monomial_X_mul_ball_containment.2 q
  refine ⟨q, o.monomial_X_mul_ball_containment.1.ge q.2, o'.monomial_X_mul_ball_containment.1.ge q.2, fun x => ⟨congrArg (· * x) e, congrArg (· * x) (e.trans ?_)⟩, fun u => ?_⟩
  · rw [h_compat_residue.monomial_X_mul_ball_containment.2, map_ratCast]
  · rw [show reduction_mod_W W q.1 = o.β (threshold_count V q) from residue_of_mem q ▸ (o.monomial_X_mul_ball_containment.2 q).symm]
    exact diagonal_in_fractional_pair_subring (W := V.toSubring) (o.β.comp (threshold_count V)) q
theorem unique_additive_map {z : σ → L} {C C' : L →+ L} (h : p_basis_structure p z C) (h' : p_basis_structure p z C') (g : L) : C g = C' g := by
  obtain ⟨a, rfl⟩ := h.gen g
  simp only [map_sum, h.lin, h'.lin, h.mon, h'.mon]
theorem valuation_extension_pth_power (existence_of_constant_main : existence_of_constant_foundations) (bound_jacobian_scaling : constant_factorization_property) (shift_by_neg_mean : ring_hom_constant_compatibility) [Algebra F K] [Algebra F L] [CharP F p] [CharP K p] [PerfectField F] (hp : p.Prime)
    (β : K →+* L) {v : σ → K} {D D'} (f : dual_pair_separation (k := F) (β ∘ v) D) (f' : dual_pair_separation (k := F) v D') {z C} (c : p_basis_structure p z C) (n : witness_determinant D z ≠ 0) {h x : L} {y}
    (e : (algebra_trace β (h ^ p * witness_determinant D z * x), y) ∈ set_indicator_representation v i) : ∃ y, (algebra_trace β (h * witness_determinant D z * C x), y) ∈ set_indicator_representation v i := by
  obtain ⟨C₁, c₁⟩ := existence_of_constant_main p F L σ _ D hp f
  obtain ⟨C₂, c₂⟩ := existence_of_constant_main p F K σ _ D' hp f'
  obtain ⟨C₃, c₃, k⟩ := bound_jacobian_scaling p F L σ _ D hp f C₁ z c₁ n
  rw [unique_additive_map c c₃, mul_assoc, mul_comm (witness_determinant D z), ← k, ← c₁.lin, (shift_by_neg_mean p K L σ β v C₂ C₁ hp c₂ c₁).2, mul_comm x, ← mul_assoc]
  exact derivation_like_map_membership hp.pos c₂.lin c₂.mon e
variable {W : def_bounded_approximation_arrays_2} (R : GoodValuationFamily W) [good_ring K] [good_ring L] {v : σ → K}
include R
theorem eventually_in_witt_vectors (h : (a, b) ∈ set_indicator_representation v i) : ∀ᶠ p in approximation_transfer_3, a ∈ W K p ∧ b ∈ W K p ∧ (reduction_mod_W (W K p) a, reduction_mod_W (W K p) b) ∈ set_indicator_representation (reduction_mod_W (W K p) ∘ v) i := by
  obtain ⟨d, k⟩ := fractional_pair_spreads h
  filter_upwards [R.mem K a, R.mem K b, R.mem K d, eventually_all.2 fun j => R.mem K (v j)] with p x y z w
  refine ⟨x, y, ?_⟩
  rw [show reduction_mod_W _ a = _ from residue_of_mem ⟨a, x⟩, show reduction_mod_W _ b = _ from residue_of_mem ⟨b, y⟩, show reduction_mod_W (W K p) ∘ v = threshold_count _ ∘ fun j => ⟨v j, w j⟩ from
    funext fun j => residue_of_mem ⟨_, w j⟩]
  exact k _ _ (W K p).subtype _ _ _ _ ⟨d, z⟩ Subtype.val_injective rfl rfl rfl rfl
theorem span_preservation_mod_p [Algebra K L] {A : ValuationSubring K} (e : ∀ a ∈ A, ∃ b, (a, b) ∈ set_indicator_representation v i) {m : Set L} {x : L} (h : x ∈ span A m) :
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W L p)], reduction_mod_W (W L p) x ∈ span ((set_indicator_representation (reduction_mod_W (W K p) ∘ v) i).map (RingHom.fst _ _)) (reduction_mod_W (W L p) '' m) := by
  induction h using span_induction with
  | mem x h => exact .of_forall fun p _ => subset_span ⟨x, h, rfl⟩
  | zero => exact .of_forall fun p _ => indicator_of_zero_is_zero (W := W L p) ▸ zero_mem _
  | add x y _ _ a b =>
    filter_upwards [a, b, R.mem L x, R.mem L y] with p a b c d _
    rw [indicator_additive_on_set c d]; exact add_mem a b
  | smul c x _ a =>
    obtain ⟨y, e⟩ := e c c.2
    filter_upwards [a, eventually_in_witt_vectors R e, R.mem L x] with p a b d o
    rw [show c • x = algebraMap K L c * x from Algebra.smul_def c.1 x, indicator_multiplicative_on_set (W := W L p) (a := algebraMap K L c) (o.monomial_X_mul_ball_containment.1.ge b.1) d, ← o.monomial_X_mul_ball_containment.2]
    exact smul_mem _ (⟨_, _, b.2.2, rfl⟩ : (set_indicator_representation (reduction_mod_W (W K p) ∘ v) i).map (RingHom.fst _ _)) a
theorem eventually_reduction_preserves_span_power (full_closure_structure_instance : reduction_preserves_module_structure) [good_ring ℚ] {G H : Submodule ℚ L} (g : G.FG) (h : H.FG) (n : ℕ) : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W ℚ p) (W L p)],
    map_stab (W ℚ p) (W L p) (G ^ n * H) = map_stab _ _ G ^ n * map_stab _ _ H := by
  induction n with
  | zero => exact .of_forall fun p _ => by simp
  | succ n ih =>
    filter_upwards [ih, ((full_closure_structure_instance W R ℚ L).2.2.2 _ _ g ((g.pow n).mul h)).1] with p a b _
    rw [pow_succ', mul_assoc, b.1, a, pow_succ', mul_assoc]
omit R [good_ring K] in
theorem sub_2 {u : σ → L} {D} (f : dual_pair_separation (k := ℚ) u D) : ∃ (K : Type) (_ : Field K) (_ : good_ring K) (_ : Algebra K L) (v : σ → K) (D' : _),
    FiniteDimensional K L ∧ algebraMap K L ∘ v = u ∧ Subfield.closure (Set.range v) = ⊤ ∧ dual_pair_separation (k := ℚ) v D' := by
  obtain ⟨K, _, _, _, v, fin, rfl, top⟩ := pair_def u f.fin
  choose D' h using fun a => shift_deriv top (D a) (f.dual a)
  refine ⟨K, _, ⟨(adjoin_fg_separable_finite_dim top).1, fun a h => ?_⟩, _, v, D', fin, rfl, top, h, .of_comp (algebraMap K L).toRatAlgHom f.ind, (adjoin_fg_separable_finite_dim top).2.1,
    (adjoin_fg_separable_finite_dim top).2.2⟩
  obtain ⟨q, e⟩ := IntermediateField.mem_bot.1 (good_ring.reg _ (h.algHom (algebraMap K L).toRatAlgHom))
  exact IntermediateField.mem_bot.2 ⟨q, (algebraMap K L).injective ((map_ratCast _ q).trans e)⟩

omit R in
theorem val (full_closure_structure_instance : reduction_preserves_module_structure) (reduction_preserves_trace_and_discriminant_foundations_2 : reduction_preserves_trace_and_derivatives) (existence_of_constant_main : existence_of_constant_foundations) (bound_jacobian_scaling : constant_factorization_property) (shift_by_neg_mean : ring_hom_constant_compatibility) : valuation_ring_axiom := by
  intro W R L σ _ _ _ _ z _ s G I H _ s0 fg paired_weight_bracket_h_e_op_o M O u i D w teichmuller_rep_eval kernel_induced_distance f monomial_weight kronecker_delta_index hy g gl_int_to_matrix_R
  refine or_iff_not_imp_left.2 fun bad_place_set => ?_
  have : good_ring ℚ := ⟨⟨∅, eq_top_iff.2 fun x _ => IntermediateField.algebraMap_mem _ x⟩, fun a _ => IntermediateField.algebraMap_mem _ a⟩
  obtain ⟨K, _, _, _, v, D', fin, rfl, top, f'⟩ := sub_2 f
  obtain ⟨A, h, n, m, κ, T, eval2_vanishing_specialized, eisenstein_lambert_series, matrix_property, hT, lt, n1, shift_two⟩ := pre f'.ind top O monomial_weight.1 monomial_weight.2.1 monomial_weight.2.2 I fg paired_weight_bracket_h_e_op_o teichmuller_rep_eval s0 kronecker_delta_index hy gl_int_to_matrix_R (not_lt.1 bad_place_set)
  refine ⟨_, lt, ?_⟩
  obtain ⟨M_component, rfl⟩ := id teichmuller_rep_eval
  obtain ⟨identity_germ, rfl⟩ := id fg
  choose t ht using fun r => (fg.pow n).mul (paired_weight_bracket_h_e_op_o r)
  choose y hy using fun x : m => eval2_vanishing_specialized _ (n1 x x.2).1
  have k := full_closure_structure_instance W R ℚ L
  filter_upwards [kernel_induced_distance, (full_closure_structure_instance W R K L).1, (full_closure_structure_instance W R ℚ K).1, k.2.2.1 _ M_component.finite_toSet, k.2.2.1 _ identity_germ.finite_toSet,
    (eventually_all_finset I).2 fun r u => (k.2.2.1 _ (t r).finite_toSet).and ((eventually_reduction_preserves_span_power R full_closure_structure_instance fg (paired_weight_bracket_h_e_op_o r) n).and ((eventually_all_finset (t r)).2
      fun x a => (R.mem L x).and (span_preservation_mod_p R eval2_vanishing_specialized (shift_two r u x (ht r ▸ subset_span a))))),
    (k.2.2.2 _ _ teichmuller_rep_eval teichmuller_rep_eval).2 ((algebraMap K L).toRatAlgHom.toLinearMap ∘ₗ T), (reduction_preserves_trace_and_discriminant_foundations_2 W R K L).1 fin, (reduction_preserves_trace_and_discriminant_foundations_2 W R L L).2 σ _ D f,
    (reduction_preserves_trace_and_discriminant_foundations_2 W R K K).2 σ v D' f', R.mem L h, R.mem L (witness_determinant D z), R.mem L (witness_determinant D z)⁻¹, eventually_all.2 fun j => R.mem L (z j), eventually_in_witt_vectors R matrix_property,
    (eventually_all_finset M_component).2 fun x a => (R.mem L x).and (eventually_in_witt_vectors R (hT x (subset_span a))),
    eventually_all.2 fun x : m => (R.mem L x).and ((eventually_in_witt_vectors R (hy x)).and ((eventually_all_finset identity_germ).2 fun γ a => (R.mem L γ).and
      (span_preservation_mod_p R eval2_vanishing_specialized ((n1 x x.2).2 γ (subset_span a))))), mem_inf_of_left (eventually_ge_atTop (s * n + I.sup id)),
    mem_inf_of_right (mem_principal_self _)] with p kernel_induced_distance ⟨⟨o⟩, _, _⟩ ⟨⟨_⟩, _, _⟩ bM bG vanishing_ideal_sum linear_form_in_pi_rho tr fL exponential_growth_bound_height_bound_thue_siegel mul_height_exp_bound_algebraic_dependence_transfer_3 h_aux_4 substitution_preserves_property congruent_aeval_int_mvPolynomial matrix_property derivation_mul_valuation_bound_valuation_quadratic_form_bounds em lp hp
  intro _ C c j r h_perm_cond perm_cond_apply γ hγ
  obtain ⟨D₁, f₁, d₁⟩ := fL
  obtain ⟨D₂, f₂, -⟩ := exponential_growth_bound_height_bound_thue_siegel
  have h_wronskian_commute : witness_determinant D₁ (reduction_mod_W (W L p) ∘ z) = reduction_mod_W _ (witness_determinant D z) := by
    refine .trans ?_ (reduction_map_det fun a b => (d₁ a _ (congruent_aeval_int_mvPolynomial b)).1).symm
    exact congrArg Matrix.det (Matrix.ext fun a b => (d₁ a _ (congruent_aeval_int_mvPolynomial b)).2)
  rw [show reduction_mod_W (W L p) ∘ algebraMap K L ∘ v = o.β ∘ reduction_mod_W (W K p) ∘ v from funext fun j => (o.monomial_X_mul_ball_containment.2 _).symm] at f₁
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + n := by
    refine Nat.exists_eq_add_of_le' (Nat.le_of_mul_le_mul_left ?_ s0)
    have : r ≤ I.sup id := Finset.le_sup (f := id) h_perm_cond
    have : s * n + I.sup id ≤ p := lp
    omega
  have sc := trivial_map_with_valuation (i := i) (W ℚ p) (W K p) (W L p)
  obtain ⟨y₁, b⟩ : ∃ y, (algebra_trace o.β (reduction_mod_W _ h ^ p * witness_determinant D₁ (reduction_mod_W (W L p) ∘ z) * γ), y) ∈ set_indicator_representation (reduction_mod_W (W K p) ∘ v) i := by
    rw [h_wronskian_commute, show reduction_mod_W (W L p) h ^ p = (reduction_mod_W _ h ^ s) ^ j * reduction_mod_W _ h ^ (s * n + r) by
      rw [← pow_mul, ← pow_add, ← add_assoc, ← mul_add, ← perm_cond_apply], mul_assoc (_ ^ j)]
    refine stab_u (k := residue_field_of_W (W ℚ p)) _ (fun c => (sc c).elim fun q e => ⟨_, e.2.2.2 _, fun x => (e.2.2.1 x).2⟩) (t := reduction_mod_W _ '' identity_germ)
      (t' := reduction_mod_W _ '' t r) (m := reduction_mod_W _ '' m) ?_ ?_ j ?_
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, eval_rename_sum_inr_eq_aeval_map, e2⟩ := em ⟨x, a⟩
      refine ⟨⟨_, (tr.2 x e1).2.symm ▸ eval_rename_sum_inr_eq_aeval_map.2.2⟩, ?_⟩
      rintro _ ⟨γ, b, rfl⟩
      rw [← reduction_map_pow mul_height_exp_bound_algebraic_dependence_transfer_3, ← indicator_multiplicative_on_set (pow_mem mul_height_exp_bound_algebraic_dependence_transfer_3 s) (e2 γ b).1, ← indicator_multiplicative_on_set (mul_mem (pow_mem mul_height_exp_bound_algebraic_dependence_transfer_3 s) (e2 γ b).1) e1]
      exact (e2 γ b).2
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, e2⟩ := (vanishing_ideal_sum r h_perm_cond).2.2 x a
      rw [mul_right_comm, ← reduction_map_pow mul_height_exp_bound_algebraic_dependence_transfer_3, ← indicator_multiplicative_on_set (pow_mem mul_height_exp_bound_algebraic_dependence_transfer_3 _) e1, ← indicator_multiplicative_on_set (mul_mem (pow_mem mul_height_exp_bound_algebraic_dependence_transfer_3 _) e1) h_aux_4]
      exact e2
    · obtain ⟨box_power, box_scalar_multiple, -⟩ := vanishing_ideal_sum r h_perm_cond
      rwa [← bG.1, ← box_power.1, ht, box_scalar_multiple, ← mul_assoc, ← pow_add]
  obtain ⟨y₂, b⟩ := valuation_extension_pth_power existence_of_constant_main bound_jacobian_scaling shift_by_neg_mean hp o.β f₁ f₂ c (h_wronskian_commute ▸ reduction_unit_nonzero eisenstein_lambert_series h_aux_4 substitution_preserves_property) b
  obtain ⟨x, witt_index_inl, x_in_w, -, e, d⟩ : ∃ x ∈ span ℚ (M_component : Set L), x ∈ W L p ∧ T x ∈ W K p ∧ reduction_mod_W _ x = C γ ∧
      (reduction_mod_W _ κ * Algebra.trace _ _ (reduction_mod_W _ h * reduction_mod_W _ (witness_determinant D z) * C γ), reduction_mod_W _ (T x)) ∈ set_indicator_representation (reduction_mod_W (W K p) ∘ v) i := by
    refine span_induction (p := fun y _ => ∃ x ∈ span ℚ (M_component : Set L), x ∈ W L p ∧ T x ∈ W K p ∧ reduction_mod_W _ x = y ∧
      (reduction_mod_W _ κ * Algebra.trace _ _ (reduction_mod_W _ h * reduction_mod_W _ (witness_determinant D z) * y), reduction_mod_W _ (T x)) ∈ set_indicator_representation (reduction_mod_W (W K p) ∘ v) i) ?_
      ⟨0, zero_mem _, zero_mem _, by simp, indicator_of_zero_is_zero, by
        rw [mul_zero, map_zero, mul_zero, map_zero, indicator_of_zero_is_zero]; exact zero_mem _⟩ ?_ ?_ (bM.1.le (subset_span (kernel_induced_distance C c _ r h_perm_cond perm_cond_apply γ hγ)))
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, -, e2, eval_rename_sum_inr_eq_aeval_map⟩ := derivation_mul_valuation_bound_valuation_quadratic_form_bounds x a
      have := tr.2 _ (mul_mem (mul_mem mul_height_exp_bound_algebraic_dependence_transfer_3 h_aux_4) e1)
      refine ⟨x, subset_span a, e1, e2, rfl, ?_⟩
      rwa [← indicator_multiplicative_on_set mul_height_exp_bound_algebraic_dependence_transfer_3 h_aux_4, ← indicator_multiplicative_on_set (mul_mem mul_height_exp_bound_algebraic_dependence_transfer_3 h_aux_4) e1, this.2, ← indicator_multiplicative_on_set matrix_property.1 this.1]
    · rintro _ _ - - ⟨x, a1, a2, a3, rfl, a_le_t_minus_invR_times_J_with_Q⟩ ⟨x', box_power, box_scalar_multiple, card_le_two_pow_threshold, rfl, complex_expression_le_bound⟩
      refine ⟨x + x', add_mem a1 box_power, add_mem a2 box_scalar_multiple, map_add T x x' ▸ add_mem a3 card_le_two_pow_threshold, indicator_additive_on_set a2 box_scalar_multiple, ?_⟩
      rw [map_add, indicator_additive_on_set a3 card_le_two_pow_threshold, mul_add, map_add, mul_add]
      exact add_mem a_le_t_minus_invR_times_J_with_Q complex_expression_le_bound
    · rintro c _ - ⟨x, a1, a2, a3, rfl, a_le_t_minus_invR_times_J_with_Q⟩
      obtain ⟨q, q_bracket_bound, pm_identity, e, b⟩ := sc c
      refine ⟨q • x, smul_mem _ q a1, ?_⟩
      rw [map_smul, Rat.smul_def, Rat.smul_def, indicator_multiplicative_on_set pm_identity a2, indicator_multiplicative_on_set q_bracket_bound a3, mul_smul_comm, (e (_ * _)).2, map_smul, smul_eq_mul, mul_left_comm]
      exact ⟨mul_mem pm_identity a2, mul_mem q_bracket_bound a3, (e _).1.symm, mul_mem (b _) a_le_t_minus_invR_times_J_with_Q⟩
  rw [h_wronskian_commute] at b
  obtain ⟨x', a1, a2, a3⟩ := (linear_form_in_pi_rho x witt_index_inl x_in_w).2 ((o.monomial_X_mul_ball_containment.2 _).symm.trans (by
    rw [floor_div_unique f₂.ind d (mul_mem matrix_property.2.2 b), indicator_of_zero_is_zero, zero_mul, map_zero]))
  exact ⟨x', ⟨a1, (map_eq_zero (algebraMap K L)).1 a2⟩, a3.trans e⟩

end transcendence_bounded_freeness.dual_pair_separation.galois_descent_valuation
theorem transcendence_bounded_freeness.dual_pair_separation.val (full_closure_structure_instance : reduction_preserves_module_structure) (reduction_preserves_trace_and_discriminant_foundations_2 : reduction_preserves_trace_and_derivatives) (existence_of_constant_main : existence_of_constant_foundations) (bound_jacobian_scaling : constant_factorization_property) (shift_by_neg_mean : ring_hom_constant_compatibility) : valuation_ring_axiom := galois_descent_valuation.val full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2 existence_of_constant_main bound_jacobian_scaling shift_by_neg_mean

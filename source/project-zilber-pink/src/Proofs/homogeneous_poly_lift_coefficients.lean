import Proofs.group_action_height_bounds_2
import Proofs.approximability_algebraic_ops
import Proofs.homogenization_ideal_membership

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.U.approximation_descent
open matrix_quadratic_form_bounds MvPolynomial

variable {κ : Type} {K : Subfield ℂ}

theorem scaling {F : Type} [Field F] [Algebra F ℂ] {P : MvPolynomial κ F} {n : ℕ} (h : P.IsHomogeneous n) (s : ℂ)
    (x : κ → ℂ) : aeval (s • x) P = s ^ n * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support hm]
  ring

theorem hom (P : MvPolynomial κ K) (c : κ) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous P.totalDegree ∧
    (∀ m, Q.coeff m ∈ K) ∧ ∀ x : κ → ℂ, x c ≠ 0 → (eval x Q = 0 ↔ aeval (fun i => x i / x c) P = 0) := by
  refine ⟨map K.subtype (∑ k ∈ Finset.range (P.totalDegree + 1), X c ^ (P.totalDegree - k) * homogeneousComponent k P),
    (IsHomogeneous.sum _ _ _ fun k hk => ?_).map _, fun m => by rw [coeff_map]; exact Subtype.prop _, fun x hx => ?_⟩
  · convert (isHomogeneous_X_pow c _).mul (homogeneousComponent_isHomogeneous k P)
    exact (Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hk)).symm
  · rw [← mul_eq_zero_iff_left (b := aeval _ P) (pow_ne_zero P.totalDegree hx)]
    refine Eq.congr_left ?_
    nth_rw 5 [← sum_homogeneousComponent P]
    rw [eval_map, show eval₂ K.subtype x = aeval x from rfl, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_mul, map_pow, aeval_X, ← pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 hk), mul_assoc,
      ← scaling (homogeneousComponent_isHomogeneous k P)]
    congr 3
    exact funext fun i => (mul_div_cancel₀ _ hx).symm

theorem lift {P : MvPolynomial κ ℂ} (h : ∀ m, P.coeff m ∈ K) :
    ∃ Q : MvPolynomial κ K, Q.totalDegree = P.totalDegree ∧ ∀ x, aeval x Q = eval x P := by
  obtain ⟨Q, rfl⟩ : P ∈ Set.range (map K.subtype) := mem_range_map_iff_coeffs_subset.2 fun z hz =>
    let ⟨m, _, e⟩ := mem_coeffs_iff.1 hz; ⟨⟨_, h m⟩, e.symm⟩
  exact ⟨Q, by rw [totalDegree, totalDegree, support_map_of_injective _ K.subtype.injective],
    fun x => (eval_map _ _ _).symm⟩

theorem mem_sub_pow {S : Set ℂ} {x : κ → ℂ} (hx : ∀ i, x i ∈ S) {P : MvPolynomial κ K} {e : ℕ} (h : P.totalDegree ≤ e) :
    aeval x P ∈ Submodule.span K (insert 1 S) ^ e := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun m hm => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (SetLike.le_def.1 (pow_le_pow_right' (Submodule.one_le.2
    (Submodule.subset_span (Set.mem_insert _ _))) ((le_totalDegree hm).trans h)) ?_)
  rw [Finsupp.sum]
  induction m.support using Finset.cons_induction with
  | empty => exact Submodule.one_le.1 (pow_zero _).ge
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons, pow_add]
    exact Submodule.mul_mem_mul
      (Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_insert_of_mem _ (hx i))) _) ih

theorem ev {v : ℕ} (P : MvPolynomial (Fin (v + 1)) K) (y : Fin v → ℂ) (z : ℂ) :
    (finSuccEquiv K v P).eval₂ (aeval y : _ →ₐ[K] ℂ) z = aeval (Fin.cons z y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases i using Fin.cases <;> simp [finSuccEquiv_X_zero, finSuccEquiv_X_succ]

theorem degree_2 {v : ℕ} (P : MvPolynomial (Fin (v + 1)) K) (k : ℕ) :
    ((finSuccEquiv K v P).coeff k).totalDegree ≤ P.totalDegree := by
  by_cases h : (finSuccEquiv K v P).coeff k = 0
  exacts [by simp [h], le_of_add_le_left (totalDegree_coeff_finSuccEquiv_add_le P k h)]

theorem specialized_aeval {v n : ℕ} {P : MvPolynomial (Fin (v + 1)) ℂ} (h0 : P ≠ 0) (h : P.IsHomogeneous n)
    (hK : ∀ m, P.coeff m ∈ K) : ∃ Q : MvPolynomial (Fin v) K, Q ≠ 0 ∧ Q.totalDegree ≤ n ∧
      ∀ y, aeval y Q = eval (Fin.cons 1 y) P := by
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := lift hK
  have e : ∀ y, aeval y ((finSuccEquiv K v Q).eval 1) = eval (Fin.cons 1 y) P := fun y => by
    rw [← pm_identity, ← ev, Polynomial.eval₂_at_one]; rfl
  refine ⟨_, fun z => h0 ((mul_eq_zero.1 (MvPolynomial.funext fun x => ?_)).resolve_left (X_ne_zero 0)), ?_, e⟩
  · rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
    intro hx
    have := scaling h (x 0) (Fin.cons 1 fun i => x i.succ / x 0)
    rw [aeval_eq_eval, aeval_eq_eval, ← e, z, map_zero, mul_zero] at this
    convert this using 3
    funext i
    cases i using Fin.cases <;> simp [mul_div_cancel₀ _ hx]
  · rw [Polynomial.eval_eq_sum_range]
    exact totalDegree_finsetSum_le fun k _ => by
      rw [one_pow, mul_one]; exact (degree_2 Q k).trans (q_bracket_bound.trans_le h.totalDegree_le)

theorem of_exists_and_bound (x : symplectic_structure) (e7_weight_finset : integral_closure_valuation_2) (coefficient_true_branch : quadratic_form_norm_bound_matrix_quadratic_form_bounds) (d_j_b_maps_join_SS_to_join_SS : zero_locus_analyticity) (nm : finite_index_zero_locus_transfer) : third_main_implication := by
  classical
  rintro to_onnf_abbrev int - g M M' e R V V' l l' d hR bound_iterated k_leq_R_bound card_le_two_pow_T hV hV' rfl bilinear_form_action_on_basis hD ⟨Θ, ⟨⟨D, block_matrix_assembly, hΘ⟩, -⟩, ⟨τ₁, t1, t2⟩, hP⟩
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := int g M M' l'.1.1 (dvd_trans (by norm_num) l.1.2.1) d
  choose ι hι using i_two_ge_one
  obtain ⟨a1, -, -, a2, -⟩ := x.diff_order_2 g M _ l.1
  have sV : V' ⊆ symm_implies g := let ⟨_, _, e⟩ := hV'.1; e ▸ fun _ h => h.1
  have par : ∀ W ⊆ V', ∀ τ ∈ jet_universe_contains_special_set (lift_matrix_invariance g M) W, ∃ τ' ∈ W, valid_params_probabilistic_independence_bounds (rational_theta_series M τ') (rational_theta_series M τ) := by
    rintro W hW _ ⟨γ, hγ, τ, hτ, rfl⟩
    exact ⟨τ, hτ, (a1 γ).1 hγ τ (sV (hW hτ))⟩
  have sub : V' ⊆ jet_universe_contains_special_set (lift_matrix_invariance g M) V' := fun τ h => ⟨1, one_mem _, τ, h, by
    rw [(x.gram_det_bounds g).1, show omega_is_good (1 : multiplicative_submultiplicative g).1 = 1 by simp [omega_is_good], ((x.gram_det_bounds g).2.2.1 τ).1]⟩
  obtain ⟨c0, c1⟩ := Function.ne_iff.1 (a2 τ₁ (sV t1))
  obtain ⟨v, boolean_component_weight⟩ : ∃ v, v = good_dim M (jet_universe_contains_special_set (lift_matrix_invariance g M) V') := ⟨_, rfl⟩
  have m := x.exists_reduction g M _ l.1
  have matrix_right_inverse := x.smoothness_lifted_2 _ _ (((F.z_component_vanishes _ _ _ _ _ m).2 c0).1 _ hV ⟨τ₁, sub t1, c1⟩).1
  rw [← (x.dimension_equals_height _ _ _ _ _ m).2 _ c0 hV ⟨τ₁, sub t1, c1⟩] at matrix_right_inverse
  obtain ⟨j, hj⟩ := (matrix_right_inverse.1 v).1 boolean_component_weight.le
  have nat_seq_to_real_seq : ∀ N, Fintype.card (separating_model_data g N) = N ^ (2 * g) := fun N => by simp [two_mul]
  have le_two_pow_T : Fintype.card (separating_model_data g M) ≤ R := (nat_seq_to_real_seq M).trans_le ((Nat.pow_le_pow_left (Nat.le_of_dvd l'.1.1 d) _).trans k_leq_R_bound)
  have poly_struct_invariance : v ≤ R := (boolean_component_weight.trans_le matrix_right_inverse.2.1).trans le_two_pow_T
  rw [← boolean_component_weight] at hD
  choose e' P p1 p2 two_pow_le_ack_three pow_four_le_two_pow using fun c => hD (Fin.cons c0 (Fin.cons c j))
  obtain ⟨K, hK, K1, K2, base_case_prop⟩ : ∃ K : Subfield ℂ, (K : Set ℂ).Countable ∧ epsilon_M M' ∈ K ∧ (∀ m, Θ.coeff m ∈ K) ∧
      ∀ c m, (P c).coeff m ∈ K :=
    ⟨.closure (insert (epsilon_M M') (Set.range Θ.coeff ∪ ⋃ c, Set.range (P c).coeff)),
      Cardinal.le_aleph0_iff_set_countable.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le
        (Cardinal.le_aleph0_iff_set_countable.2 (((Set.countable_range _).union
          (Set.countable_iUnion fun _ => Set.countable_range _)).insert _)) le_rfl)),
      Subfield.subset_closure (.inl rfl), fun m => Subfield.subset_closure (.inr (.inl ⟨m, rfl⟩)),
      fun c m => Subfield.subset_closure (.inr (.inr (Set.mem_iUnion.2 ⟨c, m, rfl⟩)))⟩
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := (x.lie_adjoint_bilinear_forms _ _ _ _ _ (x.exists_reduction g M' _ l'.1)).1 V' K hV' hK
  have q0 : rational_theta_series M q c0 ≠ 0 := fun h => c1 (by
    simpa [hι] using (pm_identity t1).2 _ ⟨1, map K.subtype (X (ι c0)), (isHomogeneous_X _ _).map _,
      fun m => by rw [coeff_map]; exact Subtype.prop _, rfl⟩ (by simpa [hι] using h))
  have gen : ∀ Q : MvPolynomial (separating_model_data g M') K, aeval (growth_factor_growth_sequence_moments M' (ι c0) q) Q = 0 →
      ∀ τ ∈ V', rational_theta_series M τ c0 ≠ 0 → aeval (growth_factor_growth_sequence_moments M' (ι c0) τ) Q = 0 := fun Q h τ hτ h0 =>
    let ⟨Q', h1, h2, h3⟩ := hom Q (ι c0)
    (h3 _ (hι c0 τ ▸ h0)).1 ((pm_identity hτ).2 _ ⟨_, Q', h1, h2, rfl⟩ ((h3 _ (hι c0 q ▸ q0)).2 h))
  have rr : ∀ τ, growth_factor_growth_sequence_moments M' (ι c0) τ ∘ ι ∘ j = growth_factor_growth_sequence_moments M c0 τ ∘ j := fun τ => funext fun i => by simp [growth_factor_growth_sequence_moments, hι]
  have real_span_lie : ∀ N (c : separating_model_data g N) τ, growth_factor_growth_sequence_moments N c τ = (rational_theta_series N τ c)⁻¹ • rational_theta_series N τ := fun _ _ _ =>
    funext fun _ => div_eq_inv_mul _ _
  have ind : ∀ Q : MvPolynomial (Fin v) K, aeval (growth_factor_growth_sequence_moments M c0 q ∘ j) Q = 0 → Q = 0 := fun Q h =>
    map_injective _ K.subtype.injective ((hj _ (by
      rintro _ ⟨τ, ⟨h1, h2⟩, rfl⟩
      obtain ⟨τ', h3, s, s0, h4⟩ := par _ le_rfl τ h1
      have := gen (rename (ι ∘ j) Q) (by rwa [aeval_rename, rr]) τ' h3 fun z => h2 (by simp [h4, z])
      rw [aeval_rename, rr] at this
      rw [aeval_rename, show F.proportional_entries_from (rational_theta_series M) c0 τ = growth_factor_growth_sequence_moments M c0 τ' from funext fun c => by
        simp [F.proportional_entries_from, growth_factor_growth_sequence_moments, h4, mul_div_mul_left _ _ s0]]
      exact (eval_map _ _ _).trans this)).trans (map_zero _).symm)
  have g1 := ((to_onnf_abbrev K _ 1 v e).2 ((to_onnf_abbrev K ∅ 1 v e).1 (Finset.univ.image (growth_factor_growth_sequence_moments M c0 q ∘ j))
    (Finset.card_image_le.trans (by simp)))).2.1 (Finset.univ.image (growth_factor_growth_sequence_moments M c0 q)) (by
      simp only [Finset.forall_mem_image]
      intro c _
      obtain ⟨n, n1, shift_two⟩ := (two_pow_le_ack_three c).1
      obtain ⟨Q, h1, h2, h3⟩ := specialized_aeval (p2 c) shift_two (base_case_prop c)
      replace h2 := h2.trans (n1.trans (Nat.cast_le.1 (p1 c)))
      refine ⟨(finSuccEquiv K v Q).map (aeval (growth_factor_growth_sequence_moments M c0 q ∘ j) : _ →ₐ[K] ℂ), (Polynomial.map_ne_zero_iff
        ((injective_iff_map_eq_zero _).2 ind)).2 (by simpa using h1), Polynomial.natDegree_map_le.trans
        ((natDegree_finSuccEquiv Q).trans_le ((degreeOf_le_totalDegree _ _).trans h2)), ?_, fun k => ?_⟩
      · have := scaling shift_two (rational_theta_series M q c0)⁻¹ (rational_theta_series M q ∘ Fin.cons c0 (Fin.cons c j))
        rw [aeval_eq_eval, aeval_eq_eval, pow_four_le_two_pow c q (sub q_bracket_bound), mul_zero] at this
        rw [Polynomial.eval_map, ev, h3, ← this]
        congr 2
        funext i
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [real_span_lie, q0]
      · rw [Polynomial.coeff_map]
        exact mem_sub_pow (by simp) ((degree_2 Q k).trans h2))
  have g2 := ((to_onnf_abbrev K _ _ v 3).2 g1).2.2.1 (Finset.univ.image (growth_factor_growth_sequence_moments M' (ι c0) q)) (by
    simp only [Finset.forall_mem_image]
    intro c _
    obtain ⟨k, a, b, h⟩ := inv_gamma_mul_eq_one c
    have : growth_factor_growth_sequence_moments M' (ι c0) q c ^ 4 = ∑ m, (⟨_, K1⟩ ^ k m / 2 ^ g : K) •
        (growth_factor_growth_sequence_moments M c0 q (b m) ^ 3 * growth_factor_growth_sequence_moments M' (ι c0) q (a m)) := by
      rw [growth_factor_growth_sequence_moments, div_pow, eq_div_of_mul_eq (pow_ne_zero g two_ne_zero) ((mul_comm _ _).trans (h q (sV q_bracket_bound))),
        Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.smul_def, map_div₀, map_pow, map_pow, map_ofNat, growth_factor_growth_sequence_moments, growth_factor_growth_sequence_moments, hι c0]
      change _ = epsilon_M M' ^ _ / _ * _
      ring
    rw [this]
    exact sum_mem fun m _ => Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _
      (Submodule.subset_span (by simp)) _) (Submodule.subset_span (by simp))))
  obtain ⟨T, T1, iterated_tower_bounds⟩ := lift K2
  have irreducible_triple_structure : ∀ τ, aeval (growth_factor_growth_sequence_moments M' (ι c0) τ) T = (rational_theta_series M τ c0)⁻¹ ^ D * eval (rational_theta_series M' τ) Θ := fun τ => by
    rw [iterated_tower_bounds, real_span_lie, ← hι]; exact scaling hΘ _ _
  obtain ⟨Q, Q_nonneg_diagonal, bad_prime_condition, matrix_auxiliary_linear_relation_existence⟩ := ((to_onnf_abbrev K _ _ v R).2 g2).2.2.2
    (Fin.cons (aeval (growth_factor_growth_sequence_moments M' (ι c0) q) T) (growth_factor_growth_sequence_moments M c0 q ∘ j)) fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact mem_sub_pow (by simp) (T1.trans_le (hΘ.totalDegree_le.trans block_matrix_assembly))
      · rw [Fin.cons_succ, ← aeval_X (R := K) (growth_factor_growth_sequence_moments M c0 q ∘ j) i]
        exact mem_sub_pow (by simp) ((totalDegree_X _).trans_le (le_trans (by norm_num) hR))
  obtain ⟨G, h_main_conjunction, G2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (finSuccEquiv K v Q)
    (by simpa using Q_nonneg_diagonal) 0
  rw [map_zero, sub_zero] at h_main_conjunction G2
  have ad_cubed_eq_ad := (degree_2 Q (0 + (finSuccEquiv K v Q).rootMultiplicity 0)).trans bad_prime_condition
  nth_rw 1 [h_main_conjunction] at ad_cubed_eq_ad
  rw [Polynomial.coeff_X_pow_mul] at ad_cubed_eq_ad
  rw [← ev, h_main_conjunction, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at matrix_auxiliary_linear_relation_existence
  have form_preservation_diophantine : ∀ τ, aeval (growth_factor_growth_sequence_moments M' (ι c0) τ) (G.eval₂ (rename (ι ∘ j) : _ →ₐ[K] _) T) =
      G.eval₂ (aeval (growth_factor_growth_sequence_moments M c0 τ ∘ j) : _ →ₐ[K] ℂ) (aeval (growth_factor_growth_sequence_moments M' (ι c0) τ) T) := fun τ =>
    (Polynomial.hom_eval₂ G _ (aeval (growth_factor_growth_sequence_moments M' (ι c0) τ) : _ →ₐ[K] ℂ).toRingHom T).trans
      (congrArg (G.eval₂ · _) (RingHom.ext fun p => (aeval_rename _ _ p).trans (by rw [rr]; rfl)))
  have dvr_uniformizer_order := gen _ ((form_preservation_diophantine q).trans ((mul_eq_zero.1 matrix_auxiliary_linear_relation_existence).resolve_left (pow_ne_zero _ fun h => mul_ne_zero
    (pow_ne_zero D (inv_ne_zero c1)) t2 ((irreducible_triple_structure τ₁).symm.trans (gen T h τ₁ t1 c1)))))
  obtain ⟨H, H1, -, H2⟩ := hom (rename j (G.coeff 0)) c0
  replace H1 := H1.mul (isHomogeneous_X ℂ c0)
  refine ⟨_, ⟨⟨_, (Nat.succ_le_succ ((totalDegree_rename_le _ _).trans ad_cubed_eq_ad)).trans (le_one_of_le_enum hR ?_), H1⟩,
    fun _ => trivial⟩, ⟨q, sub q_bracket_bound, ?_⟩, fun W hW w_of_EE_identity w_of_WEx_identity τ hτ => ?_⟩
  · have : (Finset.univ.image (growth_factor_growth_sequence_moments M c0 q)).card ≤ R := Finset.card_image_le.trans le_two_pow_T
    have : (Finset.univ.image (growth_factor_growth_sequence_moments M' (ι c0) q)).card ≤ R := Finset.card_image_le.trans ((nat_seq_to_real_seq M').trans_le k_leq_R_bound)
    have := le_refl R
    rw [Nat.succ_eq_add_one]
    repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound
  · rw [map_mul, eval_X]
    exact mul_ne_zero (fun h => G2 (Polynomial.X_dvd_iff.2 (ind _ ((aeval_rename _ _ _).symm.trans
      ((H2 _ q0).1 h))))) q0
  obtain ⟨W', u1, double_submodule_via_product, rfl, -, triple_product_of_t_minus_one_is_zero⟩ := group_action_height_bounds.lift_set_along_divisibility x e7_weight_finset coefficient_true_branch d_j_b_maps_join_SS_to_join_SS nm int l l' d hW (.inl hV'.1) w_of_EE_identity
  obtain ⟨τ', h3, s, -, h4⟩ := par _ double_submodule_via_product τ hτ
  refine (h4 ▸ scaling H1 s (rational_theta_series M τ')).trans (mul_eq_zero_of_right _ ?_)
  rw [map_mul, aeval_X, mul_eq_zero, or_iff_not_imp_right]
  refine fun h0 => (H2 _ h0).2 ((aeval_rename _ _ _).trans ?_)
  have := dvr_uniformizer_order τ' (double_submodule_via_product h3) h0
  rwa [form_preservation_diophantine, irreducible_triple_structure, hP W' u1 double_submodule_via_product (triple_product_of_t_minus_one_is_zero.trans_lt (w_of_WEx_identity.trans_eq bilinear_form_action_on_basis.symm)) τ' h3, mul_zero, Polynomial.eval₂_at_zero] at this

end approximation_growth_bounds.U.approximation_descent

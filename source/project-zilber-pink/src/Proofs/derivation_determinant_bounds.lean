import Proofs.diophantine_approximation_data
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

theorem absolute_value_entry_bound {k : Type} [Field k] (v : AbsoluteValue k ℝ) {ρ : ℕ} {P : ℝ} {A : (Fin ρ → k) → ℝ → Prop}
    (H : ∀ (r : Fin ρ → Fin ρ → k) (b : Fin ρ → ℝ), (∀ j, A (r j) (b j)) → v (Matrix.of r).det ≤ P * ∏ j, b j) (h1 : ∀ j, A (fun i => if j = i then 1 else 0) 1)
    (z : Fin ρ) {r : Fin ρ → k} {b : ℝ} (h : A r b) : v (r z) ≤ P * b := by
  have := H (Function.update (fun j i => if j = i then 1 else 0) z r) (Function.update (fun _ => 1) z b) fun j => by
    by_cases e : j = z
    · rw [e, Function.update_self, Function.update_self]; exact h
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h1 j
  rw [Finset.prod_update_of_mem (Finset.mem_univ z), Finset.prod_const_one, mul_one] at this
  have e : ((1 : Matrix (Fin ρ) (Fin ρ) k).updateRow z r).det = r z := by
    rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
    rfl
  exact e ▸ this
theorem real_exponent_bound_triple {E P a b f : ℝ} {n n' : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P * 1) (hf : f ≤ P * 1) (ha : a ≤ P * max 1 f ^ 2)
    (hb : b ≤ E ^ n) (hn : n ≤ n') : a ≤ E ^ n' * P ^ 3 ∧ b ≤ E ^ n' * P ^ 3 ∧ 1 ≤ E ^ (n' + 1) * P ^ 3 := by
  rw [mul_one] at hP hf
  have two_pow_le_ack_three : 1 ≤ P ^ 3 := one_le_pow₀ hP
  refine ⟨ha.trans (le_trans ?_ (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hE))),
    (hb.trans (pow_le_pow_right₀ hE hn)).trans (le_mul_of_one_le_right (by positivity) two_pow_le_ack_three),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) two_pow_le_ack_three⟩
  rw [pow_succ' P 2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (max_le hP hf) 2) (by linarith)

namespace quaternion_structure
variable {S : number_field_growth_data} {O C X : Type} [Fintype O] [Fintype C] [Fintype X] {D : quaternion_structure S O C X}
theorem base_change_data.evaluation_expansion_formula (hD : D.base_change_data) (δ : D.is_derivation_subring_filter_adjoin) (h : ∀ o b, δ (D.saturation_set δ o b) = 0) (χ : X) {c : O → C}
    (hc : ∀ o, D.x o (c o) 0 ≠ 0) : D.commutation_with δ χ = δ (D.evaluate_group_homomorphism_at_point δ (D.cluster_set_def χ c)) - ∑ o, D.e χ o * D.block_submodule_construction δ o (c o) := by
  rw [hD.derivative_frobenius_expansion δ χ hc, map_add, map_sum, commutation_with]
  simp only [dft_sum, hD.delta_eq_difference δ h _ _ (hc _), mul_sub, Finset.sum_sub_distrib]
  ring

theorem base_change_data.step_at (hD : D.base_change_data) [Nonempty C] (h0 : quotient_ker_one_minus_sigma_mod_range) (intro_hypothesis_12 : schanuel_type_inequality_height_bounds_and_theta_series_approximation) {ρ : ℕ} (pred_trace : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.is_derivation_subring_filter_adjoin) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) (J : Fin ρ → O × C) (z : Fin ρ)
    (left_kernel_of_one_minus_eps : ∀ i j, D.saturation_set (δ i) (J j).1 (J j).2 = if j = i then 1 else 0) (sym_implies : ∀ o b, D.saturation_set (δ z) o b ∈ D.k₀) (χ : X) :
    D.commutation_with (δ z) χ ∈ D.k₀ := by
  classical
  have lm : ∀ c, germ_eval_ring_hom S (D.cluster_set_def χ c) ∈ D.K := fun c => test_function_values_in_K (φ := Empty.elim) (fun f => f.elim) (.inr (.inl (χ, c)))
  have good_dim : ∀ c, D.evaluate_group_homomorphism_at_point (δ z) (D.cluster_set_def χ c) ∈ D.K := fun c => mul_mem (inv_mem (lm c)) (hK _ _ (lm c))
  choose φ hφ using fun c => hD.rep (good_dim c)
  have hφ' : ∀ c, germ_eval_ring_hom S (φ c) ∈ D.K := fun c => (hφ c).symm ▸ good_dim c
  obtain ⟨d, ω, hd, hω⟩ := hD.finite_transversal δ hK hφ'
  obtain ⟨P, hP⟩ : ∃ P : (O → C) → MvPolynomial (O × Option (Fin 4 × C)) ℚ, ∀ c,
    P c = -∑ o, D.e χ o * MvPolynomial.rename (Prod.mk o) (D.W (c o)) := ⟨_, fun _ => rfl⟩
  choose n Q hn using fun c => mv_polynomial_bounded_by_power (P c)
  let point_y_coordinate : (O → C) → is_real_vector S := fun c => d z (.inr (.inr c)) +
    aeval (fun p : O × _ => option_eval_selector D.ζ D.u (ω z p.1) (fun c' => D.x p.1 c' / D.x p.1 (c p.1)) p.2) (P c)
  have hy : ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) → germ_eval_ring_hom S (point_y_coordinate c) = D.commutation_with (δ z) χ := fun c hc => by
    rw [hD.evaluation_expansion_formula _ (fun o b => derivation_vanishes_on_k0 _ (sym_implies o b)) χ hc, map_add, hd, ring_hom_commutes_with_aeval_witt_vector_pair_constructions, hP, map_neg, map_sum, ← hφ, sub_eq_add_neg]
    refine congrArg (fun y => _ + -y) (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_mul, map_intCast, MvPolynomial.aeval_rename, block_submodule_construction, ← funext (hω z o), ← option_eval_selector_naturality (germ_eval_ring_hom S) germ_inv]
    rfl
  have c0 : ∀ o, D.x o (D.c₀ o) 0 ≠ 0 := fun o => by rw [hD.one]; exact one_ne_zero
  have key := hD.use h0 intro_hypothesis_12 pred_trace δ hφ' hd hω
    (Sum.elim (fun p : O × _ => option_eval_selector D.ζ D.u (ω z p.1) D.u p.2) fun q : Finset.univ.biUnion Q => algebraMap ℚ _ q.1) (by
      rintro (⟨o, i⟩ | q)
      · exact option_eval_selector_preserves_property (fun z => germ_eval_ring_hom S z ∈ D.k₀) hD.ring_hom_agreement_on_vanishing_elements.1 (fun c => ⟨hD.ring_hom_agreement_on_vanishing_elements.2 c, inv_mem (hD.ring_hom_agreement_on_vanishing_elements.2 c)⟩)
          (fun b => (hω z o b).symm ▸ sym_implies o b) hD.ring_hom_agreement_on_vanishing_elements.2 i
      · exact ((germ_eval_ring_hom S).map_rat_algebraMap q.1).symm ▸ ratio_in_multiplicative_set q.1) 3 (Finset.univ.sup n + 1) (by norm_num) (point_y_coordinate D.c₀) 1 ?_
  · rwa [map_one, div_one, hy _ c0] at key
  have e1 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) → point_y_coordinate D.c₀ m = point_y_coordinate c m :=
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => germ_eq_iff_eventually_eq_ultrametric_germ_davenport.1 ((hy _ c0).trans (hy c hc).symm)
  have e2 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, φ c m = ((D.cluster_set_def χ c)⁻¹ * d z (.inr (.inl (χ, c)))) m :=
    eventually_all.2 fun c => germ_eq_iff_eventually_eq_ultrametric_germ_davenport.1 (by rw [hφ, map_mul, germ_inv, hd]; rfl)
  have g_inverse_lipschitz : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ j i, ω i (J j).1 (J j).2 m = (if j = i then 1 else 0 : is_real_vector S) m :=
    eventually_all.2 fun j => eventually_all.2 fun i => germ_eq_iff_eventually_eq_ultrametric_germ_davenport.1 (by rw [hω, left_kernel_of_one_minus_eps, apply_ite (germ_eval_ring_hom S), map_one, map_zero])
  filter_upwards [e1, e2, g_inverse_lipschitz] with m e1 e2 g_inverse_lipschitz
  refine ⟨one_ne_zero, fun v c E R hc hE ht H => ?_⟩
  have h1 : ∀ j, local_data_structure_p_adic_valuation_galois_2 v (fun i o e => ω i o e m) (D.height_bind_le φ · m) (fun i j => d i j m) c (fun i => if j = i then 1 else 0) 1 :=
    fun j => ⟨le_rfl, .inl ⟨(J j).1, (J j).2, funext fun i => ((g_inverse_lipschitz j i).trans (ite_apply _ _ _ _)).symm⟩⟩
  have a1 := absolute_value_entry_bound v H h1 z (h1 z)
  have a2 := absolute_value_entry_bound v H h1 z ⟨le_rfl, .inr (.inl ⟨χ, rfl⟩)⟩
  have a3 := absolute_value_entry_bound v H h1 z ⟨one_le_pow₀ (le_max_left _ _), .inr (.inr ⟨c, rfl, le_rfl⟩)⟩
  have a_le_t_minus_invR_times_J_with_Q := hn c (S.k m) v E
    (fun p : O × _ => option_eval_selector D.ζ D.u (ω z p.1) (fun c' => D.x p.1 c' / D.x p.1 (c p.1)) p.2 m) hE
    (fun p => option_eval_selector_preserves_property (fun z : is_real_vector S => v (z m) ≤ E) (ht (.inl (p.1, none)))
      (fun e => ⟨ht (.inl (p.1, some (0, e))), ht (.inl (p.1, some (1, e)))⟩) (fun e => ht (.inl (p.1, some (2, e))))
      (fun c' => ((hc p.1).2 c').trans hE.1) p.2)
    fun q hq => ht (.inr ⟨q, Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hq⟩⟩)
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := real_exponent_bound_triple hE.1 ((map_one v).ge.trans ((congrArg v (if_pos rfl)).ge.trans a1))
    ((congrArg v (e2 c)).le.trans a2) a3 a_le_t_minus_invR_times_J_with_Q (Finset.le_sup (Finset.mem_univ c))
  refine ⟨?_, (map_one v).le.trans card_le_two_pow_T⟩
  rw [e1 c fun o => hD.nz _ _ _ _ (hc o).1, pow_succ', mul_assoc]
  exact hE.add bound_iterated ((congrArg v (ring_hom_commutes_with_aeval_witt_vector_pair_constructions (Pi.evalRingHom (fun m => S.k m) m) _ _)).le.trans k_leq_R_bound)

theorem base_change_data.valuation_data_from_singletons (hD : D.base_change_data) [Nonempty C] (h0 : quotient_ker_one_minus_sigma_mod_range) (intro_hypothesis_12 : schanuel_type_inequality_height_bounds_and_theta_series_approximation) {ρ : ℕ} (pred_trace : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.is_derivation_subring_filter_adjoin) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) {Ω : O × C → Fin ρ → S.G} {L : X → Fin ρ → S.G}
    (sym_implies : ∀ p i, Ω p i = D.saturation_set (δ i) p.1 p.2) (hL : ∀ χ i, L χ i = D.evaluate_group_homomorphism_at_point (δ i) (D.l χ)) (I I' : Fin ρ → (O × C) ⊕ X)
    (h : ∀ j, ((I j).isLeft = true ↔ (j : ℕ) < (Matrix.of Ω).rank) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < (Matrix.of Ω).rank)) :
    (Matrix.of fun j => Sum.elim Ω L (I j)).det / (Matrix.of fun j => Sum.elim Ω L (I' j)).det ∈ D.k₀ := by
  classical
  obtain ⟨d, ω, hd, hω⟩ := hD.finite_transversal δ hK (φ := Empty.elim) fun f => f.elim
  obtain ⟨𝒟, -, delta_x_expansion_sum⟩ := hD.delta_x_expansion_sum
  let rr : (O → C) → (O × C) ⊕ X → Fin ρ → is_real_vector S := fun c =>
    Sum.elim (fun p i => ω i p.1 p.2) fun χ i => (D.cluster_set_def χ c)⁻¹ * d i (.inr (.inl (χ, c)))
  have key : ∀ I : Fin ρ → (O × C) ⊕ X, (∀ j : Fin ρ, (j : ℕ) < (Matrix.of Ω).rank → (I j).isLeft = true) →
      (Matrix.of fun j => Sum.elim Ω L (I j)).det ≠ 0 → ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) →
      germ_eval_ring_hom S (Matrix.of fun j => rr c (I j)).det = (Matrix.of fun j => Sum.elim Ω L (I j)).det := fun I hI kernel_nonzero c hc => by
    have r1 : ∀ p, (fun i => germ_eval_ring_hom S (rr c (.inl p) i)) = Ω p := fun p => funext fun i => (hω i _ _).trans (sym_implies p i).symm
    refine ((germ_eval_ring_hom S).map_det _).trans (det_invariant_mod_submodule ((Matrix.rank_le_card_width (Matrix.of Ω)).trans (Fintype.card_fin ρ).le) (Submodule.span _ (Set.range Ω))
      (Matrix.rank_eq_finrank_span_row (Matrix.of Ω)).symm _ (fun j i => germ_eval_ring_hom S (rr c (I j) i)) (fun j hj => ?_)
      (fun j => ?_) kernel_nonzero)
    · obtain ⟨p, e⟩ := Sum.isLeft_iff.1 (hI j hj)
      rw [e]
      exact ⟨Submodule.subset_span ⟨p, rfl⟩, r1 p⟩
    · rcases I j with p | χ
      · exact (sub_eq_zero.2 (r1 p)).symm ▸ zero_mem _
      · have : (fun i => germ_eval_ring_hom S (rr c (.inr χ) i)) - L χ =
            ∑ o, ∑ b, (D.e χ o * ((germ_eval_ring_hom S (D.x o (c o)))⁻¹ * 𝒟 o (c o) b)) • Ω (o, b) := funext fun i => by
          have e : germ_eval_ring_hom S (rr c (.inr χ) i) = D.evaluate_group_homomorphism_at_point (δ i) (D.cluster_set_def χ c) := (map_mul _ _ _).trans (by rw [germ_inv, hd]; rfl)
          rw [Pi.sub_apply, e, hD.derivative_frobenius_expansion _ χ hc, hL, add_sub_cancel_left]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sym_implies, evaluate_group_homomorphism_at_point, delta_x_expansion_sum, Finset.mul_sum, mul_assoc]
        exact this.symm ▸ sum_mem fun o _ => sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  by_cases n1 : (Matrix.of fun j => Sum.elim Ω L (I j)).det = 0
  · rw [n1, zero_div]; exact zero_mem _
  by_cases shift_two : (Matrix.of fun j => Sum.elim Ω L (I' j)).det = 0
  · rw [shift_two, div_zero]; exact zero_mem _
  have c0 : ∀ o, D.x o (D.c₀ o) 0 ≠ 0 := fun o => by rw [hD.one]; exact one_ne_zero
  have matrix_right_inverse := key I (fun j => (h j).1.2) n1
  have matrix_left_inverse := key I' (fun j => (h j).2.2) shift_two
  rw [← matrix_right_inverse _ c0, ← matrix_left_inverse _ c0]
  refine hD.use h0 intro_hypothesis_12 pred_trace δ (fun f => f.elim) hd hω Empty.elim (fun f => f.elim) 1 0 one_pos _ _ ?_
  filter_upwards [germ_ne_zero_iff_eventually_ne_zero.1 ((matrix_left_inverse _ c0).trans_ne shift_two),
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => germ_eq_iff_eventually_eq_ultrametric_germ_davenport.1 ((matrix_right_inverse _ c0).trans (matrix_right_inverse c hc).symm),
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => germ_eq_iff_eventually_eq_ultrametric_germ_davenport.1 ((matrix_left_inverse _ c0).trans (matrix_left_inverse c hc).symm)]
    with m e0 e1 e2
  refine ⟨e0, fun v c E P hc _ _ H => ?_⟩
  have fin : ∀ I : Fin ρ → (O × C) ⊕ X, v ((Matrix.of fun j => rr c (I j)).det m) ≤ E ^ 0 * P ^ 1 := fun I => by
    refine (congrArg v ((Pi.evalRingHom (fun m => S.k m) m).map_det _)).le.trans
      ((H (fun j i => rr c (I j) i m) (fun _ => 1) fun j => ⟨le_rfl, ?_⟩).trans (by simp))
    rcases I j with p | χ
    · exact .inl ⟨p.1, p.2, rfl⟩
    · exact .inr (.inl ⟨χ, rfl⟩)
  rw [e1 c fun o => hD.nz _ _ _ _ (hc o).1, e2 c fun o => hD.nz _ _ _ _ (hc o).1]
  exact ⟨fin I, fin I'⟩

theorem base_change_data.index_type_constructor (hD : D.base_change_data) [Nonempty C] (h0 : quotient_ker_one_minus_sigma_mod_range) (intro_hypothesis_12 : schanuel_type_inequality_height_bounds_and_theta_series_approximation) (exists_valuation : rank_factorization_dichotomy) :
    ∃ δ : D.is_derivation_subring_filter_adjoin, (∃ j, δ (D.gen j) ≠ 0) ∧ (∀ o b, δ (D.saturation_set δ o b) = 0) ∧ ∀ χ, δ (D.commutation_with δ χ) = 0 := by
  classical
  obtain ⟨ρ, I, δ, tr, hI, hK, hz⟩ := ext_galois_basis (F := D.k₀) D.gen
  have hρ : 0 < ρ := Nat.pos_of_ne_zero fun e => by
    obtain ⟨p | χ, h⟩ := hD.pos
    · exact h (hD.alg _ (hz e (.inl p)))
    · exact h (hD.alg _ (hz e (.inr χ)))
  obtain ⟨𝒟, ring_int_embedding, delta_x_expansion_sum⟩ := hD.delta_x_expansion_sum
  obtain ⟨Ω, sym_implies⟩ : ∃ Ω : O × C → Fin ρ → S.G, ∀ p i, Ω p i = D.saturation_set (δ i) p.1 p.2 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : X → Fin ρ → S.G, ∀ χ i, L χ i = D.evaluate_group_homomorphism_at_point (δ i) (D.l χ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨tuple_x, hcb⟩ : ∃ tuple_x : (Fin ρ → S.G) → D.is_derivation_subring_filter_adjoin, ∀ x a, tuple_x x a = (fun i => δ i a) ⬝ᵥ x := ⟨_, fun x => singletons_iInf x δ⟩
  have one_le_I_one : ∀ x o b, D.saturation_set (tuple_x x) o b = Ω (o, b) ⬝ᵥ x := fun x o b => by
    simp only [saturation_set, hcb, dotProduct, sym_implies, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have one_le_two_pow_nat : ∀ x χ, D.evaluate_group_homomorphism_at_point (tuple_x x) (D.l χ) = L χ ⬝ᵥ x := fun x χ => by
    simp only [evaluate_group_homomorphism_at_point, hcb, dotProduct, hL, Finset.mul_sum, mul_assoc]
  have inj : ∀ x, (∀ j, tuple_x x (D.gen j) = 0) → x = 0 := fun x h => funext fun j => by
    have := h (I j)
    rw [hcb] at this
    simpa [dotProduct, hI] using this
  have positive_definite_preserved_by : ∀ δ : D.is_derivation_subring_filter_adjoin, (∀ o b, D.saturation_set δ o b = 0) → ∀ o c, δ (germ_eval_ring_hom S (D.x o c)) = 0 := fun δ h o c => by
    simp only [delta_x_expansion_sum, h, mul_zero, Finset.sum_const_zero]
  have k_times_Co_le : ∀ δ : D.is_derivation_subring_filter_adjoin, (∀ o c, δ (germ_eval_ring_hom S (D.x o c)) = 0) → ∀ o b, D.saturation_set δ o b = 0 := fun δ h o b => by
    simp only [saturation_set, h, mul_zero, Finset.sum_const_zero]
  have rk : (Matrix.of (Sum.elim Ω L)).rank = ρ := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => inj x ?_),
      Module.finrank_fin_fun]
    rintro (p | χ)
    · exact positive_definite_preserved_by _ (fun o b => (one_le_I_one x o b).trans (congrFun hx (.inl (o, b)))) _ _
    · exact (mul_eq_zero.1 ((one_le_two_pow_nat x χ).trans (congrFun hx (.inr χ)))).resolve_left
        (inv_ne_zero (germ_ne_zero_iff_eventually_ne_zero.2 (.of_forall (hD.bounded_witness_exists χ))))
  obtain ⟨x, x0, x1, c0_prime_bound⟩ | ⟨Y, J, one_le_y_x, y2⟩ := exists_valuation S.G D.k₀ ρ _ _ _ Ω L rfl rk hρ (hD.valuation_data_from_singletons h0 intro_hypothesis_12 tr δ hK sym_implies hL)
  · have a1 : ∀ o b, D.saturation_set (tuple_x x) o b = 0 := fun o b => (one_le_I_one x o b).trans (x1 _)
    refine ⟨tuple_x x, not_forall.1 fun h => x0 (inj x h), fun o b => by rw [a1, map_zero], fun χ => ?_⟩
    rw [commutation_with, one_le_two_pow_nat, derivation_vanishes_on_k0 _ (c0_prime_bound χ), zero_sub, map_neg, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [dft_sum, block_submodule_construction, map_complement _ _ (option_eval_selector_preserves_property (fun z => tuple_x x z = 0) (derivation_vanishes_on_k0 _ hD.ring_hom_agreement_on_vanishing_elements.1)
      (fun c => ⟨derivation_vanishes_on_k0 _ (hD.ring_hom_agreement_on_vanishing_elements.2 c), derivation_vanishes_on_k0 _ (inv_mem (hD.ring_hom_agreement_on_vanishing_elements.2 c))⟩) (fun b => by rw [a1, map_zero]) fun c => by
        rw [germ_div, Derivation.leibniz_div, positive_definite_preserved_by _ a1, positive_definite_preserved_by _ a1, smul_zero, smul_zero, sub_zero, smul_zero])
      fun q => derivation_vanishes_on_k0 _ (ratio_in_multiplicative_set q), mul_zero]
  · have a1 : ∀ i o b, D.saturation_set (tuple_x fun j => Y j i) o b ∈ D.k₀ := fun i o b => (one_le_I_one _ o b).symm ▸ y2 (o, b) i
    have a2 : ∀ i j, D.saturation_set (tuple_x fun j => Y j i) (J j).1 (J j).2 = if j = i then 1 else 0 := fun i j =>
      (one_le_I_one _ _ _).trans (congrFun (congrFun one_le_y_x j) i)
    have a3 : ∀ i j, Y j i ∈ D.K := fun i => unique_solution_bound D.K (fun (p : O × C) i => δ i (germ_eval_ring_hom S (D.x p.1 p.2)))
      (fun p i => hK i _ (generator_in_K (.inl p))) (fun x hx => by
        have : (Matrix.of fun j => Ω (J j)) *ᵥ x = 0 := funext fun j =>
          (one_le_I_one x _ _).symm.trans (k_times_Co_le _ (fun o c => (hcb x _).trans (hx (o, c))) _ _)
        rw [← Matrix.one_mulVec x, ← mul_eq_one_comm.1 one_le_y_x, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero])
      (fun j => Y j i) fun p => by
        rw [← hcb, delta_x_expansion_sum]
        exact sum_mem fun b _ => mul_mem (ring_int_embedding _ _ _) (D.K.algebraMap_mem ⟨_, a1 i _ b⟩)
    refine ⟨tuple_x fun j => Y j ⟨0, hρ⟩, not_forall.1 fun h => ?_, fun o b => derivation_vanishes_on_k0 _ (a1 _ o b), fun χ => derivation_vanishes_on_k0 _
      (hD.step_at h0 intro_hypothesis_12 tr (fun i => tuple_x fun j => Y j i) (fun i a ha => ?_) J ⟨0, hρ⟩ a2 (a1 _) χ)⟩
    · have := a2 ⟨0, hρ⟩ ⟨0, hρ⟩
      rw [k_times_Co_le _ fun o c => h (.inl (o, c)), if_pos rfl] at this
      exact zero_ne_one this
    · rw [hcb]
      exact sum_mem fun j _ => mul_mem (hK j a ha) (a3 i j)
end quaternion_structure

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport

import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

theorem natural_number_inequality_pair {a m e l w : ℕ} {μ : ENNReal} (hμ : μ = (l : ENNReal) / w)
    (h : (a : ENNReal) + m / (e * μ) ≤ m) : a ≤ m ∧ m * w ≤ (m - a) * e * l := by
  have ham : a ≤ m := by
    have : (a : ENNReal) ≤ m := le_trans le_self_add h
    exact_mod_cast this
  refine ⟨ham, ?_⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  subst hμ
  have h1 : (m : ENNReal) / (e * ((l : ENNReal) / w)) ≤ ((m - a : ℕ) : ENNReal) := by
    rw [ENNReal.natCast_sub]
    exact ENNReal.le_sub_of_add_le_left (ENNReal.natCast_ne_top _) h
  have hw0 : (w : ENNReal) ≠ 0 := by exact_mod_cast hw.ne'
  have kernel_nonzero : (e : ENNReal) * ((l : ENNReal) / w) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hw0)
  rw [ENNReal.div_le_iff_le_mul (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl kernel_nonzero)] at h1
  have h2 : (m : ENNReal) * w ≤ ((m - a : ℕ) : ENNReal) * e * l :=
    calc (m : ENNReal) * w ≤ ((m - a : ℕ) : ENNReal) * (e * ((l : ENNReal) / w)) * w := by gcongr
      _ = ((m - a : ℕ) : ENNReal) * e * l := by
        rw [mul_assoc, mul_assoc, mul_assoc, ENNReal.div_mul_cancel hw0 (ENNReal.natCast_ne_top _)]
  exact_mod_cast h2

theorem weighted_inequality_bound_height_valuation_transfer {a m e l w k : ℕ} (hl : 0 < l) (hwl : w ≤ l) (final_assembly_result : k ≤ m)
    (ham : a ≤ m) (h : m * w ≤ (m - a) * e * l) : a * e + k ≤ m * e + k * (l - w) / l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ham
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hwl
  simp only [Nat.add_sub_cancel_left] at h ⊢
  have gauss_valuation_on_polynomials := Nat.div_add_mod (k * v) (w + v)
  have infimum_related_value := Nat.mod_lt (k * v) hl
  by_contra hc
  push Not at hc
  have h3 : d * e + k * v / (w + v) + 1 ≤ k := by nlinarith
  nlinarith [Nat.mul_le_mul_left (w + v) h3, Nat.mul_le_mul_right w final_assembly_result]

theorem power_le_one_implies_x_le_one {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {γ x : Γ₀}
    (h0 : γ ≠ 0) (h1 : γ ≤ 1) {N M : ℕ} (hNM : N ≤ M) (h : γ ^ N * x ≤ γ ^ M) : x ≤ 1 :=
  (pow_ne_zero N h0).isUnit.le_of_mul_le_mul_left
    (by rw [mul_one]; exact h.trans (pow_le_pow_right_of_le_one' h1 hNM))

theorem det_of_matrix_entries_in_valuation_subring {K : Type} [Field K] (O : ValuationSubring K) {p : ℕ}
    (M : Matrix (Fin p) (Fin p) K) (h : ∀ a i, M a i ∈ O) : M.det ∈ O := by
  have hM : M = (O.subtype : O →+* K).mapMatrix (Matrix.of fun a i => (⟨M a i, h a i⟩ : O)) := by
    ext a i; rfl
  rw [hM, ← RingHom.map_det]
  exact (Matrix.det (Matrix.of fun a i => (⟨M a i, h a i⟩ : O))).2

theorem valuation_bound_from_matrix_factorization {K : Type} [Field K] (O : ValuationSubring K) {π U G : K}
    {t m a e : ℕ} {c : Fin t → K} (M : Fin t → Fin m → K) (cf : Fin m → ℕ)
    (hU : O.valuation U = O.valuation π ^ e) (heq : U ^ a * G = ∑ i, c i * ∏ j, M i j)
    (hc : ∀ i, c i ∈ O)
    (hM : ∀ i j, O.valuation (M i j) * O.valuation π ^ cf j ≤ O.valuation π ^ e) :
    O.valuation π ^ (a * e + ∑ j, cf j) * O.valuation G ≤ O.valuation π ^ (m * e) := by
  have hs : O.valuation ((∑ i, c i * ∏ j, M i j) * π ^ ∑ j, cf j) ≤ O.valuation π ^ (m * e) := by
    rw [Finset.sum_mul]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul, map_mul, map_prod, map_pow, ← Finset.prod_pow_eq_pow_sum, mul_assoc,
      ← Finset.prod_mul_distrib]
    calc _ ≤ 1 * ∏ j : Fin m, O.valuation π ^ e :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 (hc i)) (Finset.prod_le_prod fun j _ => hM i j)
      _ = _ := by
        rw [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [← heq, map_mul, map_mul, map_pow, map_pow, hU] at hs
  convert hs using 1
  rw [← pow_mul, pow_add, mul_comm e a, mul_right_comm]

theorem fiber_card_as_sum_of_row_fibers {m p n : ℕ} (J : Fin m → Fin p → Fin n) (i : Fin n) :
    Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} =
      ∑ e, (Finset.univ.filter fun a => J e a = i).card := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

theorem prop_implication_chain_13 : implication_chain_seven_hypotheses_to_transfer_property := by
  intro h_extra_83 h_intro_param_3 h_main_result_14 computable_expression h_iterated_exp_prop witness_exists_3 h_local_analytic_frac L K _ _ _ _ X Δ n p m E Y τ g b q z ι h_lift_preserves_pair h_main_5 hτ
    obtain_decomposition hq block_sign_matrix
  obtain ⟨hn, pred_trace_hyp, hwl, -⟩ := h_lift_preserves_pair
  obtain ⟨D, h_matrix_identity_2, h_prime_2⟩ := h_main_result_14 L K X n b q z hn hq block_sign_matrix.parameters
  have norm_nonneg_z : ∀ j i, ι j = some i → z i ≠ 0 := by
    intro j i hji hz
    obtain ⟨l, hl⟩ := Δ.proper j
    have hmem := coordinate_in_adjoin_height_valuation_transfer q (eqn_poly Δ b j) l
    rw [block_sign_matrix.ideal j, hji] at hmem
    obtain ⟨c, -, hc⟩ := hmem
    simp only [Option.elim, hz, Fin.sum_univ_one, Matrix.cons_val_zero, mul_zero] at hc
    simp only [eqn_poly, div_eq_zero_iff, pow_eq_zero_iff', X.x_ne b, false_and, or_false] at hc
    exact hl hc
  refine ⟨fun J => (g : K) * (∏ e, reindexed_matrix_det (D ∘ J e) fun a => (τ a : K)) / (p.factorial : K) ^ m *
    ∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} * (Δ.level - Δ.weight j) / Δ.level),
    fun J => ?_, ?_⟩
  swap
  · rw [computable_expression L K n p m D z (fun a => (τ a : K)) (g : K) h_matrix_identity_2]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_div_cancel_right₀]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    cases hj : ι j with
    | none => exact one_ne_zero
    | some i => exact pow_ne_zero _ (norm_nonneg_z j i hj)
  apply h_intro_param_3 L K X n b q _ hn pred_trace_hyp
  intro O p' h_nonvanish_4 hp' h_open_bound
  have hmem : ∀ w, w ∈ O ↔ w ∈ X.stalk_image_subring b p' := fun w => by rw [← h_open_bound]; rfl
  have effective_transfer_hyp : ∀ c : L, algebraMap L K c ∈ O := fun c =>
    (hmem _).2 (element_in_localization_at_prime p' ((X.local_deriv_bound b).algebraMap_mem c))
  have closed_under_d : ∀ i, ∀ w ∈ O, D i w ∈ O := fun i w hw => (hmem _).2 (h_prime_2 p' hp' i w ((hmem w).1 hw))
  have h_ratio_in_o_2 : X.stalk_image_subring b q ⊆ O := fun w hw => (hmem w).2 (localization_antitone_in_prime hp' hw)
  have h_xj_in_o : ∀ i, z i ∈ O := fun i =>
    h_ratio_in_o_2 (valuation_subring_in_localization q (by rw [← block_sign_matrix.parameters]; exact coordinate_in_adjoin_height_valuation_transfer q z i))
  have h_product_bound_6 : is_valuation_ring_of_chart X O := ⟨h_nonvanish_4, b, p', h_open_bound⟩
  have hfac : ((p.factorial : K) ^ m)⁻¹ ∈ O := by
    have := effective_transfer_hyp (((p.factorial : L) ^ m)⁻¹)
    simpa using this
  have h_elim_in_ideal : ∀ (j) (f : Fin n → ℕ), (ι j).elim 1 (fun i => z i ^ f i) ∈ O := by
    intro j f
    cases ι j with
    | none => exact O.one_mem
    | some i => exact pow_mem (h_xj_in_o i) _
  have h_prod_in_o : ∀ f : Fin Δ.count → Fin n → ℕ, (∏ j, (ι j).elim 1 fun i => z i ^ f j i) ∈ O :=
    fun f => prod_mem fun j _ => h_elim_in_ideal j (f j)
  beta_reduce
  rw [div_eq_mul_inv, mul_right_comm]
  refine mul_mem ?_ hfac
  rcases h_main_5 O h_product_bound_6 with hW | hW
  · have hE : ∀ x : E, (x : K) ∈ O := fun x => by
      have : x ∈ O.comap (algebraMap E K) := hW ▸ ValuationSubring.mem_top x
      exact ValuationSubring.mem_comap.1 this
    refine mul_mem (mul_mem (hE g) (prod_mem fun e _ => ?_)) (h_prod_in_o _)
    exact det_of_matrix_entries_in_valuation_subring O _ fun a i => closed_under_d _ _ (hE _)
  obtain ⟨u, a, hu, ham, hreg⟩ := obtain_decomposition _ hW
  have h_level_bounds : is_expressible_over_set L p m (O.comap (algebraMap E K) : Set E) (omega_tprod L m τ (u ^ a * g)) := by
    simpa only [omega_tprod, smul_smul] using hreg
  obtain ⟨t, c, y, hc, hy, hpb⟩ := h_iterated_exp_prop L K E p m τ (u ^ a * g) _ hτ h_level_bounds
  have c_choice_2 : ∀ i, (c i : K) ∈ O := fun i => ValuationSubring.mem_comap.1 (hc i)
  have h_key_input : ∀ i e i', (y i e i' : K) ∈ O := fun i e i' => ValuationSubring.mem_comap.1 (hy i e i')
  have heq : ∀ J : Fin m → Fin p → Fin n,
      (u : K) ^ a * ((g : K) * ∏ e, reindexed_matrix_det (D ∘ J e) fun a => (τ a : K)) =
      ∑ i, (c i : K) * ∏ e, reindexed_matrix_det (D ∘ J e) fun i' => (y i e i' : K) := fun J => by
    have h := hpb fun e => D ∘ J e
    push_cast at h
    rw [← h, mul_assoc]
  obtain ⟨-, π, hπ, hdisc⟩ := h_extra_83 L K X O h_product_bound_6
  have hu0 : (u : K) ≠ 0 := by simpa using hu.1
  have h_val_lt_one_2 : O.valuation (u : K) < 1 := (comap_valuation_lt_one_iff_height_valuation_transfer (algebraMap E K) O u).1 hu.uniformizer_valuation_lt_one
  obtain ⟨j, hj⟩ := hdisc _ hu0
  have pi_ne_zero_2 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ.1
  have h_level_bound_2 : O.valuation π < 1 := hπ.uniformizer_valuation_lt_one
  have j_pos : 0 ≤ j := by
    by_contra hneg
    push Not at hneg
    have := one_le_zpow_of_nonpos₀ (zero_lt_iff.2 pi_ne_zero_2) h_level_bound_2.le hneg.le
    rw [← hj] at this
    exact absurd h_val_lt_one_2 (not_lt.2 this)
  obtain ⟨e0, rfl⟩ := Int.eq_ofNat_of_zero_le j_pos
  rw [zpow_natCast] at hj
  have rules_z : ramified_extension_of_valuation E O (O.comap (algebraMap E K)) e0 := ⟨rfl, π, u, hπ, hu, hj⟩
  have he0 := rules_z.to_nat_primrec
  have main_result_assembled_ultrametric_germ_davenport : valuation_invariant_height_valuation_transfer X (valuation_bound_height_valuation_transfer Δ) E (O.comap (algebraMap E K)) ≤
      e0 * valuation_bound_height_valuation_transfer Δ O :=
    iInf_le_of_le O (iInf_le_of_le e0 (iInf_le_of_le ⟨h_product_bound_6, rules_z⟩ le_rfl))
  have h_a_plus_one_le : (a : ENNReal) + m / (e0 * valuation_bound_height_valuation_transfer Δ O) ≤ m :=
    le_trans (add_le_add_right (ENNReal.div_le_div_left main_result_assembled_ultrametric_germ_davenport _) _) ham
  have h_symplectic_invariance : has_transcendence_basis L E p := ⟨τ, hτ⟩
  rcases h_local_analytic_frac L K X Δ n b q z ι D O block_sign_matrix h_matrix_identity_2 h_product_bound_6 h_ratio_in_o_2 closed_under_d with hμ | ⟨ring_int_embedding, i0, hj0, hzi, hμ⟩
  · obtain ⟨ha, opaque_X_property_from_group_data⟩ := natural_number_inequality_pair (l := 1) (w := 1) (by rw [hμ]; simp) h_a_plus_one_le
    refine mul_mem ?_ (h_prod_in_o _)
    rw [← O.valuation_le_one_iff]
    refine power_le_one_implies_x_le_one pi_ne_zero_2 h_level_bound_2.le (N := a * e0 + ∑ _e : Fin m, 1) (M := m * e0) ?_
      (valuation_bound_from_matrix_factorization O _ (fun _ => 1) hj (heq J) c_choice_2 fun i e => ?_)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at opaque_X_property_from_group_data ⊢
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
      simp only [Nat.add_sub_cancel_left] at opaque_X_property_from_group_data
      nlinarith
    · rw [pow_one, ← hj]
      exact (witness_exists_3 L K E p e0 O π u (D ∘ J e) (y i e) h_symplectic_invariance effective_transfer_hyp hπ hu hj (fun a' => closed_under_d _)
        (h_key_input i e)).1
  have hγ : O.valuation π = O.valuation (z i0) := hπ.eq hzi
  rw [hγ] at hj
  have h_z_ne_zero_2 : O.valuation (z i0) ≠ 0 := (Valuation.ne_zero_iff _).2 hzi.1
  obtain ⟨ha, opaque_X_property_from_group_data⟩ := natural_number_inequality_pair hμ h_a_plus_one_le
  by_cases hinj : ∀ e, Function.Injective (J e)
  swap
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨e, a1, a2, h12, kernel_nonzero⟩ := hinj
    have det_bound_divisibility : reindexed_matrix_det (D ∘ J e) (fun a => (τ a : K)) = 0 :=
      Matrix.det_zero_of_row_eq kernel_nonzero (funext fun i => by simp [h12])
    rw [Finset.prod_eq_zero (Finset.mem_univ e) det_bound_divisibility, mul_zero, zero_mul]
    exact O.zero_mem
  set cf : Fin m → ℕ := fun e => (Finset.univ.filter fun a => J e a = i0).card with hcf
  have cf_le_one : ∀ e, cf e ≤ 1 := fun e => Finset.card_le_one.2 fun a1 h1 a2 h2 => hinj e (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1, h2])
  have hk : ∑ e, cf e ≤ m :=
    calc ∑ e, cf e ≤ ∑ _e : Fin m, 1 := Finset.sum_le_sum fun e _ => cf_le_one e
      _ = m := by simp
  have hcard : Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i0} = ∑ e, cf e :=
    fiber_card_as_sum_of_row_fibers J i0
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := valuation_bound_from_matrix_factorization O _ cf hj (heq J) c_choice_2 fun i e => by
    by_cases hce : cf e = 0
    · rw [hce, pow_zero, mul_one, ← hj]
      refine (witness_exists_3 L K E p e0 O (z i0) u (D ∘ J e) (y i e) h_symplectic_invariance effective_transfer_hyp hzi hu hj (fun a' => closed_under_d _)
        (h_key_input i e)).2 fun a' => ?_
      have kernel_nonzero : J e a' ≠ i0 := Finset.card_filter_eq_zero_iff.1 hce a' (Finset.mem_univ _)
      simp [h_matrix_identity_2.1, kernel_nonzero]
    · rw [le_antisymm (cf_le_one e) (Nat.pos_of_ne_zero hce), pow_one, ← hj]
      exact (witness_exists_3 L K E p e0 O (z i0) u (D ∘ J e) (y i e) h_symplectic_invariance effective_transfer_hyp hzi hu hj (fun a' => closed_under_d _)
        (h_key_input i e)).1
  have h_le_to_nat : O.valuation (∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} * (Δ.level - Δ.weight j) /
        Δ.level)) ≤
      O.valuation (z i0) ^ ((∑ e, cf e) * (Δ.level - Δ.weight ring_int_embedding) / Δ.level) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ring_int_embedding), hj0, map_mul, Option.elim_some, map_pow,
      hcard]
    refine le_trans (mul_le_mul' le_rfl (d := 1) ?_) (le_of_eq (mul_one _))
    rw [map_prod]
    exact Finset.prod_le_one fun j _ => (O.valuation_le_one_iff _).2 (h_elim_in_ideal j _)
  rw [← O.valuation_le_one_iff, map_mul]
  refine power_le_one_implies_x_le_one h_z_ne_zero_2 hzi.uniformizer_valuation_lt_one.le (N := a * e0 + ∑ e, cf e)
    (M := m * e0 + (∑ e, cf e) * (Δ.level - Δ.weight ring_int_embedding) / Δ.level)
    (weighted_inequality_bound_height_valuation_transfer Δ.system_positive_at_index (hwl ring_int_embedding) hk ha opaque_X_property_from_group_data) ?_
  rw [← mul_assoc, pow_add _ (m * e0)]
  exact mul_le_mul' homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_le_to_nat


end bounded_height_framework.height_valuation_transfer

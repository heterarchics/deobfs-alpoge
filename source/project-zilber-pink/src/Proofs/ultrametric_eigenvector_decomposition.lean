import Proofs.matrix_exp_p_adic_norm
import Proofs.matrix_ring_hom_map

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.ultrametric_inverse_eigenvector
open Matrix IsUltrametricDist almost_complex_lattice_automorphic.E.p_adic_complete_regular almost_complex_lattice_automorphic.L

theorem pred_pseudoinverse {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] (f : E →ₗ[K] F) :
    ∃ g : F →ₗ[K] E, ∀ x, f (g (f x)) = f x := by
  obtain ⟨a, ha⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨b, hb⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  exact ⟨a ∘ₗ b, fun x => congrArg Subtype.val ((LinearMap.congr_fun ha _).trans (LinearMap.congr_fun hb (f.rangeRestrict x)))⟩
theorem norm_bound_via_real_span {K E F G : Type} [NontriviallyNormedField K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace K F] [NormedAddCommGroup G] [NormedSpace K G] [FiniteDimensional K F] [FiniteDimensional K G]
    (Φ : E →ₗ[K] F) (Λ : F →ₗ[K] G) (h : ∀ D, Λ D = 0 → ∃ e, Φ e = D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D, ∃ e, ‖e‖ ≤ C * ‖D‖ ∧ ‖D - Φ e‖ ≤ C * ‖Λ D‖ := by
  obtain ⟨P, p⟩ := pred_pseudoinverse Λ
  obtain ⟨Q, q⟩ := pred_pseudoinverse Φ
  obtain ⟨a, a0, ha⟩ := (Q ∘ₗ (.id - P ∘ₗ Λ)).toContinuousLinearMap.bound
  obtain ⟨b, index_three, hb⟩ := P.toContinuousLinearMap.bound
  refine ⟨1 + a + b, by linarith, fun D => ⟨Q (D - P (Λ D)), (ha D).trans (by gcongr; linarith), ?_⟩⟩
  obtain ⟨e, k⟩ := h (D - P (Λ D)) (by rw [map_sub, p, sub_self])
  rw [← k, q, k, sub_sub_cancel]
  exact (hb _).trans (by gcongr; linarith)
theorem ultrametric_triangle_inequality {A : Type} [SeminormedAddCommGroup A] [IsUltrametricDist A] {a b : A} {r : ℝ} (p : ‖a‖ ≤ r) (q : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (norm_add_le_max a b).trans (max_le p q)
theorem three_way_shifted_sum {𝔸 : Type} [NormedRing 𝔸] [IsUltrametricDist 𝔸] {A B a b : 𝔸} {ε η : ℝ} (l : ε ≤ η) (s : η * η ≤ ε) (p : ‖A - 1 - a‖ ≤ ε)
    (q : ‖B - 1 - b‖ ≤ ε) (p' : ‖a‖ ≤ η) (q' : ‖b‖ ≤ η) : ‖A * B - 1 - (a + b)‖ ≤ ε := by
  rw [show A * B - 1 - (a + b) = A - 1 - a + (B - 1 - b) + (A - 1 - a + a) * (B - 1 - b + b) by noncomm_ring]
  exact ultrametric_triangle_inequality (ultrametric_triangle_inequality p q) ((norm_mul_le _ _).trans ((mul_le_mul (ultrametric_triangle_inequality (p.trans l) p') (ultrametric_triangle_inequality (q.trans l) q') (norm_nonneg _)
    ((norm_nonneg _).trans p')).trans s))

variable {l : ℕ} [Fact l.Prime] {n : ℕ} {L : structure_alt_jac n} {T : sq_matrix n ℚ_[l]}
theorem lifted_char_poly_eval (N : is_symplectic_form n ℚ_[l]) (s : ∀ x ∈ N, T *ᵥ x ∈ N) (h : ∃ a, T *ᵥ a - a ∉ N) : ∃ (d : ℕ) (β : (Fin d → ℚ_[l]) →ₗ[ℚ_[l]] vec_2 n ℚ_[l]),
    d < Module.finrank ℚ_[l] (vec_2 n ℚ_[l] ⧸ N) ∧ (∀ t, T *ᵥ β t = β t ∧ ‖β t‖ ≤ prime_norm_real l ^ 2 * ‖t‖) ∧ ∀ y, T *ᵥ y = y → ∃ t, y - β t ∈ N := by
  obtain ⟨W, w⟩ : ∃ W : is_symplectic_form n ℚ_[l], ∀ y, y ∈ W ↔ T *ᵥ y = y := ⟨LinearMap.eqLocus T.mulVecLin .id, fun _ => Iff.rfl⟩
  obtain ⟨a, ha⟩ := (N.mkQ ∘ₗ W.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have e := (Module.finBasis ℚ_[l] (LinearMap.range (N.mkQ ∘ₗ W.subtype))).equivFun
  obtain ⟨C, -, c⟩ := (W.subtype ∘ₗ a ∘ₗ e.symm.toLinearMap).toContinuousLinearMap.bound
  obtain ⟨k, hk⟩ := (reversed_projection (l := l) C (pow_pos (height_zero_real (l := l)) 2)).exists
  refine ⟨_, (l : ℚ_[l]) ^ k • W.subtype ∘ₗ a ∘ₗ e.symm.toLinearMap, Submodule.finrank_lt fun t => ?_,
    fun t => ⟨(w _).1 (W.smul_mem _ (Subtype.prop _)), ?_⟩,
    fun y p => ⟨((l : ℚ_[l]) ^ k)⁻¹ • e ((N.mkQ ∘ₗ W.subtype).rangeRestrict ⟨y, (w y).2 p⟩), ?_⟩⟩
  · obtain ⟨x, h⟩ := h
    obtain ⟨y, p⟩ := t.ge (Submodule.mem_top (x := N.mkQ x))
    replace p : y.1 - x ∈ N := (Submodule.Quotient.eq N).1 p
    exact h (by simpa [mulVec_sub, (w _).1 y.2] using sub_mem p (s _ p))
  · rw [LinearMap.smul_apply, norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (c t) (by positivity)).trans (mul_assoc _ C _ ▸ mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
  · rw [map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ p_adic_prime_nonzero), one_smul, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    exact (Submodule.Quotient.eq N).1 (congrArg Subtype.val (LinearMap.congr_fun ha
      ((N.mkQ ∘ₗ W.subtype).rangeRestrict ⟨y, (w y).2 p⟩))).symm
theorem bounded_eigenvector_unit_properties (hT : parabolic_automorphism_structure L T) {y : vec_2 n ℚ_[l]} (h : ‖y‖ ≤ prime_norm_real l ^ 2) (f : T *ᵥ y = y) : unitary_condition L (exp_series (ad L _ y)) ∧
    (exp_series (ad L _ y))⁻¹ = exp_series (-ad L _ y) ∧ exp_series (ad L _ y) * exp_series (-ad L _ y) = 1 ∧ Commute (exp_series (ad L _ y)) T :=
  have k := (norm_ad_le_norm L y).trans h
  have a := exp_lie_and_inverse L k fun x => (ad_antisymmetry_lie_algebra_adjoint_properties y x).symm
  ⟨a.1, a.2, exp_neg_exp_inverse k, exp_commute_of_commute k ((hT y).trans (by rw [f])).symm⟩

theorem countable_submodule_fin_direct_sum : p_adic_group_card_bound := by
  classical
  intro n L l _ 𝔥 T ⟨J, left_kernel_of_one_minus_eps⟩ hT _ hh ha
  obtain ⟨d, β, hd, bound_iterated, k_leq_R_bound⟩ := lifted_char_poly_eval _ (t_preserves_ideal L hT hh) ha
  obtain ⟨K, K1, A⟩ := norm_bound_via_real_span (ad_linear_map_simultaneous_diagonalization_lie L ℚ_[l] ∘ₗ β.coprod (top_divides_y0 L 𝔥 ⊓ LinearMap.eqLocus T.mulVecLin .id).subtype)
    (LinearMap.prod (LinearMap.pi fun i => LinearMap.mulRight ℚ_[l] (ad L _ (Pi.single i 1)) - LinearMap.mulLeft ℚ_[l] (ad L _ (Pi.single i 1)) -
      ad_linear_map_simultaneous_diagonalization_lie L _ ∘ₗ mul_vec_linear_map_lie_adjugation_intertwining (Pi.single i 1)) (LinearMap.mulRight ℚ_[l] T - LinearMap.mulLeft ℚ_[l] T)) fun D z => by
    obtain ⟨y, e⟩ := derivation_is_inner_simultaneous_diagonalization_lie left_kernel_of_one_minus_eps (δ := D) (weight_decomposition_proximity.pure_shimura_bounds_composite_structure.linear_combination_of_evaluations _ (by simp [ad_zero_simultaneous_diagonalization_lie]) (fun x y p q => by
      rw [mulVec_add, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, p, q]; noncomm_ring) fun i t => by
        rw [mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        exact congrArg _ (sub_eq_zero.1 (congrFun (congrArg Prod.fst z) i)).symm)
    subst e
    have f : T *ᵥ y = y := ad_L_injective_char_zero left_kernel_of_one_minus_eps (hT.1.mul_right_cancel ((hT.2 y).symm.trans (sub_eq_zero.1 (congrArg Prod.snd z)).symm))
    obtain ⟨t, m⟩ := k_leq_R_bound y f
    exact ⟨(t, ⟨_, m, show T *ᵥ _ = _ by rw [mulVec_sub, f, (bound_iterated t).1]; rfl⟩), congrArg (ad L _) (add_sub_cancel _ _)⟩
  have p0 := prime_norm_pos (l := l)
  have p1 := (prime_norm_lt_one_lie_adjugation_intertwining (l := l)).le
  obtain ⟨δ₀, d0, d1⟩ : ∃ δ₀, 0 < δ₀ ∧ K * (K * δ₀) = prime_norm_real l ^ 2 * prime_norm_real l := ⟨prime_norm_real l ^ 2 * prime_norm_real l / K / K, by positivity, by field_simp⟩
  have p2 : prime_norm_real l ^ 2 ≤ 1 := pow_le_one₀ p0.le p1
  have d2 : K * δ₀ ≤ prime_norm_real l ^ 2 := (le_mul_of_one_le_left (by positivity) K1).trans (d1.trans_le (mul_le_of_le_one_right (by positivity) p1))
  have monomial_eval_polynomial_representation_degree {t} (h : ‖t‖ ≤ 1) : ‖β t‖ ≤ prime_norm_real l ^ 2 := (bound_iterated t).2.trans (mul_le_of_le_one_right (by positivity) h)
  have intermediate_field_prime_ideal_holds {t t' τ} (sc_inv_lam_pow_le_one : τ ≤ 1) (h : ‖t‖ ≤ τ) (h' : ‖t'‖ ≤ τ) : ‖ad L _ (β (t - t'))‖ ≤ ‖t - t'‖ ∧
      ‖exp_series (-ad L _ (β t')) * exp_series (ad L _ (β t)) - 1 - ad L _ (β (t - t'))‖ ≤ τ * ‖t - t'‖ := by
    have k := (norm_ad_le_norm L _).trans ((bound_iterated (t - t')).2.trans (mul_le_of_le_one_left (norm_nonneg _) p2))
    have := exp_neg_mul_approx_bound (mul_le_of_le_one_right (by positivity) sc_inv_lam_pow_le_one) ((norm_ad_le_norm L _).trans ((bound_iterated t').2.trans (by gcongr)))
      ((norm_ad_le_norm L _).trans ((bound_iterated t).2.trans (by gcongr)))
    rw [← ad_subtractive_simultaneous_diagonalization_lie, ← map_sub, inv_pow, inv_mul_cancel_left₀ (by positivity)] at this
    exact ⟨k, this.trans (mul_le_mul_of_nonneg_left k ((norm_nonneg _).trans h))⟩
  have I (g) (g1 : parabolic_automorphism_structure L g) (g2 : Commute g T) (eta2_over_eta3_cubed : ‖g - 1‖ ≤ δ₀) (m : ℕ) : ∃ t z h, ‖t‖ ≤ K * δ₀ ∧ parabolic_automorphism_structure L z ∧ Commute z T ∧
      ‖z - 1‖ ≤ prime_norm_real l ^ m * δ₀ ∧ ‖h‖ ≤ 1 ∧ (∀ a ∈ 𝔥, h *ᵥ a ∈ 𝔥) ∧ g = exp_series (ad L _ (β t)) * z * h := by
    induction m with
    | zero => exact ⟨0, g, 1, by rw [norm_zero]; positivity, g1, g2, by simpa using eta2_over_eta3_cubed, one_norm_le_one, by simp, by simp [ad_zero_simultaneous_diagonalization_lie, exp_zero_2]⟩
    | succ m ih =>
      obtain ⟨t, z, h, t1, integer_matrix_one, total_scale, power_p_minus_one_in_closure, h1, h2, e⟩ := ih
      rw [pow_succ', mul_assoc]
      have δ0 : 0 < prime_norm_real l ^ m * δ₀ := by positivity
      have intermediate_field_witness : K * (prime_norm_real l ^ m * δ₀) ≤ K * δ₀ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left d0.le (pow_le_one₀ p0.le p1)) (by positivity)
      generalize prime_norm_real l ^ m * δ₀ = δ at *
      obtain ⟨⟨s, w, w_of_EE_identity, w_of_WEx_identity⟩, a1, a2⟩ := A (z - 1)
      obtain ⟨s1, W_cubed_zero : ‖w‖ ≤ _⟩ := norm_prod_le_iff.1 (a1.trans (mul_le_mul_of_nonneg_left power_p_minus_one_in_closure (by positivity)))
      have n1 : K * δ₀ * (K * δ) ≤ prime_norm_real l ^ 2 * (prime_norm_real l * δ) := le_of_eq (by linear_combination δ * d1)
      have shift_two := n1.trans (mul_le_of_le_one_left (by positivity) p2)
      have degree_triple : K * δ * (K * δ) ≤ K * δ₀ * (K * δ) := by gcongr
      have square_cubic_bound : prime_norm_real l * δ ≤ K * δ := by gcongr; exact p1.trans K1
      have t2 := ultrametric_triangle_inequality t1 (s1.trans intermediate_field_witness)
      have W_Ex_zero_if_EE_eigen := W_cubed_zero.trans (intermediate_field_witness.trans d2)
      have h_val_eq_max := (norm_ad_le_norm L w).trans W_cubed_zero
      obtain ⟨x1, -, -, c0_prime_bound⟩ := bounded_eigenvector_unit_properties hT.2 (monomial_eval_polynomial_representation_degree (t1.trans (d2.trans p2))) (bound_iterated t).1
      obtain ⟨one_le_y_x, -, h_zero_set_cover, y2⟩ := bounded_eigenvector_unit_properties hT.2 (y := -β (t + s)) (norm_neg (β _) ▸ monomial_eval_polynomial_representation_degree (t2.trans (d2.trans p2))) (by rw [mulVec_neg, (bound_iterated _).1])
      obtain ⟨u1, -, triple_product_of_t_minus_one_is_zero, double_submodule_via_product⟩ := bounded_eigenvector_unit_properties hT.2 (y := -w) (norm_neg w ▸ W_Ex_zero_if_EE_eigen) (by rw [mulVec_neg]; exact congrArg _ w_of_WEx_identity)
      rw [ad_negation_simultaneous_diagonalization_lie] at one_le_y_x y2 h_zero_set_cover u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero
      rw [neg_neg] at h_zero_set_cover triple_product_of_t_minus_one_is_zero
      obtain ⟨c1, c2⟩ := intermediate_field_prime_ideal_holds (d2.trans p2) t1 t2
      rw [sub_add_cancel_left, norm_neg] at c1 c2
      refine ⟨t + s, exp_series (-ad L _ (β (t + s))) * exp_series (ad L _ (β t)) * z * exp_series (-ad L _ w), exp_series (ad L _ w) * h, t2,
        ((parabolic_automorphism_structure.mul one_le_y_x.1.2 x1.1.2).mul integer_matrix_one).mul u1.1.2, ((y2.mul_left c0_prime_bound).mul_left total_scale).mul_left double_submodule_via_product, ?_,
        (coordinate_cell (exp_norm_le_one (h_val_eq_max.trans (intermediate_field_witness.trans d2))) h).trans h1, fun a m => ?_, ?_⟩
      · have k : ‖z - 1 - ad L _ (β s + w)‖ ≤ prime_norm_real l * δ := a2.trans (le_trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2
          ⟨(pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ * (K * δ))).2 fun i => ?_, ?_⟩) (by positivity))
          (mul_assoc K δ _ ▸ degree_triple.trans shift_two))
        · have := three_way_shifted_sum square_cubic_bound (degree_triple.trans shift_two) (c2.trans ((by gcongr : _ ≤ K * δ₀ * (K * δ)).trans shift_two)) k (c1.trans s1)
            ((norm_ad_le_norm L _).trans (ultrametric_triangle_inequality ((bound_iterated s).2.trans ((mul_le_of_le_one_left (norm_nonneg _) p2).trans s1)) W_cubed_zero))
          rw [← ad_additive_adjoint_structure_constants, map_neg, neg_add_cancel_left] at this
          simpa only [add_neg_cancel, sub_zero] using three_way_shifted_sum square_cubic_bound (degree_triple.trans shift_two) this ((exp_approximation_error (A := -ad L _ w)
            (norm_neg (ad L _ w) ▸ h_val_eq_max.trans (intermediate_field_witness.trans d2))).trans (by
              rw [norm_neg, inv_pow, inv_mul_le_iff₀ (by positivity), sq ‖_‖]
              exact (mul_self_le_mul_self (norm_nonneg _) h_val_eq_max).trans (degree_triple.trans n1))) h_val_eq_max (norm_neg (ad L _ w) ▸ h_val_eq_max)
        · change ‖(z - 1) * ad L _ (Pi.single i 1) - ad L _ (Pi.single i 1) * (z - 1) - ad L _ ((z - 1) *ᵥ Pi.single i 1)‖ ≤ _
          rw [show (z - 1) * ad L _ (Pi.single i 1) - ad L _ (Pi.single i 1) * (z - 1) - ad L _ ((z - 1) *ᵥ Pi.single i 1) =
            ad L _ ((z - 1) *ᵥ Pi.single i 1) * (z - 1) by rw [sub_mulVec, one_mulVec, ad_subtractive_simultaneous_diagonalization_lie, sub_mul z, integer_matrix_one]; noncomm_ring]
          exact (norm_mul_le _ _).trans (mul_le_mul ((norm_ad_le_norm L _).trans ((norm_mul_vec_le _ _).trans (by simpa [Pi.norm_single] using power_p_minus_one_in_closure)))
            (power_p_minus_one_in_closure.trans (le_mul_of_one_le_left δ0.le K1)) (norm_nonneg _) δ0.le)
        · change ‖(z - 1) * T - T * (z - 1)‖ ≤ _
          rw [(total_scale.sub_left (Commute.one_left T)).eq, sub_self, norm_zero]; positivity
      · rw [← mulVec_mulVec]
        refine exp_preserves_submodule (h_val_eq_max.trans (intermediate_field_witness.trans d2)) 𝔥 (fun v p => ?_) _ (h2 a m)
        rw [ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w_of_EE_identity v) p)
      · simp only [← mul_assoc]
        rw [mul_eq_one_comm.1 h_zero_set_cover, one_mul, mul_assoc _ _ (exp_series (ad L _ w)), triple_product_of_t_minus_one_is_zero, mul_one, e]
  obtain ⟨s₀, s1, s2, cancellation_mod_three⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall (0 : sq_matrix n ℚ_[l]) 1).totallyBounded.subset
    (s₁ := {g | unitary_condition L g ∧ Commute g T}) fun g m => mem_closedBall_zero_iff.2 ((nat_le_pow_T zero_le_one).2 m.1.2.1)) δ₀ d0
  refine ⟨s2.toFinset.card, fun m => ⟨(s2.toFinset ×ˢ Finset.univ).image fun p : _ × (Fin d → Fin (l ^ m)) =>
    p.1 * exp_series (ad L _ (β fun i => (p.2 i : ℕ))), Finset.card_image_le.trans ?_, fun g g1 g2 => ?_⟩⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨u, m₀, triple_product_of_t_minus_one_is_zero⟩ := Set.mem_iUnion₂.1 (cancellation_mod_three ⟨g1, g2⟩)
  obtain ⟨u1, double_submodule_via_product⟩ := s1 m₀
  have u4 := mul_nonsing_inv u ((isUnit_iff_isUnit_det u).1 u1.1.1)
  have h_snd_bound := (nat_le_pow_T zero_le_one).2 u1.2.2
  obtain ⟨t, z, h, t1, -, -, power_p_minus_one_in_closure, h1, h2, e⟩ := I (u⁻¹ * g) ((parabolic_automorphism_structure.action_preserves_membership u1.1.2 u4).mul g1.1.2) (Commute.mul_left
    (Commute.units_inv_left (u := ⟨u, u⁻¹, u4, mul_eq_one_comm.1 u4⟩) double_submodule_via_product) g2) (by
      rw [← mul_eq_one_comm.1 u4, ← mul_sub]; exact (coordinate_cell h_snd_bound _).trans (mem_ball_iff_norm.1 triple_product_of_t_minus_one_is_zero).le) m
  replace t1 := t1.trans (d2.trans p2)
  replace power_p_minus_one_in_closure := power_p_minus_one_in_closure.trans (mul_le_of_le_one_right (by positivity) ((le_mul_of_one_le_left d0.le K1).trans (d2.trans p2)))
  choose a a1 using fun i => show ∃ a : Fin (l ^ m), ‖t i - (a : ℕ)‖ ≤ prime_norm_real l ^ m from ⟨⟨_, PadicInt.appr_lt
    ⟨t i, (norm_le_pi_norm t i).trans t1⟩ m⟩, neg_int_pow_eq_inv_pow_lie_adjugation_intertwining (l := l) m ▸ (PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 (PadicInt.appr_spec m _)⟩
  have a2 : ‖fun i => ((a i : ℕ) : ℚ_[l])‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => nat_cast_norm_le_one_lie_adjugation_intertwining _
  have a3 : ‖t - fun i => ((a i : ℕ) : ℚ_[l])‖ ≤ prime_norm_real l ^ m := (pi_norm_le_iff_of_nonneg (by positivity)).2 a1
  obtain ⟨x1, c0_prime_bound, -, -⟩ := bounded_eigenvector_unit_properties hT.2 (monomial_eval_polynomial_representation_degree a2) (bound_iterated _).1
  obtain ⟨c1, c2⟩ := intermediate_field_prime_ideal_holds le_rfl t1 a2
  have o {y : sq_matrix n ℚ_[l]} (h : ‖y - 1‖ ≤ prime_norm_real l ^ m) : ‖y‖ ≤ 1 := sub_add_cancel y 1 ▸ ultrametric_triangle_inequality (h.trans (pow_le_one₀ p0.le p1)) one_norm_le_one
  have abs_le_one_cases := ultrametric_triangle_inequality (c2.trans ((one_mul _).trans_le a3)) (c1.trans a3)
  rw [sub_add_cancel] at abs_le_one_cases
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product (s2.mem_toFinset.2 m₀) (Finset.mem_univ a)),
    ⟨⟨u1.1.1.mul x1.1.1, parabolic_automorphism_structure.mul u1.1.2 x1.1.2⟩, (nat_le_pow_T zero_le_one).1 ((coordinate_cell ((nat_le_pow_T zero_le_one).2 u1.2.1) _).trans ((nat_le_pow_T zero_le_one).2 x1.2.1)),
      (nat_le_pow_T zero_le_one).1 ?_⟩, ?_⟩ <;> rw [Matrix.mul_inv_rev]
  · exact (fiber_norm_scaling h_snd_bound _).trans ((nat_le_pow_T zero_le_one).2 x1.2.2)
  · rw [c0_prime_bound, mul_assoc, e, mul_assoc, ← mul_assoc]
    exact congruent_mod_h_mul (o abs_le_one_cases) ((fiber_norm_scaling h1 z).trans (o power_p_minus_one_in_closure)) (congruent_mod_h_of_norm_bound _ abs_le_one_cases) (congruent_mod_h_mul (o power_p_minus_one_in_closure) h1 (congruent_mod_h_of_norm_bound _ power_p_minus_one_in_closure) (congruent_mod_h_of_ideal_mul _ _ h2))

theorem finsupp_of_tuple : property_with_bound := central_finiteness_implies_main countable_submodule_fin_direct_sum
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.ultrametric_inverse_eigenvector

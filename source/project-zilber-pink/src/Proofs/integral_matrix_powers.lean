import Proofs.matrix_entries_subring
import Proofs.matrix_mod_three
import Proofs.lie_algebra_closure_action

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E.p_adic_complete_regular
open Matrix Filter Topology IsUltrametricDist almost_complex_lattice_automorphic.L
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling Eqv)
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ}

theorem map_ad_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : vec_2 n R) :
    f.mapMatrix (ad L R x) = ad L R' fun i => f (x i) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem ring_hom_map_identity_matrix {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') : f.mapMatrix (transpose_relation L R) = transpose_relation L R' := by
  ext p q; simp [transpose_relation]
theorem ring_hom_map_matVec_mul {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (A : sq_matrix n R) (x : vec_2 n R) :
    (f.mapMatrix A *ᵥ fun i => f (x i)) = fun i => f ((A *ᵥ x) i) := by
  ext p; simp [mulVec, dotProduct]

theorem neg_identity_times_scalar_posdef_near {y : vec_2 n ℝ} (h : y ∈ special_mu_set L) : ∀ᶠ t in 𝓝 y, (-(transpose_relation L ℝ * left_mult_conjugation L t)).PosDef := by
  have c0 : Continuous (ad L ℝ) := (ad_linear_map_simultaneous_diagonalization_lie L ℝ).continuous_on_pi
  have c1 : Continuous fun z : vec_2 n ℝ × vec_2 n ℝ => z.2 ⬝ᵥ (-(transpose_relation L ℝ * left_mult_conjugation L z.1)) *ᵥ z.2 :=
    continuous_snd.dotProduct ((continuous_const.mul (continuous_const.add
      (((c0.comp continuous_fst).pow 2).const_smul (2 : ℝ)))).neg.matrix_mulVec continuous_snd)
  filter_upwards [(isCompact_sphere (0 : vec_2 n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun t x => 0 < x ⬝ᵥ (-(transpose_relation L ℝ * left_mult_conjugation L t)) *ᵥ x) fun x hx => (c1.tendsto (y, x)).eventually (lt_mem_nhds (by
      simpa [left_mult_conjugation] using h.2.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)))] with t ht
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x x0 => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, ad_trace_form_symmetric, left_mult_conjugation, transpose_add,
      transpose_one, transpose_smul, pow_two, transpose_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, ad_transpose_anti_commute,
      mul_neg, ← mul_assoc, ad_transpose_anti_commute, neg_mul, neg_neg, mul_assoc, one_mul, mul_one]
  · have p := norm_pos_iff.2 x0
    have := ht (‖x‖⁻¹ • x) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    simpa using pos_of_mul_pos_left_2 (pos_of_mul_pos_left_2 this (inv_pos.2 p)) (inv_pos.2 p)
where pos_of_mul_pos_left_2 {a b : ℝ} (h : 0 < a * b) (h' : 0 < a) : 0 < b := (mul_pos_iff_of_pos_left h').1 h

theorem kernel_containment_factorization {A B : sq_matrix n ℚ} (h : ∀ x, A *ᵥ x = 0 → B *ᵥ x = 0) : ∃ C, B = C * A := by
  obtain ⟨g, hg⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨G, hG⟩ := g.exists_extend
  refine ⟨B * LinearMap.toMatrix' G, matrix_bilinear_form_injective fun u x => ?_⟩
  have e1 : G (A *ᵥ x) = g ⟨_, x, rfl⟩ := LinearMap.congr_fun hG ⟨_, x, rfl⟩
  have e2 : A *ᵥ g ⟨_, x, rfl⟩ = A *ᵥ x := congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, x, rfl⟩)
  have g_inverse_lipschitz := h (x - g ⟨_, x, rfl⟩) (by rw [mulVec_sub, e2, sub_self])
  rw [mulVec_sub, sub_eq_zero] at g_inverse_lipschitz
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, e1, g_inverse_lipschitz]

theorem subring_membership_pow {R : Type} [CommRing R] {S : Subring R} {A : sq_matrix n R} (h : monotone_predicate_le S A) (k : ℕ) : monotone_predicate_le S (A ^ k) := by
  induction k with
  | zero => intro i j; rw [pow_zero, one_apply]; split_ifs; exacts [S.one_mem, S.zero_mem]
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem integral_matrix_scalar_power_eventually {τ : sq_matrix n ℚ} (h : monotone_predicate_le (representable_by_polynomial l) τ) : ∀ᶠ j : ℕ in atTop, ∃ A, integer_cast_bound_at_level ℚ A = ((l ^ j : ℕ) : ℚ) • τ := by
  have k : ∀ᶠ j : ℕ in atTop, ∀ a b, ∃ z : ℤ, (z : ℚ) = (l : ℚ) ^ j * τ a b := eventually_all.2 fun a => eventually_all.2 fun b => by
    obtain ⟨j, z, e⟩ := h a b
    refine eventually_atTop.2 ⟨j, fun j' hj => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact ⟨l ^ d * z, by push_cast; rw [← e]; ring⟩
  filter_upwards [k] with j hj
  choose A hA using hj
  exact ⟨of A, Matrix.ext fun a b => by simpa using hA a b⟩

theorem unit_integral_matrix_power (p_adic_prime_nonzero : 0 < l) {τ τ' : sq_matrix n ℚ} (i : τ * τ' = 1) (h : monotone_predicate_le (representable_by_polynomial l) τ) (h' : monotone_predicate_le (representable_by_polynomial l) τ') : ∃ j, is_clearable_by_scaling (l ^ j) τ := by
  obtain ⟨j, ⟨A, a⟩, B, b⟩ := ((integral_matrix_scalar_power_eventually h).and (integral_matrix_scalar_power_eventually h')).exists
  exact ⟨j, by positivity, det_ne_zero_of_right_inverse i, A, B, a, by rw [inv_eq_right_inv i]; exact b⟩

theorem unit_integral_matrix_coprime_power {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {τ τ' : sq_matrix n ℚ} (i : τ * τ' = 1) (h : monotone_predicate_le (representable_by_polynomial l) τ) (h' : monotone_predicate_le (representable_by_polynomial l) τ') :
    ∃ m, 0 < m ∧ Eqv l M (τ ^ m) 1 := by
  obtain ⟨j, ⟨A, a⟩, B, b⟩ := ((integral_matrix_scalar_power_eventually h).and (integral_matrix_scalar_power_eventually h')).exists
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨E, hE⟩ : ∃ E : sq_matrix n ℤ, E = ((l ^ j : ℕ) : ℤ) • 1 := ⟨_, rfl⟩
  have e0 : ∀ (R : Type) [CommRing R], integer_cast_bound_at_level R E = ((l ^ j : ℕ) : R) • 1 := fun R _ => by rw [hE, int_matrix_to_R_smul, map_one, Int.cast_natCast]
  have e1 : A * B = E * E := Matrix.map_injective (Int.cast_injective (α := ℚ)) (show integer_cast_bound_at_level ℚ _ = integer_cast_bound_at_level ℚ _ by
    rw [map_mul, map_mul, a, b, e0, smul_mul_smul_comm, smul_mul_smul_comm, i, one_mul])
  have sub_zero_one : IsUnit (integer_cast_bound_at_level (ZMod M) E) := by
    rw [e0, ← Algebra.algebraMap_eq_smul_one]
    exact ((ZMod.isUnit_iff_coprime _ M).2 (c.symm.pow_left j)).map _
  have pi_pow_mem_A : IsUnit (integer_cast_bound_at_level (ZMod M) A) := by
    have := sub_zero_one.mul sub_zero_one
    rw [← map_mul, ← e1, map_mul, isUnit_iff_isUnit_det, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left this)
  have nat_poly_bound_growth_bound_predicates : ∀ X : sq_matrix n (ZMod M), IsUnit X → X ^ Nat.card (sq_matrix n (ZMod M))ˣ = 1 := by
    rintro _ ⟨u, rfl⟩
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]
  refine ⟨Nat.card (sq_matrix n (ZMod M))ˣ, Nat.card_pos, ?_⟩
  generalize Nat.card (sq_matrix n (ZMod M))ˣ = m at nat_poly_bound_growth_bound_predicates
  have e2 : integer_cast_bound_at_level (ZMod M) (A ^ m - E ^ m) = 0 := by rw [map_sub, map_pow, map_pow, nat_poly_bound_growth_bound_predicates _ pi_pow_mem_A, nat_poly_bound_growth_bound_predicates _ sub_zero_one, sub_self]
  choose C hC using fun p q => (ZMod.intCast_zmod_eq_zero_iff_dvd ((A ^ m - E ^ m) p q) M).1 (congrFun (congrFun e2 p) q)
  have g_inverse_lipschitz := congrArg (integer_cast_bound_at_level ℚ) (show A ^ m - E ^ m = (M : ℤ) • (of C : sq_matrix n ℤ) from Matrix.ext hC)
  rw [map_sub, map_pow, map_pow, a, e0, int_matrix_to_R_smul, smul_pow, smul_pow, one_pow, ← smul_sub, Nat.cast_pow, ← pow_mul,
    Int.cast_natCast] at g_inverse_lipschitz
  exact ⟨_, _, g_inverse_lipschitz⟩

variable [Fact l.Prime]

theorem option_degree_weight {y : vec_2 n ℝ} {a : vec_2 n ℚ_[l]} {U : Set (vec_2 n ℝ)} {V : Set (vec_2 n ℚ_[l])} (hU : U ∈ 𝓝 y) (hV : V ∈ 𝓝 a) :
    ∃ t : vec_2 n ℚ, (fun i => (t i : ℝ)) ∈ U ∧ (fun i => (t i : ℚ_[l])) ∈ V := by
  have d1 : DenseRange fun (t : vec_2 n ℚ) i => (t i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have d2 : DenseRange fun (t : vec_2 n ℚ) i => (t i : ℚ_[l]) := DenseRange.piMap fun _ => Padic.denseRange_ratCast l
  obtain ⟨t₁, m₁⟩ := d1.mem_nhds (interior_mem_nhds.2 hU)
  obtain ⟨t₂, m₂⟩ := d2.mem_nhds (interior_mem_nhds.2 hV)
  have r : Tendsto (fun k : ℕ => (1 + (l : ℝ) ^ k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : l.Prime).one_lt)))
  have r' : Tendsto (fun k : ℕ => (1 + (l : ℚ_[l]) ^ k)⁻¹) atTop (𝓝 1) := by
    simpa using ((l_pow_tendsto_zero (l := l)).const_add 1).inv₀ (by simp)
  have matrix_right_inverse : Tendsto (fun (k : ℕ) i => ((t₁ i + (1 + (l : ℚ) ^ k)⁻¹ * (t₂ i - t₁ i) : ℚ) : ℝ)) atTop (𝓝 fun i => (t₁ i : ℝ)) :=
    tendsto_pi_nhds.2 fun i => by simpa using (r.mul_const ((t₂ i : ℝ) - t₁ i)).const_add (t₁ i : ℝ)
  have matrix_left_inverse : Tendsto (fun (k : ℕ) i => ((t₁ i + (1 + (l : ℚ) ^ k)⁻¹ * (t₂ i - t₁ i) : ℚ) : ℚ_[l])) atTop
      (𝓝 fun i => (t₂ i : ℚ_[l])) :=
    tendsto_pi_nhds.2 fun i => by simpa using (r'.mul_const ((t₂ i : ℚ_[l]) - t₁ i)).const_add (t₁ i : ℚ_[l])
  obtain ⟨k, h1, h2⟩ := ((matrix_right_inverse.eventually (mem_interior_iff_mem_nhds.1 m₁)).and (matrix_left_inverse.eventually (mem_interior_iff_mem_nhds.1 m₂))).exists
  exact ⟨_, h1, h2⟩

theorem tor {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {w : sq_matrix n ℚ_[l]} {t : vec_2 n ℚ_[l]} (a : parabolic_automorphism_structure L w) (d : ‖w - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2)
    (f : w *ᵥ t = t) : ∃ y, ad L ℚ_[l] t *ᵥ y = 0 ∧ (∀ z, ad L ℚ_[l] y *ᵥ z = 0 → w *ᵥ z = z) ∧
      ∀ s, parabolic_automorphism_structure L s → s *ᵥ y = y → w * s = s * w := by
  obtain ⟨b, X, a1, a2, a3⟩ := theta_log_map (l := l) d
  obtain ⟨y, rfl⟩ := mod_three_cancellation_stabilizer.shift_deriv left_kernel_of_one_minus_eps X _ b (fun k => ⟨pow_ne_zero k p_adic_prime_nonzero, by rw [a1]; exact is_eigenvector_pow a _⟩) l_pow_tendsto_zero a2
  refine ⟨y, ?_, fun z hz => ?_, fun s hs e => limit_commutator_implies_centralization d a1 a2 (by rw [hs y, e])⟩
  · have k : ∀ k, b k * (of fun i _ => t i : sq_matrix n ℚ_[l]) = 0 := fun k => by
      have := fixed_vector_pow_mulVec f (l ^ k)
      rw [← a1, add_mulVec, one_mulVec, add_eq_left, smul_mulVec, smul_eq_zero_iff_right (pow_ne_zero k p_adic_prime_nonzero)] at this
      exact Matrix.ext fun i _ => congrFun this i
    have := tendsto_nhds_unique (a2.mul_const (of fun i _ => t i)) (tendsto_const_nhds.congr fun i => (k i).symm)
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
    exact funext fun i => congrFun (congrFun this i) i
  · have e1 := a3 (of fun i _ => z i) (Matrix.ext fun i _ => congrFun hz i)
    have e2 : (w - 1) *ᵥ z = 0 := funext fun i => congrFun (congrFun e1 i) i
    rwa [sub_mulVec, one_mulVec, sub_eq_zero] at e2

theorem ratio_P_n_Nprime (D : data_bundle_almost_complex_lattice_automorphic) (mk : integral_extension_automorphism D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {t : vec_2 D.n ℚ} {x : vec_2 D.n ℝ} (hx : x ∈ D.X)
    (commutator_defect_with_ab : (ad D.L ℝ fun i => (t i : ℝ)) *ᵥ x = 0) (pd : (-(transpose_relation D.L ℝ * left_mult_conjugation D.L fun i => (t i : ℝ))).PosDef)
    {s s' : sq_matrix D.n ℚ_[l]} (i : s * s' = 1) (a : parabolic_automorphism_structure D.L s) (h : ∀ z, (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → s *ᵥ z = z ∧
      ∀ z', (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z' = 0 → ad D.L ℚ_[l] z *ᵥ z' = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ submodule_extension_structure D l M, ∃ (j : ℕ) (w : sq_matrix D.n ℚ_[l]), 0 < j ∧ W.integrality_conditions_main τ x = x ∧ parabolic_automorphism_structure D.L w ∧ ‖w - 1‖ < ε ∧ theta_linear_map τ = s ^ j * w ∧
      s * w = w * s := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose T hT using hd
  replace d0 := nonZeroDivisors.ne_zero d0
  have zero_label : ∀ (K : Type) [Field K] [CharZero K], (fun i => (T i : K)) = (d : K) • fun i => (t i : K) := fun K _ _ =>
    funext fun i => by simpa using congrArg (Rat.cast : ℚ → K) (hT i)
  have h_extended_model_3 : ∀ (K : Type) [Field K] [CharZero K], integer_cast_bound_at_level K (-(transpose_relation D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2))) =
      ((d : K) * d) • -(transpose_relation D.L K * left_mult_conjugation D.L fun i => (t i : K)) := fun K _ _ => by
    have := map_ad_map (L := D.L) (Int.castRingHom K) T
    simp only [eq_intCast] at this
    rw [map_neg, map_mul, map_add, int_matrix_to_R_smul, int_matrix_to_R_smul, map_one, map_pow, ring_hom_map_identity_matrix, this, zero_label, ad_smul_linear_bilinear_symplectic_bounds, left_mult_conjugation, smul_pow]
    simp only [mul_add, mul_smul_comm]
    push_cast
    module
  have st := (h _ (ad_self_zero _)).1
  have i' := mul_eq_one_comm.1 i
  have p2 : 0 < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos height_zero_real 2
  obtain ⟨τ, τ', k, j, w, ring_int_embedding, inv_apply_2, integer_matrix_one, total_scale, pt_second_component, h_ineq_6, downward_map, embed_torsion⟩ := index_type_constructor (l := l) mk
    (Q := -(transpose_relation D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2)))
    (by rw [h_extended_model_3]; exact pd.smul (mul_self_pos.2 (Int.cast_ne_zero.2 d0))) T i' a (by rw [zero_label, mulVec_smul, st]) (by
      have e1 := parabolic_automorphism_structure.left_mult_conjugation (y := fun i => (t i : ℚ_[l])) a i
      rw [st] at e1
      rw [h_extended_model_3, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      conv_lhs => rw [e1]
      rw [mul_assoc, mul_assoc, mul_assoc, i', mul_one, ← mul_assoc, ← mul_assoc, a.transpose_relation i]) (lt_min e p2)
  have h_vec_mul_identity : (s' *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    conv_lhs => rw [← st, mulVec_mulVec, i', one_mulVec]
  have h_tau_action : τ *ᵥ t = t := by
    rw [zero_label, mulVec_smul] at h_ineq_6
    exact smul_right_injective _ (Int.cast_ne_zero.2 d0) h_ineq_6
  have h_coeff_ext_fixed : (le_pow_base_bound ℚ_[l] τ *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    have := ring_hom_map_matVec_mul (Rat.castHom ℚ_[l]) τ t
    rwa [h_tau_action] at this
  have alpha_mul_w_zero : parabolic_automorphism_structure D.L w := embed_torsion ▸ ((is_eigenvector_pow (a.action_preserves_membership i) _).mul (matrix_set_preserved_under_ring_hom _ pt_second_component)).mul (is_eigenvector_pow a _)
  obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := tor D.mem alpha_mul_w_zero (downward_map.trans_le (min_le_right _ _)).le (t := fun i => (t i : ℚ_[l])) (by
    rw [embed_torsion, ← mulVec_mulVec, ← mulVec_mulVec, fixed_vector_pow_mulVec st, h_coeff_ext_fixed, fixed_vector_pow_mulVec h_vec_mul_identity])
  have cm : Commute s w := (h_zero_set_cover s a (h y one_le_y_x).1).symm
  have h_ring_witness : le_pow_base_bound ℚ_[l] τ = s ^ j * w := by
    have e1 : s ^ (k + j) * w * s' ^ k = le_pow_base_bound ℚ_[l] τ := by
      rw [embed_torsion, ← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ i, one_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
    rw [← e1, add_comm, pow_add, mul_assoc (s ^ j), (cm.pow_left k).eq, ← mul_assoc, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
  obtain ⟨C, hC⟩ := kernel_containment_factorization (A := ad D.L ℚ t) (B := τ - 1) fun z hz => by
    have matrix_right_inverse := ring_hom_map_matVec_mul (Rat.castHom ℚ_[l]) (ad D.L ℚ t) z
    rw [hz, map_ad_map] at matrix_right_inverse
    replace matrix_right_inverse : ((ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ fun i => (z i : ℚ_[l])) = 0 := matrix_right_inverse.trans (funext fun _ => map_zero _)
    have matrix_left_inverse : (le_pow_base_bound ℚ_[l] τ *ᵥ fun i => (z i : ℚ_[l])) = _ := ring_hom_map_matVec_mul (Rat.castHom ℚ_[l]) τ z
    rw [h_ring_witness, ← mulVec_mulVec, y2 _ ((h y one_le_y_x).2 _ matrix_right_inverse), fixed_vector_pow_mulVec (h _ matrix_right_inverse).1] at matrix_left_inverse
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => (Rat.castHom ℚ_[l]).injective (congrFun matrix_left_inverse i).symm
  have h_index_construction : le_pow_base_bound ℝ τ *ᵥ x = x := by
    have := congrArg (fun A => le_pow_base_bound ℝ A *ᵥ x) hC
    simp only [map_sub, map_mul, map_one, map_ad_map, ← mulVec_mulVec, sub_mulVec, one_mulVec, eq_ratCast, commutator_defect_with_ab, mulVec_zero] at this
    exact sub_eq_zero.1 this
  obtain ⟨m, m0, hm⟩ := unit_integral_matrix_coprime_power M0 c inv_apply_2 integer_matrix_one total_scale
  have im := pow_mul_pow_eq_one m inv_apply_2
  have fx : le_pow_base_bound ℝ (τ ^ m) *ᵥ x = x := by rw [map_pow]; exact fixed_vector_pow_mulVec h_index_construction m
  refine ⟨τ ^ m, ⟨⟨is_eigenvector_pow pt_second_component m, fun z hz => ?_⟩, unit_integral_matrix_power (Fact.out : l.Prime).pos im (subring_membership_pow integer_matrix_one m) (subring_membership_pow total_scale m), hm⟩, j * m, w ^ m,
    mul_pos ring_int_embedding m0, fx, is_eigenvector_pow alpha_mul_w_zero m, (power_near_one_norm_bound ((downward_map.trans_le (min_le_right _ _)).le.trans (pow_le_one₀ height_zero_real.le height_one_real.le)) m).trans_lt
      (downward_map.trans_le (min_le_left _ _)), ?_, (cm.pow_right m).eq⟩
  · exact R.group_action_preserves_orbit_forward (matrix_set_preserved_under_ring_hom (Rat.castHom ℝ) (is_eigenvector_pow pt_second_component m)) (g' := le_pow_base_bound ℝ (τ' ^ m)) (by rw [← map_mul, im, map_one])
      (connectedComponentIn_subset _ _ hx) (fx.symm ▸ hx) (show z ∈ connectedComponentIn _ x from connectedComponentIn_eq hx ▸ hz)
  · show le_pow_base_bound ℚ_[l] (τ ^ m) = _
    rw [map_pow, h_ring_witness, (cm.pow_left j).mul_pow, ← pow_mul]

def main_approximation_property_padic_exponential_subring_norm : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime] (M : ℕ) (s : sq_matrix D.n ℚ_[l]) (a : vec_2 D.n ℚ_[l]), 0 < M → M.Coprime l →
  Lie.is_good_transform D.L s → (∀ x, ad D.L ℚ_[l] a *ᵥ ad D.L ℚ_[l] a *ᵥ x = 0 → ad D.L ℚ_[l] a *ᵥ x = 0) →
  (∀ b, ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧
    ∀ b', ad D.L ℚ_[l] a *ᵥ b' = 0 → ad D.L ℚ_[l] b *ᵥ b' = 0) → ∀ ε > 0, ∃ τ ∈ submodule_extension_structure D l M, ∃ (j : ℕ) (v v' : sq_matrix D.n ℚ_[l]),
      0 < j ∧ (∃ x ∈ D.X, W.integrality_conditions_main τ x = x) ∧ Lie.is_good_transform D.L v ∧ Lie.is_good_transform D.L v' ∧ approx_pair_polynomial_approximation_bounds_2 ε v 1 ∧ approx_pair_polynomial_approximation_bounds_2 ε v' 1 ∧ theta_linear_map τ * v = v * s ^ j * v' ∧
        s * v' = v' * s

omit [Fact l.Prime] in
theorem main_approximation_holds (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) : main_approximation_property_padic_exponential_subring_norm := by
  intro D l _ M s a M0 c as sp h ε e
  have e1 : 0 < min ε 1 := lt_min e one_pos
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have kappa_injective : Continuous fun t : vec_2 D.n ℝ => (⟨t, trivial⟩ : (⊤ : Submodule ℝ (vec_2 D.n ℝ))) := continuous_id.subtype_mk _
  obtain ⟨t, ⟨⟨x, -, hx, -, commutator_defect_with_ab⟩, pd⟩, v, a', volume_bound_measure, dvd_map, ta, proj_second_component⟩ := option_degree_weight
    (((kappa_injective.tendsto D.y₀).eventually (local_adjoint_action_vanishing (V := ⊤) y0_in_domain_X (fun _ _ _ _ => trivial) trivial univ_mem)).and (neg_identity_times_scalar_posdef_near D.mem))
    (galois_image_membership sp (fun b b' m m' => (h b m).2 b' m') e1)
  obtain ⟨v', inv_apply_2, approx_norm, norm_le_z_sq⟩ := unit_near_one_has_bounded_inverse (dvd_map.trans_le (min_le_right _ _))
  obtain ⟨s', is⟩ := as.1.exists_right_inv
  have i_component_plus := mul_eq_one_comm.1 inv_apply_2
  have matrix_map_subtype : ∀ X : sq_matrix D.n ℚ_[l], v' * (v * X) = X := fun X => by rw [← mul_assoc, i_component_plus, one_mul]
  have h_v'_prop : ∀ X : sq_matrix D.n ℚ_[l], v * (v' * X) = X := fun X => by rw [← mul_assoc, inv_apply_2, one_mul]
  have val_D_L : ∀ z, (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → ad D.L ℚ_[l] a *ᵥ v' *ᵥ z = 0 := fun z hz => proj_second_component _ (by
    have := (volume_bound_measure.action_preserves_membership inv_apply_2).commutator_x (v *ᵥ a') z
    rwa [mulVec_mulVec a', i_component_plus, one_mulVec, ← ta, hz, mulVec_zero, eq_comm] at this)
  obtain ⟨τ, h_tau_in_insert, j, w, ring_int_embedding, fx, alpha_mul_w_zero, downward_map, h_ring_witness, cm⟩ := ratio_P_n_Nprime D (R.level3_element_fixes_z gamma_existence_2 choice_q_H_pi_bound _) M0 c hx commutator_defect_with_ab pd (s := v * s * v') (s' := v * s' * v')
    (by rw [mul_assoc, mul_assoc v s', matrix_map_subtype, mul_assoc, ← mul_assoc s, is, one_mul, inv_apply_2]) ((volume_bound_measure.mul as.2).mul (volume_bound_measure.action_preserves_membership inv_apply_2))
    (fun z hz => ⟨by rw [← mulVec_mulVec, ← mulVec_mulVec, (h _ (val_D_L z hz)).1, mulVec_mulVec, inv_apply_2, one_mulVec], fun z' hz' => by
      have := volume_bound_measure.commutator_x (v' *ᵥ z) (v' *ᵥ z')
      rwa [(h _ (val_D_L z hz)).2 _ (val_D_L z' hz'), mulVec_zero, mulVec_mulVec z, mulVec_mulVec z', inv_apply_2, one_mulVec, one_mulVec,
        eq_comm] at this⟩) e1
  have d' : ‖v' * w * v - 1‖ < min ε 1 := by
    rw [show v' * w * v - 1 = v' * (w - 1) * v by rw [mul_sub, sub_mul, mul_one, i_component_plus]]
    exact ((fiber_norm_scaling approx_norm _).trans (coordinate_cell norm_le_z_sq _)).trans_lt downward_map
  obtain ⟨u, valuation_prime_not_dvd, -⟩ := unit_near_one_has_bounded_inverse (d'.trans_le (min_le_right _ _))
  have pj : ∀ j : ℕ, (v * s * v') ^ j = v * s ^ j * v' := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, mul_one, inv_apply_2]
    | succ j ih => rw [pow_succ, pow_succ, ih]; simp only [mul_assoc, matrix_map_subtype]
  refine ⟨τ, h_tau_in_insert, j, v, v' * w * v, ring_int_embedding, ⟨x, hx, fx⟩, ⟨IsUnit.of_mul_eq_one _ inv_apply_2, volume_bound_measure⟩,
    ⟨IsUnit.of_mul_eq_one _ valuation_prime_not_dvd, ((volume_bound_measure.action_preserves_membership inv_apply_2).mul alpha_mul_w_zero).mul volume_bound_measure⟩, (matrix_norm_lt_iff_entries_lt e).1 (dvd_map.trans_le (min_le_left _ _)),
    (matrix_norm_lt_iff_entries_lt e).1 (d'.trans_le (min_le_left _ _)), ?_, ?_⟩
  · rw [h_ring_witness, pj]; simp only [mul_assoc]
  · have := congrArg (fun X => v' * (X * v)) cm
    simpa only [mul_assoc, matrix_map_subtype, i_component_plus, mul_one] using this

omit [Fact l.Prime] in
theorem delta_i (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) : separable_minpoly_factorization := fun D l _ M s a M0 c as sp =>
  main_approximation_holds gamma_existence_2 choice_q_H_pi_bound D l M s a M0 c as fun _ => nilpotent_index_one_from_separable_minpoly sp

end almost_complex_lattice_automorphic.E.p_adic_complete_regular

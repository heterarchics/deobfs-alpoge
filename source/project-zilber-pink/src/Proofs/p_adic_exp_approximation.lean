import Proofs.galois_subgroup_conditions
import Proofs.integral_matrix_powers

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.A
open Matrix Filter Topology IsUltrametricDist almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Module
open NormedSpace (exp)
open lie_adjugation_intertwining (abs_val_le_pow is_symplectic_form top_divides_y0 unitary_condition auxiliary_structure_hypotheses_transcendence_flatness_framework)
open scoped Nat
variable {n l : ℕ} [Fact l.Prime] {L : structure_alt_jac n}

theorem p_independent_element_in_units {m : ℕ} (h : m ≠ 0) : ‖((m ! : ℚ_[l]))⁻¹‖ * ‖(l : ℚ_[l])‖ ^ m ≤ 1 := by
  have h1 : ¬ l ^ m ∣ m ! := fun d =>
    (padicValNat_factorial_lt_of_ne_zero l h).not_ge ((padicValNat_dvd_iff_le m.factorial_ne_zero).1 d)
  have h2 : ‖(l : ℚ_[l])‖ ^ m < ‖(m ! : ℚ_[l])‖ := lt_of_not_ge fun h =>
    h1 (by exact_mod_cast dvd_map (l := l) (z := (m ! : ℕ)) (j := m) (by rwa [Int.cast_natCast]))
  rw [norm_inv, inv_mul_le_iff₀ (lt_trans (pow_pos height_zero_real m) h2), mul_one]
  exact h2.le

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸] [IsUltrametricDist 𝔸]
theorem exp_nilpotent_order2_action [CompleteSpace 𝔸] {δ : 𝔸} (h : ‖δ‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : ∃ r, exp δ = 1 + δ + r ∧ ‖r‖ * ‖(l : ℚ_[l])‖ ^ 2 ≤ ‖δ‖ ^ 2 ∧
    ∀ 𝒜 : NonUnitalSubalgebra ℚ_[l] 𝔸, IsClosed (𝒜 : Set 𝔸) → δ ∈ 𝒜 → r ∈ 𝒜 := by
  have p0 := height_zero_real (l := l)
  have e : exp δ = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • δ ^ m := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ_[l])) δ
  refine ⟨∑' m : ℕ, (((m + 2)! : ℚ_[l]))⁻¹ • δ ^ (m + 2), ?_, ?_, fun 𝒜 c m => tsum_mem c fun i => SMulMemClass.smul_mem _ ?_⟩
  · rw [e, ← (exp_series_summable_small_norm h).of_norm.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  · rw [← le_div_iff₀ (by positivity)]
    refine norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun m => ?_
    rw [le_div_iff₀ (by positivity), norm_smul]
    have h1 : ‖δ ^ (m + 2)‖ ≤ ‖(l : ℚ_[l])‖ ^ m * ‖δ‖ ^ 2 := (norm_pow_le' δ (by omega)).trans (by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h.trans (pow_le_of_le_one p0.le height_one_real.le two_ne_zero)) m)
        (by positivity))
    have h2 := mul_le_mul_of_nonneg_right (p_independent_element_in_units (l := l) (m := m + 2) (by omega)) (sq_nonneg ‖δ‖)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (by positivity)).trans
      (le_of_eq_of_le ?_ (h2.trans_eq (one_mul _)))
    ring
  · induction i with
    | zero => rw [zero_add, pow_two]; exact mul_mem m m
    | succ i ih => rw [add_right_comm, pow_succ]; exact mul_mem ih m

theorem limit_of_approximate_log_sequence {δ X : 𝔸} (h : ‖δ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) {a : ℕ → 𝔸} (ha : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k = δ ^ l ^ k)
    (hX : Tendsto a atTop (𝓝 X)) : ‖(l : ℚ_[l])‖ * ‖X - (δ - 1)‖ ≤ ‖δ - 1‖ ^ 2 := by
  have p0 := height_zero_real (l := l)
  have p1 := height_one_real (l := l)
  have a0 : a 0 = δ - 1 := by
    have := ha 0
    rw [pow_zero, pow_zero, pow_one, one_smul] at this
    rw [← this, add_sub_cancel_left]
  rw [← a0] at h ⊢
  have h' : ‖a 0‖ ≤ ‖(l : ℚ_[l])‖ := h.trans (pow_le_of_le_one p0.le p1.le two_ne_zero)
  refine le_of_tendsto' ((hX.sub_const (a 0)).norm.const_mul _) fun k => ?_
  induction k with
  | zero => simp
  | succ k ih =>
    have bound_iterated : ‖a k‖ ≤ ‖a 0‖ := by
      have := norm_add_le_max (a k - a 0) (a 0)
      rw [sub_add_cancel] at this
      exact this.trans (max_le (le_of_mul_le_mul_left (ih.trans (by nlinarith [norm_nonneg (a 0)])) p0) le_rfl)
    have n1 : ‖(l : ℚ_[l]) ^ k • a k‖ ≤ ‖a 0‖ := by
      rw [norm_smul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ p0.le p1.le)).trans bound_iterated
    obtain ⟨c, d, e⟩ := nat_pow_le_exp (n1.trans (h'.trans p1.le)) l
    rw [ha, ← pow_mul, ← pow_succ, ← ha, add_assoc, add_right_inj, ← Nat.cast_smul_eq_nsmul ℚ_[l], mul_smul_comm, smul_comm,
      ← smul_add, pow_succ, mul_smul] at e
    have e' : (l : ℚ_[l]) • (a (k + 1) - a 0) = (l : ℚ_[l]) • (a k - a 0) + c * a k := by
      rw [smul_sub, smul_right_injective 𝔸 (pow_ne_zero k (p_adic_prime_nonzero (l := l))) e, smul_sub]; abel
    rw [← norm_smul, e']
    refine (norm_add_le_max _ _).trans (max_le (by rwa [norm_smul]) ((norm_mul_le _ _).trans ?_))
    rw [pow_two]
    exact mul_le_mul (d.trans n1) bound_iterated (norm_nonneg _) (norm_nonneg _)
end

theorem ball_norm_equivalence {g : sq_matrix n ℚ_[l]} {r : ℝ} (h : 0 ≤ r) : abs_val_le_pow r g ↔ ‖g‖ ≤ r := (nat_le_pow_T h).symm
theorem matrix_vector_norm_submultiplicative (A : sq_matrix n ℚ_[l]) (x : vec_2 n ℚ_[l]) : ‖A *ᵥ x‖ ≤ ‖A‖ * ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
  show ‖∑ j, A i j * x j‖ ≤ _ from norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => (norm_mul_le _ _).trans
    (mul_le_mul ((nat_le_pow_T (norm_nonneg A)).1 le_rfl i j) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _))
theorem contraction_matrix_vector_bound {A : sq_matrix n ℚ_[l]} (h : ‖A‖ ≤ 1) (x : vec_2 n ℚ_[l]) : ‖A *ᵥ x‖ ≤ ‖x‖ :=
  (matrix_vector_norm_submultiplicative A x).trans (mul_le_of_le_one_left (norm_nonneg _) h)
theorem ad_L_norm_bound (x : vec_2 n ℚ_[l]) : ‖ad L ℚ_[l] x‖ ≤ ‖x‖ := norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ =>
  (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (nz (L.c i))).trans (norm_le_pi_norm x i))
theorem mul_comm_le_mul_pow_add (x y : vec_2 n ℚ_[l]) : ‖ad L ℚ_[l] x *ᵥ y‖ ≤ ‖x‖ * ‖y‖ := (matrix_vector_norm_submultiplicative _ _).trans (mul_le_mul_of_nonneg_right (ad_L_norm_bound x) (norm_nonneg _))
theorem norm_sub_le_max {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le a (by rwa [norm_neg]))
theorem norm_add_le_of_norm_le {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (norm_add_le_max _ _).trans (max_le a b)
theorem norm_contraction_implies_zero {E : Type} [NormedAddCommGroup E] {x : E} {c : ℝ} (h : ‖x‖ ≤ c * ‖x‖) (c1 : c < 1) : x = 0 :=
  norm_le_zero_iff.1 (by nlinarith [norm_nonneg x])
theorem mem_proj_second_iff {a x : vec_2 n ℚ_[l]} : x ∈ proj_second_component L a ↔ ad L ℚ_[l] a *ᵥ x = 0 := Iff.rfl
theorem mem_ad_stabilizer_iff {K : Type} [Field K] {V : is_symplectic_form n K} {a : vec_2 n K} : a ∈ top_divides_y0 L V ↔ ∀ b ∈ V, ad L K a *ᵥ b ∈ V := by
  simp only [top_divides_y0, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_mem_iff]

theorem fin_n_vector {K : Type} [Field K] (V : is_symplectic_form n K) (f : sq_matrix n K) :
    finrank K (V.map f.mulVecLin) + finrank K ↥(V ⊓ LinearMap.ker f.mulVecLin) = finrank K V := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.mulVecLin.domRestrict V), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
theorem finrank_map_eq_of_injective_on {K : Type} [Field K] {V : is_symplectic_form n K} {f : sq_matrix n K} (h : ∀ x ∈ V, f *ᵥ x = 0 → x = 0) :
    finrank K (V.map f.mulVecLin) = finrank K V := by
  rw [← fin_n_vector V f, show V ⊓ LinearMap.ker f.mulVecLin = ⊥ from eq_bot_iff.2 fun x m => h x m.1 m.2, finrank_bot, add_zero]

theorem valuation_integral_basis_existence {S V : is_symplectic_form n ℚ_[l]} (le : S ≤ V) {c : ℝ} (c1 : c < 1) (h : ∀ x ∈ V, ∃ s ∈ S, ‖x - s‖ ≤ c * ‖x‖) : V ≤ S := fun x m => by
  obtain ⟨s, ms, e⟩ := S.closed_of_finiteDimensional.exists_infDist_eq_dist ⟨0, S.zero_mem⟩ x
  obtain ⟨s', ms', d⟩ := h _ (sub_mem m (le ms))
  have := Metric.infDist_le_dist_of_mem (x := x) (S.add_mem ms ms')
  rw [e, dist_eq_norm, dist_eq_norm, ← sub_sub] at this
  exact sub_eq_zero.1 (norm_contraction_implies_zero (this.trans d) c1) ▸ ms

variable {V : is_symplectic_form n ℚ_[l]} {v v' : sq_matrix n ℚ_[l]}
theorem adjoin_map_mem_subalgebra {W W' : is_symplectic_form n ℚ_[l]} (le : W' ≤ W) (h : ∀ x ∈ V, ∀ w ∈ W, ad L ℚ_[l] x *ᵥ w ∈ W') {A : sq_matrix n ℚ_[l]}
    (m : A ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)) : ∀ w ∈ W, A *ᵥ w ∈ W' := by
  induction m using NonUnitalAlgebra.adjoin_induction with
  | mem A m => obtain ⟨x, m, rfl⟩ := m; exact h x m
  | add A B _ _ a b => exact fun w m => (add_mulVec A B w).symm ▸ add_mem (a w m) (b w m)
  | zero => exact fun w _ => (zero_mulVec w).symm ▸ zero_mem _
  | mul A B _ _ a b => exact fun w m => mulVec_mulVec w A B ▸ a _ (le (b w m))
  | smul c A _ a => exact fun w m => (smul_mulVec c A w).symm ▸ W'.smul_mem c (a w m)
theorem unit_approx_one_bound (h : close_to_one_condition L V v) : ‖v - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := (ball_norm_equivalence (by positivity)).1 h.2.1
theorem unit_has_bounded_inverse (h : close_to_one_condition L V v) : ∃ v', v * v' = 1 ∧ ‖v‖ ≤ 1 ∧ ‖v'‖ ≤ 1 :=
  unit_near_one_has_bounded_inverse ((unit_approx_one_bound h).trans_lt (pow_lt_one₀ height_zero_real.le height_one_real two_ne_zero))
theorem unit_mulVecLin_norm_lower_bound (h : close_to_one_condition L V v) (x : vec_2 n ℚ_[l]) : ‖x‖ ≤ ‖v *ᵥ x‖ := by
  obtain ⟨v', i, -, b⟩ := unit_has_bounded_inverse h
  have := contraction_matrix_vector_bound b (v *ᵥ x)
  rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec] at this
theorem one_satisfies_unit_property : close_to_one_condition L V 1 := ⟨fun x => by simp, fun i j => by simp, by simp⟩
theorem unit_property_mul_closed (h : close_to_one_condition L V v) (h' : close_to_one_condition L V v') : close_to_one_condition L V (v * v') := by
  obtain ⟨_, -, b, -⟩ := unit_has_bounded_inverse h
  refine ⟨h.1.mul h'.1, (ball_norm_equivalence (by positivity)).2 ?_, ?_⟩
  · rw [show v * v' - 1 = v * (v' - 1) + (v - 1) by noncomm_ring]
    exact norm_add_le_of_norm_le ((coordinate_cell b _).trans (unit_approx_one_bound h')) (unit_approx_one_bound h)
  · rw [show v * v' - 1 = (v - 1) * (v' - 1) + (v - 1) + (v' - 1) by noncomm_ring]
    exact add_mem (add_mem (mul_mem h.2.2 h'.2.2) h.2.2) h'.2.2
theorem unit_mulVecLin_maps_to_self (h : close_to_one_condition L V v) {W : is_symplectic_form n ℚ_[l]} (s : ∀ x ∈ V, ∀ w ∈ W, ad L ℚ_[l] x *ᵥ w ∈ W) : W.map v.mulVecLin = W :=
  Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨w, m, rfl⟩
    simpa [sub_mulVec] using add_mem (adjoin_map_mem_subalgebra le_rfl s h.2.2 w m) m)
    (finrank_map_eq_of_injective_on fun x _ e => norm_le_zero_iff.1 ((unit_mulVecLin_norm_lower_bound h x).trans_eq (by rw [e, norm_zero])))
theorem unit_ker_implies_fixed_point (h : close_to_one_condition L V v) {z : vec_2 n ℚ_[l]} (s : ∀ x ∈ V, ad L ℚ_[l] x *ᵥ z = 0) : v *ᵥ z = z := by
  have : (v - 1) *ᵥ z = 0 := adjoin_map_mem_subalgebra (W := ⨅ x ∈ V, proj_second_component L x) (W' := ⊥) bot_le (fun x m w k => by
    simp only [Submodule.mem_iInf] at k; exact k x m) h.2.2 z (by simp only [Submodule.mem_iInf]; exact s)
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at this
theorem adjoin_is_closed : IsClosed (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) : Set (sq_matrix n ℚ_[l])) :=
  (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)).toSubmodule.closed_of_finiteDimensional
theorem exp_adjoin_unit_approximation {z : vec_2 n ℚ_[l]} (m : z ∈ V) (h : ‖z‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : close_to_one_condition L V (exp (ad L ℚ_[l] z)) ∧ ‖exp (ad L ℚ_[l] z) - 1‖ ≤ ‖z‖ ∧
    ∃ r, exp (ad L ℚ_[l] z) = 1 + ad L ℚ_[l] z + r ∧ ‖r‖ * ‖(l : ℚ_[l])‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h' := (ad_L_norm_bound (L := L) z).trans h
  obtain ⟨r, e, b, c⟩ := exp_nilpotent_order2_action h'
  have a : ad L ℚ_[l] z ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) := NonUnitalAlgebra.subset_adjoin _ ⟨z, m, rfl⟩
  replace e : exp (ad L ℚ_[l] z) = 1 + ad L ℚ_[l] z + r := e
  replace b := b.trans (pow_le_pow_left₀ (norm_nonneg _) (ad_L_norm_bound z) 2)
  have k : ‖exp (ad L ℚ_[l] z) - 1‖ ≤ ‖z‖ := by
    rw [e, add_assoc, add_sub_cancel_left]
    exact norm_add_le_of_norm_le (ad_L_norm_bound z) (le_of_mul_le_mul_right (b.trans ((pow_two _).trans_le (mul_le_mul_of_nonneg_left h (norm_nonneg _))))
      (pow_pos height_zero_real 2))
  refine ⟨⟨E.p_adic_complete_regular.exp_ad_mem_set h', (ball_norm_equivalence (by positivity)).2 (k.trans h), ?_⟩, k, r, e, b⟩
  rw [e, add_assoc, add_sub_cancel_left]
  exact add_mem a (c _ adjoin_is_closed a)
theorem map_compatibility_x (x : vec_2 n ℚ_[l]) : Continuous fun v : sq_matrix n ℚ_[l] => v *ᵥ x := Continuous.matrix_mulVec continuous_id continuous_const
theorem unit_set_is_closed : IsClosed {v : sq_matrix n ℚ_[l] | parabolic_automorphism_structure L v} := by
  have c0 : Continuous (ad L ℚ_[l]) := (ad_linear_map_simultaneous_diagonalization_lie L ℚ_[l]).continuous_on_pi
  simp only [parabolic_automorphism_structure, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_eq (continuous_id.mul continuous_const) ((c0.comp (map_compatibility_x x)).mul continuous_id)
theorem is_compact_unit_ball_submodule : IsCompact {v | close_to_one_condition L V v} := by
  have e : {v | close_to_one_condition L V v} = Metric.closedBall 1 (‖(l : ℚ_[l])‖ ^ 2) ∩ ({v | parabolic_automorphism_structure L v} ∩ (· - 1) ⁻¹'
      (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) : Set (sq_matrix n ℚ_[l]))) :=
    Set.ext fun v => ⟨fun h => ⟨mem_closedBall_iff_norm.2 (unit_approx_one_bound h), h.1, h.2.2⟩,
      fun h => ⟨h.2.1, (ball_norm_equivalence (by positivity)).2 (mem_closedBall_iff_norm.1 h.1), h.2.2⟩⟩
  rw [e]
  exact (isCompact_closedBall (1 : sq_matrix n ℚ_[l]) _).inter_right (unit_set_is_closed.inter (adjoin_is_closed.preimage (continuous_sub_right 1)))

theorem exists_close_unit_approximation {b : ℝ} {a a' : vec_2 n ℚ_[l]} (admissible_from_relation : a ∈ V) (ma' : a' ∈ V) (s : Lie.Sub L V) (bound_iterated : 1 ≤ b) (le_add_dup : ‖a‖ ≤ 1)
    (ad_orthogonality : ∀ x ∈ V ⊓ proj_second_component L a, V ⊓ proj_second_component L a ≤ proj_second_component L x) (dec : ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ x - ad L ℚ_[l] a *ᵥ z ∈ proj_second_component L a)
    (submatrix_2 : b ^ 4 * ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ ^ 3) :
    ∃ v, (close_to_one_condition L V v ∧ (V ⊓ proj_second_component L a).map v.mulVecLin = V ⊓ proj_second_component L a') ∧ ‖v - 1‖ ≤ b * ‖a' - a‖ := by
  have p0 := height_zero_real (l := l)
  have p1 := height_one_real (l := l)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖a' - a‖ := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := hδ ▸ norm_nonneg _
  rw [← hδ] at submatrix_2 ⊢
  have pm_identity : b * (b * δ) ≤ ‖(l : ℚ_[l])‖ ^ 3 := le_trans (by
    rw [← mul_assoc, ← pow_two]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ bound_iterated (by norm_num)) δ0) submatrix_2
  have q_bracket_bound : b * δ ≤ ‖(l : ℚ_[l])‖ ^ 3 := (le_mul_of_one_le_left (by positivity) bound_iterated).trans pm_identity
  have minimum_exponential_sum_implies_zero_derivative : ‖(l : ℚ_[l])‖ ^ 3 ≤ ‖(l : ℚ_[l])‖ := pow_le_of_le_one p0.le p1.le (by norm_num)
  have val_D_L : ∀ k z x : vec_2 n ℚ_[l], ‖k‖ ≤ b * δ → ‖z‖ ≤ b * ‖x‖ → ‖ad L ℚ_[l] k *ᵥ z‖ ≤ ‖(l : ℚ_[l])‖ * ‖x‖ := fun k z x h h' =>
    (mul_comm_le_mul_pow_add k z).trans ((mul_le_mul h h' (norm_nonneg _) (by positivity)).trans (by
      rw [mul_left_comm, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (pm_identity.trans minimum_exponential_sum_implies_zero_derivative) (norm_nonneg _)))
  obtain ⟨⟨v, k⟩, ⟨⟨boolean_component_weight, dvd_map⟩, noetherian_implies_factorization_opaque, mk⟩, basis_product⟩ := (((is_compact_unit_ball_submodule (L := L) (V := V)).inter_right
    (Metric.isClosed_closedBall (x := 1) (ε := b * δ))).prod ((isCompact_closedBall (0 : vec_2 n ℚ_[l]) (b * δ)).inter_right
    (V ⊓ proj_second_component L a).closed_of_finiteDimensional)).exists_isMinOn
    ⟨(1, 0), ⟨one_satisfies_unit_property, Metric.mem_closedBall_self (by positivity)⟩, Metric.mem_closedBall_self (by positivity), zero_mem _⟩
    (f := fun p => ‖a' - p.1 *ᵥ (a + p.2)‖)
    (continuous_const.sub (Continuous.matrix_mulVec continuous_fst (continuous_const.add continuous_snd))).norm.continuousOn
  rw [mem_closedBall_zero_iff] at noetherian_implies_factorization_opaque
  rw [mem_closedBall_iff_norm] at dvd_map
  obtain ⟨_, -, approx_norm, -⟩ := unit_has_bounded_inverse boolean_component_weight
  have e2_matrix_product := unit_mulVecLin_maps_to_self boolean_component_weight s
  obtain ⟨y, my, eval_mv_poly_map⟩ := e2_matrix_product.ge ma'
  replace eval_mv_poly_map : v *ᵥ y = a' := eval_mv_poly_map
  obtain ⟨x, hx⟩ : ∃ x, x = y - (a + k) := ⟨_, rfl⟩
  have max_bound_bounded_arithmetic_instances_3_2 : x ∈ V := hx ▸ sub_mem my (add_mem admissible_from_relation mk.1)
  have f_i_nonzero : ‖x‖ ≤ ‖a' - v *ᵥ (a + k)‖ := by rw [← eval_mv_poly_map, ← mulVec_sub, ← hx]; exact unit_mulVecLin_norm_lower_bound boolean_component_weight x
  have iterate_99 : ‖x‖ ≤ δ := f_i_nonzero.trans ((basis_product (a := (1, 0)) ⟨⟨one_satisfies_unit_property, Metric.mem_closedBall_self (by positivity)⟩,
    Metric.mem_closedBall_self (by positivity), zero_mem _⟩).trans_eq (by simp [hδ]))
  obtain ⟨z, lifting_with_ring_hom, nz, scalar_coefficient_map⟩ := dec x max_bound_bounded_arithmetic_instances_3_2
  have nonvanishing_exists : ‖z‖ ≤ b * δ := nz.trans (mul_le_mul_of_nonneg_left iterate_99 (by positivity))
  obtain ⟨k', hk'⟩ : ∃ k', k' = k + (x - ad L ℚ_[l] a *ᵥ z) := ⟨_, rfl⟩
  have h_k_prime_norm : ‖k'‖ ≤ b * δ := hk' ▸ norm_add_le_of_norm_le noetherian_implies_factorization_opaque (norm_sub_le_max (iterate_99.trans (le_mul_of_one_le_left δ0 bound_iterated)) ((contraction_matrix_vector_bound ((ad_L_norm_bound a).trans le_add_dup) z).trans nonvanishing_exists))
  obtain ⟨hE, lifted_point_value, r, exponential_bound_k_bounded_field_degree_framework, fiber_norm_scaling⟩ := exp_adjoin_unit_approximation (L := L) (neg_mem lifting_with_ring_hom) (by
    rw [norm_neg]; exact nonvanishing_exists.trans (q_bracket_bound.trans (pow_le_pow_of_le_one p0.le p1.le (by norm_num))))
  have x0 : x = 0 := norm_contraction_implies_zero (f_i_nonzero.trans ((basis_product (a := (_, k')) ⟨⟨unit_property_mul_closed boolean_component_weight hE, mem_closedBall_iff_norm.2 (by
      rw [show ∀ u, v * u - 1 = v * (u - 1) + (v - 1) from fun u => by noncomm_ring]
      exact norm_add_le_of_norm_le ((coordinate_cell approx_norm _).trans (lifted_point_value.trans ((norm_neg z).trans_le nonvanishing_exists))) dvd_map)⟩, mem_closedBall_zero_iff.2 h_k_prime_norm,
      hk' ▸ add_mem mk ⟨sub_mem max_bound_bounded_arithmetic_instances_3_2 (s a admissible_from_relation z lifting_with_ring_hom), scalar_coefficient_map⟩⟩).trans (by
    have e : y - (1 + ad L ℚ_[l] (-z) + r) *ᵥ (a + k') = -(ad L ℚ_[l] k' *ᵥ z) - r *ᵥ (a + k') := by
      rw [add_mulVec, add_mulVec, one_mulVec, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, ← ad_antisymmetric_simultaneous_diagonalization_lie, ad_additive_adjoint_structure_constants, add_mulVec, eq_add_of_sub_eq hx.symm]
      nth_rw 1 [hk']
      abel
    show ‖a' - (v * exp (ad L ℚ_[l] (-z))) *ᵥ (a + k')‖ ≤ _
    rw [← eval_mv_poly_map, ← mulVec_mulVec, ← mulVec_sub, exponential_bound_k_bounded_field_degree_framework, e]
    refine (contraction_matrix_vector_bound approx_norm _).trans (norm_sub_le_max (by rw [norm_neg]; exact val_D_L _ _ _ h_k_prime_norm nz) ((matrix_vector_norm_submultiplicative _ _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (norm_add_le_of_norm_le le_add_dup (h_k_prime_norm.trans (q_bracket_bound.trans (minimum_exponential_sum_implies_zero_derivative.trans p1.le))))).trans (le_of_mul_le_mul_right (fiber_norm_scaling.trans ?_) (pow_pos p0 2)))))
    rw [norm_neg, pow_two]
    refine (mul_le_mul nonvanishing_exists nz (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right pm_identity (norm_nonneg _)).trans_eq (by ring)))) p1
  rw [x0, eq_comm, sub_eq_zero] at hx
  have imag_part : y ∈ V ⊓ proj_second_component L a := hx ▸ add_mem ⟨admissible_from_relation, ad_self_zero a⟩ mk
  have e1 : V ⊓ proj_second_component L a = V ⊓ proj_second_component L y := by
    refine Submodule.eq_of_le_of_finrank_le (le_inf inf_le_left (ad_orthogonality y imag_part)) ?_
    have h1 := Submodule.finrank_mono (valuation_integral_basis_existence (S := V.map (ad L ℚ_[l] y).mulVecLin ⊔ V ⊓ proj_second_component L a) (V := V)
      (sup_le (by rintro _ ⟨w, m, rfl⟩; exact s y my w m) inf_le_left) p1 fun w m => by
        obtain ⟨z, lifting_with_ring_hom, nz, kw⟩ := dec w m
        refine ⟨_, Submodule.add_mem_sup ⟨z, lifting_with_ring_hom, rfl⟩ ⟨sub_mem m (s a admissible_from_relation z lifting_with_ring_hom), kw⟩, ?_⟩
        rw [mulVecLin_apply, Lie.commutator_x, hx, ad_additive_adjoint_structure_constants, add_mulVec, show ∀ p q : vec_2 n ℚ_[l], w - (p + q + (w - p)) = -q from fun p q => by abel,
          norm_neg]
        exact val_D_L _ _ _ noetherian_implies_factorization_opaque nz)
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (V.map (ad L ℚ_[l] y).mulVecLin) (V ⊓ proj_second_component L a)
    exact Nat.le_of_add_le_add_left ((fin_n_vector V (ad L ℚ_[l] y)).le.trans (h1.trans h2))
  refine ⟨v, ⟨boolean_component_weight, le_antisymm ?_ fun w m => ?_⟩, dvd_map⟩
  · rw [e1]
    rintro _ ⟨w, m, rfl⟩
    exact ⟨e2_matrix_product.le ⟨w, m.1, rfl⟩, mem_proj_second_iff.2 (by rw [← eval_mv_poly_map, mulVecLin_apply, ← boolean_component_weight.1.commutator_x, mem_proj_second_iff.1 m.2, mulVec_zero])⟩
  · obtain ⟨u, mu, rfl⟩ := e2_matrix_product.ge m.1
    refine ⟨u, e1.ge ⟨mu, norm_le_zero_iff.1 ((unit_mulVecLin_norm_lower_bound boolean_component_weight _).trans_eq ?_)⟩, rfl⟩
    rw [mulVecLin_apply, boolean_component_weight.1.commutator_x, eval_mv_poly_map]
    exact norm_eq_zero.2 m.2

theorem main_existence_statement_holds_unit_approximation_norm_bounds : main_existence_statement_valuation_integrality_spectral_3 := fun _ _ _ _ _ _ _ _ admissible_from_relation _ ma' s bound_iterated le_add_dup ad_orthogonality dec submatrix_2 => (exists_close_unit_approximation admissible_from_relation ma' s bound_iterated le_add_dup ad_orthogonality dec submatrix_2).imp fun _ => And.left

theorem eval_pair_in {R : Type} [Ring R] (S : Subring R) {A : R} (h : A ∈ S) (g : Polynomial ℤ) : Polynomial.aeval A g ∈ S :=
  Algebra.adjoin_le (S := subalgebraOfSubring S) (Set.singleton_subset_iff.2 h) (Polynomial.aeval_mem_adjoin_singleton ℤ A)
variable (n l) in
def ramsey_countable_set_all : Subring (sq_matrix n ℚ_[l]) where
  carrier := {A | ‖A‖ ≤ 1}
  mul_mem' a b := (coordinate_cell a _).trans b
  one_mem' := sum_cubic_bound
  add_mem' := norm_add_le_of_norm_le
  zero_mem' := norm_zero.trans_le zero_le_one
  neg_mem' a := (norm_neg _).trans_le a
def lift_matrix_invariance {K : Type} [Field K] (V : is_symplectic_form n K) : Subalgebra K (sq_matrix n K) where
  carrier := {A | ∀ x ∈ V, A *ᵥ x ∈ V}
  mul_mem' {A B} a b x m := mulVec_mulVec x A B ▸ a _ (b x m)
  add_mem' a b x m := (add_mulVec _ _ x).symm ▸ add_mem (a x m) (b x m)
  algebraMap_mem' c x m := by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem c m

variable {a : vec_2 n ℚ_[l]}
theorem exists_unit_norm_one_in_adjoin (h : flow_relation L a) : ∃ Q : sq_matrix n ℚ_[l], ‖Q‖ ≤ 1 ∧ ad L ℚ_[l] a * (1 - ad L ℚ_[l] a * Q) = 0 ∧
    ∀ S : Subalgebra ℚ_[l] (sq_matrix n ℚ_[l]), ad L ℚ_[l] a ∈ S → Q ∈ S := by
  obtain ⟨le_add_dup, -, f, -, e, sp⟩ := h
  have e1 := f.X_mul_divX_add
  have e2 := f.divX.X_mul_divX_add
  by_cases c0 : f.coeff 0 = 0
  · rw [c0, map_zero, add_zero, ← e2] at e1
    generalize f.divX.coeff 0 = c at e1
    generalize f.divX.divX = g at e1
    have c1 : ‖(c : ℚ_[l])‖ = 1 := le_antisymm (Padic.norm_int_le_one c) (not_lt.1 fun d =>
      Polynomial.not_isUnit_X (sp.squarefree Polynomial.X ⟨g.map (Int.castRingHom (ZMod l)), by
        rw [← e1, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eq_intCast,
          (ZMod.intCast_zmod_eq_zero_iff_dvd c l).2 (Padic.norm_intCast_lt_one_iff.1 d), map_zero, add_zero, mul_assoc]⟩))
    have c2 : (c : ℚ_[l]) ≠ 0 := norm_ne_zero_iff.1 (c1.trans_ne one_ne_zero)
    refine ⟨(-(c : ℚ_[l])⁻¹) • Polynomial.aeval (ad L ℚ_[l] a) g, ?_, smul_right_injective _ c2 ?_,
      fun S m => S.smul_mem (eval_pair_in S.toSubring m g) _⟩
    · rw [norm_smul, norm_neg, norm_inv, c1, inv_one, one_mul]
      exact eval_pair_in (ramsey_countable_set_all n l) ((ad_L_norm_bound a).trans le_add_dup) g
    · rw [← e1, map_mul, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        ← Int.cast_smul_eq_zsmul ℚ_[l]] at e
      simp only
      rwa [← mul_smul_comm, smul_sub, ← mul_smul_comm, smul_smul, mul_neg, mul_inv_cancel₀ c2, neg_one_smul, mul_neg, sub_neg_eq_add,
        smul_zero, add_comm]
  · have := congrArg (· *ᵥ a) e
    rw [← e1, mul_comm] at this
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, add_mulVec,
      ← mulVec_mulVec, ad_self_zero, mulVec_zero, zero_add, smul_mulVec, one_mulVec, zero_mulVec] at this
    rw [(smul_eq_zero.1 this).resolve_left c0, ad_zero_simultaneous_diagonalization_lie]
    exact ⟨0, norm_zero.trans_le zero_le_one, zero_mul _, fun S _ => zero_mem S⟩
theorem adjoin_kernel_preservation {K : Type} [Field K] [CharZero K] {a b x : vec_2 n K} (h : ad L K b ∈ Algebra.adjoin K {ad L K a}) (m : ad L K a *ᵥ b = 0)
    (m' : ad L K a *ᵥ x = 0) : ad L K b *ᵥ x = 0 := by
  have k : ∀ B ∈ Algebra.adjoin K {ad L K a}, ∃ c : K, ∀ x, ad L K a *ᵥ x = 0 → B *ᵥ x = c • x := fun B m => by
    induction m using Algebra.adjoin_induction with
    | mem B m => exact ⟨0, fun x e => by rw [Set.mem_singleton_iff.1 m, e, zero_smul]⟩
    | algebraMap c => exact ⟨c, fun x _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add _ _ _ _ p q =>
      obtain ⟨c, p⟩ := p
      obtain ⟨d, q⟩ := q
      exact ⟨c + d, fun x e => by rw [add_mulVec, p x e, q x e, add_smul]⟩
    | mul _ _ _ _ p q =>
      obtain ⟨c, p⟩ := p
      obtain ⟨d, q⟩ := q
      exact ⟨d * c, fun x e => by rw [← mulVec_mulVec, q x e, mulVec_smul, p x e, smul_smul]⟩
  obtain ⟨c, e⟩ := k _ h
  rcases smul_eq_zero.1 ((e b m).symm.trans (ad_self_zero b)) with z | z
  · rw [e x m', z, zero_smul]
  · rw [z, ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
theorem projection_fixes_V {π : sq_matrix n ℚ_[l]} (h : good_pair_structure_good_pair_approximation L π V) {x : vec_2 n ℚ_[l]} (m : x ∈ V) : π *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := h.2.2.2.1.ge m
  rw [mulVecLin_apply, mulVec_mulVec, h.2.1]
theorem projection_maps_into_V {π : sq_matrix n ℚ_[l]} (h : good_pair_structure_good_pair_approximation L π V) (x : vec_2 n ℚ_[l]) : π *ᵥ x ∈ V := h.2.2.2.1.le ⟨x, rfl⟩
theorem projection_adjoint_identity {π : sq_matrix n ℚ_[l]} (h : good_pair_structure_good_pair_approximation L π V) (x y : vec_2 n ℚ_[l]) : (π *ᵥ x) ⬝ᵥ transpose_relation L ℚ_[l] *ᵥ y = x ⬝ᵥ transpose_relation L ℚ_[l] *ᵥ π *ᵥ y := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.2.2.1]
theorem ad_invariant_under_projection {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {π : sq_matrix n ℚ_[l]} (h : good_pair_structure_good_pair_approximation L π V) (le_add_dup : a ∈ top_divides_y0 L V) {x : vec_2 n ℚ_[l]} (m : x ∈ V) :
    ad L ℚ_[l] (π *ᵥ a) *ᵥ x = ad L ℚ_[l] a *ᵥ x := by
  have w : ad L ℚ_[l] (π *ᵥ a) *ᵥ x - ad L ℚ_[l] a *ᵥ x ∈ V := sub_mem (h.2.2.2.2 _ (projection_maps_into_V h a) x m) (mem_ad_stabilizer_iff.1 le_add_dup x m)
  rw [← sub_eq_zero]
  rw [← sub_mulVec, ← ad_subtractive_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie, neg_mem_iff] at w
  rw [← sub_mulVec, ← ad_subtractive_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
  refine eq_zero_of_mulVec_eq_zero (M_nonsingular (R := ℚ_[l]) left_kernel_of_one_minus_eps) (funext fun i => ?_)
  have e := projection_adjoint_identity h (Pi.single i 1) (ad L ℚ_[l] x *ᵥ (π *ᵥ a - a))
  rw [projection_fixes_V h w, ← neg_neg (_ ⬝ᵥ _), ← ad_skew_orthogonality, ← projection_fixes_V h (x := ad L ℚ_[l] x *ᵥ _) (h.2.2.2.2 x m _ (projection_maps_into_V h _)), projection_adjoint_identity h, mulVec_sub π,
    projection_fixes_V h (projection_maps_into_V h a), sub_self] at e
  simpa using e.symm

theorem submodule_image_existence_holds : submodule_image_existence := by
  rintro n L l _ ⟨J, left_kernel_of_one_minus_eps⟩ a π V T' g g' c unit_l_adic_element pj le_add_dup nat_literal_bound gg le hT good_dim
  have p0 := height_zero_real (l := l)
  have minimum_exponential_sum_implies_zero_derivative : ‖(l : ℚ_[l])‖ ^ 3 < 1 := pow_lt_one₀ p0.le height_one_real (by norm_num)
  obtain ⟨Q, h_size_bound_9, modular_e4, mQ⟩ := exists_unit_norm_one_in_adjoin unit_l_adic_element
  have sQ : ∀ x ∈ V, Q *ᵥ x ∈ V := mQ (lift_matrix_invariance V) (mem_ad_stabilizer_iff.1 le_add_dup)
  have box_theta_transform : ad L ℚ_[l] a * Q = Q * ad L ℚ_[l] a := mQ (Subalgebra.centralizer _ {ad L ℚ_[l] a})
    (fun _ m => Set.mem_singleton_iff.1 m ▸ rfl) _ rfl
  have eisenstein_e2 : ∀ x, (1 - ad L ℚ_[l] a * Q) *ᵥ x = x - ad L ℚ_[l] a *ᵥ Q *ᵥ x := fun x => by rw [sub_mulVec, one_mulVec, mulVec_mulVec]
  have action_end : ∀ x ∈ V, x - ad L ℚ_[l] a *ᵥ Q *ᵥ x ∈ V ⊓ proj_second_component L a := fun x m =>
    ⟨sub_mem m (mem_ad_stabilizer_iff.1 le_add_dup _ (sQ x m)), mem_proj_second_iff.2 (by rw [← eisenstein_e2, mulVec_mulVec, modular_e4, zero_mulVec])⟩
  have modular_form_norm_estimates : ∀ x ∈ T', ‖ad L ℚ_[l] a *ᵥ Q *ᵥ x‖ ≤ ‖(l : ℚ_[l])‖ ^ 3 * ‖x‖ := fun x m => by
    obtain ⟨x₀, m₀, d⟩ := nat_literal_bound x (le m)
    have e : ad L ℚ_[l] a *ᵥ Q *ᵥ x = Q *ᵥ ad L ℚ_[l] a *ᵥ (x - x₀) := by
      rw [mulVec_sub, mem_proj_second_iff.1 m₀.2, sub_zero, mulVec_mulVec, mulVec_mulVec, box_theta_transform]
    have d' := (matrix_vector_norm_submultiplicative (g - g') x).trans (mul_le_mul_of_nonneg_right ((ball_norm_equivalence (by positivity)).1 gg) (norm_nonneg _))
    rw [sub_mulVec, (hT x m).1] at d'
    rw [e]
    refine (contraction_matrix_vector_bound h_size_bound_9 _).trans ((contraction_matrix_vector_bound ((ad_L_norm_bound a).trans unit_l_adic_element.1) _).trans (d.trans ((mul_le_mul_of_nonneg_left d' (by positivity)).trans_eq ?_)))
    rw [pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, Padic.norm_p, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero),
      one_pow, one_mul]
  have eval_poly_mv_at : V ⊓ proj_second_component L (π *ᵥ a) = V ⊓ proj_second_component L a := Submodule.ext fun x => and_congr_right fun m => by
    show _ *ᵥ x = 0 ↔ _ *ᵥ x = 0
    rw [ad_invariant_under_projection left_kernel_of_one_minus_eps pj le_add_dup m]
  obtain ⟨a', ma', ea'⟩ := (Submodule.eq_of_le_of_finrank_le (S₁ := T'.map (1 - ad L ℚ_[l] a * Q).mulVecLin) (S₂ := V ⊓ proj_second_component L a)
    (by rintro _ ⟨x, m, rfl⟩; rw [mulVecLin_apply, eisenstein_e2]; exact action_end x (le m)) (good_dim.trans_eq (finrank_map_eq_of_injective_on fun x m e => by
      rw [eisenstein_e2, sub_eq_zero] at e
      exact norm_contraction_implies_zero ((congrArg norm e).trans_le (modular_form_norm_estimates x m)) minimum_exponential_sum_implies_zero_derivative).symm)).ge (eval_poly_mv_at.le ⟨projection_maps_into_V pj a, ad_self_zero _⟩)
  rw [mulVecLin_apply, eisenstein_e2] at ea'
  have n1 : ‖π *ᵥ a‖ ≤ 1 := (contraction_matrix_vector_bound ((ball_norm_equivalence zero_le_one).1 pj.1) a).trans unit_l_adic_element.1
  have shift_two : ‖a'‖ ≤ 1 := by
    have := norm_add_le_max (π *ᵥ a) (ad L ℚ_[l] a *ᵥ Q *ᵥ a')
    rw [← eq_add_of_sub_eq ea'] at this
    exact (le_max_iff.1 this).elim (·.trans n1) fun h => by rw [norm_contraction_implies_zero (h.trans (modular_form_norm_estimates a' ma')) minimum_exponential_sum_implies_zero_derivative, norm_zero]; exact zero_le_one
  obtain ⟨v, boolean_component_weight, ev⟩ := main_existence_statement_holds_unit_approximation_norm_bounds n L l ⟨J, left_kernel_of_one_minus_eps⟩ V 1 _ (projection_maps_into_V pj a) a' (le ma') pj.2.2.2.2 le_rfl n1
    (by rw [eval_poly_mv_at]; exact fun x m y m' => adjoin_kernel_preservation (unit_l_adic_element.2.1 x m.2) m.2 m'.2)
    (fun x m => ⟨_, sQ x m, (contraction_matrix_vector_bound h_size_bound_9 x).trans_eq (one_mul _).symm, by rw [ad_invariant_under_projection left_kernel_of_one_minus_eps pj le_add_dup (sQ x m)]; exact (eval_poly_mv_at.ge (action_end x m)).2⟩)
    (by rw [one_pow, one_mul, ← ea', sub_sub_cancel]; exact (modular_form_norm_estimates a' ma').trans (mul_le_of_le_one_right (by positivity) shift_two))
  rw [eval_poly_mv_at] at ev
  exact ⟨v, boolean_component_weight, (Submodule.eq_of_le_of_finrank_le ((le_inf le (hT a' ma').2).trans ev.ge)
    ((Submodule.finrank_map_le _ _).trans good_dim)).symm⟩

theorem unit_iff_two_sided_inverse_norm_one {g : sq_matrix n ℚ_[l]} : unitary_condition L g ↔ parabolic_automorphism_structure L g ∧ ‖g‖ ≤ 1 ∧ ∃ g', g * g' = 1 ∧ ‖g'‖ ≤ 1 :=
  ⟨fun h => ⟨h.1.2, (ball_norm_equivalence zero_le_one).1 h.2.1, _, mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 h.1.1), (ball_norm_equivalence zero_le_one).1 h.2.2⟩,
    fun ⟨h, b, _, i, b'⟩ => ⟨⟨IsUnit.of_mul_eq_one _ i, h⟩, (ball_norm_equivalence zero_le_one).2 b, (ball_norm_equivalence zero_le_one).2 (inv_eq_right_inv i ▸ b')⟩⟩

theorem norm_bound_via_real_span : heat_kernel_expansion := by
  rintro n L l _ ⟨J, left_kernel_of_one_minus_eps⟩ G _ ϱ G₀ preserves_mem proper_subgroup_existence x max_bound_bounded_arithmetic_instances_3_2 ε e
  have p0 := height_zero_real (l := l)
  have mk_indexed_function : ad L ℚ_[l] x ∈ tangent_space_def l (G₀.toSubmonoid.map ϱ) := (Submodule.span_le (p := (tangent_space_def l _).comap (ad_linear_map_simultaneous_diagonalization_lie L ℚ_[l]))).2 (by
    rintro a ⟨g, m, -, t⟩
    obtain ⟨i, i0, -, inverse_right_mul_eq_one⟩ := Subgroup.exists_pow_mem_of_index_ne_zero proper_subgroup_existence g
    have t1 : Tendsto (fun j : ℕ => ϱ g ^ (m * l ^ j)) atTop (𝓝 1) := by
      simpa [smul_inv_smul₀ (pow_ne_zero _ (p_adic_prime_nonzero (l := l)))] using ((l_pow_tendsto_zero (l := l)).smul t).add_const 1
    have t2 := (tendsto_finset_sum (Finset.range i) fun k _ => t1.pow k).mul t
    have := (topologically_nilpotent_approx.topologically_nilpotent_approx_limit (l := l) (G := G₀.toSubmonoid.map ϱ) (fun j => ⟨(g ^ i) ^ (m * l ^ j), G₀.pow_mem inverse_right_mul_eq_one _, by
      rw [← mul_smul_comm, smul_inv_smul₀ (pow_ne_zero _ p_adic_prime_nonzero), geom_sum_mul, add_sub_cancel, map_pow, map_pow, pow_right_comm]⟩) t2).smul
      (i : ℚ_[l])⁻¹
    simp only [one_pow, Finset.sum_const, Finset.card_range, smul_mul_assoc, one_mul] at this
    rwa [← Nat.cast_smul_eq_nsmul ℚ_[l], inv_smul_smul₀ (Nat.cast_ne_zero.2 i0.ne')] at this) max_bound_bounded_arithmetic_instances_3_2
  obtain ⟨C, C0, hC⟩ := (ad_linear_map_simultaneous_diagonalization_lie L ℚ_[l]).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (ad_L_injective_char_zero left_kernel_of_one_minus_eps))
  have C1 : (0 : ℝ) < C := C0
  obtain ⟨η, eta_pos, hη⟩ : ∃ η > 0, C * η < ε := ⟨ε / (2 * C), by positivity, by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith⟩
  obtain ⟨k, ⟨A, ⟨g₀, m₀, e₀⟩, dA⟩, matrix_right_inverse, matrix_left_inverse⟩ := ((mk_indexed_function η eta_pos).and ((reversed_projection (l := l) (‖ad L ℚ_[l] x‖ + η) (pow_pos p0 2)).and
    (reversed_projection (l := l) ((‖ad L ℚ_[l] x‖ + η) ^ 2) (mul_pos p0 eta_pos)))).exists
  have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k p_adic_prime_nonzero
  refine ⟨g₀, m₀, ‖(l : ℚ_[l])‖ ^ k * η, by positivity, fun g bilinear_form_g_invariance d => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, g - 1 = (l : ℚ_[l]) ^ k • B := ⟨_, (smul_inv_smul₀ t0 _).symm⟩
  have d_a_param : ‖B - ad L ℚ_[l] x‖ ≤ η := by
    have := (ball_norm_equivalence (by positivity)).1 d
    rw [e₀, ← sub_sub, hB, ← smul_sub, norm_smul, norm_pow] at this
    rw [← sub_add_sub_cancel B A]
    exact norm_add_le_of_norm_le (le_of_mul_le_mul_left this (by positivity)) dA.le
  have exponential_growth_bounds_4 : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ k * (‖ad L ℚ_[l] x‖ + η) := by
    rw [hB, norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le B (ad L ℚ_[l] x)]) (by positivity)
  obtain ⟨b, Y, a1, a2, -⟩ := theta_log_map (l := l) (exponential_growth_bounds_4.trans matrix_right_inverse.le)
  obtain ⟨y, rfl⟩ := E.mod_three_cancellation_stabilizer.shift_deriv left_kernel_of_one_minus_eps Y _ b (fun k => ⟨pow_ne_zero k p_adic_prime_nonzero, by rw [a1]; exact is_eigenvector_pow bilinear_form_g_invariance.1.2 _⟩) l_pow_tendsto_zero a2
  obtain ⟨y, rfl⟩ : ∃ y', y = (l : ℚ_[l]) ^ k • y' := ⟨_, (smul_inv_smul₀ t0 _).symm⟩
  have h3 := (limit_of_approximate_log_sequence (exponential_growth_bounds_4.trans matrix_right_inverse.le) a1 a2).trans (pow_le_pow_left₀ (norm_nonneg _) exponential_growth_bounds_4 2)
  rw [hB, ad_smul_linear_bilinear_symplectic_bounds, ← smul_sub, norm_smul, norm_pow, mul_left_comm, mul_pow, pow_two, mul_assoc] at h3
  refine ⟨y, _, ⟨1, one_pos, a2.congr fun j => by rw [one_mul, ← a1, add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero _ p_adic_prime_nonzero)]⟩, t0,
    lt_of_le_of_lt ?_ hη⟩
  have := hC.le_mul_dist y x
  rw [dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel _ B] at this
  exact this.trans (mul_le_mul_of_nonneg_left (norm_add_le_of_norm_le (le_of_mul_le_mul_left
    ((le_of_mul_le_mul_left h3 (by positivity)).trans matrix_left_inverse.le) p0) d_a_param) C1.le)

end almost_complex_lattice_automorphic.valuation_integrality_spectral.A

import Proofs.lie_ad_eigenvalue_p_adic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
open IsNilpotent (exp)
section
variable {n : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] {r s : ℝ} {A B : sq_matrix n F}
def matrix_entrywise_norm_bound_p_adic_valuation_galois_2 (r : ℝ) (A : sq_matrix n F) : Prop := ∀ i j, ‖A i j‖ ≤ r
theorem matrix_entrywise_norm_bound_p_adic_valuation_galois_2.mul (h : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 r A) (h' : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 s B) (hr : 0 ≤ r) (hs : 0 ≤ s) : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 (r * s) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i k) (h' k j) (norm_nonneg _) hr)
theorem matrix_entrywise_norm_bound_p_adic_valuation_galois_2.fin_enum_to_poly_ring (h : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 r A) (hr : 0 ≤ r) (v : vec_2 n F) : ‖A *ᵥ v‖ ≤ r * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun k _ => (norm_mul _ _).trans_le (mul_le_mul (h i k) (norm_le_pi_norm v k) (norm_nonneg _) hr)
theorem norm_sub_le_max (a b : F) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
theorem matrix_entrywise_norm_bound_p_adic_valuation_galois_2.lift_map_ring_equiv_compat (h : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 1 A) (h' : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 1 B) (e : B * A = 1) (v : vec_2 n F) : ‖A *ᵥ v‖ = ‖v‖ :=
  ((h.fin_enum_to_poly_ring one_pos.le v).trans_eq (one_mul _)).antisymm (by
    have := h'.fin_enum_to_poly_ring one_pos.le (A *ᵥ v)
    rwa [mulVec_mulVec, e, one_mulVec, one_mul] at this)
omit [IsUltrametricDist F] in
theorem matrix_entrywise_norm_bound_p_adic_valuation_galois_2.smul (h : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 r A) (c : F) : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 (‖c‖ * r) (c • A) := fun i j =>
  (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h i j) (norm_nonneg c))
omit [IsUltrametricDist F] in
theorem matrix_entrywise_norm_bound_exists (A : sq_matrix n F) : ∃ r, 0 < r ∧ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 r A := ⟨∑ i, ∑ j, ‖A i j‖ + 1, by positivity, fun i j =>
  ((Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
    (f := fun i => ∑ j, ‖A i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))).trans (le_add_of_nonneg_right one_pos.le)⟩
theorem heat_kernel_bound [CharZero F] (h : IsNilpotent A) : ∃ r, 0 ≤ r ∧ ∀ t : F, ‖t‖ ≤ 1 → matrix_entrywise_norm_bound_p_adic_valuation_galois_2 r (exp (t • A)) := by
  obtain ⟨m, hm⟩ := h
  choose r height_zero_real hr using fun i : ℕ => matrix_entrywise_norm_bound_exists ((i.factorial : ℚ)⁻¹ • A ^ i)
  have h0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range m) => (height_zero_real i).le
  refine ⟨_, h0, fun t ht a b => ?_⟩
  rw [IsNilpotent.exp_eq_sum (k := m) (by rw [smul_pow, hm, smul_zero]), Matrix.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i hi => ?_
  rw [smul_pow, smul_comm]
  exact ((hr i).smul _ a b).trans ((mul_le_of_le_one_left (height_zero_real i).le ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) ht))).trans
    (Finset.single_le_sum (fun i _ => (height_zero_real i).le) hi))
end
theorem small (l : ℕ) [Fact l.Prime] (r : ℝ) : ∃ m : ℕ, ‖((l ^ m : ℕ) : ℚ_[l])‖ * r ≤ 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt r (Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt : (1 : ℝ) < l)
  refine ⟨m, ?_⟩
  rw [Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow]
  exact inv_mul_le_one_of_le₀ hm.le (by positivity)
section
variable {p n : ℕ}
def ev_injective_second (q : primes_neq_p p) : sq_matrix n (contraction_like_map p) →+* sq_matrix n ℚ_[q.1.1] := (Pi.evalRingHom (fun q : primes_neq_p p => ℚ_[q.1.1]) q).mapMatrix
theorem matrix_eval_iff_entrywise_bound {q : primes_neq_p p} {r : ℝ} {a : sq_matrix n (contraction_like_map p)} : norm_bounded_by_p_adic_valuation_galois_2 q r a ↔ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 r (ev_injective_second q a) := Iff.rfl
theorem ev_eq_implies_f_eq_f {a b : sq_matrix n (contraction_like_map p)} (h : ∀ q, ev_injective_second q a = ev_injective_second q b) : a = b :=
  Matrix.ext fun i j => funext fun q => congrFun (congrFun (h q) i) j
theorem integral_matrix_criterion {N : ℕ} {a a' : sq_matrix n (contraction_like_map p)} (h0 : 0 < N) (e : a * a' = 1)
    (h : ∀ q : primes_neq_p p, matrix_entrywise_norm_bound_p_adic_valuation_galois_2 1 ((N : ℚ_[q.1.1]) • ev_injective_second q a) ∧ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 1 ((N : ℚ_[q.1.1]) • ev_injective_second q a')) : unit_norm_condition_p_adic_valuation_galois_2 N a :=
  ⟨h0, .of_mul_eq_one _ e, unit_criterion_iff.2 fun q => (h q).1, unit_criterion_iff.2 fun q => by rw [inv_eq_right_inv e]; exact (h q).2⟩
theorem lie_condition_preserved_under_eval {Lt : structure_alt_jac n} {a : sq_matrix n (contraction_like_map p)} (h : Lie.is_good_transform Lt a) (q : primes_neq_p p) : Lie.is_good_transform Lt (ev_injective_second q a) :=
  ⟨h.1.map _, ad_intertwining_map h.2 _⟩
theorem nat_smul_preserves_entrywise_bound_one {q : primes_neq_p p} {A : sq_matrix n ℚ_[q.1.1]} (h : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 1 A) (N : ℕ) : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 1 ((N : ℚ_[q.1.1]) • A) := fun i j =>
  (h.smul _ i j).trans ((mul_one _).trans_le (nat_le_pow_T q N))
variable {D : data_bundle_almost_complex_lattice_automorphic} [Fact p.Prime]
theorem mem_set_pow_closed {a : sq_matrix D.n (contraction_like_map p)} (h : a ∈ transfer_structure_congruence D p) (k : ℕ) : a ^ k ∈ transfer_structure_congruence D p :=
  Nat.rec (pow_zero a ▸ K.special_set_subset_of_target K.zero_set_in_family) (fun k ih => pow_succ a k ▸ K.target_set_mul_closed ih h) k
theorem element_integrality_from_set {k : sq_matrix D.n (contraction_like_map p)} (h3 : 3 < p) (h : k ∈ unit_approximation_set D p 3) : unit_norm_condition_p_adic_valuation_galois_2 1 k :=
  integral_matrix_criterion one_pos (K.right_inverse_in_units_set h3 h.1) fun q => ⟨nat_smul_preserves_entrywise_bound_one (modular_set_implies_condition h q).1 1, nat_smul_preserves_entrywise_bound_one (modular_set_implies_condition h q).2 1⟩
theorem cartan_matrix_condition.integral_at_top {C : D.galois_descent_data_approximation_admissibility} {e : p_adic_data_structure D C p} {P : triplet_structure e} {b γ} (h : cartan_matrix_condition P b γ) : P.base_change_data :=
  let ⟨_, _, _, _, _, _, _, a, _⟩ := h.2.1
  a.2.1
end

theorem good_pair_implies_separability_p_adic_valuation_galois_2_3 (grp : ring_structure_axiom) (property_downward : joint_property_prop) (red : self_referential_property) (rat : cross_domain_galois_bound) (adic_cover_finite_subcover : pigeonhole_commuting_element_p_adic_valuation_galois_2) : good_pair_implies_separability_p_adic_valuation_galois_2_2 := fun D C g ite_choice => by
  obtain ⟨c1, h1, grp⟩ := grp D C g ite_choice
  obtain ⟨c2, -, property_downward⟩ := property_downward D C g ite_choice
  obtain ⟨abs_le_one_cases, -, red⟩ := red D C g ite_choice
  obtain ⟨main_result_step_three, -, rat⟩ := rat D C g ite_choice
  obtain ⟨linear_bound_coefficient, -, adic_cover_finite_subcover⟩ := adic_cover_finite_subcover D C g ite_choice
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + 3, by omega, fun p _ e eg hc P b γ bs q => by_contra fun subgroup_finiteness_property_base => ?_⟩
  obtain ⟨-, sub, -, -, tau⟩ := grp p e eg (by omega)
  replace property_downward := fun a h => lie_condition_preserved_under_eval ((property_downward p e eg (by omega)).2 a h).1 q
  have two_pow_le_ack_three : 3 < p := by omega
  have gamma_inv_map := bs.2.2.2.1
  have u : (transpose_relation D.L ℚ).det ≠ 0 := L.M_nonsingular D.mem
  obtain ⟨s, z, h, delta_x_expansion_sum, delta_eq_difference, coordinate_cell, e1, matrix_right_inverse, matrix_left_inverse, h_main_implication, commutator_prop_imp, -⟩ := lie_element_decomposition u (property_downward γ gamma_inv_map.1)
  obtain ⟨τ, sc_inv_lam_pow_le_one, h_tau_pow, tau_exists⟩ := tau q h delta_x_expansion_sum
  obtain ⟨i_two_ge_one, h_inverse_units⟩ := K.inverse_in_units_set two_pow_le_ack_three (sub sc_inv_lam_pow_le_one)
  have inv_gamma_mul_eq_one : ∀ j : ℕ, τ ^ j * τ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute τ τ⁻¹ from i_two_ge_one.trans (mul_eq_one_comm.1 i_two_ge_one).symm).mul_pow, i_two_ge_one, one_pow]
  have iterate_three_eq_compose : ∀ j : ℕ, γ ^ j * γ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute γ γ⁻¹ from (K.right_inverse_in_units_set two_pow_le_ack_three gamma_inv_map.1).trans (K.left_inverse_in_units_set two_pow_le_ack_three gamma_inv_map.1).symm).mul_pow, K.right_inverse_in_units_set two_pow_le_ack_three gamma_inv_map.1, one_pow]
  obtain ⟨l, p_adic_prime_nonzero, l1, scalar_multiple⟩ : ∃ l : ℚ_[q.1.1], l ≠ 0 ∧ ‖l‖ < 1 ∧ ev_injective_second q τ *ᵥ z = l • z := by
    have h0 : (q.1.1 : ℚ_[q.1.1]) ≠ 0 := Nat.cast_ne_zero.2 q.1.2.ne_zero
    exact ⟨_, zpow_ne_zero _ h0, (norm_zpow _ _).trans_lt (zpow_lt_one₀ (norm_pos_iff.2 h0) Padic.norm_p_lt_one (by omega)),
      tau_exists z 2 (by exact_mod_cast delta_eq_difference)⟩
  have h_eigenvalue_action_2 : ∀ j : ℕ, ev_injective_second q (τ ^ j) *ᵥ z = l ^ j • z := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, ← mulVec_mulVec, scalar_multiple, mulVec_smul, ih, smul_smul, pow_succ']
  have commute_ev_injective : Commute (ev_injective_second q τ) s := ad_eigenvalue_determines_matrix delta_x_expansion_sum fun i x a => by
    have : ad D.L _ h *ᵥ s *ᵥ x = (i : ℚ_[q.1.1]) • s *ᵥ x := by rw [mulVec_mulVec, ← matrix_right_inverse.eq, ← mulVec_mulVec, a, mulVec_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, show ev_injective_second q τ *ᵥ x = _ from tau_exists x i a, show ev_injective_second q τ *ᵥ s *ᵥ x = _ from tau_exists _ i this,
      mulVec_smul]
  have span_of_bilinear_pair : ∀ t t' : ℚ_[q.1.1], exp (t • ad D.L _ z) * exp (t' • ad D.L _ z) = exp ((t + t') • ad D.L _ z) := fun t t' => by
    rw [add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl _).smul_left t).smul_right t') (coordinate_cell.smul t) (coordinate_cell.smul t')]
  have span_of_pair : ∀ k : ℕ, ev_injective_second q (γ ^ k) = s ^ k * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) := fun k => by
    rw [map_pow, e1, (algebraic_group_decomposition.to_real_block_matrix.commute_exp matrix_left_inverse).mul_pow]
    congr 1
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, ← span_of_bilinear_pair, one_smul]
  have normalized_projection_continuity : ∀ j k : ℕ, ev_injective_second q (τ ^ j * γ ^ k * τ⁻¹ ^ j) = ev_injective_second q (γ ^ k) * exp ((k * l ^ j - k) • ad D.L _ z) := fun j k => by
    have : ev_injective_second q (τ ^ j) * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) = exp ((k * l ^ j) • ad D.L _ z) * ev_injective_second q (τ ^ j) :=
      unipotent_submonoid_and_eigenvector_separation.aeval_intertwining (by rw [Matrix.mul_smul, (property_downward _ (mem_set_pow_closed (sub sc_inv_lam_pow_le_one) j)).2, h_eigenvalue_action_2, L.ad_smul_linear_bilinear_symplectic_bounds, mul_smul, Matrix.smul_mul (k : ℚ_[q.1.1])])
        (coordinate_cell.smul _) (coordinate_cell.smul _)
    rw [map_mul, map_mul, span_of_pair, ← Matrix.mul_assoc, show ev_injective_second q (τ ^ j) * s ^ k = s ^ k * ev_injective_second q (τ ^ j) from
      map_pow (ev_injective_second q) τ j ▸ (commute_ev_injective.pow_pow j k).eq, Matrix.mul_assoc (s ^ k), this, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, inv_gamma_mul_eq_one,
      map_one, Matrix.mul_one, Matrix.mul_assoc, span_of_bilinear_pair, add_sub_cancel]
  obtain ⟨r, height_zero_real, hr⟩ := heat_kernel_bound coordinate_cell
  obtain ⟨m, hm⟩ := small q.1.1 r
  have bounded_of_succ : ∀ j k : ℕ, unit_norm_condition_p_adic_valuation_galois_2 (q.1.1 ^ m) (τ ^ j * γ ^ k * τ⁻¹ ^ j) := fun j k => by
    have e2 : τ ^ j * γ ^ k * τ⁻¹ ^ j * (τ ^ j * γ⁻¹ ^ k * τ⁻¹ ^ j) = 1 :=
      (map_mul (matrix_conjugate (inv_gamma_mul_eq_one j) (mul_eq_one_comm.1 (inv_gamma_mul_eq_one j))) _ _).symm.trans (by rw [iterate_three_eq_compose, map_one])
    refine integral_matrix_criterion (pow_pos q.1.2.pos m) e2 fun q' => ?_
    have bound_iterated := matrix_eval_iff_entrywise_bound.1 ((modular_set_implies_condition gamma_inv_map q').1.pow k)
    have k_leq_R_bound := matrix_eval_iff_entrywise_bound.1 ((modular_set_implies_condition gamma_inv_map q').2.pow k)
    by_cases a : q' = q
    · subst a
      have t1 : ‖(k * l ^ j - k : ℚ_[q'.1.1])‖ ≤ 1 := (norm_sub_le_max _ _).trans (max_le
        ((norm_mul _ _).trans_le (mul_le_one₀ (nat_le_pow_T _ k) (norm_nonneg _) ((norm_pow _ _).trans_le
          (pow_le_one₀ (norm_nonneg _) l1.le)))) (nat_le_pow_T _ k))
      have g_inverse_lipschitz := congrArg (ev_injective_second q') e2
      rw [map_mul, map_one, normalized_projection_continuity] at g_inverse_lipschitz
      rw [normalized_projection_continuity, ← left_inv_eq_right_inv (b := exp (-(k * l ^ j - k) • ad D.L _ z) * ev_injective_second q' (γ⁻¹ ^ k)) (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ev_injective_second q' _), ← map_mul, mul_eq_one_comm.1 (iterate_three_eq_compose k), map_one, Matrix.one_mul, span_of_bilinear_pair,
          neg_add_cancel, zero_smul, IsNilpotent.exp_zero]) g_inverse_lipschitz]
      exact ⟨fun a b => ((bound_iterated.mul (hr _ t1) one_pos.le height_zero_real).smul _ a b).trans (by rwa [one_mul]),
        fun a b => (((hr _ ((norm_neg _).trans_le t1)).mul k_leq_R_bound height_zero_real one_pos.le).smul _ a b).trans (by rwa [mul_one])⟩
    · have t1 : ev_injective_second q' τ = 1 := h_tau_pow q' a
      have t2 : ev_injective_second q' τ⁻¹ = 1 := by rw [← Matrix.one_mul (ev_injective_second q' _), ← t1, ← map_mul, i_two_ge_one, map_one, t1]
      simp only [map_mul, map_pow (ev_injective_second q') τ, map_pow (ev_injective_second q') τ⁻¹, t1, t2, one_pow, Matrix.one_mul, Matrix.mul_one]
      exact ⟨nat_smul_preserves_entrywise_bound_one bound_iterated _, nat_smul_preserves_entrywise_bound_one k_leq_R_bound _⟩
  obtain ⟨B, adic_cover_finite_subcover⟩ := adic_cover_finite_subcover p e eg (by omega) (q.1.1 ^ m) 3 1
  obtain ⟨i, -, j, -, ne, κ, h_kappa_witness, h_eta_ne_one, choose_property_2, -⟩ := adic_cover_finite_subcover γ 1 ℕ (Finset.range (B + 1)) (fun _ => P) (fun j => τ⁻¹ ^ j)
    ⟨three_pos, dvd_rfl, K.abs_le_one_cases two_pow_le_ack_three⟩ (by simp) (K.special_set_subset_of_target K.zero_set_in_family) fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1,
      by rw [one_p_adic_valuation_galois_2_2]; exact ((red p e eg (by omega)).1 P bs.integral_at_top).1, mem_set_pow_closed h_inverse_units i, fun k => by rw [inv_eq_left_inv (inv_gamma_mul_eq_one i)]; exact bounded_of_succ i k,
      by rw [inv_eq_left_inv (inv_gamma_mul_eq_one i), Matrix.mul_one, inv_gamma_mul_eq_one]; exact element_integrality_from_set two_pow_le_ack_three K.one_in_modular_set⟩
  have f := congrArg (fun x => ‖ev_injective_second q (τ ^ i) *ᵥ x‖) (commuting_ad_eigenvalue_action u (property_downward _ (sub h_eta_ne_one)) (commutator_prop_imp _ (Commute.map choose_property_2 (ev_injective_second q))))
  simp only [inv_eq_left_inv (inv_gamma_mul_eq_one j)] at f
  rw [mulVec_mulVec, ← map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inv_gamma_mul_eq_one, Matrix.one_mul, map_mul, ← mulVec_mulVec,
    matrix_entrywise_norm_bound_p_adic_valuation_galois_2.lift_map_ring_equiv_compat (matrix_eval_iff_entrywise_bound.1 (modular_set_implies_condition h_kappa_witness q).1) (matrix_eval_iff_entrywise_bound.1 (modular_set_implies_condition h_kappa_witness q).2) (by rw [← map_mul, K.left_inverse_in_units_set two_pow_le_ack_three h_kappa_witness.1, map_one]), h_eigenvalue_action_2, h_eigenvalue_action_2, norm_smul,
    norm_smul, norm_pow, norm_pow] at f
  exact ne (pow_right_injective₀ (norm_pos_iff.2 p_adic_prime_nonzero) l1.ne (mul_right_cancel₀ (norm_ne_zero_iff.2 (mt h_main_implication subgroup_finiteness_property_base)) f)).symm

section
variable {p : ℕ} {e : Loc p} {b h : sq_matrix e.s.N e.K}
theorem map_pow_eq_pow_p_adic_valuation_galois_2_2 (σb : b.map e.σ = b) (N : ℕ) : (b ^ N).map e.σ = b ^ N := (map_pow e.σ.mapMatrix b N).trans (congrArg (· ^ N) σb)
theorem map_inv_eq_inv (u : IsUnit b) (σb : b.map e.σ = b) : b⁻¹.map e.σ = b⁻¹ := (map_inv' u e.σ.toRingHom).trans (congrArg _ σb)
theorem galois_action_pow_mul (σb : b.map e.σ = b) (approx_condition_a : h.map e.σ = h) (N : ℕ) : e.iterated_twist b N h = b ^ N * h := by
  induction N with
  | zero => rw [pow_zero, Matrix.one_mul]; rfl
  | succ N ih => rw [Loc.iterated_twist, ih, Matrix.map_mul, map_pow_eq_pow_p_adic_valuation_galois_2_2 σb, approx_condition_a, pow_succ', Matrix.mul_assoc]
theorem Loc.equivalence_mod_G.left {h'} (x : e.equivalence_mod_G h h') (g) : e.equivalence_mod_G (g * h) (g * h') := let ⟨k, a, b⟩ := x
  ⟨k, a, by rw [b, Matrix.mul_assoc]⟩
theorem exists_galois_power [hp : Fact p.Prime] (h : sq_matrix e.s.N e.K) : ∃ N, e.spectral_gap_data N h := by
  obtain ⟨N, hN⟩ := bounded_by_power_of_p (p := p) e.v.ν (e.C h)
  refine ⟨N, fun i j => (e.valuation_power_set_bound _).2 (show e.v.ν ((p : ℂ) ^ N * e.C h i j) ≤ 1 from ?_)⟩
  rw [map_mul, map_pow, e.v.hp.2, inv_pow]
  exact inv_mul_le_one_of_le₀ (hN i j) (by positivity)
end
theorem phi_galois_inverse {n : ℕ} {R : Type} [CommRing R] {g x : sq_matrix n R} (u : IsUnit g) (h : Commute g x) : Commute g⁻¹ x := by
  obtain ⟨g, rfl⟩ := u
  rw [← Matrix.coe_units_inv]
  exact h.units_inv_left

theorem main_result_78 (para : inductive_sequence_property) (height_bound_from_derivations_weight_support_and_adic_conditions : main_existence_conjecture_p_adic_valuation_galois_2) (grp : ring_structure_axiom) (red : self_referential_property) (coherence_axiom_holds : coherence_axiom) (property_one_from_group_and_function : equivariant_polynomial_functor_property) (rat : cross_domain_galois_bound) (adic_cover_finite_subcover : telescoping_average_bound) : good_element_property :=
    fun D C g ite_choice => by
  obtain ⟨c0, -, para⟩ := para g.toapprox_condition_A
  obtain ⟨c1, -, grp⟩ := grp D C g ite_choice
  obtain ⟨c2, -, red⟩ := red D C g ite_choice
  obtain ⟨abs_le_one_cases, -, coherence_axiom_holds⟩ := coherence_axiom_holds D C g ite_choice
  obtain ⟨main_result_step_three, -, property_one_from_group_and_function⟩ := property_one_from_group_and_function D C g ite_choice
  obtain ⟨linear_bound_coefficient, -, rat⟩ := rat D C g ite_choice
  obtain ⟨main_result_final, -, adic_cover_finite_subcover⟩ := adic_cover_finite_subcover D C g ite_choice
  obtain ⟨main_classification_result, -, height_bound_from_derivations_weight_support_and_adic_conditions⟩ := height_bound_from_derivations_weight_support_and_adic_conditions D C g ite_choice
  refine ⟨c0 + c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + main_result_final + main_classification_result + 3, by omega, fun p _ e eg hc P b γ bs => ?_⟩
  obtain ⟨gp, sub, bounded_of_succ, -⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨-, r2, -⟩ := red p e eg (by omega)
  obtain ⟨n1, shift_two⟩ := coherence_axiom_holds p e eg (by omega)
  obtain ⟨Y, height_bound_from_derivations_weight_support_and_adic_conditions⟩ := height_bound_from_derivations_weight_support_and_adic_conditions p e eg (by omega)
  replace rat := (rat p e eg (by omega) P b γ bs).2.1
  replace property_one_from_group_and_function := property_one_from_group_and_function p e eg (by omega) 1
  rw [pow_one, pow_one] at property_one_from_group_and_function
  obtain ⟨-, ⟨h₀, -, -, -, m0⟩, σb, gamma_inv_map, matrix_conjugate, wn⟩ := bs
  have two_pow_le_ack_three : 3 < p := by omega
  have σ := e.hH.1
  have hγ := approximation_subgroup_membership_from_level3 (e := e) gamma_inv_map
  have witt_trunc_lift : ∀ {P Q : triplet_structure e}, approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 Q P := fun a => (n1 _ _ a).1
  have tr : ∀ {P Q T : triplet_structure e}, approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 Q T → approx_pair_polynomial_approximation_bounds_2 P T := fun a b => (n1 _ _ a).2.1 _ (.inl b)
  have hk : ∀ {P Q : triplet_structure e} {η}, η ∈ e.good_p_adic_elements → approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 (P.mul_preservation η) (Q.mul_preservation η) := fun m a => (n1 _ _ a).2.2.1 _ m
  have fr : ∀ {P Q : triplet_structure e} g, approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 (P.apply_group_element_at_index g) (Q.apply_group_element_at_index g) := fun g a => (n1 _ _ a).2.2.2.1 g
  suffices ∀ η j, good_tuple_structure_polynomial_representation_and_determinant_solvers P η j → η * γ = γ * η → ∀ x, x = b ∨ x = j → separable_element x from
    ⟨this 1 1 ⟨gi.1, one_mem _, by rw [one_p_adic_valuation_galois_2_2, one_p_adic_valuation_galois_2_3]; exact (shift_two _ _ _ m0).1⟩ (by simp) b (.inl rfl),
      fun η j pp => this η j pp.1 pp.2.1 j (.inr rfl)⟩
  intro η j s k x hx
  obtain ⟨E_ring_hom_W_to_O, w_2, symplectic_block_from_XZ, -⟩ := (rat η j s).2 k
  have cast_to_complex : ∀ g, Commute g b → Commute g j → Commute g x := fun g a a' => hx.elim (· ▸ a) (· ▸ a')
  have pair_set_bounded_dependence_structure := cast_to_complex b (.refl b) symplectic_block_from_XZ.symm
  by_contra subgroup_finiteness_property_base
  obtain ⟨h, hh⟩ := para p e.toLoc (congrArg local_data_structure_weight_decomposition_proximity.toapprox_condition_A eg) (by omega) x b j (hx.elim (· ▸ (element_in_G_and_condition wn).1) (· ▸ s.2.1))
    (hx.elim (· ▸ σb) (· ▸ w_2)) σb w_2 pair_set_bounded_dependence_structure (cast_to_complex j symplectic_block_from_XZ (.refl j)) (element_in_G_and_condition wn).2 E_ring_hom_W_to_O subgroup_finiteness_property_base
  choose N hN using fun i => exists_galois_power (h₀⁻¹ * h i)
  choose Q y using fun i => height_bound_from_derivations_weight_support_and_adic_conditions.ex (N i) P h₀ b (h i) m0 (hh i).2.1 (hN i)
  choose h' map_int_poly_to_rat s1 using fun i => height_bound_from_derivations_weight_support_and_adic_conditions.mk' _ _ _ _ _ _ m0 (y i)
  choose Q' int_to_rat_coe using fun i => (map_int_poly_to_rat i).2.elim fun _ a => a.elim fun _ a => (property_one_from_group_and_function (Q i)).1 _ _ _ a.1
  have fx : ∀ i, approx_pair_polynomial_approximation_bounds_2 (Q' i) ((Q i).mul_preservation γ) := fun i => height_bound_from_derivations_weight_support_and_adic_conditions.uniq _ _ _ _ _ _ _ (height_bound_from_derivations_weight_support_and_adic_conditions.matrix_conjugate _ _ _ _ _ _ (y i) matrix_conjugate (int_to_rat_coe i))
    (height_bound_from_derivations_weight_support_and_adic_conditions.hk _ _ _ _ γ hγ (y i)) (hk hγ (shift_two _ _ _ m0).1) ⟨1, one_mem _, by rw [(hh i).1, Matrix.mul_one]⟩
  have st : ∀ i, approx_pair_polynomial_approximation_bounds_2 ((Q i).mul_preservation η) ((Q i).apply_group_element_at_index j) := fun i => height_bound_from_derivations_weight_support_and_adic_conditions.uniq _ _ _ _ _ _ _ (height_bound_from_derivations_weight_support_and_adic_conditions.hk _ _ _ _ η s.1 (y i))
    (height_bound_from_derivations_weight_support_and_adic_conditions.fr _ _ _ _ j s.2.1 (y i)) s.2.2 (hh i).2.2.1
  have frobenius_lift_degree_bound_result : ∀ i, normalized_ratio_power (Q i) γ := fun i => by
    obtain ⟨_, _, _, _, -, -, -, y', u, u', E, m, l, q⟩ := int_to_rat_coe i
    exact ⟨gamma_inv_map.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 ((r2 _ _).2 (fx i).1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  obtain ⟨M, hM⟩ := (bounded_of_succ η (sub s.1)).1
  obtain ⟨i, -, i', -, ne, κ, -, h_kappa_witness, witness_b, h_gamma_le_mul, nu_bound_le⟩ := adic_cover_finite_subcover p e eg (by omega) 3 M γ η ℕ (Finset.range ((3 * M * p) ^ main_result_final + 1)) Q
    (fun _ => 1) ⟨three_pos, dvd_rfl, K.abs_le_one_cases two_pow_le_ack_three⟩ (by simp) (sub s.1) fun i _ => ⟨frobenius_lift_degree_bound_result i, ((r2 _ _).2 ((st i).1.param_matrix (Q i).E)).1,
      sub gi.1, by rw [inv_one, Matrix.one_mul, Matrix.mul_one]; exact element_integrality_from_set two_pow_le_ack_three gamma_inv_map,
      by rwa [inv_one, Matrix.one_mul, Matrix.mul_one]⟩
  generalize 1 * κ * (1 : sq_matrix D.n (contraction_like_map p))⁻¹ = κ at h_kappa_witness witness_b h_gamma_le_mul nu_bound_le
  have ex : ∀ a ∈ e.good_p_adic_elements, approximable_by_witness ((Q i).mul_preservation a) (Q i') → ∃! g, g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ ∧ approx_pair_polynomial_approximation_bounds_2 ((Q i).mul_preservation a) ((Q i').apply_group_element_at_index g) := fun a m r =>
    let ⟨_, m', _⟩ := (shift_two _ _ _ (map_int_poly_to_rat i)).2.2.1 a m
    ((shift_two _ _ _ m').2.2.2.2.1 _ _ _ (map_int_poly_to_rat i')).2 r
  obtain ⟨g, ⟨g1, g2⟩, eta2_over_eta3_cubed⟩ := ex κ h_kappa_witness nu_bound_le
  obtain ⟨h3, ad_J_is_idempotent_cubed, cancellation_mod_three⟩ := (shift_two _ _ _ (map_int_poly_to_rat i)).2.2.1 κ h_kappa_witness
  obtain ⟨e1, existence_bound_nat_param⟩ := ((shift_two _ _ _ ad_J_is_idempotent_cubed).2.2.2.2.1 _ _ _ ((shift_two _ _ _ (map_int_poly_to_rat i')).2.2.2.1 g g1)).1 g2
  have G_set_map_sigma_closed : g.map e.σ = g := by
    have a := (((property_one_from_group_and_function _).2 _ (((property_one_from_group_and_function _).2 _ (int_to_rat_coe i)).2.1 κ h_kappa_witness)).1 _ _ (((property_one_from_group_and_function _).2 _ (int_to_rat_coe i')).2.2.1 g)).2.2 g2
    have a' := hk (gi.2 _ hγ).2.1 (tr (tr (witt_trunc_lift (hk h_kappa_witness (fx i))) a) (fr _ (fx i')))
    rw [mul_p_adic_valuation_galois_2_5, mul_p_adic_valuation_galois_2_5, ← Matrix.mul_assoc, ← witness_b, Matrix.mul_assoc, K.right_inverse_in_units_set two_pow_le_ack_three gamma_inv_map.1, Matrix.mul_one,
      show (((Q i').mul_preservation γ).apply_group_element_at_index _).mul_preservation γ⁻¹ = (((Q i').mul_preservation γ).mul_preservation γ⁻¹).apply_group_element_at_index _ from rfl, mul_p_adic_valuation_galois_2_5, K.right_inverse_in_units_set two_pow_le_ack_three gamma_inv_map.1, one_p_adic_valuation_galois_2_2] at a'
    exact eta2_over_eta3_cubed _ ⟨map_preserves_group_membership two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) g1, a'⟩
  have gj : Commute g j := by
    have a := tr (hk s.1 g2) (fr g (st i'))
    have a' := tr (hk h_kappa_witness (st i)) (fr j g2)
    rw [mul_p_adic_valuation_galois_2_5, mul_p_adic_valuation_galois_2_6] at a a'
    rw [← h_gamma_le_mul] at a'
    exact (ex _ ((gi.2 _ h_kappa_witness).2.2 _ s.1) (a.1.param_matrix (Q i').E)).unique ⟨mul_mem g1 s.2.1, a⟩ ⟨mul_mem s.2.1 g1, a'⟩
  have H_satisfies_conditions := cast_to_complex g (((congrArg (· * g) e1).trans (by rw [G_set_map_sigma_closed, Matrix.mul_assoc, (inverse_in_group σ g1).2.2, Matrix.mul_one])).symm) gj
  have bN := fun N => pow_mem (element_in_G_and_condition wn).1 N
  have iterated_ack_right_bound := ((((s1 i).trans cancellation_mod_three).trans existence_bound_nat_param).trans ((s1 i').symm.left g)).left (b ^ N i)⁻¹
  rw [galois_action_pow_mul σb (hh i).1, galois_action_pow_mul σb (hh i').1, ← Matrix.mul_assoc, (inverse_in_group σ (bN _)).2.2, Matrix.one_mul, ← Matrix.mul_assoc g,
    ← Matrix.mul_assoc] at iterated_ack_right_bound
  have t1 := mul_mem (inverse_in_group σ (bN (N i))).1 (mul_mem g1 (bN (N i')))
  have t2 : ((b ^ N i)⁻¹ * (g * b ^ N i')).map e.σ = (b ^ N i)⁻¹ * (g * b ^ N i') := by
    rw [Matrix.map_mul, Matrix.map_mul, G_set_map_sigma_closed, map_pow_eq_pow_p_adic_valuation_galois_2_2 σb, map_inv_eq_inv (g_set_elements_are_units σ (bN _)) (map_pow_eq_pow_p_adic_valuation_galois_2_2 σb _)]
  have sum_bounded_by_next_growth := (phi_galois_inverse (g_set_elements_are_units σ (bN (N i))) (pair_set_bounded_dependence_structure.pow_left _)).mul_left (H_satisfies_conditions.mul_left (pair_set_bounded_dependence_structure.pow_left (N i')))
  rcases ne.lt_or_gt with lt | lt
  · exact (hh i).2.2.2 i' lt _ t1 t2 sum_bounded_by_next_growth iterated_ack_right_bound
  · have := (iterated_ack_right_bound.left ((b ^ N i)⁻¹ * (g * b ^ N i'))⁻¹).symm
    rw [← Matrix.mul_assoc, (inverse_in_group σ t1).2.2, Matrix.one_mul] at this
    exact (hh i').2.2.2 i lt _ (inverse_in_group σ t1).1 (map_inv_eq_inv (g_set_elements_are_units σ t1) t2) (phi_galois_inverse (g_set_elements_are_units σ t1) sum_bounded_by_next_growth) this

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2

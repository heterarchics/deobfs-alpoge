import Proofs.cayley_diagonalization_lie

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Finset
open NormedSpace (exp)
variable {n : ℕ} {L : structure_alt_jac n} {y y' z Y Y' b v : Fin n → ℝ} {m μ : ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

variable (L) in
def lattice_reindexing_linear_maps (y : Fin n → ℝ) (e : ι → Fin n → ℝ) (τ : ι → ℝ) : Fin n → ℝ := ∑ i, τ i • construct_H_from_e L y (e i)
variable (L) in
def y0_in_domain_X (y : Fin n → ℝ) (e : ι → Fin n → ℝ) : Fin n → ℝ := y - ∑ j, (e j + left_mult_conjugation L y *ᵥ e j)
theorem sl2_triple_structure_simultaneous_diagonalization_lie.main_result_step_two (o : sl2_triple_structure_simultaneous_diagonalization_lie L y e) (i : ι) : ad L ℝ (construct_H_from_e L y (e i)) *ᵥ e i = e i := by
  rw [construct_H_from_e, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, o.sl2]; module
theorem sl2_triple_structure_simultaneous_diagonalization_lie.embed_inr_to_complex (o : sl2_triple_structure_simultaneous_diagonalization_lie L y e) {i j : ι} (d : i ≠ j) : ad L ℝ (construct_H_from_e L y (e i)) *ᵥ e j = 0 := by
  rw [construct_H_from_e, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, (o.mapped_G_satisfies_condition i j).1, ad_antisymmetric_simultaneous_diagonalization_lie _ (e j),
    (o.mapped_G_satisfies_condition j i).2 d.symm]
  simp
theorem sl2_triple_structure_simultaneous_diagonalization_lie.weighted_ad_eigenvalue (o : sl2_triple_structure_simultaneous_diagonalization_lie L y e) (τ : ι → ℝ) (j : ι) : ad L ℝ (lattice_reindexing_linear_maps L y e τ) *ᵥ e j = τ j • e j := by
  rw [lattice_reindexing_linear_maps, ad_finset_sum, sum_mulVec, sum_eq_single j (fun i _ d => by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, o.embed_inr_to_complex d, smul_zero]) (by simp), ad_smul_linear_bilinear_symplectic_bounds,
    smul_mulVec, o.main_result_step_two]
variable (h : y ∈ special_mu_set L)
include h
theorem weighted_sum_satisfies_condition_simultaneous_diagonalization_lie (τ : ι → ℝ) : eigenvector_equation L y (lattice_reindexing_linear_maps L y e τ) := by
  rw [eigenvector_equation, lattice_reindexing_linear_maps, mulVec_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [mulVec_smul, construct_H_satisfies_anti_commutation h, smul_neg]
theorem projection_fixes_residual : left_mult_conjugation L y *ᵥ y0_in_domain_X L y e = y0_in_domain_X L y e := by
  simp only [y0_in_domain_X, mulVec_sub, left_inverse_on_vector, mulVec_sum, mulVec_add, trace_norm_weight h, add_comm]
namespace sl2_triple_structure_simultaneous_diagonalization_lie
variable (o : sl2_triple_structure_simultaneous_diagonalization_lie L y e) (τ : ι → ℝ)
include o
theorem unit_factor_of_two (j : ι) : ad L ℝ (lattice_reindexing_linear_maps L y e τ) *ᵥ left_mult_conjugation L y *ᵥ e j = -τ j • left_mult_conjugation L y *ᵥ e j := (weighted_sum_satisfies_condition_simultaneous_diagonalization_lie h τ).span_covers_top h (o.weighted_ad_eigenvalue τ j)
theorem l_fixes_phi_v_u (i : ι) : ad L ℝ (y0_in_domain_X L y e) *ᵥ left_mult_conjugation L y *ᵥ e i = 0 := by
  rw [← projection_fixes_residual h, ← (left_mult_matrix_is_invertible h.1).commutator_x, show ad L ℝ (y0_in_domain_X L y e) *ᵥ e i = 0 from o.def_complement_element i, mulVec_zero]
theorem h_nonzero : ad L ℝ (lattice_reindexing_linear_maps L y e τ) *ᵥ y0_in_domain_X L y e = (0 : ℝ) • y0_in_domain_X L y e := by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, lattice_reindexing_linear_maps, mulVec_sum, sum_eq_zero, neg_zero, zero_smul]
  intro i _
  rw [construct_H_from_e, mulVec_smul, mulVec_smul, twisted_discriminant, o.l_fixes_phi_v_u h, show ad L ℝ (y0_in_domain_X L y e) *ᵥ e i = 0 from o.def_complement_element i, ad_zero_simultaneous_diagonalization_lie]
  simp
theorem h_lift_zmod (τ' : ι → ℝ) : ad L ℝ (lattice_reindexing_linear_maps L y e τ) *ᵥ lattice_reindexing_linear_maps L y e τ' = 0 := by
  nth_rw 2 [lattice_reindexing_linear_maps]
  rw [mulVec_sum]
  exact sum_eq_zero fun i _ => by rw [construct_H_from_e, mulVec_smul, mulVec_smul, ad_mul_eigenvalue_sum (o.weighted_ad_eigenvalue τ i) (o.unit_factor_of_two h τ i)]; simp
theorem primrec_fst_of_tuple (c : idempotent_projection_properties (neg_j_times_tau L y) (ad L ℝ (lattice_reindexing_linear_maps L y e τ))) (f : ℝ → ℝ) :
    c.F f *ᵥ y = f 0 • y0_in_domain_X L y e + ∑ i, (f (τ i) • e i + f (-τ i) • left_mult_conjugation L y *ᵥ e i) := by
  rw [← c.primrec_fst_of_tuple (o.h_nonzero h τ), y0_in_domain_X, mulVec_sub, mulVec_sum]
  simp only [mulVec_add, c.primrec_fst_of_tuple (o.weighted_ad_eigenvalue τ _), c.primrec_fst_of_tuple (o.unit_factor_of_two h τ _), sub_add_cancel]
theorem le (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (lattice_reindexing_linear_maps L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : m ≤ μ :=
  (weighted_sum_satisfies_condition_simultaneous_diagonalization_lie h τ).le h z (Set.mem_of_eq_of_mem (sub_add_cancel y _).symm (add_mem
    (Submodule.subset_span ⟨0, neg_nonpos.2 z, o.h_nonzero h τ⟩) (sum_mem fun i _ => add_mem
      (Submodule.subset_span ⟨_, (abs_le.1 (t i)).1, o.weighted_ad_eigenvalue τ i⟩)
      (Submodule.subset_span ⟨_, neg_le_neg (abs_le.1 (t i)).2, o.unit_factor_of_two h τ i⟩)))) k d
theorem upper_tail_sup (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (lattice_reindexing_linear_maps L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : -m ≤ μ :=
  o.le h τ z t ((weighted_sum_satisfies_condition_simultaneous_diagonalization_lie h τ).span_covers_top h k) fun q => d (by rw [← trace_norm_weight h v, q, mulVec_zero])
theorem nil' (t : ∀ i, |τ i| ≤ 1) (k : ad L ℝ (lattice_reindexing_linear_maps L y e τ) *ᵥ v = (1 : ℝ) • v) : ad L ℝ v ^ 3 = 0 := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) ((weighted_sum_satisfies_condition_simultaneous_diagonalization_lie (e := e) h τ).sym h)
  refine c.ext' fun a _ u q => by_contra fun d => ?_
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at d
  linarith [o.le h τ zero_le_one t (ad_mul_eigenvalue_sum k (ad_mul_eigenvalue_sum k (ad_mul_eigenvalue_sum k q))) d,
    o.upper_tail_sup h τ zero_le_one t q fun w => d (by simp only [w, mulVec_zero])]
theorem multiplicative_map_preserves_nilpotent (s t : Finset ι) (d : Disjoint s t) : ad L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, left_mult_conjugation L y *ᵥ e i) ^ 3 = 0 := by
  classical
  refine o.nil' h (fun i => if i ∈ s then 1 else -1) (fun i => by split_ifs <;> simp) ?_
  rw [mulVec_add, mulVec_sum, mulVec_sum, one_smul]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i a => by rw [o.weighted_ad_eigenvalue, if_pos a, one_smul])
    (sum_congr rfl fun i a => by rw [o.unit_factor_of_two h, if_neg (disjoint_right.1 d a), neg_neg, one_smul])
theorem one_minus_ad_positive_definite (t : ∀ i, |τ i| < 1) : (neg_j_times_tau L y * (1 - ad L ℝ (lattice_reindexing_linear_maps L y e τ))).PosDef := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) ((weighted_sum_satisfies_condition_simultaneous_diagonalization_lie (e := e) h τ).sym h)
  have := c.pos (1 - id) fun a q => by
    obtain ⟨v, d, k⟩ := c.span_covers_top a q
    exact sub_pos.2 ((o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d).trans_lt ((pi_norm_lt_iff one_pos).2 t))
  rwa [map_sub, map_one, c.id] at this
end sl2_triple_structure_simultaneous_diagonalization_lie
omit h in
theorem ex_eq_ad_exp {Q : Matrix (Fin n) (Fin n) ℝ} (c : idempotent_projection_properties Q (ad L ℝ Y)) :
    exp (ad L ℝ Y) = c.F Real.exp ∧ exp (-ad L ℝ Y) = c.F (Real.exp ∘ Neg.neg) :=
  ⟨(congrArg exp c.id.symm).trans (c.exp id), (congrArg exp (by rw [map_neg, c.id])).trans (c.exp (-id))⟩
omit h in
theorem exp_neg_exp_identity (A : Matrix (Fin n) (Fin n) ℝ) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem sl2_triple_structure_simultaneous_diagonalization_lie.mem_open_map_mul (o : sl2_triple_structure_simultaneous_diagonalization_lie L y e) (τ l : ι → ℝ) (t : ∀ i, (1 - τ i) * Real.exp (l i) = 1 + τ i) :
    (1 - ad L ℝ (lattice_reindexing_linear_maps L y e τ)) *ᵥ exp (ad L ℝ (lattice_reindexing_linear_maps L y e l)) *ᵥ y = (1 + ad L ℝ (lattice_reindexing_linear_maps L y e τ)) *ᵥ y := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) ((weighted_sum_satisfies_condition_simultaneous_diagonalization_lie (e := e) h l).sym h)
  have := o.primrec_fst_of_tuple h l c 1
  rw [map_one, one_mulVec] at this
  rw [(ex_eq_ad_exp c).1, o.primrec_fst_of_tuple h, congrArg (1 + ad L ℝ (lattice_reindexing_linear_maps L y e τ)).mulVec this]
  simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sum, mulVec_smul, o.weighted_ad_eigenvalue, o.unit_factor_of_two h, o.h_nonzero h, Real.exp_zero,
    Pi.one_apply, one_smul, zero_smul, add_zero, sub_zero]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  have k : (1 + τ i) * Real.exp (-l i) = 1 - τ i := by rw [← t, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination (norm := module) t i • e i + k • left_mult_conjugation L y *ᵥ e i
theorem eigenvector_equation.ex (p : eigenvector_equation L y Y) : parabolic_automorphism_structure L (exp (ad L ℝ Y)) ∧ exp (ad L ℝ Y) * left_mult_conjugation L y = left_mult_conjugation L y * exp (-ad L ℝ Y) ∧
    (neg_j_times_tau L y * exp (-ad L ℝ Y)).PosDef ∧ ∀ b, ad L ℝ Y *ᵥ b = 0 → exp (ad L ℝ Y) *ᵥ b = b := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (p.sym h)
  rw [(ex_eq_ad_exp c).1, (ex_eq_ad_exp c).2]
  refine ⟨c.lift_equiv (f := (AddMonoidHom.mulLeft (c.F Real.exp)).comp (ad_linear_map_simultaneous_diagonalization_lie L ℝ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight (c.F Real.exp)).comp (ad_linear_map_simultaneous_diagonalization_lie L ℝ ∘ₗ mulVecLin (c.F Real.exp)).toAddMonoidHom) fun a _ u k => ?_,
    c.iterated_power_tower_bounded_height_finiteness c (fun _ _ _ k => p.span_covers_top h k) _, c.pos _ fun _ _ => Real.exp_pos _, fun b k => by
      rw [c.primrec_fst_of_tuple (k.trans (zero_smul ℝ b).symm), Real.exp_zero, one_smul]⟩
  change _ * ad L ℝ u = ad L ℝ (_ *ᵥ u) * _
  rw [c.iterated_power_tower_bounded_height_finiteness c (φ := (a + ·)) fun _ _ _ k' => ad_mul_eigenvalue_sum k k', c.primrec_fst_of_tuple k, ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc, ← mul_smul_comm, ← map_smul]
  exact congrArg _ (c.ext _ _ fun x _ => Real.exp_add a x)
theorem eigenvector_equation.exp_ad_maps_into_orbit (p : eigenvector_equation L y Y) : exp (ad L ℝ Y) *ᵥ y ∈ special_mu_set L := (p.ex h).1.special_mu_set (exp_neg_exp_identity _) h
theorem eval_shift_hom (h' : y' ∈ special_mu_set L) : ∃ Y, eigenvector_equation L y Y ∧ ∃ z ∈ special_mu_set L, left_mult_conjugation L z = left_mult_conjugation L y ∧ y' = exp (ad L ℝ Y) *ᵥ z := by
  have q : (neg_j_times_tau L y * (left_mult_conjugation L y' * left_mult_conjugation L y)).PosDef := by
    have := (posDef_simultaneous_diagonalization_lie h').conjTranspose_mul_mul_same (B := left_mult_conjugation L y) (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (left_mult_involution h.1)))
    change ((left_mult_conjugation L y)ᵀ * _ * _).PosDef at this
    convert this using 1
    simp only [neg_j_times_tau]
    linear_combination (norm := noncomm_ring) commutes_simultaneous_diagonalization_lie h * left_mult_conjugation L y' * left_mult_conjugation L y
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (T := left_mult_conjugation L y' * left_mult_conjugation L y) (by
    have : (neg_j_times_tau L y * _)ᵀ = _ := q.1
    rwa [transpose_mul, show (neg_j_times_tau L y)ᵀ = _ from (posDef_simultaneous_diagonalization_lie h).1] at this)
  have embed_to_r_vector : ∀ a ∈ c.s, 0 < a := fun a m => let ⟨_, d, k⟩ := c.span_covers_top a m; eigenvalue_positive_posdef (posDef_simultaneous_diagonalization_lie h) q k d
  let f : ℝ → ℝ := fun x => Real.log x / 2
  obtain ⟨Y, hY⟩ := derivation_is_inner_simultaneous_diagonalization_lie h (δ := c.F f) (c.lift_equiv (f := (ad_linear_map_simultaneous_diagonalization_lie L ℝ ∘ₗ mulVecLin (c.F f)).toAddMonoidHom)
    (g := ((LinearMap.mulLeft ℝ (c.F f) - LinearMap.mulRight ℝ (c.F f)) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℝ).toAddMonoidHom) fun a m u k => by
      change ad L ℝ (_ *ᵥ u) = _ * ad L ℝ u - ad L ℝ u * _
      rw [c.iterated_power_tower_bounded_height_finiteness c (φ := (a * ·)) fun _ _ _ k' => by
          rw [((left_mult_matrix_is_invertible h'.1).mul (left_mult_matrix_is_invertible h.1)).commutator_x, k, k', ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_smul],
        c.primrec_fst_of_tuple k, ad_smul_linear_bilinear_symplectic_bounds, ← mul_sub, ← map_sub, c.ext _ (f a • 1) fun x w => by
          simp [f, Real.log_mul (embed_to_r_vector a m).ne' (embed_to_r_vector x w).ne', add_div], map_smul, map_one, mul_smul_comm, mul_one])
  have p : eigenvector_equation L y Y := ad_L_injective_char_zero h (by
    have := c.iterated_power_tower_bounded_height_finiteness c (M := left_mult_conjugation L y) (φ := Inv.inv) (fun a m u k => by
      rw [← mulVec_mulVec, trace_norm_weight h, eq_inv_smul_iff₀ (embed_to_r_vector a m).ne', ← mulVec_smul, ← k, ← mulVec_mulVec, trace_norm_weight h']) f
    rw [c.ext (f ∘ Inv.inv) (-f) fun x _ => by simp [f, neg_div], map_neg, hY] at this
    rw [(left_mult_matrix_is_invertible h.1).ad_linear_expansion (left_mult_involution h.1), ad_negation_simultaneous_diagonalization_lie, mul_assoc, this, ← mul_assoc, left_mult_involution h.1, one_mul])
  have g : exp (ad L ℝ Y) * exp (ad L ℝ Y) = left_mult_conjugation L y' * left_mult_conjugation L y := by
    rw [← hY, c.exp, ← map_mul]
    exact (c.ext _ id fun x w => (Real.exp_add _ _).symm.trans (by rw [add_halves]; exact Real.exp_log (embed_to_r_vector x w))).trans c.id
  have i := exp_neg_exp_identity (ad L ℝ Y)
  have i' := mul_eq_one_comm.1 i
  refine ⟨Y, p, _, ((p.ex h).1.action_preserves_membership i).special_mu_set i' h', ?_, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [((p.ex h).1.action_preserves_membership i).left_mult_conjugation i']
  linear_combination (norm := noncomm_ring) i' * exp (ad L ℝ Y) * left_mult_conjugation L y * exp (ad L ℝ Y) + (p.ex h).2.1 * exp (ad L ℝ Y) +
    left_mult_conjugation L y * i' - exp (-ad L ℝ Y) * g * left_mult_conjugation L y * exp (ad L ℝ Y) - exp (-ad L ℝ Y) * left_mult_conjugation L y' * left_mult_involution h.1 * exp (ad L ℝ Y)
theorem eigenvector_equation.e_is_idempotent (p : eigenvector_equation L y Y) (t : left_mult_conjugation L z = left_mult_conjugation L y) : left_mult_conjugation L y * left_mult_conjugation L (exp (ad L ℝ Y) *ᵥ z) = exp (-ad L ℝ Y) * exp (-ad L ℝ Y) := by
  rw [(p.ex h).1.left_mult_conjugation (exp_neg_exp_identity _), t, (p.ex h).2.1, ← mul_assoc, ← mul_assoc, left_mult_involution h.1, one_mul]
theorem exp_ad_eq_implies_eq (p : eigenvector_equation L y Y) (p' : eigenvector_equation L y Y') (t : left_mult_conjugation L z = left_mult_conjugation L y) (k : exp (ad L ℝ Y) *ᵥ y = exp (ad L ℝ Y') *ᵥ z) :
    z = y := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (p.sym h)
  have s := (p.e_is_idempotent h rfl).symm.trans (k ▸ p'.e_is_idempotent h t)
  have : exp (-ad L ℝ Y) = exp (-ad L ℝ Y') := c.ext' fun a _ u w => by_contra fun d => by
    have w' := c.primrec_fst_of_tuple w (Real.exp ∘ Neg.neg)
    rw [← (ex_eq_ad_exp c).2] at w'
    refine (eigenvalue_positive_posdef (posDef_simultaneous_diagonalization_lie h) (p'.ex h).2.2.1 (a := -Real.exp (-a)) ?_ (sub_ne_zero.2 d)).not_gt (neg_neg_of_pos (Real.exp_pos _))
    rw [mulVec_sub, mulVec_mulVec u (exp (-ad L ℝ Y')) (exp (-ad L ℝ Y')), ← s, ← mulVec_mulVec, w', mulVec_smul, mulVec_smul, w']
    simp only [Function.comp]
    module
  rw [← one_mulVec z, ← mul_eq_one_comm.1 (exp_neg_exp_identity (ad L ℝ Y')), ← mulVec_mulVec, ← k, ← this, mulVec_mulVec,
    mul_eq_one_comm.1 (exp_neg_exp_identity _), one_mulVec]

end almost_complex_lattice_automorphic.L

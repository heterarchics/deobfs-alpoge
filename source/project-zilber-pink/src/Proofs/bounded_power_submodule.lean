import Proofs.ad_invariant_submodule_analysis
import Proofs.semisimple_eigenspace

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
open Matrix Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular
variable {n l : ℕ} {L : structure_alt_jac n}

section
variable {K : Type} [NormedField K] {b : sq_matrix n K} {w : vec_2 n K}
def germ_valuation_axioms (a : sq_matrix n K) : Submodule K (vec_2 n K) where
  carrier := {v | ∃ R : ℝ, ∀ m : ℕ, ‖a ^ m *ᵥ v‖ ≤ R}
  add_mem' := fun ⟨R, a⟩ ⟨R', b⟩ => ⟨R + R', fun m => by rw [mulVec_add]; exact norm_add_le_of_le (a m) (b m)⟩
  zero_mem' := ⟨0, fun m => by rw [mulVec_zero, norm_zero]⟩
  smul_mem' := fun c _ ⟨R, a⟩ => ⟨‖c‖ * R, fun m => by
    rw [mulVec_smul, norm_smul]; exact mul_le_mul_of_nonneg_left (a m) (norm_nonneg c)⟩
theorem trace_zero_norm_bound [IsUltrametricDist K] {k : ℕ} (h : (b - 1) ^ k *ᵥ w = 0) : w ∈ germ_valuation_axioms b := by
  induction k generalizing w with
  | zero => rw [pow_zero, one_mulVec] at h; exact h ▸ zero_mem _
  | succ k ih =>
    obtain ⟨R, a⟩ := ih (w := (b - 1) *ᵥ w) (by rwa [mulVec_mulVec, ← pow_succ])
    refine ⟨max ‖w‖ R, fun m => ?_⟩
    induction m with
    | zero => rw [pow_zero, one_mulVec]; exact le_max_left _ _
    | succ m ih =>
      rw [show b ^ (m + 1) *ᵥ w = b ^ m *ᵥ w + b ^ m *ᵥ (b - 1) *ᵥ w by
        rw [mulVec_mulVec, mul_sub, mul_one, sub_mulVec, add_sub_cancel, pow_succ]]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ((a m).trans (le_max_right _ _)))
theorem bounded_power_scalar_mul (h : w ∈ germ_valuation_axioms b) {c : K} (d : ‖c‖ = 1) (e : ℕ) : w ∈ germ_valuation_axioms (c • b ^ e) := h.imp fun R a m => by
  rw [smul_pow, smul_mulVec, norm_smul, norm_pow, d, one_pow, one_mul, ← pow_mul]; exact a _
theorem eigenvalue_norm_le_one {μ : K} (h : w ∈ germ_valuation_axioms b) (z : w ≠ 0) (e : b *ᵥ w = μ • w) : ‖μ‖ ≤ 1 := by_contra fun c => by
  obtain ⟨R, a⟩ := h
  obtain ⟨m, d⟩ := pow_unbounded_of_one_lt (R / ‖w‖) (not_le.1 c)
  have k : ∀ m, b ^ m *ᵥ w = μ ^ m • w := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  have := a m
  rw [k, norm_smul, norm_pow] at this
  exact ((div_lt_iff₀ (norm_pos_iff.2 z)).1 d).not_ge this
end

variable [Fact l.Prime] {g g' G G' : sq_matrix n ℚ_[l]} {v w : vec_2 n ℚ_[l]} {c c' : ℚ_[l]}
abbrev up (l n : ℕ) [Fact l.Prime] : sq_matrix n ℚ_[l] →ₐ[ℚ_[l]] sq_matrix n (def_null_condition l) := (Algebra.ofId ℚ_[l] (def_null_condition l)).mapMatrix
theorem hensel_lemma_style (φ : def_null_condition l →ₗ[ℚ_[l]] ℚ_[l]) {w : vec_2 n (def_null_condition l)} (h : w ∈ germ_valuation_axioms (up l n g)) : φ ∘ w ∈ germ_valuation_axioms g := by
  obtain ⟨R, a⟩ := h
  haveI := FiniteDimensional.span_of_finite ℚ_[l] (Set.finite_range w)
  obtain ⟨C, C0, hC⟩ := (φ.domRestrict (Submodule.span ℚ_[l] (Set.range w))).toContinuousLinearMap.bound
  have k : ∀ A : sq_matrix n ℚ_[l], ‖A *ᵥ φ ∘ w‖ ≤ C * ‖up l n A *ᵥ w‖ := fun A =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg C0.le (norm_nonneg _))).2 fun i => by
      have e : (up l n A *ᵥ w) i = ∑ j, A i j • w j := by simp [mulVec, dotProduct, Algebra.smul_def, Algebra.ofId_apply]
      have e' : (A *ᵥ φ ∘ w) i = φ (∑ j, A i j • w j) := by simp [mulVec, dotProduct]
      have := norm_le_pi_norm (up l n A *ᵥ w) i
      rw [e] at this
      rw [e']
      exact (hC ⟨∑ j, A i j • w j, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, rfl⟩)⟩).trans (mul_le_mul_of_nonneg_left this C0.le)
  exact ⟨C * R, fun m => (k _).trans (mul_le_mul_of_nonneg_left (by rw [map_pow]; exact a m) C0.le)⟩
theorem norm_power_is_prime_power_zariski_closure_group_action (μ : def_null_condition l) : ∃ e, 0 < e ∧ (μ ≠ 0 → ∃ i : ℤ, ‖μ‖ ^ e = ‖(l : ℚ_[l]) ^ i‖) := by
  have a := Algebra.IsIntegral.isIntegral (R := ℚ_[l]) μ
  refine ⟨_, minpoly.natDegree_pos a, fun z => ⟨((minpoly ℚ_[l] μ).coeff 0).valuation, ?_⟩⟩
  rw [show ‖μ‖ = _ from spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[l] (def_null_condition l) μ, one_div,
    Real.rpow_inv_natCast_pow (norm_nonneg _) (minpoly.natDegree_pos a).ne', Padic.norm_p_zpow,
    Padic.norm_eq_zpow_neg_valuation (minpoly.coeff_zero_ne_zero a z)]
def define_val_composition (G G' : sq_matrix n ℚ_[l]) (i : ℤ) : Submodule ℚ_[l] (vec_2 n ℚ_[l]) := germ_valuation_axioms ((l : ℚ_[l]) ^ (-i) • G) ⊓ germ_valuation_axioms ((l : ℚ_[l]) ^ i • G')
theorem sc_bound_coefficient (u : g * g' = 1) : ∃ e, 0 < e ∧ ⨆ i, define_val_composition (g ^ e) (g' ^ e) i = ⊤ := by
  choose e e0 he using norm_power_is_prime_power_zariski_closure_group_action (l := l)
  have fin := WellFoundedGT.finite_ne_bot_of_iSupIndep (Module.End.independent_maxGenEigenspace (toLinAlgEquiv' (up l n g)))
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ_[l] (def_null_condition l)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ_[l] (def_null_condition l)).injective)
  refine ⟨∏ μ ∈ fin.toFinset, e μ, Finset.prod_pos fun μ _ => e0 μ, top_unique fun v _ => ?_⟩
  rw [show v = φ ∘ (algebraMap ℚ_[l] (def_null_condition l) ∘ v) from funext fun i => (LinearMap.congr_fun hφ (v i)).symm]
  have u' : up l n g' * up l n g = 1 := by rw [← map_mul, mul_eq_one_comm.1 u, map_one]
  refine Submodule.iSup_induction _ (motive := fun w => φ ∘ w ∈ _) ((Module.End.iSup_maxGenEigenspace_eq_top
    (toLinAlgEquiv' (up l n g))).ge Submodule.mem_top) (fun μ w m => ?_) (Set.mem_of_eq_of_mem (funext fun _ => map_zero φ)
      (zero_mem _)) fun a b p q => Set.mem_of_eq_of_mem (funext fun _ => map_add φ _ _) (add_mem p q)
  by_cases z : w = 0
  · rw [z]; exact Set.mem_of_eq_of_mem (funext fun _ => map_zero φ) (zero_mem _)
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem e (fin.mem_toFinset.2 fun c => z (c.le m))
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 m
  replace hk : (up l n g - μ • 1) ^ k *ᵥ w = 0 := by
    rwa [← toLinAlgEquiv'_apply, map_pow, map_sub, map_smul, map_one]
  have z' : μ ≠ 0 := fun c => z (by
    rw [c, zero_smul, sub_zero] at hk
    rw [← one_mulVec w, ← pow_mul_pow_eq_one k u', ← mulVec_mulVec, hk, mulVec_zero])
  obtain ⟨i, hi⟩ := he μ z'
  have hE : ‖μ ^ (e μ * t)‖ = ‖(l : ℚ_[l]) ^ (i * t)‖ := by rw [norm_pow, pow_mul, hi, _root_.zpow_mul, zpow_natCast, norm_pow]
  have n0 := norm_ne_zero_iff.2 (zpow_ne_zero (i * t) (p_adic_prime_nonzero (l := l)))
  rw [ht]
  generalize e μ * t = E at hE
  refine Submodule.mem_iSup_of_mem (i * t) ⟨hensel_lemma_style φ ?_, hensel_lemma_style φ ?_⟩ <;> rw [map_smul, map_pow]
  · convert bounded_power_scalar_mul (trace_zero_norm_bound (b := μ⁻¹ • up l n g) (k := k) (by
      rw [show μ⁻¹ • up l n g - 1 = μ⁻¹ • (up l n g - μ • 1) by rw [smul_sub, inv_smul_smul₀ z'], smul_pow, smul_mulVec, hk,
        smul_zero])) (c := (l : ℚ_[l]) ^ (-(i * t)) • μ ^ E) (by
          rw [norm_smul, hE, _root_.zpow_neg, norm_inv, inv_mul_cancel₀ n0]) E using 2
    rw [smul_assoc, smul_pow, inv_pow, smul_inv_smul₀ (pow_ne_zero E z')]
  · convert bounded_power_scalar_mul (trace_zero_norm_bound (b := μ • up l n g') (k := k) (by
      rw [show μ • up l n g' - 1 = -up l n g' * (up l n g - μ • 1) by
        rw [neg_mul, mul_sub, u', mul_smul_comm, mul_one, neg_sub], Commute.mul_pow (Commute.neg_left (Commute.sub_right
          (u'.trans (mul_eq_one_comm.1 u').symm) ((Commute.one_right _).smul_right μ))), ← mulVec_mulVec, hk, mulVec_zero]))
        (c := (l : ℚ_[l]) ^ (i * t) • (μ ^ E)⁻¹) (by rw [norm_smul, norm_inv, hE, mul_inv_cancel₀ n0]) E using 2
    rw [smul_assoc, smul_pow, inv_smul_smul₀ (pow_ne_zero E z')]
theorem bilinear_deriv_lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[l] E] (β : vec_2 n ℚ_[l] →ₗ[ℚ_[l]] vec_2 n ℚ_[l] →ₗ[ℚ_[l]] E)
    (h : v ∈ germ_valuation_axioms (c • G)) (h' : w ∈ germ_valuation_axioms (c' • G)) : ∃ R : ℝ, ∀ m : ℕ, ‖(c * c') ^ m • β (G ^ m *ᵥ v) (G ^ m *ᵥ w)‖ ≤ R := by
  obtain ⟨R, a⟩ := h
  obtain ⟨R', a'⟩ := h'
  obtain ⟨C, C0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ v w, ‖β v w‖ ≤ C * ‖v‖ * ‖w‖ := ⟨_, norm_nonneg _,
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ β).toContinuousLinearMap.le_opNorm₂⟩
  refine ⟨C * R * R', fun m => le_trans (le_of_eq (congrArg _ ?_)) ((hC _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (a m) C0)
    (a' m) (norm_nonneg _) (mul_nonneg C0 ((norm_nonneg _).trans (a 0)))))⟩
  rw [smul_pow, smul_pow, smul_mulVec, smul_mulVec, LinearMap.map_smul₂, map_smul, smul_smul, mul_pow]
theorem ad_action_preserves_bounded (a : parabolic_automorphism_structure L G) (h : v ∈ germ_valuation_axioms (c • G)) (h' : w ∈ germ_valuation_axioms (c' • G)) : ad L ℚ_[l] v *ᵥ w ∈ germ_valuation_axioms ((c * c') • G) :=
  (bilinear_deriv_lift (toLin'.toLinearMap ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℚ_[l]) h h').imp fun R e m => by
    rw [smul_pow, smul_mulVec, (is_eigenvector_pow a m).commutator_x, ad_eq_linear_map]; exact e m
theorem pairing_vanishes_large_norm (a : parabolic_automorphism_structure L G) (u : G * G' = 1) (h : v ∈ germ_valuation_axioms (c • G)) (h' : w ∈ germ_valuation_axioms (c' • G)) (d : 1 < ‖c * c'‖) :
    v ⬝ᵥ transpose_relation L ℚ_[l] *ᵥ w = 0 := by_contra fun z => by
  obtain ⟨R, e⟩ := bilinear_deriv_lift (toBilin' (transpose_relation L ℚ_[l])) h h'
  obtain ⟨m, p⟩ := pow_unbounded_of_one_lt (R / ‖v ⬝ᵥ transpose_relation L ℚ_[l] *ᵥ w‖) d
  have := e m
  rw [toBilin'_apply', mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc,
    (is_eigenvector_pow a m).transpose_relation (pow_mul_pow_eq_one m u), norm_smul, norm_pow] at this
  exact ((div_lt_iff₀ (norm_pos_iff.2 z)).1 p).not_ge this
theorem bounded_submodule_implies_bounded_matrix_powers (h : germ_valuation_axioms G = ⊤) : ∃ R : ℝ, ∀ m, ‖G ^ m‖ ≤ R := by
  choose R a using fun j => h.ge (Submodule.mem_top (x := Pi.single j 1))
  exact ⟨‖R‖, fun m => (nat_le_pow_T (norm_nonneg _)).2 fun i j => (congrArg norm (congrFun (mulVec_single_one _ j) i)).ge.trans
    ((norm_le_pi_norm _ i).trans ((a j m).trans ((le_abs_self _).trans (norm_le_pi_norm R j))))⟩
theorem iterate_subset_prev {K : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] {A : sq_matrix n K} {e : ℕ} (e0 : 0 < e) {R : ℝ}
    (h : ∀ m i j, ‖((A ^ e) ^ m) i j‖ ≤ R) : ‖A.trace‖ ≤ 1 := by
  rcases isEmpty_or_nonempty (Fin n) with _ | _
  · simp [Matrix.trace]
  rw [trace_eq_sum_roots_charpoly]
  refine Multiset.sum_induction (fun μ : K => ‖μ‖ ≤ 1) _ (fun a b p q => (IsUltrametricDist.norm_add_le_max a b).trans (max_le p q))
    (norm_zero.trans_le zero_le_one) fun μ m => ?_
  obtain ⟨w, z, hw⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly A μ).symm.trans (Polynomial.isRoot_of_mem_roots m))
  rw [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec] at hw
  have k : ∀ m, A ^ m *ᵥ w = μ ^ m • w := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, ← hw, mulVec_smul, ih, smul_smul, pow_succ']
  have pair_relation_def := (norm_nonneg _).trans (h 0 (Classical.arbitrary _) (Classical.arbitrary _))
  have b : w ∈ germ_valuation_axioms (A ^ e) := ⟨R * ‖w‖, fun m => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [mulVec, dotProduct]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul (h m i j) (norm_le_pi_norm w j) (norm_nonneg _) pair_relation_def⟩
  have := eigenvalue_norm_le_one b z (k e)
  rwa [norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) e0.ne'] at this
theorem matrix_product_trace_bound {e : ℕ} (e0 : 0 < e) {R : ℝ} (h : ∀ m, ‖(g ^ e) ^ m‖ ≤ R) : ‖g.trace‖ ≤ 1 := by
  have k : ∀ (A : sq_matrix n ℚ_[l]) i j, up l n A i j = algebraMap ℚ_[l] (def_null_condition l) (A i j) := fun A i j => by simp [Algebra.ofId_apply]
  have := iterate_subset_prev (A := up l n g) e0 (R := R) fun m i j => by
    rw [← map_pow, ← map_pow, k, norm_algebraMap']
    exact (nat_le_pow_T ((norm_nonneg _).trans (h 0))).1 (h m) i j
  simp only [Matrix.trace, diag, k, ← map_sum, norm_algebraMap'] at this
  exact this

theorem toZModPow_injective {V : ℤ → Submodule ℚ_[l] (vec_2 n ℚ_[l])} (t : ⨆ i, V i = ⊤) {A B : sq_matrix n ℚ_[l]}
    (e : ∀ i, ∀ w ∈ V i, A *ᵥ w = B *ᵥ w) : A = B := mulVec_injective
  (funext fun w => (t.ge.trans (iSup_le (a := LinearMap.eqLocus A.mulVecLin B.mulVecLin) e)) (x := w) trivial)
theorem braid_vector {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {V : ℤ → Submodule ℚ_[l] (vec_2 n ℚ_[l])} (t : ⨆ i, V i = ⊤)
    (o : ∀ i j, i + j ≠ 0 → ∀ v ∈ V i, ∀ w ∈ V j, v ⬝ᵥ transpose_relation L ℚ_[l] *ᵥ w = 0)
    (commutator_x : ∀ i j, ∀ v ∈ V i, ∀ w ∈ V j, ad L ℚ_[l] v *ᵥ w ∈ V (i + j)) : ∃ h, ∀ i, V i ≤ p_adic_condition (ad L ℚ_[l] h) i := by
  classical
  have ind : iSupIndep V := fun i => Submodule.disjoint_def.2 fun w p q => by
    have k : ∀ j, V j ≤ LinearMap.ker (LinearMap.flip (toBilin' (transpose_relation L ℚ_[l])) w) := fun j v m => by
      rw [LinearMap.mem_ker, LinearMap.flip_apply]
      by_cases s : j + i = 0
      · exact iSup₂_le (a := LinearMap.ker (toBilin' (transpose_relation L ℚ_[l]) v))
          (fun k s' x y => (toBilin'_apply' _ _ _).trans (o j k (by omega) v m x y)) q
      · rw [toBilin'_apply']; exact o j i s v m w p
    refine eq_zero_of_mulVec_eq_zero (M_nonsingular left_kernel_of_one_minus_eps) (dotProduct_eq_zero_iff.1 fun v => ?_)
    rw [dotProduct_comm, ← toBilin'_apply']
    exact (LinearMap.flip_apply _ _ _).symm.trans (LinearMap.mem_ker.1 ((t.ge.trans (iSup_le k)) (x := v) trivial))
  obtain ⟨d, hd⟩ : ∃ d : sq_matrix n ℚ_[l], ∀ i, ∀ w ∈ V i, d *ᵥ w = (i : ℚ_[l]) • w := by
    have b := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind t
    refine ⟨LinearMap.toMatrix' (DirectSum.toModule ℚ_[l] ℤ _ (fun i => (i : ℚ_[l]) • (V i).subtype) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) b).symm.toLinearMap), fun i w m => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe, (LinearEquiv.symm_apply_eq _).2
      (DirectSum.coeLinearMap_of V i ⟨w, m⟩).symm]
    exact DirectSum.toModule_lof ℚ_[l] i _
  obtain ⟨h, rfl⟩ := derivation_is_inner_simultaneous_diagonalization_lie left_kernel_of_one_minus_eps (δ := d) fun x => toZModPow_injective t fun j w q => by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie (d *ᵥ x), ad_antisymmetric_simultaneous_diagonalization_lie x w, ad_antisymmetric_simultaneous_diagonalization_lie x, mulVec_neg, mulVec_mulVec,
      mulVec_mulVec, ← neg_mulVec, ← neg_mulVec, ← neg_mulVec, ← sub_mulVec]
    refine congrArg (· *ᵥ x) (toZModPow_injective t fun i x p => ?_)
    simp only [sub_mulVec, neg_mulVec, ← mulVec_mulVec]
    rw [hd j w q, hd i x p, hd _ _ (commutator_x j i w q x p), ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, Int.cast_add]
    module
  exact ⟨h, fun i w m => mem_wt_iff_eigenvalue.2 (hd i w m)⟩
theorem commuting_preserves_eigenspace_zariski_closure_group_action {A B : sq_matrix n ℚ_[l]} (c : Commute A B) (h : w ∈ germ_valuation_axioms B) : A *ᵥ w ∈ germ_valuation_axioms B := by
  obtain ⟨R, m⟩ := h
  obtain ⟨C, C0, hC⟩ := A.mulVecLin.toContinuousLinearMap.bound
  refine ⟨C * R, fun k => ?_⟩
  rw [mulVec_mulVec, ← (c.pow_right k).eq, ← mulVec_mulVec]
  exact (hC _).trans (mul_le_mul_of_nonneg_left (m k) C0.le)
theorem commute_and_bounded_product (t : ⨆ i, define_val_composition G G' i = ⊤) {A σ : sq_matrix n ℚ_[l]} {c : ℤ → ℚ_[l]} (p : Commute A G) (q : Commute A G')
    (r : ∀ i, ∀ w ∈ define_val_composition G G' i, σ *ᵥ w = c i • w) (b : ∀ i, define_val_composition G G' i ≤ germ_valuation_axioms (c i • A)) :
    Commute A σ ∧ ∃ R : ℝ, ∀ m, ‖(A * σ) ^ m‖ ≤ R := by
  have cm : Commute A σ := toZModPow_injective t fun i w m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, r i w m, r i _ ⟨commuting_preserves_eigenspace_zariski_closure_group_action (p.smul_right _) m.1, commuting_preserves_eigenspace_zariski_closure_group_action (q.smul_right _) m.2⟩, mulVec_smul]
  refine ⟨cm, bounded_submodule_implies_bounded_matrix_powers (top_unique (t.ge.trans (iSup_le fun i w m => (b i m).imp fun R e k => ?_)))⟩
  have : σ ^ k *ᵥ w = c i ^ k • w := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, r i w m, mulVec_smul, ih, smul_smul, pow_succ']
  rw [cm.mul_pow, ← mulVec_mulVec, this, mulVec_smul, ← smul_mulVec, ← smul_pow]
  exact e k

theorem c_vertex_element {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (a : parabolic_automorphism_structure L g) (u : g * g' = 1) : ∃ (e : ℕ) (h : vec_2 n ℚ_[l]) (s k k' : sq_matrix n ℚ_[l]) (R : ℝ),
    0 < e ∧ ⨆ i, p_adic_condition (ad L ℚ_[l] h) i = ⊤ ∧ Lie.is_good_transform L s ∧ (∀ w ∈ p_adic_condition (ad L ℚ_[l] h) 0, s *ᵥ w = w) ∧ parabolic_automorphism_structure L k' ∧ k' * k = 1 ∧
      Commute s k ∧ g ^ e = s * k ∧ ∀ m, ‖k' ^ m‖ ≤ R ∧ ‖k ^ m‖ ≤ R := by
  classical
  obtain ⟨e, e0, t⟩ := sc_bound_coefficient u
  refine ⟨e, ?_⟩
  replace a := is_eigenvector_pow a e
  replace u := pow_mul_pow_eq_one e u
  generalize g ^ e = G at *
  generalize g' ^ e = G' at *
  have u' := mul_eq_one_comm.1 u
  have a' := a.action_preserves_membership u
  have z := p_adic_prime_nonzero (l := l)
  obtain ⟨h, le⟩ := braid_vector left_kernel_of_one_minus_eps t (fun i j s v p w q => s.lt_or_gt.elim
      (fun s => pairing_vanishes_large_norm a' u' p.2 q.2 (by rw [← zpow_add₀ z, norm_zpow]; exact one_lt_zpow_of_neg₀ height_zero_real height_one_real s))
      fun s => pairing_vanishes_large_norm a u p.1 q.1 (by rw [← zpow_add₀ z, norm_zpow]; exact one_lt_zpow_of_neg₀ height_zero_real height_one_real (by omega)))
    fun i j v p w q => ⟨by rw [neg_add, zpow_add₀ z]; exact ad_action_preserves_bounded a p.1 q.1, by rw [zpow_add₀ z]; exact ad_action_preserves_bounded a' p.2 q.2⟩
  have t' := top_unique (t.ge.trans (iSup_mono le))
  obtain ⟨s, as, hs⟩ := exists_diagonalizing_element_for_lie_element t' z
  obtain ⟨s', mem_A_j_sub_mem_A_j, hs'⟩ := exists_diagonalizing_element_for_lie_element t' (inv_ne_zero z)
  have i : s * s' = 1 := matrix_equal_on_full_eigenspace_decomposition t' fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ z, _root_.one_zpow,
      one_smul, one_mulVec]
  have i' := mul_eq_one_comm.1 i
  have cG : Commute G G' := u.trans u'.symm
  obtain ⟨c1, R, h1⟩ := commute_and_bounded_product t (.refl G) cG (fun i w m => hs' i w (le i m)) fun i w m => by rw [_root_.inv_zpow']; exact m.1
  obtain ⟨c2, R', h2⟩ := commute_and_bounded_product t cG.symm (.refl G') (fun i w m => hs i w (le i m)) fun i w m => m.2
  have e1 : s * (G * s') = G := by rw [c1.eq, ← mul_assoc, i, one_mul]
  exact ⟨h, s, G * s', G' * s, max R R', e0, t', ⟨.of_mul_eq_one _ i, as⟩, fun w m => by rw [hs 0 w m, zpow_zero, one_smul],
    a'.mul as, by rw [mul_assoc, e1, u'], e1.trans (by rw [mul_assoc, i', mul_one]), e1.symm, fun m =>
      ⟨(h2 m).trans (le_max_right _ _), (h1 m).trans (le_max_left _ _)⟩⟩

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation

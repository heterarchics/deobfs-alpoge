import Proofs.padic_lie_action

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module Filter Topology almost_complex_lattice_automorphic.transfer_structure_congruence MvPolynomial
open almost_complex_lattice_automorphic.E.p_adic_complete_regular hiding map_ad_map ring_hom_map_matVec_mul
open scoped almost_complex_lattice_automorphic.E.p_adic_complete_regular
open E (vector_field_and_frame_conditions rep_pair_admissibility approx_pair_polynomial_approximation_bounds_2 theta_linear_map submodule_extension_structure)
variable {n : ℕ} {L : structure_alt_jac n}
section
variable {K : Type} [Field K] {𝒮 : Set (sq_matrix n K)} {g g' ε H : sq_matrix n K} {z : K} {b : vec_2 n K}
def polynomial_closure (𝒮 : Set (sq_matrix n K)) (g : sq_matrix n K) : Prop := ∀ Q : MvPolynomial (Fin n × Fin n) K,
  (∀ a ∈ 𝒮, eval (fun i => a i.1 i.2) Q = 0) → eval (fun i => g i.1 i.2) Q = 0
theorem linear_map_polynomial_representation (φ : sq_matrix n K →ₗ[K] K) : ∃ Q : MvPolynomial (Fin n × Fin n) K, ∀ a : sq_matrix n K, eval (fun i => a i.1 i.2) Q = φ a :=
  ⟨∑ i, ∑ j, X (i, j) * C (φ (single i j 1)), fun a => by
    conv_rhs => rw [matrix_eq_sum_single a]
    simp only [map_sum, map_mul, eval_X, eval_C]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]⟩
theorem polynomial_closure.linear_combination_of_evaluations (h : polynomial_closure 𝒮 g) {W : Submodule K (sq_matrix n K)} (e : ∀ a ∈ 𝒮, a ∈ W) : g ∈ W :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W g).1 fun φ u => by
    obtain ⟨Q, q⟩ := linear_map_polynomial_representation φ
    exact (q g).symm.trans (h Q fun a m => (q a).trans ((Submodule.mem_dualAnnihilator φ).1 u a (e a m)))
theorem polynomial_closure.map (h : polynomial_closure 𝒮 g) (f : sq_matrix n K →ₗ[K] sq_matrix n K) (c : sq_matrix n K) {𝒯 : Set (sq_matrix n K)} (e : ∀ a ∈ 𝒮, f a + c ∈ 𝒯) :
    polynomial_closure 𝒯 (f g + c) := fun Q u => by
  obtain ⟨Q', q⟩ : ∃ Q' : MvPolynomial (Fin n × Fin n) K, ∀ a : sq_matrix n K,
      eval (fun i => a i.1 i.2) Q' = eval (fun i => (f a + c) i.1 i.2) Q := by
    clear u
    induction Q using MvPolynomial.induction_on with
    | C t => exact ⟨C t, fun _ => by simp only [eval_C]⟩
    | add p q a b => exact a.elim fun p' a => b.elim fun q' b => ⟨p' + q', fun x => by rw [map_add, map_add, a, b]⟩
    | mul_X p i a =>
      obtain ⟨p', a⟩ := a
      obtain ⟨r, b⟩ := linear_map_polynomial_representation (entryLinearMap K K i.1 i.2 ∘ₗ f)
      exact ⟨p' * (r + C (c i.1 i.2)), fun x => by rw [map_mul, map_mul, map_add, a, b, eval_C, eval_X]; rfl⟩
  exact (q g).symm.trans (h Q' fun a m => (q a).trans (u _ (e a m)))
def term_soudpy (ε g : sq_matrix n K) : sq_matrix n K := ε * g + (1 - ε)
theorem idempotent_interp_at_one : term_soudpy ε 1 = 1 := by rw [term_soudpy, mul_one, add_sub_cancel]
theorem idempotent_interp_multiplicative (i : ε * ε = ε) (c : g * ε = ε * g) : term_soudpy ε (g * g') = term_soudpy ε g * term_soudpy ε g' := by
  have h : ε * g * ε = ε * g := by rw [mul_assoc, c, ← mul_assoc, i]
  simp only [term_soudpy, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, i, mul_one, one_mul]
  abel
theorem idempotent_interp_left_absorb (i : ε * ε = ε) : ε * term_soudpy ε g = ε * g := by rw [term_soudpy, mul_add, mul_sub, ← mul_assoc, i, mul_one, sub_self, add_zero]
theorem idempotent_interp_right_absorb (i : ε * ε = ε) (c : g * ε = ε * g) : term_soudpy ε g * ε = ε * g := by
  rw [term_soudpy, add_mul, sub_mul, mul_assoc, c, ← mul_assoc, i, one_mul, sub_self, add_zero]
theorem idempotent_preserves_unitary (e : ε ∈ compose_single L K) (i : ε * ε = ε) (h : parabolic_automorphism_structure L g) : parabolic_automorphism_structure L (term_soudpy ε g) := fun x => by
  have a : ∀ y, ε * ad L K y * ε = ε * ad L K y := fun y => by rw [mul_assoc, ← mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 e, ← mul_assoc, i]
  rw [term_soudpy, add_mulVec, ← mulVec_mulVec, ad_additive_adjoint_structure_constants, ad_embed_eq_mapMatrix e, ad_embed_eq_mapMatrix (sub_mem (one_mem _) e), add_mul, mul_assoc, h]
  simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, a, mul_one, one_mul, ← mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 e]
  abel
theorem matrix_spectrum_cardinality_bound (g : sq_matrix n K) : (spectrum K g).ncard ≤ n := by
  classical
  refine (Set.ncard_le_ncard (t := g.charpoly.roots.toFinset) (fun a u => ?_) (Finset.finite_toSet _)).trans ?_
  · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots g.charpoly_monic.ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 u))
  · rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq (by simp))
variable [CharZero K]
def filter_mul_step (H : sq_matrix n K) (z : K) : sq_matrix n K := 1 + (z - 1) • (2 : K)⁻¹ • (H ^ 2 + H) + (z⁻¹ - 1) • (2 : K)⁻¹ • (H ^ 2 - H)
theorem involutory_eigenspaces_span (h : H ^ 3 = H) : ⨆ k, p_adic_condition H k = ⊤ := Submodule.eq_top_iff'.2 fun v => by
  have e : ∀ (k : ℤ) (M : sq_matrix n K), H * M = (k : K) • M → M *ᵥ v ∈ ⨆ k, p_adic_condition H k := fun k M e =>
    Submodule.mem_iSup_of_mem k (mem_wt_iff_eigenvalue.2 (by rw [mulVec_mulVec, e, smul_mulVec]))
  have := add_mem (e 0 (1 - H ^ 2) (by rw [mul_sub, ← pow_succ', h]; simp)) (Submodule.smul_mem _ (2 : K)⁻¹ (add_mem
    (e 1 (H ^ 2 + H) (by rw [mul_add, ← pow_succ', h, ← sq, add_comm]; simp))
    (e (-1) (H ^ 2 - H) (by rw [mul_sub, ← pow_succ', h, ← sq]; simp))))
  rwa [← add_mulVec, ← smul_mulVec, ← add_mulVec, add_add_sub_cancel, ← two_smul K, inv_smul_smul₀ two_ne_zero, sub_add_cancel,
    one_mulVec] at this
theorem involutory_matrix_eigenvalue_action (h : H ^ 3 = H) (z : K) (k : ℤ) : ∀ w ∈ p_adic_condition H k, filter_mul_step H z *ᵥ w = z ^ k • w := fun w u => by
  have e := mem_wt_iff_eigenvalue.1 u
  have e2 : H ^ 2 *ᵥ w = ((k : K) * k) • w := by rw [sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul]
  have g_inverse_lipschitz : ((k * (k - 1) * (k + 1) : ℤ) : K) • w = 0 := by
    have := congrArg (· *ᵥ w) h
    simp only [pow_succ' H 2, ← mulVec_mulVec, e2, mulVec_smul, e, smul_smul] at this
    rw [← sub_eq_zero.2 this, ← sub_smul]
    congr 1
    push_cast
    ring
  rcases smul_eq_zero.1 g_inverse_lipschitz with g_inverse_lipschitz | rfl
  · simp only [filter_mul_step, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, e, e2]
    rcases mul_eq_zero.1 (Int.cast_eq_zero.1 g_inverse_lipschitz) with g_inverse_lipschitz | g_inverse_lipschitz
    · rcases mul_eq_zero.1 g_inverse_lipschitz with rfl | g_inverse_lipschitz
      · simp
      · rw [sub_eq_zero.1 g_inverse_lipschitz, zpow_one, Int.cast_one]; module
    · rw [eq_neg_of_add_eq_zero_left g_inverse_lipschitz, _root_.zpow_neg_one, Int.cast_neg, Int.cast_one]; module
  · rw [mulVec_zero, smul_zero]
theorem involutory_matrix_inverse (h : H ^ 3 = H) (z0 : z ≠ 0) : filter_mul_step H z * filter_mul_step H z⁻¹ = 1 := matrix_equal_on_full_eigenspace_decomposition (involutory_eigenspaces_span h) fun k w u => by
  rw [← mulVec_mulVec, involutory_matrix_eigenvalue_action h _ k w u, mulVec_smul, involutory_matrix_eigenvalue_action h _ k w u, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ z0,
    _root_.one_zpow, one_smul, one_mulVec]
theorem involutory_ad_unitary (h : ad L K b ^ 3 = ad L K b) (z0 : z ≠ 0) : parabolic_automorphism_structure L (filter_mul_step (ad L K b) z) := by
  obtain ⟨s, a, e⟩ := exists_diagonalizing_element_for_lie_element (involutory_eigenspaces_span h) z0
  rwa [matrix_equal_on_full_eigenspace_decomposition (involutory_eigenspaces_span h) fun k w u => (involutory_matrix_eigenvalue_action h z k w u).trans (e k w u).symm]
omit [CharZero K] in
theorem involutory_matrix_commutes (c : Commute H g) : filter_mul_step H z * g = g * filter_mul_step H z :=
  ((Commute.one_left g).add_left ((((c.pow_left 2).add_left c).smul_left _).smul_left _)).add_left
    ((((c.pow_left 2).sub_left c).smul_left _).smul_left _)
omit [CharZero K] in
theorem involutory_matrix_idempotent_compat (i : ε * ε = ε) (c : ε * H = H * ε) : term_soudpy ε (filter_mul_step H z) = filter_mul_step (ε * H) z := by
  rw [filter_mul_step, filter_mul_step, term_soudpy, Commute.mul_pow c, sq ε, i]
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
  abel
omit [CharZero K] in
theorem involutory_matrix_conjugation (i : g * g' = 1) : g * filter_mul_step H z * g' = filter_mul_step (g * H * g') z := by
  rw [filter_mul_step, filter_mul_step, conjugate_power_identity_adic_approximation_submonoids i (mul_eq_one_comm.1 i)]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, i]
omit [CharZero K] in
theorem map_sigma_decomposition {K' : Type} [Field K'] (f : K →+* K') : (filter_mul_step H z).map f = filter_mul_step (H.map f) (f z) := Matrix.ext fun i j => by
  simp [filter_mul_step, one_apply, sq, mul_apply, apply_ite f, map_ofNat]
theorem span_membership_in_submodule {s : Set (vec_2 n ℚ)} {V : is_symplectic_form n K} (e : ∀ v ∈ s, p_adic_val K v ∈ V) : ∀ v ∈ Submodule.span ℚ s, p_adic_val K v ∈ V :=
  (Submodule.span_le (p := (V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ K).compLeft _))).2 e
theorem universal_membership_in_submodule {V : is_symplectic_form n K} (e : ∀ v, p_adic_val K v ∈ V) (y : vec_2 n K) : y ∈ V := by
  rw [pi_eq_sum_univ' y]
  exact sum_mem fun i _ => V.smul_mem _ (single_embedding_idempotent (R := K) i ▸ e _)
omit [CharZero K] in
theorem height_range_card (U : is_symplectic_form n K) : ∃ A : sq_matrix n K, (∀ a, A *ᵥ a ∈ U) ∧ ∀ a ∈ U, A *ᵥ a = a := by
  obtain ⟨f, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have q := LinearMap.toMatrix'_mulVec (U.subtype ∘ₗ f)
  exact ⟨_, fun a => q a ▸ (f a).2, fun a u => (q a).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨a, u⟩))⟩
variable (L) in
def gamma_existence_2 (A : sq_matrix n K) : is_symplectic_form n K where
  carrier := {v | ∃ f : sq_matrix n K →ₗ[K] vec_2 n K, ∀ g, (∀ X ∈ compose_single L K, g * X = X * g) → f (g * A) = g *ᵥ v}
  add_mem' := fun ⟨f, a⟩ ⟨f', b⟩ => ⟨f + f', fun g c => by rw [LinearMap.add_apply, a g c, b g c, mulVec_add]⟩
  zero_mem' := ⟨0, fun g _ => (mulVec_zero g).symm⟩
  smul_mem' := fun t _ ⟨f, a⟩ => ⟨t • f, fun g c => by rw [LinearMap.smul_apply, a g c, mulVec_smul]⟩
omit [CharZero K] in
theorem central_element_mulvec_in_stabilizer {A X : sq_matrix n K} (c : X ∈ compose_single L K) (v : vec_2 n K) : X *ᵥ A *ᵥ v ∈ gamma_existence_2 L A :=
  ⟨X.mulVecLin ∘ₗ (mulVecBilin K K).flip v, fun g e => show X *ᵥ (g * A) *ᵥ v = _ by
    rw [← mulVec_mulVec, mulVec_mulVec, ← e X c, ← mulVec_mulVec]⟩
end
theorem taylor_log_derivative_converges_to_H {K : Type} [NormedField K] [CharZero K] (H : sq_matrix n K) {t : ℕ → K} (z : ∀ j, t j ≠ 0 ∧ 1 + t j ≠ 0)
    (h : Tendsto t atTop (𝓝 0)) : Tendsto (fun j => (t j)⁻¹ • (filter_mul_step H (1 + t j) - 1)) atTop (𝓝 H) := by
  have := ((((h.const_add 1).inv₀ (by simp)).neg.smul_const ((2 : K)⁻¹ • (H ^ 2 - H))).const_add ((2 : K)⁻¹ • (H ^ 2 + H))).congr
    (f₂ := fun j => (t j)⁻¹ • (filter_mul_step H (1 + t j) - 1)) fun j => by
      have := (z j).1
      have := (z j).2
      rw [filter_mul_step]
      match_scalars <;> field_simp <;> ring
  rwa [show (2 : K)⁻¹ • (H ^ 2 + H) + -(1 + 0 : K)⁻¹ • (2 : K)⁻¹ • (H ^ 2 - H) = H by rw [add_zero, inv_one]; module] at this

variable {l : ℕ} [Fact l.Prime] {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {k : vector_field_and_frame_conditions} {S : zeta_measure_structure}
theorem ring_hom_continuous : Continuous (ack_monotone_add l) := continuous_algebraMap _ _
theorem drop_prefix_x (j : ℕ) : ack_monotone_add l (l ^ (j + 1)) ≠ 0 ∧ 1 + ack_monotone_add l (l ^ (j + 1)) ≠ 0 :=
  ⟨(map_ne_zero _).2 (pow_ne_zero _ p_adic_prime_nonzero), by
    have : ((1 + l ^ (j + 1) : ℕ) : def_null_condition l) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simpa using this⟩
theorem ring_hom_powers_tendsto_zero : Tendsto (fun j : ℕ => ack_monotone_add l (l ^ (j + 1))) atTop (𝓝 0) :=
  map_zero (ack_monotone_add l) ▸ (ring_hom_continuous.tendsto 0).comp (l_pow_tendsto_zero.comp (tendsto_add_atTop_nat 1))
omit [Fact l.Prime] in
theorem prod_nilpotent_elements_in_submonoid {s : ℕ} {Z : Fin s → vec_2 D.n ℂ} (h : ∀ i, ad D.L ℂ (Z i) ^ 3 = 0) {P : Submonoid (sq_matrix D.n ℂ)}
    (e : ∀ i, Lie.is_good_transform D.L (D.e2 (Z i)) → D.e2 (Z i) ∈ P) : (List.ofFn fun i => D.e2 (Z i)).prod ∈ P :=
  P.list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => e i ⟨.of_mul_eq_one _ (truncated_expansion_inverse (h i)), nilpotent_adjugate_in_group (h i)⟩)
def nilpotent_ad_submonoid {K : Type} [Field K] (L : structure_alt_jac n) : Submonoid (sq_matrix n K) :=
  ⟨⟨{g | Lie.is_good_transform L g}, fun a b => ⟨a.1.mul b.1, parabolic_automorphism_structure.mul a.2 b.2⟩⟩, isUnit_one, fun x => by rw [one_mul, mul_one, one_mulVec]⟩
theorem main_approximation_existence_e7_padic_matrix_and_dense_action (ht : uniform_diophantine_structural_data.unipotent_approximation_property S) (h : (S.C D).monotone_predicate_le k y) (σ : ℂ ≃+* def_null_condition l) : ∃ (s : ℕ) (Z : Fin s → vec_2 D.n ℂ) (b : vec_2 D.n (def_null_condition l)),
    (∀ i, Z i ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie (D.minimal_sub_object y) : Set (vec_2 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
    b = σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • unit_conjugate y)) ∧ ad D.L _ b ^ 3 = ad D.L _ b ∧
    ∀ A : sq_matrix D.n ℚ, (∀ a, A *ᵥ a ∈ D.shift_deriv (D.minimal_sub_object y)) → ∀ z ≠ 0,
      polynomial_closure {X | ∃ g ∈ good_p_adic_elements l (S.C D) k y, X = g.map (ack_monotone_add l) * map_int_poly_to_rat _ A} (filter_mul_step (ad D.L _ b) z * map_int_poly_to_rat _ A) := by
  obtain ⟨φ, f⟩ := E.ultrametric_frobenius_embedding.arithmetic_frobenius_exists l
  obtain ⟨s, Z, g, one_point_weighted_sum_probabilistic_independence_bounds, e, H⟩ := ht D y k h l ⟨(NormedField.toAbsoluteValue _).comp (f := σ.toRingHom) σ.injective,
    σ.trans (φ.toRingEquiv.trans σ.symm), fun a b => (congrArg norm (map_add σ a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    ⟨Fact.out, (congrArg norm ((map_natCast σ l).trans (map_natCast (ack_monotone_add l) l).symm)).trans ((norm_algebraMap' _ _).trans Padic.norm_p)⟩,
    fun a => ⟨(congrArg norm (σ.apply_symm_apply _)).trans (E.ultrametric_frobenius_embedding.gal_action_preserves_norm l φ _), fun u => show ‖σ (σ.symm (φ (σ a)) - a ^ l)‖ < 1 by
      rw [map_sub, map_pow, σ.apply_symm_apply]; exact f _ u⟩⟩
  have component_x : Lie.is_good_transform D.L g := e ▸ prod_nilpotent_elements_in_submonoid (P := nilpotent_ad_submonoid D.L) (fun i => (one_point_weighted_sum_probabilistic_independence_bounds i).2) fun _ a => a
  obtain ⟨i, i', -⟩ := stability_inverse component_x
  have e1 : ad D.L _ (σ ∘ (g *ᵥ (-I • unit_conjugate y))) = (g * (-I • D.embed_right_real y) * g⁻¹).map σ := by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← ad_smul_linear_bilinear_symplectic_bounds, ← parabolic_automorphism_structure.ad_linear_expansion component_x.2 i]
    exact (map_ad_map σ.toRingHom _).symm
  have q : ∀ (x : Fin D.n × Fin D.n → ℂ) (Q : MvPolynomial _ (def_null_condition l)), σ (eval x (map σ.symm.toRingHom Q)) = eval (σ ∘ x) Q :=
    fun x Q => by induction Q using MvPolynomial.induction_on <;> simp_all
  refine ⟨s, Z, _, one_point_weighted_sum_probabilistic_independence_bounds, rfl, ?_, fun A hA z z0 Q hQ => ?_⟩
  · rw [← e, e1]
    refine (map_pow σ.toRingHom.mapMatrix _ 3).symm.trans (congrArg σ.toRingHom.mapMatrix ?_)
    rw [conjugate_power_identity_adic_approximation_submonoids i i', smul_pow, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_left_cubed_is_neg_self (connectedComponentIn_subset _ _ h.1), neg_pow, I_pow_three]
    simp [show (-1 : ℂ) ^ 3 = -1 by norm_num]
  · have := congrArg σ (H A (map σ.symm.toRingHom Q) hA (fun τ u a m => by
      obtain ⟨g, t⟩ := coherent_sequence_yields_group_element (l := l) m
      have := (((continuous_eval Q).comp (continuous_pi fun i : Fin D.n × Fin D.n => ((continuous_id.matrix_map ring_hom_continuous).matrix_mul
        (continuous_const (y := map_int_poly_to_rat (def_null_condition l) A))).matrix_elem i.1 i.2)).norm.tendsto g).comp t
      simp only [Function.comp_apply, id, hQ _ ⟨g, ⟨u, ⟨τ, a, m⟩, t⟩, rfl⟩, norm_zero] at this
      refine this.congr fun j => congrArg norm (Eq.trans ?_ (q _ Q).symm)
      exact congrArg (eval · Q) (funext fun i => by simp [mul_apply, map_int_poly_to_rat, frobenius_lift_framework.map_int_to_rat])) (σ.symm z) ((map_ne_zero _).2 z0))
    rw [q, map_zero, show 1 + (σ.symm z - 1) • D.filter_add_step y + ((σ.symm z)⁻¹ - 1) • D.pm y = filter_mul_step (-I • D.embed_right_real y) (σ.symm z) by
      rw [filter_mul_step, data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.pm, smul_pow, neg_sq, I_sq]; module, involutory_matrix_conjugation i] at this
    rw [← e, e1, ← σ.apply_symm_apply z, ← rational_matrix_map_field_hom σ.toRingHom, ← show _ = filter_mul_step (Matrix.map _ σ) (σ _) from map_sigma_decomposition σ.toRingHom,
      ← Matrix.map_mul]
    exact this
end almost_complex_lattice_automorphic.E7

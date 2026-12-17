import Proofs.p_adic_matrix_truncation
import Proofs.exp_local_factorization
import Proofs.lie_algebra_closure_action
import Proofs.padic_algcl_frobenius

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.p_adic_galois_framework.M
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.Z.OpSubgroupStructure Filter Topology
open MvPolynomial (eval X aeval aeval_X pderiv)
open NormedSpace (exp)
open Complex (ofReal)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {Q : MvPolynomial (Fin D.n) ℚ}

lemma aeval_eigenvalue_map {σ A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B] (f : A →+* B) (x : σ → A) (Q : MvPolynomial σ ℚ) :
    f (aeval x Q) = aeval (f ∘ x) Q := MvPolynomial.comp_aeval_apply x f.toRatAlgHom Q
lemma eval2_hom_linear_map_identity {F A : Type} [CommRing F] [CommRing A] (f : F →+* A) (g : sq_matrix n F) (x : vec_2 n A) :
    MvPolynomial.eval₂Hom f x ∘ (g.map MvPolynomial.C *ᵥ X) = g.map f *ᵥ x := funext fun i => by simp [mulVec, dotProduct]
lemma eval_invariant_implies_unitary {F : Type} [Field F] [CharZero F] {g : sq_matrix D.n F} (h : ∀ Q, structure_involution_properties D Q → ∀ x, aeval (g *ᵥ x) Q = aeval x Q) : is_invariant_element D g := by
  intro Q i A _ _ f x
  have k : ∀ {A : Type} [CommRing A] [Algebra ℚ A] (f : F →+* A) (x : vec_2 D.n A), MvPolynomial.eval₂Hom f x
      (aeval (g.map MvPolynomial.C *ᵥ X) Q - aeval X Q) = aeval (g.map f *ᵥ x) Q - aeval x Q := fun f x => by
    rw [map_sub, aeval_eigenvalue_map, aeval_eigenvalue_map, eval2_hom_linear_map_identity]
    exact congrArg (_ - aeval · Q) (funext (MvPolynomial.eval₂Hom_X' f x))
  rw [← sub_eq_zero, ← k, MvPolynomial.funext (q := 0) fun x => (k (RingHom.id F) x).trans (sub_eq_zero.2 (h Q i x)), map_zero]
lemma eval_invariant_via_complex_embedding {F : Type} [Field F] [CharZero F] {g : sq_matrix D.n F} (j : F →+* ℂ) (h : ∀ Q, structure_involution_properties D Q → ∀ x, aeval (g.map j *ᵥ x) Q = aeval x Q) :
    is_invariant_element D g := eval_invariant_implies_unitary fun Q i x => j.injective (by rw [aeval_eigenvalue_map, aeval_eigenvalue_map, ring_hom_map_matVec_mul]; exact h Q i _)
lemma pi_single_one_degree_bound {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (i : Fin n) : f ∘ Pi.single i 1 = Pi.single i 1 :=
  funext fun k => by simp [Pi.single_apply, apply_ite f]
lemma ad_intertwining_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {g : sq_matrix D.n R} (h : parabolic_automorphism_structure D.L g) : parabolic_automorphism_structure D.L (g.map f) := fun x => by
  have k : ∀ i, g.map f * ad D.L R' (Pi.single i 1) = ad D.L R' (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg f.mapMatrix (h (Pi.single i 1))
    rwa [map_mul, map_mul, map_ad_map, map_ad_map, ring_hom_map_matVec_mul, pi_single_one_degree_bound] at this
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, k]
lemma chain_rule_multivariate_polynomial_p_adic_approximation_lemmas {σ : Type} [Fintype σ] {u : ℂ → σ → ℂ} {u' : σ → ℂ} {t : ℂ} (h : ∀ o, HasDerivAt (u · o) (u' o) t)
    (Q : MvPolynomial σ ℚ) : HasDerivAt (fun z => aeval (u z) Q) (∑ o, aeval (u t) (pderiv o Q) * u' o) t := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t (a : ℂ)
  | add P Q a b => simpa [add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, aeval_X]
    convert a.fun_mul (h i) using 1
    rw [add_comm, mul_comm _ (u t i)]
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, mul_assoc, apply_ite (aeval (u t))]
lemma derivative_exponential_normed_algebra {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ 𝔸] (δ : 𝔸) (Φ : 𝔸 →ₗ[ℂ] ℂ) (t : ℂ) :
    HasDerivAt (fun t : ℂ => Φ (exp (t • δ))) (Φ (δ * exp (t • δ))) t :=
  Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)
variable (D) in
def filtration_structure_filtration_weight_decomposition (φ : vec_2 D.n ℂ → ℂ) : Prop := ∀ x v, φ (exp (ad D.L ℂ x) *ᵥ v) = φ v
open scoped Matrix.Norms.Operator in
lemma aeval_is_ad_invariant (h : structure_involution_properties D Q) : filtration_structure_filtration_weight_decomposition D (aeval · Q) := fun x v => by
  have k : ∀ v, ∑ i, aeval v (pderiv i Q) * (ad D.L ℂ x *ᵥ v) i = 0 := fun v => by
    have k : ∀ j, ∑ i, aeval v (pderiv i Q) * (ad D.L ℂ (Pi.single j 1) *ᵥ v) i = 0 := fun j => by
      have := congrArg (aeval v) (h (Pi.single j 1))
      rw [← pi_single_one_degree_bound (algebraMap ℚ ℂ), ← map_ad_map]
      simpa [mulVec, dotProduct] using this
    rw [pi_eq_sum_univ' x]
    simp only [ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm _ (x _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, k, mul_zero, Finset.sum_const_zero]
  have d1 : ∀ (t : ℂ) i, HasDerivAt (fun t : ℂ => (exp (t • ad D.L ℂ x) *ᵥ v) i) (((ad D.L ℂ x * exp (t • ad D.L ℂ x)) *ᵥ v) i) t :=
    fun t i => derivative_exponential_normed_algebra (ad D.L ℂ x) (LinearMap.proj i ∘ₗ (mulVecBilin ℂ ℂ).flip v) t
  simp only [← mulVec_mulVec] at d1
  have d : ∀ t : ℂ, HasDerivAt (fun t : ℂ => aeval (exp (t • ad D.L ℂ x) *ᵥ v) Q) 0 t := fun t =>
    (chain_rule_multivariate_polynomial_p_adic_approximation_lemmas (u := fun t => exp (t • ad D.L ℂ x) *ᵥ v) (d1 t) Q).congr_deriv (k _)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
lemma filtration_structure_filtration_weight_decomposition.comp {φ} (h : filtration_structure_filtration_weight_decomposition D φ) {g : sq_matrix D.n ℂ} (u : IsUnit g) (a : parabolic_automorphism_structure D.L g) : filtration_structure_filtration_weight_decomposition D fun v => φ (g *ᵥ v) := fun x v => by
  have d := (isUnit_iff_isUnit_det g).1 u
  have := h (g *ᵥ x) (g *ᵥ v)
  rwa [a.ad_linear_expansion (mul_nonsing_inv g d), Matrix.exp_conj _ _ u, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ d, ← mulVec_mulVec] at this
lemma filtration_structure_filtration_weight_decomposition.replace_form {φ} (h : filtration_structure_filtration_weight_decomposition D φ) (x : vec_2 D.n ℝ) (v) : φ ((exp (ad D.L ℝ x)).map ofReal *ᵥ v) = φ v := by rw [N.exp_derivative_projection.matrix_exp_continuous, ← ad_complex_lifts_real, h]
lemma compact_monoid_power_convergence {k k' : sq_matrix n ℝ} (e : k * k' = 1) {B : ℝ} (b : ∀ i r s, |(k ^ i) r s| ≤ B ∧ |(k' ^ i) r s| ≤ B) {O : Set (sq_matrix n ℝ)}
    (o : O ∈ 𝓝 1) : ∃ m, 0 < m ∧ k ^ m ∈ O := by
  have c := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -B) (b := B)
  obtain ⟨a, -, φ, m, t⟩ := (c.prod c).tendsto_subseq (x := fun i => (fun r s => (k ^ i) r s, fun r s => (k' ^ i) r s)) fun i =>
    ⟨fun r _ s _ => abs_le.1 (b i r s).1, fun r _ s _ => abs_le.1 (b i r s).2⟩
  have t1 : Tendsto (fun i => k ^ φ i) atTop (𝓝 (of a.1)) := t.fst_nhds
  have t2 : Tendsto (fun i => k' ^ φ i) atTop (𝓝 (of a.2)) := t.snd_nhds
  have q : ∀ i, k ^ i * k' ^ i = 1 := fun i => pow_mul_pow_eq_one i e
  rw [tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (t1.mul t2) (.of_forall fun i => (q _).symm)] at o
  obtain ⟨i, h⟩ := (((t1.comp (tendsto_add_atTop_nat 1)).mul t2).eventually o).exists
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (m i.lt_succ_self)
  refine ⟨d + 1, d.succ_pos, Set.mem_of_eq_of_mem ?_ h⟩
  rw [Function.comp_apply, show φ (i + 1) = d + 1 + φ i from hd.trans (by omega), pow_add k (d + 1), mul_assoc, q, mul_one]
lemma affine_transform {g : sq_matrix D.n ℝ} (r : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D g) : ∃ m, 0 < m ∧ ∀ φ, filtration_structure_filtration_weight_decomposition D φ → ∀ v, φ (g.map ofReal ^ m *ᵥ v) = φ v := by
  obtain ⟨Y, -, e, -⟩ := matrix_determinant_diophantine_approximation.A.exists_g_properties matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (r.2 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)
  obtain ⟨k, rk, kappa_injective, rfl⟩ : ∃ k, matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D k ∧ k *ᵥ D.y₀ = D.y₀ ∧ g = exp (ad D.L ℝ Y) * k :=
    ⟨_, Z.ultraproduct_germs_and_hyperfilter.positive_component_mul (exp_ad_preserves_data_structure D (-Y)) r, by
      rw [← mulVec_mulVec, e, mulVec_mulVec, ad_negation_simultaneous_diagonalization_lie, mul_eq_one_comm.1 (exp_delta_mul_exp_neg_delta _), one_mulVec], by
      rw [← mul_assoc, ad_negation_simultaneous_diagonalization_lie, exp_delta_mul_exp_neg_delta, one_mul]⟩
  have p : ∀ i, N.is_good_transform D (k ^ i) ∧ k ^ i *ᵥ D.y₀ = D.y₀ := fun i => by
    induction i with
    | zero => exact ⟨N.matrix_regularity_and_sqrt.one_is_in_domain, one_mulVec _⟩
    | succ i h => exact ⟨pow_succ k i ▸ N.matrix_regularity_and_sqrt.unit_product h.1 rk.1, by rw [pow_succ, ← mulVec_mulVec, kappa_injective, h.2]⟩
  obtain ⟨B, b⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.sequence_selector_def (D := D)
  obtain ⟨m, m0, h⟩ := compact_monoid_power_convergence (mul_nonsing_inv k rk.1.1) (fun i r s => by
    have := b _ (p i).1 r s
    rwa [(p i).2, ← inv_pow'] at this) (matrix_determinant_diophantine_approximation.A.Z_satisfies_relation univ_mem)
  obtain ⟨x, -, h⟩ := h (p m).1
  have a := Z.ultraproduct_germs_and_hyperfilter.map_ofReal_preserves rk.1
  have q : ∀ i φ, filtration_structure_filtration_weight_decomposition D φ → ∀ v, φ ((exp (ad D.L ℝ Y) * k).map ofReal ^ i *ᵥ v) = φ ((k ^ i).map ofReal *ᵥ v) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro φ f v
      rw [pow_succ', pow_succ', Z.ultraproduct_germs_and_hyperfilter.map_ofReal_mul_local_invertibility_and_analytic_estimates k, ← mulVec_mulVec, ← mulVec_mulVec, ← ih _ (f.comp ((isUnit_iff_isUnit_det _).2 a.1) a.2)]
      generalize (exp (ad D.L ℝ Y) * k).map ofReal ^ i *ᵥ v = w
      rw [Z.ultraproduct_germs_and_hyperfilter.map_ofReal_mul_local_invertibility_and_analytic_estimates, ← mulVec_mulVec, f.replace_form]
  exact ⟨m, m0, fun φ f v => by rw [q m φ f, ← h, f.replace_form]⟩
lemma divisibility_3_vanishing {σ : Type} (d : ℕ) (w : MvPolynomial σ ℤ) (h : ¬ 3 ∣ d) (k : ∀ i, ∃ b, d ^ i • w = 3 ^ i • b) : w = 0 := by
  ext m
  obtain ⟨b, e⟩ := k (w.coeff m).natAbs
  replace e := (MvPolynomial.coeff_smul m _ w).symm.trans ((congrArg (·.coeff m) e).trans (MvPolynomial.coeff_smul m _ b))
  rw [nsmul_eq_mul, nsmul_eq_mul] at e
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((Nat.isCoprime_iff_coprime.2 ((Nat.prime_three.coprime_iff_not_dvd.2 h).pow _
    _)).dvd_of_dvd_mul_left ⟨_, e⟩) (by rw [Int.natAbs_natCast]; exact Nat.lt_pow_self (by norm_num))
lemma level3_element_fixes_z {Λ : Type} [AddCommGroup Λ] (s : ∀ (d : ℕ) (w : Λ), ¬ 3 ∣ d → (∀ i, ∃ b, d ^ i • w = 3 ^ i • b) → w = 0)
    (t : ∀ w : Λ, 3 • w = 0 → w = 0) (P : Λ) (m : ℕ) :
    0 < m → ∀ N T : AddMonoid.End Λ, T = 1 + 3 • N → (T ^ m) P = P → 3 • N P = 0 := by
  have key : ∀ (d : ℕ) (S : AddMonoid.End Λ) w, ¬ 3 ∣ d → (d : AddMonoid.End Λ) w + 3 • S w = 0 → w = 0 := fun d S w h e =>
    s d w h fun i => ⟨((-S) ^ i) w, by
      rw [AddMonoid.End.natCast_apply] at e
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', mul_smul, ih, smul_comm, ← map_nsmul _ d, eq_neg_of_add_eq_zero_left e, ← smul_neg, map_nsmul, ← mul_smul]
        rfl⟩
  induction m using Nat.strong_induction_on with | _ m ih =>
  rintro m0 N _ rfl h
  by_cases c : 3 ∣ m
  · obtain ⟨e, rfl⟩ := c
    rw [pow_mul] at h
    exact key 1 (N + N * N) _ (by norm_num) (t _ (ih e (by omega) (by omega) (((1 : ℕ) + 3 • (N + N * N)) * 3 • N) _
      (by rw [Nat.cast_one]; noncomm_ring) h))
  obtain ⟨S, e⟩ : ∃ S, (1 + 3 • N) ^ m = 1 + (m + 3 • S) * 3 • N := by
    clear ih m0 h c
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih => exact ih.elim fun S e => ⟨S + N * (m + 3 • S), by rw [pow_succ', e, Nat.cast_succ]; noncomm_ring⟩
  rw [e] at h
  exact key m S _ c (add_eq_left.1 h)
lemma span_element_scaling {σ : Type} (Q : MvPolynomial σ ℚ) : ∃ (d : ℕ) (P : MvPolynomial σ ℤ), d ≠ 0 ∧ ∀ v : σ → ℂ, aeval v P = d * aeval v Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, .C a.num, a.den_ne_zero, fun v => by simp [Rat.cast_def, mul_div_cancel₀]⟩
  | add P Q a b =>
    obtain ⟨⟨d, P, d0, a⟩, e, Q, e0, b⟩ := a, b
    exact ⟨d * e, e * P + d * Q, mul_ne_zero d0 e0, fun v => by simp only [map_add, map_mul, map_natCast, a, b, Nat.cast_mul]; ring⟩
  | mul_X P i a =>
    obtain ⟨d, P, d0, a⟩ := a
    exact ⟨d, P * X i, d0, fun v => by simp only [map_mul, aeval_X, a, mul_assoc]⟩
lemma element_of_3_profinite_implies_unitary {γ : gl_int D.n} (g : γ ∈ D.tag_of 3) : is_invariant_element D (matrix_degree_bounded.map_int_to_rat γ.1) := eval_invariant_via_complex_embedding (Rat.castHom ℂ) fun Q i v => by
  obtain ⟨m, m0, h⟩ := affine_transform (Z.ultraproduct_germs_and_hyperfilter.congruence_element_maps_to_group (((field_property_instance D 3).1 γ).1 g).1)
  obtain ⟨d, P, d0, e⟩ := span_element_scaling Q
  choose G hG using unit_in_set_implies_coprime g
  let T := aeval (R := ℤ) (γ.1.map MvPolynomial.C *ᵥ X : vec_2 D.n (MvPolynomial (Fin D.n) ℤ))
  have t : ∀ P, ∃ P', T P = P + 3 • P' := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨0, by simp⟩
    | add P Q a b => obtain ⟨⟨P', a⟩, Q', b⟩ := a, b; exact ⟨P' + Q', by rw [map_add, a, b, smul_add]; abel⟩
    | mul_X P i a =>
      obtain ⟨P', a⟩ := a
      have : T (X i) = X i + 3 * ∑ j, .C (G i j) * X j := by
        simp only [T, aeval_X, mulVec, dotProduct, map_apply, fun j => sub_eq_iff_eq_add'.1 (hG i j)]
        simp [add_mul, Finset.sum_add_distrib, one_apply, Finset.mul_sum, mul_assoc]
      exact ⟨P' * T (X i) + P * ∑ j, .C (G i j) * X j, by rw [map_mul, a, add_mul, smul_mul_assoc, smul_add, this]; ring⟩
  choose N hN using t
  let N' : AddMonoid.End (MvPolynomial (Fin D.n) ℤ) := AddMonoidHom.mk' N fun a b => smul_right_injective _ three_ne_zero
    (add_left_cancel (a := a + b) ((hN _).symm.trans (by simp only [map_add, hN a, hN b, smul_add]; abel)))
  obtain ⟨T', hT⟩ : ∃ T' : AddMonoid.End (MvPolynomial (Fin D.n) ℤ), ∀ P, T' P = T P := ⟨T.toRingHom.toAddMonoidHom, fun _ => rfl⟩
  have k : ∀ v P, aeval v (T P) = aeval (gl_int_to_matrix_R ℂ γ *ᵥ v) P := fun v P =>
    (MvPolynomial.comp_aeval_apply _ (aeval v) P).trans (congrArg (aeval · P) (eval2_hom_linear_map_identity (algebraMap ℤ ℂ) _ v))
  have k' : ∀ (i : ℕ) v, aeval v ((T' ^ i) P) = aeval (gl_int_to_matrix_R ℂ γ ^ i *ᵥ v) P := fun i => by
    induction i with
    | zero => simp
    | succ i ih => exact fun v => by rw [pow_succ', pow_succ, ← mulVec_mulVec, ← ih, ← k, ← hT]; rfl
  have z : 3 • N P = 0 := level3_element_fixes_z divisibility_3_vanishing (fun w h => (smul_eq_zero.1 h).resolve_left three_ne_zero) P m m0 N' T'
    (AddMonoidHom.ext fun P => (hT P).trans (hN P)) (MvPolynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective
      (MvPolynomial.funext fun v => by
        rw [MvPolynomial.eval_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def, k', e, e,
          ← show (gl_int_to_matrix_R ℝ γ).map ofReal = gl_int_to_matrix_R ℂ γ from Matrix.ext fun _ _ => Complex.ofReal_intCast _]
        exact congrArg _ (h _ (aeval_is_ad_invariant i) v)))
  have := k v P
  rw [hN, z, add_zero, e, e] at this
  rw [show (matrix_degree_bounded.map_int_to_rat γ.1).map (Rat.castHom ℂ) = gl_int_to_matrix_R ℂ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 d0) this).symm
lemma at_4 {T : Submodule ℝ (vec_2 D.n ℝ)} {c : vec_2 D.n ℝ} (m : c ∈ D.X) (t : c ∈ T) (h : ∀ y, y ∈ T ↔ ∀ x ∈ T, ad D.L ℝ x *ᵥ y = 0) :
    ∃ a ∈ T, ∀ v, ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ v = 0 → v ∈ T := by
  have cm : ∀ a ∈ T, ∀ b ∈ T, Commute (ad D.L ℝ a) (ad D.L ℝ b) := fun a p b q => sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, (h b).1 q a p, ad_zero_simultaneous_diagonalization_lie])
  obtain ⟨a, p, basis_product⟩ := (measure fun a => Module.finrank ℝ (LinearMap.ker (ad D.L ℝ a).mulVecLin)).wf.has_min T ⟨c, t⟩
  have sk : ∀ v, ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ v = 0 → ad D.L ℝ a *ᵥ v = 0 := fun v z => by_contra fun o =>
    ((posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L m)).dotProduct_mulVec_pos o).ne' (by
      rw [star_trivial, neg_j_times_tau, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, ad_skew_orthogonality, mulVec_mulVec _ (ad D.L ℝ a), left_mult_conjugation,
        ((Commute.one_right _).add_right (((cm a p c t).pow_right 2).smul_right _)).eq, ← mulVec_mulVec, z]
      simp)
  refine ⟨a, p, fun v z => (h v).2 fun b q => ?_⟩
  let f := fun x => LinearMap.toContinuousLinearMap ((ad D.L ℝ x).mulVecLin ∘ₗ (LinearMap.range (ad D.L ℝ a).mulVecLin).subtype)
  have matrix_entry_bound_conjTranspose : Continuous fun s : ℝ => f a + s • f b := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨s, s1, s0⟩ := ((((matrix_entry_bound_conjTranspose.tendsto' 0 (f a) ((congrArg (f a + ·) (zero_smul ℝ _)).trans (add_zero _))).eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds ((injective_iff_map_eq_zero _).2 (by
      rintro ⟨_, w, rfl⟩ k
      exact Subtype.ext (sk w k))))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have r := add_mem p (T.smul_mem s q)
  have e := Submodule.eq_of_le_of_finrank_le (S₁ := LinearMap.ker (ad D.L ℝ (a + s • b)).mulVecLin) (fun w k =>
    congrArg Subtype.val ((injective_iff_map_eq_zero _).1 s1 ⟨_, w, rfl⟩ (by
      change ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ w + s • ad D.L ℝ b *ᵥ ad D.L ℝ a *ᵥ w = 0
      rw [← smul_mulVec, ← add_mulVec, ← ad_smul_linear_bilinear_symplectic_bounds, ← ad_additive_adjoint_structure_constants, mulVec_mulVec, (cm _ r a p).eq, ← mulVec_mulVec,
        show ad D.L ℝ (a + s • b) *ᵥ w = 0 from k, mulVec_zero]))) (not_lt.1 (basis_product _ r))
  have k : ad D.L ℝ (a + s • b) *ᵥ v = 0 := e.ge (sk v z)
  rw [ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, sk v z, zero_add, smul_mulVec] at k
  exact (smul_eq_zero.1 k).resolve_left s0
lemma eval_shift_hom {𝔱 : nat_le_mul_class D.n} {c : vec_2 D.n ℝ} (A : D.good_sequence_properties 𝔱 c) (h : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) {g : sq_matrix D.n ℂ} (u : IsUnit g)
    (a : parabolic_automorphism_structure D.L g) (f : ∀ t ∈ 𝔱, g *ᵥ unit_conjugate (int_to_rat_coe t) = unit_conjugate (int_to_rat_coe t)) (Q) (i : structure_involution_properties D Q) (v : vec_2 D.n ℂ) : aeval (g *ᵥ v) Q = aeval v Q := by
  have h' : ∀ y, y ∈ real_span_lie 𝔱 ↔ ∀ x ∈ real_span_lie 𝔱, ad D.L ℝ x *ᵥ y = 0 := fun y => by
    rw [← mem_span_iff_ad_zero, show D.exists_commute 𝔱 = 𝔱 from Submodule.ext fun z => by simp only [mem_iff_ad_zero, h z, ad_antisymmetric_simultaneous_diagonalization_lie z, neg_eq_zero]]
  obtain ⟨b, m, r⟩ := at_4 A.1 A.2.2 h'
  obtain ⟨π, hπ⟩ := (real_span_lie 𝔱).subtype.exists_leftInverse_of_injective (real_span_lie 𝔱).ker_subtype
  obtain ⟨l, l1, choice_q_H_pi_bound⟩ := strict_fderiv_exp_composition_simultaneous_diagonalization_lie (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) (LinearMap.toMatrix' ((real_span_lie 𝔱).subtype ∘ₗ π)) b
  simp only [LinearMap.toMatrix'_mulVec, ← ad_eq_linear_map] at l1 choice_q_H_pi_bound
  have e := choice_q_H_pi_bound.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero _).2 fun w z => by
      replace z := (l1 w).symm.trans z
      have k := congrArg (ad D.L ℝ b *ᵥ ·) z
      simp only [mulVec_add, mulVec_zero] at k
      rw [show ad D.L ℝ b *ᵥ ((real_span_lie 𝔱).subtype ∘ₗ π) w = 0 from (h' _).1 (π w).2 b m, zero_add, ad_antisymmetric_simultaneous_diagonalization_lie w, mulVec_neg, neg_eq_zero] at k
      rw [(h' b).1 m w (r w k), add_zero] at z
      exact (congrArg Subtype.val (LinearMap.congr_fun hπ ⟨w, r w k⟩)).symm.trans z)))
  have f' : ∀ t ∈ real_span_lie 𝔱, g *ᵥ unit_conjugate t = unit_conjugate t := fun t k => (real_span_le_iff (W := LinearMap.eqLocus (g.mulVecLin.restrictScalars ℝ ∘ₗ real_to_complex_linear_map_simultaneous_diagonalization_lie _) (real_to_complex_linear_map_simultaneous_diagonalization_lie _))).2 f k
  have o : ∀ᶠ w in map (fun v => exp (ad D.L ℝ v) *ᵥ (b + ((real_span_lie 𝔱).subtype ∘ₗ π) v)) (𝓝 0), aeval (g *ᵥ unit_conjugate w) Q = aeval (unit_conjugate w) Q :=
    eventually_map.2 (.of_forall fun w => by
      rw [mat_vec_mul_commutes_real_embedding]
      exact (((aeval_is_ad_invariant i).comp u a).replace_form _ _).trans ((congrArg (aeval · Q) (f' _ (add_mem m (π w).2))).trans ((aeval_is_ad_invariant i).replace_form _ _).symm))
  rw [e] at o
  obtain ⟨z, ε, e0, o⟩ : ∃ z, ∃ ε > 0, ∀ w ∈ Metric.ball z ε, aeval (g *ᵥ unit_conjugate w) Q = aeval (unit_conjugate w) Q :=
    ⟨_, Metric.eventually_nhds_iff_ball.1 o⟩
  have k : ∀ x : vec_2 D.n ℂ, eval x (aeval (g.map MvPolynomial.C *ᵥ X) Q - aeval X Q) = aeval (g *ᵥ x) Q - aeval x Q := fun x => by
    rw [map_sub, aeval_eigenvalue_map, aeval_eigenvalue_map]
    exact congrArg₂ (aeval · Q - aeval · Q) (eval2_hom_linear_map_identity (RingHom.id ℂ) g x) (funext MvPolynomial.eval_X)
  refine sub_eq_zero.1 ((k v).symm.trans ((congrArg (eval v) (MvPolynomial.funext_set (q := 0) (fun i => ofReal '' Metric.ball (z i) ε)
    (fun i => (infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ e0)).image Complex.ofReal_injective.injOn) fun x hx => ?_)).trans (map_zero _)))
  choose w w_of_EE_identity w_of_WEx_identity using fun i => hx i trivial
  rw [k, ← show unit_conjugate w = x from funext w_of_WEx_identity, o w ((dist_pi_lt_iff e0).2 w_of_EE_identity), sub_self, map_zero]

theorem exists_g_scalar_multiple (to_function : ring_homomorphism_properties) : invariance_axiom := fun D C p hp => ⟨fun _ => element_of_3_profinite_implies_unitary, fun 𝔱 c A h => ⟨fun δ i f => eval_invariant_via_complex_embedding (Rat.castHom ℂ) (eval_shift_hom A h
  (((isUnit_iff_isUnit_det δ).2 (det_unit_of i)).map (Rat.castHom ℂ).mapMatrix) (ad_intertwining_map _ i.2.2.1) fun t m =>
    (ring_hom_map_matVec_mul (Rat.castHom ℂ) δ t).symm.trans (congrArg _ (f t m))), fun σ w y y' a m k => by
  obtain ⟨b, hb⟩ := compatible_family_gives_truncation (p := p) m
  have ad_orthogonality := twist_scalar_is_lie_element (mk_iff.2 ⟨w, m, hb⟩)
  obtain ⟨e⟩ := diophantine_valuation_approximation.ultrametric_frobenius_embedding.lift_map_ring_equiv_compat p
  let j := e.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p])
  have ib : is_invariant_element D (pos_sqrt_matrix b) := eval_invariant_via_complex_embedding j (eval_shift_hom A h (g := b.map (j.comp PadicInt.Coe.ringHom)) (ad_orthogonality.1.map (RingHom.mapMatrix _))
    (ad_intertwining_map _ ad_orthogonality.2) fun t ht => by
      obtain ⟨d, T, -, d0, hT, -⟩ := exists_common_denominator_for_two_vectors t t
      have z := to_function D C σ c w m T (by
        rw [ad_antisymmetric_simultaneous_diagonalization_lie, mem_span_iff_ad_zero.1 ((show D.exists_commute 𝔱 = 𝔱 from Submodule.ext fun z => by
          simp only [mem_iff_ad_zero, h z, ad_antisymmetric_simultaneous_diagonalization_lie z, neg_eq_zero]).symm ▸ A.2.2) _ (coe_mem_real_span (hT ▸ 𝔱.smul_mem _ ht)), neg_zero])
      have integer_matrix_one : b *ᵥ (Int.castRingHom _ ∘ T) = Int.castRingHom _ ∘ T := funext fun i => PadicInt.ext_of_toZModPow.1 fun l => by
        refine (congrFun (ring_hom_map_matVec_mul (PadicInt.toZModPow l) b _) i).trans ?_
        rw [← gamma_existence_2, hb, show PadicInt.toZModPow l ∘ Int.castRingHom ℤ_[p] ∘ T = Int.castRingHom _ ∘ T from funext fun i =>
          map_intCast _ _, matrix_int_to_zmod, ← ring_hom_map_matVec_mul]
        exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (z _ i linear_map_lift)).symm.trans (map_intCast _ _).symm
      have total_scale := (ring_hom_map_matVec_mul (j.comp PadicInt.Coe.ringHom) b _).symm.trans (congrArg _ integer_matrix_one)
      rw [show j.comp PadicInt.Coe.ringHom ∘ Int.castRingHom ℤ_[p] ∘ T = (d : ℂ) • unit_conjugate (int_to_rat_coe t) from funext fun i =>
        (map_intCast _ _).trans (by simpa [cast_vec_int_to_rat, unit_conjugate, int_to_rat_coe] using congrArg (Rat.cast : ℚ → ℂ) (congrFun hT i)), mulVec_smul] at total_scale
      exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') total_scale)
  have ap : ∀ l, ∃ β ∈ D.tag_of 3, gamma_existence_2 l (over_implies β.1 * b) = gamma_existence_2 l a := fun l => by
    obtain ⟨u, k', -⟩ := id k
    obtain ⟨c', v, v1, v2⟩ := (transfer_from_class C).tot _ σ y y' u (three_p_pow_j_pos (p := p) (j := l)) (dvd_mul_right _ _) k' c A.1
    obtain ⟨β, g, -, r⟩ := (transfer_from_class C).map_submodule_by_linear m (one_mem _) ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one c).symm ▸ v1 :)
    have := r _ (three_p_pow_j_pos (p := p) (j := l))
    rw [Units.val_one, mul_one] at this
    exact ⟨β, g, by rw [lift_matches_truncation k k' three_p_pow_j_pos (dvd_mul_left _ _) (relation_M_transitive (relation_M_symmetric v2) this), map_mul, map_mul, proj_int_eq_lift,
      lift_matches_truncation (mk_iff.2 ⟨w, m, hb⟩) m three_p_pow_j_pos (dvd_mul_left _ 3) congruent_mod_N_refl]⟩
  choose β g r using ap
  have t : Tendsto (fun l => over_implies (β l).1 * b) atTop (𝓝 a) := tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun k' =>
    tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_order.2 ⟨fun _ c => .of_forall fun _ => c.trans_le (norm_nonneg _), fun ε e =>
      (truncation_separates_points e).elim fun l q => (eventually_ge_atTop l).mono fun i c => q _ _ (truncation_monotone_p_adic_approximation_lemmas c (r i)) k k'⟩)
  refine eval_invariant_implies_unitary fun Q i x => ?_
  have c : Continuous fun g : sq_matrix D.n ℤ_[p] => aeval (pos_sqrt_matrix g *ᵥ x) Q := by
    simp only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    exact (MvPolynomial.continuous_eval _).comp ((continuous_id.matrix_map continuous_subtype_val).matrix_mulVec continuous_const)
  refine tendsto_nhds_unique_of_eventuallyEq ((c.tendsto a).comp t) tendsto_const_nhds (.of_forall fun l => ?_)
  refine Eq.trans (congrArg (aeval · Q) ?_) ((element_of_3_profinite_implies_unitary (g l) Q i _ (Rat.castHom ℚ_[p]) _).trans (ib Q i _ (RingHom.id _) x))
  rw [mulVec_mulVec]
  exact congrArg (· *ᵥ x) ((Matrix.map_mul (f := PadicInt.Coe.ringHom)).trans (congrArg (· * _) (Matrix.ext fun _ _ =>
    (map_intCast PadicInt.Coe.ringHom _).trans (Rat.cast_intCast _).symm)))⟩⟩

end almost_complex_lattice_automorphic.p_adic_galois_framework.M

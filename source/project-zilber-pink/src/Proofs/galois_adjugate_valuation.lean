import Proofs.p_adic_reduction_map

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry OpSubgroupStructure Eqv map_int_to_rat is_clearable_by_scaling)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p n : ℕ}
theorem hom_composition_action (α β : sq_matrix D.n ℚ) (y : vec_2 D.n ℝ) : matrix_degree_bounded.transpose_2 (α * β) y = matrix_degree_bounded.transpose_2 α (matrix_degree_bounded.transpose_2 β y) := by
  unfold matrix_degree_bounded.transpose_2
  rw [mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))
theorem hom_identity_action (y : vec_2 D.n ℝ) : matrix_degree_bounded.transpose_2 (1 : sq_matrix D.n ℚ) y = y := by
  unfold matrix_degree_bounded.transpose_2
  rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem hom_one_x : D.Hom D 1 := ⟨fun x => by simp, fun y h => show matrix_degree_bounded.transpose_2 1 y ∈ D.X by rwa [hom_identity_action]⟩
theorem hom_compose {α β : sq_matrix D.n ℚ} (a : D.Hom D α) (b : D.Hom D β) : D.Hom D (α * β) :=
  ⟨fun x => by rw [Matrix.mul_assoc, b.1, ← Matrix.mul_assoc, a.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y h => show matrix_degree_bounded.transpose_2 (α * β) y ∈ D.X by rw [hom_composition_action]; exact a.2 _ (b.2 y h)⟩
theorem positive_d : matrix_degree_bounded.multiplier_structure D D 1 1 := ⟨one_pos, hom_one_x, 1, hom_one_x, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem adjugate_mul_vec_compat {α : sq_matrix D.n ℚ} (a : D.Hom D α) (x z : vec_2 D.n ℚ) : ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ z = α *ᵥ ad D.L ℚ x *ᵥ z := by
  rw [mulVec_mulVec, mulVec_mulVec, a.1]
theorem span_map_eq_map_span (β : sq_matrix D.n ℚ) {U : nat_le_mul_class D.n} {y : vec_2 D.n ℝ} (h : y ∈ real_span_lie U) : matrix_degree_bounded.transpose_2 β y ∈ real_span_lie (U.map β.mulVecLin) := by
  refine (Submodule.span_le (p := (real_span_lie (U.map β.mulVecLin)).comap (β.map (Rat.cast : ℚ → ℝ)).mulVecLin)).2 ?_ h
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.subset_span ⟨_, ⟨x, hx, rfl⟩, funext fun i => RingHom.map_mulVec (Rat.castHom ℝ) β x i⟩
variable {α β δ δ' : sq_matrix D.n ℚ} {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℝ}
theorem is_maximal_toroidal_subalgebra.map (h : is_maximal_toroidal_subalgebra D 𝔱 x) (b : D.Hom D β) (e : β * α = 1) (e' : α * β = 1) :
    is_maximal_toroidal_subalgebra D (𝔱.map β.mulVecLin) (matrix_degree_bounded.transpose_2 β x) := by
  refine ⟨⟨b.2 x h.1.1, ?_, span_map_eq_map_span β h.1.2.2⟩, fun z => ⟨?_, fun k => ⟨α *ᵥ z, (h.2 _).2 fun a ha => ?_, ?_⟩⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    exact ⟨_, h.1.2.1 a ha a' ha', (adjugate_mul_vec_compat b a a').symm⟩
  · rintro ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    exact (adjugate_mul_vec_compat b a' a).trans (by rw [(h.2 a).1 ha a' ha', mulVec_zero])
  · have := adjugate_mul_vec_compat b a (α *ᵥ z)
    rw [mulVec_mulVec z β α, e, one_mulVec, show ad D.L ℚ (β *ᵥ a) *ᵥ z = 0 from k _ ⟨a, ha, rfl⟩] at this
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← e', ← mulVec_mulVec, ← this, mulVec_zero]
  · show β *ᵥ α *ᵥ z = z
    rw [mulVec_mulVec, e, one_mulVec]
theorem is_toroidal_homomorphism.map (h : is_toroidal_homomorphism D 𝔱 δ) (a : D.Hom D α) (b : D.Hom D β) (e : β * α = 1) (e' : α * β = 1) :
    is_toroidal_homomorphism D (𝔱.map β.mulVecLin) (β * δ * α) := by
  refine ⟨hom_compose (hom_compose b h.1) a, ?_, ?_⟩
  · rw [det_mul, det_mul, mul_right_comm, ← det_mul, e, det_one, one_mul]
    exact h.2.1
  · rintro _ ⟨z, hz, rfl⟩
    show _ *ᵥ β *ᵥ z = β *ᵥ z
    rw [mulVec_mulVec, Matrix.mul_assoc, e', Matrix.mul_one, ← mulVec_mulVec, h.2.2 z hz]
theorem is_toroidal_homomorphism.mul (h : is_toroidal_homomorphism D 𝔱 δ) (h' : is_toroidal_homomorphism D 𝔱 δ') : is_toroidal_homomorphism D 𝔱 (δ * δ') := ⟨hom_compose h.1 h'.1,
  det_mul δ δ' ▸ mul_ne_zero h.2.1 h'.2.1, fun a ha => by rw [← mulVec_mulVec, h'.2.2 a ha, h.2.2 a ha]⟩
theorem is_toroidal_homomorphism.pow (h : is_toroidal_homomorphism D 𝔱 δ) (k : ℕ) : is_toroidal_homomorphism D 𝔱 (δ ^ k) := by
  induction k with
  | zero => exact pow_zero δ ▸ ⟨hom_one_x, by simp, fun a _ => one_mulVec a⟩
  | succ k ih => exact pow_succ δ k ▸ ih.mul h
def matrix_conjugate {R : Type} [Ring R] {a b : R} (e : b * a = 1) (e' : a * b = 1) : R →+* R where
  toFun z := b * z * a
  map_one' := by rw [mul_one, e]
  map_mul' z z' := by simp only [mul_assoc]; rw [← mul_assoc a b, e', one_mul]
  map_zero' := by simp
  map_add' z z' := by rw [mul_add, add_mul]
theorem is_integral_of_power {R : Type} [Ring R] {z : R} {k : ℕ} (hk : 0 < k) (h : IsIntegral ℤ (z ^ k)) : IsIntegral ℤ z :=
  let ⟨f, m, e⟩ := h
  ⟨Polynomial.expand ℤ k f, m.expand hk, by rw [← Polynomial.aeval_def, Polynomial.expand_aeval]; exact e⟩
theorem is_clearable_by_scaling.mul {N : ℕ} {γ : sq_matrix n ℚ} (h : is_clearable_by_scaling N γ) {k : ℕ} (hk : 0 < k) : is_clearable_by_scaling (k * N) γ := by
  obtain ⟨h0, h1, A, B, a, b⟩ := h
  have : ∀ A : sq_matrix n ℤ, map_int_to_rat ((k : ℤ) • A) = (k : ℚ) • map_int_to_rat A := fun A => Matrix.ext fun i j => by
    simp only [map_int_to_rat, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  exact ⟨Nat.mul_pos hk h0, h1, (k : ℤ) • A, (k : ℤ) • B, by rw [this, a, smul_smul, Nat.cast_mul],
    by rw [this, b, smul_smul, Nat.cast_mul]⟩
theorem coprime_scalar_reduction (hp : p.Prime) {N E : ℕ} {γ : sq_matrix n ℚ} {A : sq_matrix n ℤ} (h0 : 0 < N) (a : map_int_to_rat A = (N : ℚ) • γ) (hE : N ≤ p ^ E)
    (h : ∀ q : primes_neq_p p, norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p γ)) : ∃ B, map_int_to_rat B = ((p ^ E : ℕ) : ℚ) • γ := by
  have : ∀ i j, ∃ k, p ^ E = (γ i j).den * k := fun i j => by
    have h1 := Nat.eq_prime_pow_of_unique_prime_dvd (p := p) (γ i j).den_ne_zero fun {l} hl e => by_contra fun e' =>
      norm_le_one_denominator_coprime (h ⟨⟨l, hl⟩, e'⟩ i j) e
    have h2 : γ i j = Rat.divInt (A i j) N := by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h0.ne'), mul_comm]
      exact (congrFun (congrFun a i) j).symm
    have h3 : (γ i j).den ≤ N := Nat.le_of_dvd h0 (Int.natCast_dvd_natCast.1 (h2 ▸ Rat.den_dvd _ _))
    rw [h1] at h3 ⊢
    exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).1 (h3.trans hE))
  choose k hk using this
  refine ⟨.of fun i j => (γ i j).num * k i j, Matrix.ext fun i j => ?_⟩
  simp only [map_int_to_rat, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, of_apply, Int.cast_mul, Int.cast_natCast,
    ← Rat.mul_den_eq_num]
  rw [hk i j, Nat.cast_mul]
  ring
theorem inverse_mod_p_unique {γ : sq_matrix n ℚ} (h : γ.det ≠ 0) {a : sq_matrix n (contraction_like_map p)} (e : semiconj_map p γ * a = 1) : semiconj_map p γ⁻¹ = a := by
  rw [← Matrix.mul_one (semiconj_map p γ⁻¹), ← e, ← Matrix.mul_assoc, ← map_preserves_multiplication_p_adic_valuation_galois_2, nonsing_inv_mul _ (Ne.isUnit h), map_preserves_one_p_adic_valuation_galois_2, Matrix.one_mul]

theorem main_result_p_adic_valuation_galois_2_4 {C : D.galois_descent_data_approximation_admissibility} {v : rule_entry p} [Fact p.Prime] {r₀ c F E N₀ d₀ : ℕ} {y : vec_2 D.n ℝ} {u : ℕ → sq_matrix D.n ℤ} {w : ℕ → gl_int D.n}
    {γ γ' a w' : sq_matrix D.n (contraction_like_map p)} {δ₀ : sq_matrix D.n ℚ} (hr : OpSubgroupStructure p (3 * r₀)) (hu : structure_good_function u γ) (hw : structure_good_function (fun M => (w M).1) w')
    (e : γ * γ' = 1) (hγ : ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 γ') (e₁ : a * w' = 1) (ha : ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 a) (m : is_maximal_toroidal_subalgebra D 𝔱 x)
    (ta : ∀ z ∈ 𝔱, γ *ᵥ w' *ᵥ combined_param p z = w' *ᵥ combined_param p z) (i₀ : is_toroidal_homomorphism D 𝔱 δ₀) (n₀ : is_clearable_by_scaling N₀ δ₀) (fx : ∀ z, δ₀ *ᵥ z = z ↔ z ∈ 𝔱)
    (sep : (minpoly ℚ δ₀).Separable ∧ D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱)
    (den : ∀ δ (N : ℕ), is_toroidal_homomorphism D 𝔱 δ → 0 < N → IsIntegral ℤ ((N : ℚ) • δ) → ∃ d ≤ d₀, is_clearable_by_scaling (d * N) δ)
    (i : is_toroidal_homomorphism D 𝔱 δ) (int : IsIntegral ℤ ((p : ℚ) ^ c • δ)) (hF : 0 < F) (lift_upper_half_plane : w' * semiconj_map p (δ ^ F) = γ ^ (c * F) * w')
    (g_inverse_lipschitz : ∀ q : primes_neq_p p, q.1.1 ∣ 3 * r₀ → (w' * semiconj_map p δ).map (· q) = (γ ^ c * w').map (· q))
    (st : ∀ M, OpSubgroupStructure p M → w M ∈ D.tag_of 3 ∧ frobenius_lift_framework.matrix_reduction_relation C v E M y (multiplicative_action_instance (w M) x) ∧ frobenius_lift_framework.matrix_reduction_relation C v E M (multiplicative_action_instance (w M) x) y)
    (b₁ : N₀ ≤ E) (b₂ : d₀ * p ^ c ≤ E) (b₃ : d₀ + (c + 1) * F ≤ E) : uniform_diophantine_structural_data.germ_data_structure C v r₀ y u c E F x w 𝔱 δ₀ δ := by
  have hp : p.Prime := Fact.out
  have e₂ : w' * a = 1 := mul_eq_one_comm.1 e₁
  have key : ∀ M (k : ℕ) (z : sq_matrix D.n ℚ) (q : primes_neq_p p), OpSubgroupStructure p M → (w' * semiconj_map p z).map (· q) = (γ ^ k * w').map (· q) →
      norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p z) ∧ norm_bounded_by_p_adic_valuation_galois_2 q ‖(M : ℚ_[q.1.1])‖ (semiconj_map p (map_int_to_rat (w M).1 * z) - semiconj_map p (map_int_to_rat (u M ^ k * (w M).1))) := fun M k z q l h => by
    have h0 : norm_bounded_by_p_adic_valuation_galois_2 q ‖(M : ℚ_[q.1.1])‖ (w' * semiconj_map p z - γ ^ k * w') := fun i j => by
      exact (norm_eq_zero.2 (sub_eq_zero.2 (congrFun (congrFun h i) j))).trans_le (norm_nonneg _)
    have h1 : norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p z) := by
      rw [← Matrix.one_mul (semiconj_map p z), ← e₁, Matrix.mul_assoc]
      exact (ha q).hasDeriv_mul_eventuallyEq (h0.integral_of_close_and_integral (nat_le_pow_T q M) ((hu.int.pow k).hasDeriv_mul_eventuallyEq hw.int))
    have h2 := equiv_iff_valuation.1 (hw M l.1 l.2.2) q
    refine ⟨h1, ?_⟩
    rw [mul_integral_extension_automorphism_2, int_map_pow_eq_pow, map_preserves_multiplication_p_adic_valuation_galois_2, map_preserves_multiplication_p_adic_valuation_galois_2, map_pow_eq_pow_p_adic_valuation_galois_2_3]
    exact ((h2.sandwich_mul_distrib (integral_zero_diff (norm_nonneg _)) (norm_nonneg _) (int_reduction_norm_bounded _) h1).trans h0).trans
      (((equiv_iff_valuation.1 (hu M l.1 l.2.2) q).integral_pow_diff (norm_nonneg _) (int_reduction_norm_bounded _) hu.int k).sandwich_mul_distrib h2 (norm_nonneg _)
        ((int_reduction_norm_bounded _).pow k) hw.int).symm
  refine ⟨⟨m.1, m.2, fun z => (fx z).symm⟩, ⟨i₀.1, N₀, b₁, n₀⟩, sep, fun M l => ⟨(st M l).1, fun M' l' d => ?_⟩,
    ⟨hF, by nlinarith, i.1, i.2.2, ?_, ?_, int, fun M l => equiv_from_data l.1 (equiv_iff_valuation.2 fun q => (key M _ _ q l (by rw [lift_upper_half_plane])).2)⟩,
    fun j => ?_, fun M l => (st M l).2, fun M l z hz k => ?_⟩
  · exact eqv_implies_congruent_mod l.1 l.2.2 (equiv_iff_valuation.2 fun q => (equiv_iff_valuation.1 (hw M l.1 l.2.2) q).trans
      ((equiv_iff_valuation.1 (hw M' l'.1 l'.2.2) q).mono (norm_monotone_divisibility q d)).symm)
  · obtain ⟨d, h1, h2⟩ := den δ (p ^ c) i (pow_pos hp.pos c) (by exact_mod_cast int)
    exact ⟨_, (Nat.mul_le_mul_right _ h1).trans b₂, h2⟩
  · obtain ⟨d, h1, h2, h3, A, B, hA, hB⟩ := den (δ ^ F) (p ^ (c * F)) (i.pow F) (pow_pos hp.pos _)
      (by rw [Nat.cast_pow, pow_mul, ← smul_pow]; exact int.pow F)
    have h4 : d * p ^ (c * F) ≤ p ^ E := (Nat.mul_le_mul_right _ (Nat.lt_pow_self hp.one_lt).le).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by nlinarith))
    obtain ⟨A', hA'⟩ := coprime_scalar_reduction hp h2 hA h4 fun q => (key _ _ _ q hr (by rw [lift_upper_half_plane])).1
    obtain ⟨B', hB'⟩ := coprime_scalar_reduction hp h2 hB h4 fun q => by
      rw [inverse_mod_p_unique h3 (a := a * γ' ^ (c * F) * w') (mul_eq_one_comm.1 (by
        rw [Matrix.mul_assoc, lift_upper_half_plane, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ w',
          ← (show Commute γ' γ from (mul_eq_one_comm.1 e).trans e.symm).mul_pow, mul_eq_one_comm.1 e, one_pow,
          Matrix.one_mul, e₁]))]
      exact ((ha q).hasDeriv_mul_eventuallyEq ((hγ q).pow _)).hasDeriv_mul_eventuallyEq hw.int
    exact ⟨pow_pos hp.pos E, h3, A', B', hA', hB'⟩
  · have l : OpSubgroupStructure p ((3 * r₀) ^ (j + 1)) := ⟨pow_pos hr.1 _, hr.2.1.trans (dvd_pow_self _ j.succ_ne_zero), hr.2.2.pow_left _⟩
    obtain ⟨d, A, -, h1, h2⟩ := integral_clearing_denominators {q : primes_neq_p p | q.1.1 ∣ 3 * r₀} l.1 fun q hq => map_sub_eq_sub_map _ _ ▸ (key _ c δ q l (g_inverse_lipschitz q hq)).2
    refine ⟨d, A, Nat.coprime_of_dvd fun k hk h3 h4 => h1 ⟨⟨k, hk⟩, fun h5 => ?_⟩ h4 h3, h2⟩
    exact hk.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hr.2.2 h4 (dvd_of_eq h5))
  · let Z : sq_matrix D.n ℤ := .of fun i _ => z i
    have h1 : γ * (w' * semiconj_map p (map_int_to_rat Z)) = w' * semiconj_map p (map_int_to_rat Z) := Matrix.ext fun i _ => congrFun (ta _ hz) i
    refine eqv_implies_congruent_mod (A := u M * ((w M).1 * Z)) (B := (w M).1 * Z) l.1 l.2.2 (equiv_iff_valuation.2 fun q => ?_) k k
    have h2 := (equiv_iff_valuation.1 (hw M l.1 l.2.2) q).sandwich_mul_distrib (integral_zero_diff (norm_nonneg _)) (norm_nonneg _) (int_reduction_norm_bounded _) (int_reduction_norm_bounded Z)
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, map_preserves_multiplication_p_adic_valuation_galois_2, map_preserves_multiplication_p_adic_valuation_galois_2]
    exact ((equiv_iff_valuation.1 (hu M l.1 l.2.2) q).sandwich_mul_distrib h2 (norm_nonneg _) (int_reduction_norm_bounded _) (hw.int.hasDeriv_mul_eventuallyEq (int_reduction_norm_bounded Z))).trans (h1.symm ▸ h2.symm)

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2

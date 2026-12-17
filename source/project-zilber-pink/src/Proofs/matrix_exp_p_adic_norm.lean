import Mathlib
import Proofs.lie_adjugation_intertwining_2
import Proofs.p_adic_nilpotent_approx
import Proofs.adjoint_trace_form
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix Filter Topology IsUltrametricDist
open almost_complex_lattice_automorphic.E (approx_pair_polynomial_approximation_bounds_2)

section Exp
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open almost_complex_lattice_automorphic.E.p_adic_complete_regular

abbrev prime_norm_real (l : ℕ) [Fact l.Prime] : ℝ := ‖(l : ℚ_[l])‖

theorem prime_norm_pos : 0 < prime_norm_real l := height_zero_real
theorem prime_norm_lt_one_lie_adjugation_intertwining : prime_norm_real l < 1 := height_one_real

theorem factorial_norm_bound (k : ℕ) : prime_norm_real l ^ k ≤ ‖((k.factorial : ℕ) : ℚ_[l])‖ := by
  by_contra h
  push_neg at h
  have e : prime_norm_real l = (l : ℝ)⁻¹ := Padic.norm_p
  have hρ : prime_norm_real l ^ k = (l : ℝ) ^ (-(k : ℤ)) := by rw [e, _root_.zpow_neg, zpow_natCast, inv_pow]
  have h' : ‖((k.factorial : ℤ) : ℚ_[l])‖ < (l : ℝ) ^ (-(k : ℤ)) := by rw [← hρ]; exact_mod_cast h
  have h2 := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one _ _).1 h'
  have h3 : ‖((k.factorial : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    convert h2 using 2; push_cast; ring
  have h4 := (Padic.norm_int_le_pow_iff_dvd _ _).1 h3
  have h5 : l ^ (k + 1) ∣ k.factorial := by exact_mod_cast h4
  have reduction_coordinate_height_dichotomy := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).1 h5
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at reduction_coordinate_height_dichotomy
  · have := padicValNat_factorial_lt_of_ne_zero (p := l) hk.ne'
    omega

def exp_term (A : sq_matrix n ℚ_[l]) (k : ℕ) : sq_matrix n ℚ_[l] := ((k.factorial : ℚ_[l]))⁻¹ • A ^ k
def exp_series (A : sq_matrix n ℚ_[l]) : sq_matrix n ℚ_[l] := ∑' k, exp_term A k

theorem one_norm_le_one : ‖(1 : sq_matrix n ℚ_[l])‖ ≤ 1 :=
  (nat_le_pow_T zero_le_one).2 fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp

theorem matrix_pow_norm_le (A : sq_matrix n ℚ_[l]) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, pow_zero]; exact one_norm_le_one
  · exact norm_pow_le' A hk

theorem exp_term_norm_bound (A : sq_matrix n ℚ_[l]) (k : ℕ) : ‖exp_term A k‖ ≤ (prime_norm_real l)⁻¹ ^ k * ‖A‖ ^ k := by
  unfold exp_term
  rw [norm_smul, norm_inv]
  refine mul_le_mul ?_ (matrix_pow_norm_le A k) (norm_nonneg _) (by positivity)
  rw [inv_pow]
  exact inv_anti₀ (pow_pos prime_norm_pos k) (factorial_norm_bound k)

theorem exp_term_norm_le_prime_pow {A : sq_matrix n ℚ_[l]} (h : ‖A‖ ≤ prime_norm_real l ^ 2) (k : ℕ) : ‖exp_term A k‖ ≤ prime_norm_real l ^ k := by
  refine (exp_term_norm_bound A k).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [inv_mul_le_iff₀ prime_norm_pos, ← sq]
  exact h

theorem exp_term_norm_summable {A : sq_matrix n ℚ_[l]} (h : ‖A‖ ≤ prime_norm_real l ^ 2) : Summable fun k => ‖exp_term A k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (exp_term_norm_le_prime_pow h) (summable_geometric_of_lt_one prime_norm_pos.le prime_norm_lt_one_lie_adjugation_intertwining)

theorem exp_series_summable {A : sq_matrix n ℚ_[l]} (h : ‖A‖ ≤ prime_norm_real l ^ 2) : Summable (exp_term A) := (exp_term_norm_summable h).of_norm

theorem tsum_norm_le_bound {f : ℕ → sq_matrix n ℚ_[l]} (hf : Summable f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖f k‖ ≤ C) :
    ‖∑' k, f k‖ ≤ C :=
  le_of_tendsto' (hf.hasSum.tendsto_sum_nat).norm fun _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun k _ => h k

theorem exp_term_zero (A : sq_matrix n ℚ_[l]) : exp_term A 0 = 1 := by simp [exp_term]
theorem exp_term_one (A : sq_matrix n ℚ_[l]) : exp_term A 1 = A := by simp [exp_term]

theorem exp_norm_le_one {A : sq_matrix n ℚ_[l]} (h : ‖A‖ ≤ prime_norm_real l ^ 2) : ‖exp_series A‖ ≤ 1 :=
  tsum_norm_le_bound (exp_series_summable h) zero_le_one fun k => (exp_term_norm_le_prime_pow h k).trans (pow_le_one₀ prime_norm_pos.le prime_norm_lt_one_lie_adjugation_intertwining.le)

theorem exp_approximation_error {A : sq_matrix n ℚ_[l]} (h : ‖A‖ ≤ prime_norm_real l ^ 2) :
    ‖exp_series A - 1 - A‖ ≤ (prime_norm_real l)⁻¹ ^ 2 * ‖A‖ ^ 2 := by
  have s := exp_series_summable h
  have e : exp_series A - 1 - A = ∑' k, exp_term A (k + 2) := by
    rw [exp_series, ← s.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, exp_term_zero, exp_term_one]
    abel
  rw [e]
  have h1 : (prime_norm_real l)⁻¹ * ‖A‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ prime_norm_pos, mul_one]
    exact h.trans (pow_le_of_le_one prime_norm_pos.le prime_norm_lt_one_lie_adjugation_intertwining.le two_ne_zero)
  refine tsum_norm_le_bound ((summable_nat_add_iff 2).2 s) (by positivity) fun k => (exp_term_norm_bound A (k + 2)).trans ?_
  calc (prime_norm_real l)⁻¹ ^ (k + 2) * ‖A‖ ^ (k + 2) = ((prime_norm_real l)⁻¹ * ‖A‖) ^ k * ((prime_norm_real l)⁻¹ ^ 2 * ‖A‖ ^ 2) := by ring
    _ ≤ 1 * ((prime_norm_real l)⁻¹ ^ 2 * ‖A‖ ^ 2) := by gcongr; exact pow_le_one₀ (by positivity) h1
    _ = _ := one_mul _

theorem binomial_factorial_identity_lie_adjugation_intertwining (p q : ℕ) : (((p + q).factorial : ℚ_[l]))⁻¹ * ((p + q).choose p : ℚ_[l]) =
    ((p.factorial : ℚ_[l]))⁻¹ * ((q.factorial : ℚ_[l]))⁻¹ := by
  have e : ((p + q).choose p : ℚ_[l]) * p.factorial * q.factorial = (p + q).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have h1 : (p.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have h2 : (q.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have h3 : ((p + q).choose p : ℚ_[l]) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_right p q)).ne'
  rw [← e]; field_simp

theorem exp_add_exp {A B : sq_matrix n ℚ_[l]} (c : Commute A B) (k : ℕ) :
    ∑ of_symm_c ∈ Finset.HasAntidiagonal.antidiagonal k, exp_term A of_symm_c.1 * exp_term B of_symm_c.2 = exp_term (A + B) k := by
  show _ = ((k.factorial : ℚ_[l]))⁻¹ • (A + B) ^ k
  rw [c.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun of_symm_c hpq => ?_
  obtain ⟨p, q⟩ := of_symm_c
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  simp only at hpq ⊢
  subst hpq
  simp only [exp_term]
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, binomial_factorial_identity_lie_adjugation_intertwining]

theorem exp_add_exp_mul {A B : sq_matrix n ℚ_[l]} (hA : ‖A‖ ≤ prime_norm_real l ^ 2) (hB : ‖B‖ ≤ prime_norm_real l ^ 2) (c : Commute A B) :
    exp_series A * exp_series B = exp_series (A + B) := by
  show (∑' k, exp_term A k) * (∑' k, exp_term B k) = ∑' k, exp_term (A + B) k
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (exp_term_norm_summable hA) (exp_term_norm_summable hB)).trans
    (tsum_congr (exp_add_exp c))

theorem exp_zero_2 : exp_series (0 : sq_matrix n ℚ_[l]) = 1 := by
  rw [exp_series, tsum_eq_single 0 fun k hk => by simp [exp_term, zero_pow hk], exp_term_zero]

theorem exp_neg_exp_inverse {A : sq_matrix n ℚ_[l]} (h : ‖A‖ ≤ prime_norm_real l ^ 2) : exp_series A * exp_series (-A) = 1 := by
  rw [exp_add_exp_mul h (by rwa [norm_neg]) (Commute.refl A).neg_right, add_neg_cancel, exp_zero_2]

def ad_linear_map_lie_adjugation_intertwining (L : structure_alt_jac n) : vec_2 n ℚ_[l] →ₗ[ℚ_[l]] sq_matrix n ℚ_[l] where
  toFun := ad L ℚ_[l]
  map_add' x y := by simp [ad, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [ad, Finset.smul_sum, smul_smul]

def mul_vec_linear_map_lie_adjugation_intertwining (x : vec_2 n ℚ_[l]) : sq_matrix n ℚ_[l] →ₗ[ℚ_[l]] vec_2 n ℚ_[l] where
  toFun M := M *ᵥ x
  map_add' M N := add_mulVec M N x
  map_smul' c M := smul_mulVec c M x

theorem norm_mul_vec_le (M : sq_matrix n ℚ_[l]) (v : vec_2 n ℚ_[l]) : ‖M *ᵥ v‖ ≤ ‖M‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm M) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)

theorem norm_ad_le_norm (L : structure_alt_jac n) (v : vec_2 n ℚ_[l]) : ‖ad L ℚ_[l] v‖ ≤ ‖v‖ := by
  rw [ad]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  have hC : ‖(L.c i).map (Int.cast : ℤ → ℚ_[l])‖ ≤ 1 :=
    (nat_le_pow_T zero_le_one).2 fun a b => by simpa using Padic.norm_int_le_one (p := l) (L.c i a b)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hC).trans (norm_le_pi_norm v i)

theorem ad_pow_levi_identity (L : structure_alt_jac n) {D : sq_matrix n ℚ_[l]}
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) (x : vec_2 n ℚ_[l]) (k : ℕ) :
    D ^ k * ad L ℚ_[l] x =
      ∑ of_symm_c ∈ Finset.HasAntidiagonal.antidiagonal k, k.choose of_symm_c.1 • (ad L ℚ_[l] (D ^ of_symm_c.1 *ᵥ x) * D ^ of_symm_c.2) := by
  set lifting_condition_integrality_embedding_bounded := LinearMap.mulLeft ℚ_[l] D
  set cubic_rational_function_identity := LinearMap.mulRight ℚ_[l] D
  set δ := lifting_condition_integrality_embedding_bounded - cubic_rational_function_identity
  have hc : Commute δ cubic_rational_function_identity := (LinearMap.commute_mulLeft_right D D).sub_left (Commute.refl cubic_rational_function_identity)
  have h1 : ∀ M, δ M = D * M - M * D := fun M => rfl
  have hδ : ∀ p y, (δ ^ p) (ad L ℚ_[l] y) = ad L ℚ_[l] (D ^ p *ᵥ y) := by
    intro p
    induction p with
    | zero => intro y; simp
    | succ p ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih, h1, hD, mulVec_mulVec, ← pow_succ']
  have e1 : lifting_condition_integrality_embedding_bounded = δ + cubic_rational_function_identity := by simp [δ]
  have e2 : D ^ k * ad L ℚ_[l] x = (lifting_condition_integrality_embedding_bounded ^ k) (ad L ℚ_[l] x) := by rw [LinearMap.pow_mulLeft]; rfl
  rw [e2, e1, hc.add_pow', LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun of_symm_c _ => ?_
  rw [LinearMap.smul_apply, (hc.pow_pow of_symm_c.1 of_symm_c.2).eq, Module.End.mul_apply, hδ, LinearMap.pow_mulRight]
  rfl

theorem exp_commutes_ad (L : structure_alt_jac n) {D : sq_matrix n ℚ_[l]} (h : ‖D‖ ≤ prime_norm_real l ^ 2)
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) (x : vec_2 n ℚ_[l]) :
    exp_series D * ad L ℚ_[l] x = ad L ℚ_[l] (exp_series D *ᵥ x) * exp_series D := by
  let ψ : sq_matrix n ℚ_[l] →ₗ[ℚ_[l]] sq_matrix n ℚ_[l] := (ad_linear_map_lie_adjugation_intertwining L).comp (mul_vec_linear_map_lie_adjugation_intertwining x)
  let flat_val_fn := LinearMap.toContinuousLinearMap ψ
  have hs := exp_series_summable h
  have hf : Summable fun p => ‖ψ (exp_term D p)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => (norm_ad_le_norm L _).trans (norm_mul_vec_le _ _)) ((exp_term_norm_summable h).mul_right ‖x‖)
  calc exp_series D * ad L ℚ_[l] x = ∑' k, exp_term D k * ad L ℚ_[l] x := (hs.tsum_mul_right _).symm
    _ = ∑' k, ∑ of_symm_c ∈ Finset.HasAntidiagonal.antidiagonal k, ψ (exp_term D of_symm_c.1) * exp_term D of_symm_c.2 := tsum_congr fun k => by
      rw [exp_term, smul_mul_assoc, ad_pow_levi_identity L hD x k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun of_symm_c hpq => ?_
      obtain ⟨p, q⟩ := of_symm_c
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      simp only at hpq ⊢
      subst hpq
      rw [exp_term, exp_term, map_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, binomial_factorial_identity_lie_adjugation_intertwining]
      rfl
    _ = (∑' p, ψ (exp_term D p)) * ∑' q, exp_term D q :=
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf (exp_term_norm_summable h)).symm
    _ = ψ (exp_series D) * exp_series D := by
      rw [exp_series]
      congr 1
      exact (flat_val_fn.map_tsum hs).symm
    _ = _ := rfl

theorem exp_lie_algebra_mem (L : structure_alt_jac n) {D : sq_matrix n ℚ_[l]} (h : ‖D‖ ≤ prime_norm_real l ^ 2)
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) : almost_complex_lattice_automorphic.Lie.is_good_transform L (exp_series D) := by
  have h' : ‖-D‖ ≤ prime_norm_real l ^ 2 := by rwa [norm_neg]
  have inv_gamma_mul_eq_one := exp_neg_exp_inverse h'
  rw [neg_neg] at inv_gamma_mul_eq_one
  exact ⟨⟨⟨exp_series D, exp_series (-D), exp_neg_exp_inverse h, inv_gamma_mul_eq_one⟩, rfl⟩, exp_commutes_ad L h hD⟩

theorem ad_scalar_commute_identity (L : structure_alt_jac n) (c : ℚ_[l]) (y x : vec_2 n ℚ_[l]) :
    (c • ad L ℚ_[l] y) * ad L ℚ_[l] x - ad L ℚ_[l] x * (c • ad L ℚ_[l] y) =
      ad L ℚ_[l] ((c • ad L ℚ_[l] y) *ᵥ x) := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mulVec, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties]

theorem exp_lie_and_inverse (L : structure_alt_jac n) {X : sq_matrix n ℚ_[l]} (h : ‖X‖ ≤ prime_norm_real l ^ 2)
    (hD : ∀ x, X * ad L ℚ_[l] x - ad L ℚ_[l] x * X = ad L ℚ_[l] (X *ᵥ x)) :
    unitary_condition L (exp_series X) ∧ (exp_series X)⁻¹ = exp_series (-X) := by
  have h' : ‖-X‖ ≤ prime_norm_real l ^ 2 := by rwa [norm_neg]
  have e : (exp_series X)⁻¹ = exp_series (-X) := Matrix.inv_eq_right_inv (exp_neg_exp_inverse h)
  refine ⟨⟨exp_lie_algebra_mem L h hD, (nat_le_pow_T zero_le_one).1 (exp_norm_le_one h), ?_⟩, e⟩
  rw [e]; exact (nat_le_pow_T zero_le_one).1 (exp_norm_le_one h')

theorem exp_preserves_submodule {A : sq_matrix n ℚ_[l]} (h : ‖A‖ ≤ prime_norm_real l ^ 2) (V : Submodule ℚ_[l] (vec_2 n ℚ_[l]))
    (hV : ∀ v ∈ V, A *ᵥ v ∈ V) : ∀ v ∈ V, exp_series A *ᵥ v ∈ V := by
  intro v boolean_component_weight
  have hk : ∀ k, exp_term A k *ᵥ v ∈ V := fun k => by
    rw [exp_term, smul_mulVec]
    refine V.smul_mem _ ?_
    induction k with
    | zero => simpa using boolean_component_weight
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hV _ ih
  have hs : HasSum (fun k => exp_term A k *ᵥ v) (exp_series A *ᵥ v) :=
    (exp_series_summable h).hasSum.mapL (LinearMap.toContinuousLinearMap (mul_vec_linear_map_lie_adjugation_intertwining v))
  exact V.closed_of_finiteDimensional.mem_of_tendsto hs.tendsto_sum_nat
    (Eventually.of_forall fun N => V.sum_mem fun k _ => hk k)

theorem exp_commute_of_commute {A T : sq_matrix n ℚ_[l]} (h : ‖A‖ ≤ prime_norm_real l ^ 2) (c : Commute A T) : Commute (exp_series A) T := by
  have hs := exp_series_summable h
  show exp_series A * T = T * exp_series A
  exact (hs.tsum_mul_right T).symm.trans ((tsum_congr fun k => by
    show exp_term A k * T = T * exp_term A k
    rw [exp_term, smul_mul_assoc, mul_smul_comm, (c.pow_left k).eq]).trans (hs.tsum_mul_left T))

theorem neg_int_pow_eq_inv_pow_lie_adjugation_intertwining (m : ℕ) : (l : ℝ) ^ (-(m : ℤ)) = prime_norm_real l ^ m := by
  rw [prime_norm_real, Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]

theorem congruent_mod_h_one (𝔥 : is_symplectic_form n ℚ_[l]) (m : ℕ) : matrix_mv_polynomial_entries 𝔥 m (1 : sq_matrix n ℚ_[l]) :=
  fun a ha _ => ⟨a, ha, by rw [one_mulVec, sub_self, norm_zero]; positivity⟩

theorem congruent_mod_h_of_norm_bound (𝔥 : is_symplectic_form n ℚ_[l]) {m : ℕ} {g : sq_matrix n ℚ_[l]} (h : ‖g - 1‖ ≤ prime_norm_real l ^ m) : matrix_mv_polynomial_entries 𝔥 m g :=
  fun a ha le_add_dup => ⟨a, ha, by
    rw [neg_int_pow_eq_inv_pow_lie_adjugation_intertwining]
    have e : g *ᵥ a - a = (g - 1) *ᵥ a := by rw [sub_mulVec, one_mulVec]
    rw [e]
    exact ((norm_mul_vec_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) le_add_dup)).trans h⟩

theorem congruent_mod_h_of_ideal_mul (𝔥 : is_symplectic_form n ℚ_[l]) (m : ℕ) {g : sq_matrix n ℚ_[l]} (h : ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) : matrix_mv_polynomial_entries 𝔥 m g :=
  fun a ha _ => ⟨g *ᵥ a, h a ha, by rw [sub_self, norm_zero]; positivity⟩

theorem congruent_mod_h_mul {𝔥 : is_symplectic_form n ℚ_[l]} {m : ℕ} {u v : sq_matrix n ℚ_[l]} (hu : ‖u‖ ≤ 1) (boolean_component_weight : ‖v‖ ≤ 1)
    (pu : matrix_mv_polynomial_entries 𝔥 m u) (predicate_from_base_condition : matrix_mv_polynomial_entries 𝔥 m v) : matrix_mv_polynomial_entries 𝔥 m (u * v) := fun a ha le_add_dup => by
  obtain ⟨b, hb, fourier_transform_sum_b_identity⟩ := predicate_from_base_condition a ha le_add_dup
  have nb : ‖b‖ ≤ 1 := by
    have e : b = v *ᵥ a + -(v *ᵥ a - b) := by abel
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (norm_mul_vec_le _ _).trans (mul_le_one₀ boolean_component_weight (norm_nonneg _) le_add_dup)
    · rw [norm_neg]
      rw [neg_int_pow_eq_inv_pow_lie_adjugation_intertwining] at fourier_transform_sum_b_identity
      exact fourier_transform_sum_b_identity.trans (pow_le_one₀ prime_norm_pos.le prime_norm_lt_one_lie_adjugation_intertwining.le)
  obtain ⟨b', hb', h_dist_le_fourier⟩ := pu b hb nb
  refine ⟨b', hb', ?_⟩
  have e : (u * v) *ᵥ a - b' = u *ᵥ (v *ᵥ a - b) + (u *ᵥ b - b') := by
    rw [← mulVec_mulVec, mulVec_sub]; abel
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ?_ h_dist_le_fourier)
  exact ((norm_mul_vec_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)).trans fourier_transform_sum_b_identity

theorem pow_sub_norm_bound (X X' : sq_matrix n ℚ_[l]) {r : ℝ} (hr : 0 ≤ r) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) (k : ℕ) :
    ‖X' ^ (k + 1) - X ^ (k + 1)‖ ≤ r ^ k * ‖X' - X‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : X' ^ (k + 1 + 1) - X ^ (k + 1 + 1) =
        X' * (X' ^ (k + 1) - X ^ (k + 1)) + (X' - X) * X ^ (k + 1) := by
      rw [pow_succ' X' (k + 1), pow_succ' X (k + 1), mul_sub, sub_mul]; abel
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (matrix_norm_mul_le _ _).trans ?_
      calc ‖X'‖ * ‖X' ^ (k + 1) - X ^ (k + 1)‖ ≤ r * (r ^ k * ‖X' - X‖) :=
            mul_le_mul hX' ih (norm_nonneg _) hr
        _ = r ^ (k + 1) * ‖X' - X‖ := by ring
    · refine (matrix_norm_mul_le _ _).trans ?_
      calc ‖X' - X‖ * ‖X ^ (k + 1)‖ ≤ ‖X' - X‖ * r ^ (k + 1) :=
            mul_le_mul_of_nonneg_left ((matrix_pow_norm_le X _).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)) (norm_nonneg _)
        _ = r ^ (k + 1) * ‖X' - X‖ := by ring

theorem exp_approx_bound {X X' : sq_matrix n ℚ_[l]} {r : ℝ} (hr : r ≤ prime_norm_real l ^ 2) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) :
    ‖exp_series X' - exp_series X - (X' - X)‖ ≤ (prime_norm_real l)⁻¹ ^ 2 * r * ‖X' - X‖ := by
  have height_zero_real : 0 ≤ r := (norm_nonneg _).trans hX
  have s1 := exp_series_summable (hX.trans hr)
  have s2 := exp_series_summable (hX'.trans hr)
  have t1 := (summable_nat_add_iff 2).2 s1
  have t2 := (summable_nat_add_iff 2).2 s2
  have e : exp_series X' - exp_series X - (X' - X) = ∑' k, (exp_term X' (k + 2) - exp_term X (k + 2)) := by
    rw [Summable.tsum_sub t2 t1]
    have a1 := s1.sum_add_tsum_nat_add 2
    have a2 := s2.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, exp_term_zero, exp_term_one] at a1 a2
    rw [exp_series, exp_series, ← a1, ← a2]
    abel
  rw [e]
  have hq : (prime_norm_real l)⁻¹ * r ≤ 1 := by
    rw [inv_mul_le_iff₀ prime_norm_pos, mul_one]
    exact hr.trans (pow_le_of_le_one prime_norm_pos.le prime_norm_lt_one_lie_adjugation_intertwining.le two_ne_zero)
  refine tsum_norm_le_bound (t2.sub t1) (by positivity) fun k => ?_
  have e2 : exp_term X' (k + 2) - exp_term X (k + 2) = (((k + 2).factorial : ℚ_[l]))⁻¹ • (X' ^ (k + 2) - X ^ (k + 2)) := by
    rw [exp_term, exp_term, smul_sub]
  rw [e2, norm_smul, norm_inv]
  have f := factorial_norm_bound (l := l) (k + 2)
  have p := pow_sub_norm_bound X X' height_zero_real hX hX' (k + 1)
  calc ‖(((k + 2).factorial : ℕ) : ℚ_[l])‖⁻¹ * ‖X' ^ (k + 2) - X ^ (k + 2)‖
      ≤ ((prime_norm_real l) ^ (k + 2))⁻¹ * (r ^ (k + 1) * ‖X' - X‖) :=
        mul_le_mul (inv_anti₀ (pow_pos prime_norm_pos _) f) p (norm_nonneg _) (by positivity)
    _ = ((prime_norm_real l)⁻¹ * r) ^ k * ((prime_norm_real l)⁻¹ ^ 2 * r * ‖X' - X‖) := by rw [← inv_pow]; ring
    _ ≤ 1 * ((prime_norm_real l)⁻¹ ^ 2 * r * ‖X' - X‖) := by gcongr; exact pow_le_one₀ (by positivity) hq
    _ = _ := one_mul _

theorem exp_neg_mul_approx_bound {X X' : sq_matrix n ℚ_[l]} {r : ℝ} (hr : r ≤ prime_norm_real l ^ 2) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) :
    ‖exp_series (-X) * exp_series X' - 1 - (X' - X)‖ ≤ (prime_norm_real l)⁻¹ ^ 2 * r * ‖X' - X‖ := by
  have height_zero_real : 0 ≤ r := (norm_nonneg _).trans hX
  have h1 : ‖-X‖ ≤ prime_norm_real l ^ 2 := by rw [norm_neg]; exact hX.trans hr
  have hinv : exp_series (-X) * exp_series X = 1 := by
    have := exp_neg_exp_inverse h1
    rwa [neg_neg] at this
  have e : exp_series (-X) * exp_series X' - 1 - (X' - X) =
      exp_series (-X) * (exp_series X' - exp_series X - (X' - X)) + (exp_series (-X) - 1) * (X' - X) := by
    rw [mul_sub, mul_sub, hinv, sub_mul, one_mul]; abel
  rw [e]
  have q_bracket_bound : (prime_norm_real l)⁻¹ ^ 2 * r ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos prime_norm_pos 2), mul_one]; exact hr
  have n1 : ‖exp_series (-X) - 1‖ ≤ r := by
    have h2 := exp_approximation_error h1
    have e2 : exp_series (-X) - 1 = (exp_series (-X) - 1 - -X) + -X := by abel
    rw [e2]
    refine (norm_add_le_max _ _).trans (max_le (h2.trans ?_) (by rw [norm_neg]; exact hX))
    rw [norm_neg]
    calc (prime_norm_real l)⁻¹ ^ 2 * ‖X‖ ^ 2 ≤ (prime_norm_real l)⁻¹ ^ 2 * r ^ 2 := by gcongr
      _ = ((prime_norm_real l)⁻¹ ^ 2 * r) * r := by ring
      _ ≤ 1 * r := by gcongr
      _ = r := one_mul r
  have one_le : 1 ≤ (prime_norm_real l)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ prime_norm_pos).2 prime_norm_lt_one_lie_adjugation_intertwining.le)
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (matrix_norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (exp_norm_le_one h1)).trans (exp_approx_bound hr hX hX'))
  · refine (matrix_norm_mul_le _ _).trans ?_
    calc ‖exp_series (-X) - 1‖ * ‖X' - X‖ ≤ r * ‖X' - X‖ := mul_le_mul_of_nonneg_right n1 (norm_nonneg _)
      _ ≤ (prime_norm_real l)⁻¹ ^ 2 * r * ‖X' - X‖ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left height_zero_real one_le) (norm_nonneg _)

theorem exp_sub_one_norm_bound {A : sq_matrix n ℚ_[l]} (h : ‖A‖ ≤ prime_norm_real l ^ 2) : ‖exp_series A - 1‖ ≤ ‖A‖ := by
  have e : exp_series A - 1 = (exp_series A - 1 - A) + A := by abel
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ((exp_approximation_error h).trans ?_) le_rfl)
  have q : (prime_norm_real l)⁻¹ ^ 2 * ‖A‖ ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos prime_norm_pos 2), mul_one]; exact h
  calc (prime_norm_real l)⁻¹ ^ 2 * ‖A‖ ^ 2 = ((prime_norm_real l)⁻¹ ^ 2 * ‖A‖) * ‖A‖ := by ring
    _ ≤ 1 * ‖A‖ := by gcongr
    _ = ‖A‖ := one_mul _

end Exp

section section_name_45
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open almost_complex_lattice_automorphic.E.p_adic_complete_regular

theorem bounded_congruence_implies_norm_bound (L : structure_alt_jac n) (𝔥 : is_symplectic_form n ℚ_[l]) (C : Submodule ℚ_[l] (vec_2 n ℚ_[l])) (hC : C ⊓ top_divides_y0 L 𝔥 = ⊥) :
    ∃ (S : Finset (vec_2 n ℚ_[l])) (N : ℕ) (K : ℝ), 0 < K ∧ (∀ s ∈ S, s ∈ 𝔥) ∧
      (∀ s ∈ S, ‖(l : ℚ_[l]) ^ N • s‖ ≤ 1) ∧
      ∀ y ∈ C, ∀ (F : sq_matrix n ℚ_[l]) (δ : ℝ), 0 ≤ δ →
        (∀ s ∈ S, ∃ b ∈ 𝔥, ‖(ad L ℚ_[l] y + F) *ᵥ ((l : ℚ_[l]) ^ N • s) - b‖ ≤ δ) →
          ‖y‖ ≤ K * max δ ‖F‖ := by
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian 𝔥
  have approx_condition_A : ∀ s ∈ S, s ∈ 𝔥 := fun s hs => hS ▸ Submodule.subset_span hs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, prime_norm_real l ^ N * (∑ s ∈ S, ‖s‖) ≤ 1 := by
    have h0 : 0 ≤ ∑ s ∈ S, ‖s‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < ∑ s ∈ S, ‖s‖ + 1)) (prime_norm_lt_one_lie_adjugation_intertwining (l := l))
    refine ⟨N, ?_⟩
    calc prime_norm_real l ^ N * ∑ s ∈ S, ‖s‖ ≤ (∑ s ∈ S, ‖s‖ + 1)⁻¹ * (∑ s ∈ S, ‖s‖ + 1) := by
          gcongr
          linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have scaled_bounded_def : ∀ s ∈ S, ‖(l : ℚ_[l]) ^ N • s‖ ≤ 1 := fun s hs => by
    rw [norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun x : vec_2 n ℚ_[l] => ‖x‖) (fun x _ => norm_nonneg x) hs) (by positivity)).trans hN
  obtain ⟨H', hc⟩ := Submodule.exists_isCompl 𝔥
  let π : vec_2 n ℚ_[l] →ₗ[ℚ_[l]] vec_2 n ℚ_[l] := H'.projection 𝔥 hc.symm
  have h_proj_eq_zero_iff : ∀ v, π v = 0 ↔ v ∈ 𝔥 := fun v => Submodule.projection_apply_eq_zero_iff hc.symm
  let proj_fst := LinearMap.toContinuousLinearMap π
  let Φ : C →ₗ[ℚ_[l]] (↥S → vec_2 n ℚ_[l]) :=
    LinearMap.pi fun s : ↥S => π ∘ₗ (mul_vec_linear_map_lie_adjugation_intertwining ((l : ℚ_[l]) ^ N • (s : vec_2 n ℚ_[l]))) ∘ₗ (ad_linear_map_lie_adjugation_intertwining L) ∘ₗ C.subtype
  have h_smoothness_4 : ∀ (y : C) (s : ↥S), Φ y s = π (ad L ℚ_[l] y *ᵥ ((l : ℚ_[l]) ^ N • (s : vec_2 n ℚ_[l]))) := fun _ _ => rfl
  have ker_is_bot : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have h1 : ∀ s ∈ S, ad L ℚ_[l] y *ᵥ ((l : ℚ_[l]) ^ N • s) ∈ 𝔥 := fun s hs =>
      (h_proj_eq_zero_iff _).1 ((h_smoothness_4 y ⟨s, hs⟩).symm.trans (congrFun hy ⟨s, hs⟩))
    have h2 : ∀ s ∈ S, ad L ℚ_[l] y *ᵥ s ∈ 𝔥 := fun s hs => by
      have := 𝔥.smul_mem (((l : ℚ_[l]) ^ N)⁻¹) (h1 s hs)
      rwa [mulVec_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ p_adic_prime_nonzero), one_smul] at this
    have h3 : Submodule.span ℚ_[l] (S : Set (vec_2 n ℚ_[l])) ≤ 𝔥.comap (ad L ℚ_[l] y).mulVecLin :=
      Submodule.span_le.2 fun s hs => h2 s hs
    rw [hS] at h3
    have h4 : (y : vec_2 n ℚ_[l]) ∈ top_divides_y0 L 𝔥 := by
      simp only [top_divides_y0, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
      intro b hb
      rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie]
      exact 𝔥.neg_mem (h3 hb)
    have h5 : (y : vec_2 n ℚ_[l]) ∈ C ⊓ top_divides_y0 L 𝔥 := ⟨y.2, h4⟩
    rw [hC] at h5
    exact Subtype.ext ((Submodule.mem_bot _).1 h5)
  obtain ⟨K0, antilipschitz_2, hK0⟩ := Φ.exists_antilipschitzWith ker_is_bot
  refine ⟨S, N, K0 * (2 * ‖proj_fst‖) + 1, by positivity, approx_condition_A, scaled_bounded_def, fun y hy F δ δ0 hb => ?_⟩
  have hm : 0 ≤ max δ ‖F‖ := le_max_of_le_left δ0
  have hΦ : ‖Φ ⟨y, hy⟩‖ ≤ 2 * ‖proj_fst‖ * max δ ‖F‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
    obtain ⟨b, b_is_homogeneous, fourier_transform_sum_b_identity⟩ := hb s s.2
    set w := (l : ℚ_[l]) ^ N • (s : vec_2 n ℚ_[l])
    have e : Φ ⟨y, hy⟩ s = π ((ad L ℚ_[l] y + F) *ᵥ w - b) - π (F *ᵥ w) := by
      rw [map_sub, (h_proj_eq_zero_iff b).2 b_is_homogeneous, sub_zero, add_mulVec, map_add, add_sub_cancel_right]
      rfl
    rw [e]
    have n1 : ‖π ((ad L ℚ_[l] y + F) *ᵥ w - b)‖ ≤ ‖proj_fst‖ * δ :=
      (proj_fst.le_opNorm _).trans (mul_le_mul_of_nonneg_left fourier_transform_sum_b_identity (norm_nonneg _))
    have shift_two : ‖π (F *ᵥ w)‖ ≤ ‖proj_fst‖ * ‖F‖ :=
      (proj_fst.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_vec_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (scaled_bounded_def s s.2))) (norm_nonneg _))
    calc _ ≤ ‖proj_fst‖ * δ + ‖proj_fst‖ * ‖F‖ := (norm_sub_le _ _).trans (add_le_add n1 shift_two)
      _ ≤ ‖proj_fst‖ * max δ ‖F‖ + ‖proj_fst‖ * max δ ‖F‖ := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ = 2 * ‖proj_fst‖ * max δ ‖F‖ := by ring
  have h1 := hK0.le_mul_dist ⟨y, hy⟩ 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  calc ‖y‖ = ‖(⟨y, hy⟩ : C)‖ := rfl
    _ ≤ K0 * ‖Φ ⟨y, hy⟩‖ := h1
    _ ≤ K0 * (2 * ‖proj_fst‖ * max δ ‖F‖) := by gcongr
    _ ≤ (K0 * (2 * ‖proj_fst‖) + 1) * max δ ‖F‖ := by nlinarith

end section_name_45

section section_ctx_14
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open almost_complex_lattice_automorphic.E.p_adic_complete_regular

theorem nat_cast_norm_le_one_lie_adjugation_intertwining (a : ℕ) : ‖((a : ℕ) : ℚ_[l])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := l) (a : ℤ)
  rwa [Int.cast_natCast] at this

theorem distinct_nat_casts_separated {m : ℕ} {a b : Fin (l ^ m)} (h : a ≠ b) :
    prime_norm_real l ^ m < ‖(((b : ℕ) : ℚ_[l]) - ((a : ℕ) : ℚ_[l]))‖ := by
  by_contra hc
  push_neg at hc
  have e : (((b : ℕ) : ℚ_[l]) - ((a : ℕ) : ℚ_[l])) = ((((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) : ℤ) : ℚ_[l]) := by push_cast; ring
  rw [e, ← neg_int_pow_eq_inv_pow_lie_adjugation_intertwining] at hc
  have hd := (Padic.norm_int_le_pow_iff_dvd _ _).1 hc
  have hlt : |(((b : ℕ) : ℤ) - ((a : ℕ) : ℤ))| < ((l : ℤ) ^ m) := by
    have ha : ((a : ℕ) : ℤ) < ((l ^ m : ℕ) : ℤ) := by exact_mod_cast a.isLt
    have hb : ((b : ℕ) : ℤ) < ((l ^ m : ℕ) : ℤ) := by exact_mod_cast b.isLt
    rw [← Nat.cast_pow, abs_lt]
    generalize ((l ^ m : ℕ) : ℤ) = Q at *
    constructor <;> omega
  have h0 := Int.eq_zero_of_abs_lt_dvd hd hlt
  exact h (Fin.ext (by omega))

theorem bounded_congruence_subgroup_existence (L : structure_alt_jac n) (𝔥 : is_symplectic_form n ℚ_[l]) (C : Submodule ℚ_[l] (vec_2 n ℚ_[l])) (hC : C ⊓ top_divides_y0 L 𝔥 = ⊥)
    {r : ℝ} (height_zero_real : 0 < r) : ∃ c : ℕ, ∀ m, ∃ s : Finset (sq_matrix n ℚ_[l]),
      l ^ (m * Module.finrank ℚ_[l] C) ≤ c * s.card ∧
        ∀ g ∈ s, unitary_condition L g ∧ approx_pair_polynomial_approximation_bounds_2 r g 1 ∧ ∀ g' ∈ s, matrix_mv_polynomial_entries 𝔥 m (g⁻¹ * g') → g = g' := by
  classical
  obtain ⟨S, N, K, K0, approx_condition_A, scaled_bounded_def, hsep⟩ := bounded_congruence_implies_norm_bound L 𝔥 C hC
  set d := Module.finrank ℚ_[l] C
  let embed_left_real := Module.finBasis ℚ_[l] C
  let β : (Fin d → ℚ_[l]) →ₗ[ℚ_[l]] vec_2 n ℚ_[l] := C.subtype ∘ₗ embed_left_real.equivFun.symm.toLinearMap
  have beta_in_c : ∀ t, β t ∈ C := fun t => (embed_left_real.equivFun.symm t).2
  have βi : LinearMap.ker β = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact C.injective_subtype.comp embed_left_real.equivFun.symm.injective
  obtain ⟨positive_valuation_set, h_antilipschitz, log_approx_bound_2⟩ := β.exists_antilipschitzWith βi
  set B := ∑ i, ‖(embed_left_real i : vec_2 n ℚ_[l])‖
  have e_base_sequence : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h_beta_le_b : ∀ t : Fin d → ℚ_[l], ‖t‖ ≤ 1 → ‖β t‖ ≤ B := fun t ht => by
    have e : β t = ∑ i, t i • (embed_left_real i : vec_2 n ℚ_[l]) := by
      show ((embed_left_real.equivFun.symm t : C) : vec_2 n ℚ_[l]) = _
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      try rfl
    rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg e_base_sequence fun i _ => ?_
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm t i).trans ht)).trans
      (Finset.single_le_sum (f := fun j => ‖(embed_left_real j : vec_2 n ℚ_[l])‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i))
  have rho_eq_s_on_G2 : 0 < prime_norm_real l ^ 2 := pow_pos prime_norm_pos 2
  set μ := min (prime_norm_real l ^ 2) (min r (prime_norm_real l ^ 2 / K))
  have mu_is_nonzero : 0 < μ := lt_min rho_eq_s_on_G2 (lt_min height_zero_real (div_pos rho_eq_s_on_G2 K0))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos mu_is_nonzero (by linarith : (0 : ℝ) < B + 1)) (prime_norm_lt_one_lie_adjugation_intertwining (l := l))
  set R := prime_norm_real l ^ k * B
  have hR : R < μ := by
    have conditional_select : 0 ≤ prime_norm_real l ^ k := pow_nonneg prime_norm_pos.le k
    calc R ≤ prime_norm_real l ^ k * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) conditional_select
      _ < μ / (B + 1) * (B + 1) := mul_lt_mul_of_pos_right hk (by linarith)
      _ = μ := div_mul_cancel₀ _ (by linarith)
  have bad_reduction_condition : R ≤ prime_norm_real l ^ 2 := (hR.trans_le (min_le_left _ _)).le
  have galois_root_adjoin : R < r := hR.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  set q := (prime_norm_real l)⁻¹ ^ 2 * R with h_fourth_component
  have valuation_bounded_by_prime_power : K * q < 1 := by
    have h1 : R < prime_norm_real l ^ 2 / K := hR.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ K0] at h1
    calc K * q = (R * K) * (prime_norm_real l ^ 2)⁻¹ := by rw [h_fourth_component, inv_pow]; ring
      _ < prime_norm_real l ^ 2 * (prime_norm_real l ^ 2)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ rho_eq_s_on_G2.ne'
  have h_prob_pos : (0 : ℝ) < positive_valuation_set := NNReal.coe_pos.2 h_antilipschitz
  obtain ⟨M0, omega1_relation⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < K * positive_valuation_set + 1)) (prime_norm_lt_one_lie_adjugation_intertwining (l := l))
  have hM : prime_norm_real l ^ M0 * (K * positive_valuation_set) ≤ 1 := by
    have p0 : 0 ≤ prime_norm_real l ^ M0 := pow_nonneg prime_norm_pos.le M0
    calc prime_norm_real l ^ M0 * (K * positive_valuation_set) ≤ prime_norm_real l ^ M0 * (K * positive_valuation_set + 1) := by gcongr; linarith
      _ ≤ (K * positive_valuation_set + 1)⁻¹ * (K * positive_valuation_set + 1) := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨l ^ ((k + M0) * d), fun m => ?_⟩
  set m' := m - (k + M0) with hm'
  let trace_sequence : (Fin d → Fin (l ^ m')) → Fin d → ℚ_[l] := fun t i => ((t i : ℕ) : ℚ_[l])
  have h_degree_bound_50 : ∀ t, ‖trace_sequence t‖ ≤ 1 := fun t => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => nat_cast_norm_le_one_lie_adjugation_intertwining _
  let X : (Fin d → Fin (l ^ m')) → sq_matrix n ℚ_[l] := fun t => ((l : ℚ_[l]) ^ k) • ad L ℚ_[l] (β (trace_sequence t))
  have hX : ∀ t, ‖X t‖ ≤ R := fun t => by
    show ‖((l : ℚ_[l]) ^ k) • ad L ℚ_[l] (β (trace_sequence t))‖ ≤ R
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((norm_ad_le_norm L _).trans (h_beta_le_b _ (h_degree_bound_50 t))) (pow_nonneg (norm_nonneg _) k)
  let g : (Fin d → Fin (l ^ m')) → sq_matrix n ℚ_[l] := fun t => exp_series (X t)
  have rho_commutes_with_smul : ∀ t, unitary_condition L (g t) ∧ (g t)⁻¹ = exp_series (-X t) := fun t => exp_lie_and_inverse L ((hX t).trans bad_reduction_condition) (fun x => ad_scalar_commute_identity L _ _ x)
  have core : ∀ t t', t ≠ t' → ¬ matrix_mv_polynomial_entries 𝔥 m ((g t)⁻¹ * g t') := by
    intro t t' h_norm_sq_nonneg hP
    set y := (l : ℚ_[l]) ^ k • (β (trace_sequence t') - β (trace_sequence t)) with h_directed
    have Y_function_t_eq_three : y ∈ C := C.smul_mem _ (C.sub_mem (beta_in_c _) (beta_in_c _))
    have eval_mv_poly_map : ad L ℚ_[l] y = X t' - X t := by
      rw [h_directed, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, almost_complex_lattice_automorphic.L.ad_subtractive_simultaneous_diagonalization_lie, smul_sub]
    set F := (g t)⁻¹ * g t' - 1 - ad L ℚ_[l] y with h_exists_f
    have hF : ‖F‖ ≤ q * ‖y‖ := by
      have hb := exp_neg_mul_approx_bound bad_reduction_condition (hX t) (hX t')
      rw [← eval_mv_poly_map] at hb
      calc ‖F‖ = ‖exp_series (-X t) * exp_series (X t') - 1 - ad L ℚ_[l] y‖ := by rw [h_exists_f, (rho_commutes_with_smul t).2]
        _ ≤ q * ‖ad L ℚ_[l] y‖ := hb
        _ ≤ q * ‖y‖ := by gcongr; exact norm_ad_le_norm L y
    have hy := hsep y Y_function_t_eq_three F (prime_norm_real l ^ m) (by positivity) fun s hs => by
      obtain ⟨b, hb, fourier_transform_sum_b_identity⟩ := hP ((l : ℚ_[l]) ^ N • s) (𝔥.smul_mem _ (approx_condition_A s hs)) (scaled_bounded_def s hs)
      refine ⟨b - (l : ℚ_[l]) ^ N • s, 𝔥.sub_mem hb (𝔥.smul_mem _ (approx_condition_A s hs)), ?_⟩
      rw [neg_int_pow_eq_inv_pow_lie_adjugation_intertwining] at fourier_transform_sum_b_identity
      have e : (ad L ℚ_[l] y + F) *ᵥ ((l : ℚ_[l]) ^ N • s) - (b - (l : ℚ_[l]) ^ N • s) =
          ((g t)⁻¹ * g t') *ᵥ ((l : ℚ_[l]) ^ N • s) - b := by
        rw [h_exists_f, add_sub_cancel, sub_mulVec, one_mulVec]
        abel
      rwa [e]
    have up : ‖y‖ ≤ K * prime_norm_real l ^ m := by
      rcases le_total (prime_norm_real l ^ m) ‖F‖ with h | h
      · rw [max_eq_right h] at hy
        have h2 : ‖y‖ ≤ K * (q * ‖y‖) := hy.trans (mul_le_mul_of_nonneg_left hF K0.le)
        have h3 : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
        exact h3.trans (by positivity)
      · rwa [max_eq_left h] at hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h_norm_sq_nonneg
    have m1 : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | h0
      · exfalso
        have e1 : l ^ m' = 1 := by rw [h0, pow_zero]
        have a1 : (t i).val < 1 := lt_of_lt_of_eq (t i).isLt e1
        have a2 : (t' i).val < 1 := lt_of_lt_of_eq (t' i).isLt e1
        exact hi (Fin.ext (by omega))
      · exact h0
    have mm : m = m' + k + M0 := by omega
    have tail_span := distinct_nat_casts_separated hi
    have d1 : prime_norm_real l ^ m' < ‖trace_sequence t' - trace_sequence t‖ := tail_span.trans_le (norm_le_pi_norm (trace_sequence t' - trace_sequence t) i)
    have d2 : ‖trace_sequence t' - trace_sequence t‖ ≤ positive_valuation_set * ‖β (trace_sequence t') - β (trace_sequence t)‖ := by
      have := log_approx_bound_2.le_mul_dist (trace_sequence t') (trace_sequence t)
      rwa [dist_eq_norm, dist_eq_norm] at this
    have ny : ‖y‖ = prime_norm_real l ^ k * ‖β (trace_sequence t') - β (trace_sequence t)‖ := by
      rw [h_directed, norm_smul, norm_pow]
    have low : K * prime_norm_real l ^ m < ‖y‖ := by
      rw [ny, mm, pow_add, pow_add]
      have conditional_select : 0 < prime_norm_real l ^ k := pow_pos prime_norm_pos k
      have h5 : prime_norm_real l ^ m' < positive_valuation_set * ‖β (trace_sequence t') - β (trace_sequence t)‖ := d1.trans_le d2
      calc K * (prime_norm_real l ^ m' * prime_norm_real l ^ k * prime_norm_real l ^ M0)
          = prime_norm_real l ^ k * prime_norm_real l ^ m' * (prime_norm_real l ^ M0 * K) := by ring
        _ ≤ prime_norm_real l ^ k * prime_norm_real l ^ m' * (1 / positive_valuation_set) := by
          gcongr
          rw [le_div_iff₀ h_prob_pos]
          linarith [hM]
        _ < prime_norm_real l ^ k * (positive_valuation_set * ‖β (trace_sequence t') - β (trace_sequence t)‖) * (1 / positive_valuation_set) := by gcongr
        _ = prime_norm_real l ^ k * ‖β (trace_sequence t') - β (trace_sequence t)‖ := by field_simp
    linarith
  have ginj : Function.Injective g := fun t t' e => by
    by_contra h
    apply core t t' h
    rw [← e, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (rho_commutes_with_smul t).1.1.1)]
    exact congruent_mod_h_one 𝔥 m
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ginj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
    have hm : m ≤ (k + M0) + m' := by omega
    calc l ^ (m * d) ≤ l ^ (((k + M0) + m') * d) :=
          Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.mul_le_mul_right d hm)
      _ = l ^ ((k + M0) * d) * l ^ (m' * d) := by rw [add_mul, pow_add]
  · intro g_at_base hg0
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hg0
    refine ⟨(rho_commutes_with_smul t).1, (matrix_norm_lt_iff_entries_lt height_zero_real).1 ((exp_sub_one_norm_bound ((hX t).trans bad_reduction_condition)).trans_lt ((hX t).trans_lt galois_root_adjoin)), ?_⟩
    intro g1 hg1 hP
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hg1
    by_contra h
    exact core t t' (fun e => h (congrArg g e)) hP

end section_ctx_14

def p_adic_group_card_bound : Prop := ∀ n (L : structure_alt_jac n) (l : ℕ) [Fact l.Prime] (𝔥 : is_symplectic_form n ℚ_[l]) (T : sq_matrix n ℚ_[l]), (special_mu_set L).Nonempty →
  almost_complex_lattice_automorphic.Lie.is_good_transform L T → IsOfFinOrder T → 𝔥.map T.mulVecLin = 𝔥 → (∃ a, T *ᵥ a - a ∉ top_divides_y0 L 𝔥) → ∃ c : ℕ, ∀ m,
    ∃ s : Finset (sq_matrix n ℚ_[l]), s.card ≤ c * l ^ (m * (Module.finrank ℚ_[l] (vec_2 n ℚ_[l] ⧸ top_divides_y0 L 𝔥) - 1)) ∧
      ∀ g, unitary_condition L g → g * T = T * g → ∃ g' ∈ s, unitary_condition L g' ∧ matrix_mv_polynomial_entries 𝔥 m (g'⁻¹ * g)

theorem central_finiteness_implies_main (h2 : p_adic_group_card_bound) : property_with_bound := by
  intro n L l _ 𝔥 T hp hT hfo hh ha r hr
  obtain ⟨c2, norm_inv_two_complex_le_one⟩ := h2 n L l 𝔥 T hp hT hfo hh ha
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (top_divides_y0 L 𝔥)
  have discriminant_of_z : Module.finrank ℚ_[l] C = Module.finrank ℚ_[l] (vec_2 n ℚ_[l] ⧸ top_divides_y0 L 𝔥) :=
    (Submodule.quotientEquivOfIsCompl _ _ hC).finrank_eq.symm
  have Cb : C ≠ ⊥ := fun h0 => by
    obtain ⟨a, ha⟩ := ha
    have e : top_divides_y0 L 𝔥 = ⊤ := by simpa [h0] using hC.sup_eq_top
    exact ha (e ▸ Submodule.mem_top)
  have pos : 0 < Module.finrank ℚ_[l] C := Nat.pos_of_ne_zero fun h => Cb (Submodule.finrank_eq_zero.1 h)
  obtain ⟨c1, hc1⟩ := bounded_congruence_subgroup_existence L 𝔥 C (by rw [inf_comm]; exact hC.inf_eq_bot) hr
  refine ⟨Module.finrank ℚ_[l] C - 1, max c1 c2, fun m => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, hs'⟩ := hc1 m
    refine ⟨s, ?_, hs'⟩
    rw [Nat.sub_add_cancel pos]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · obtain ⟨s, hs, hs'⟩ := norm_inv_two_complex_le_one m
    refine ⟨s, ?_, hs'⟩
    rw [discriminant_of_z]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

section sec_name_2
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem t_preserves_ideal (L : structure_alt_jac n) {T : sq_matrix n ℚ_[l]} (hT : almost_complex_lattice_automorphic.Lie.is_good_transform L T) {𝔥 : is_symplectic_form n ℚ_[l]}
    (hh : 𝔥.map T.mulVecLin = 𝔥) : ∀ x ∈ top_divides_y0 L 𝔥, T *ᵥ x ∈ top_divides_y0 L 𝔥 := by
  intro x hx
  simp only [top_divides_y0, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hx ⊢
  intro b hb
  rw [← hh] at hb
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hb
  rw [Matrix.mulVecLin_apply]
  have e : ad L ℚ_[l] (T *ᵥ y) *ᵥ (T *ᵥ x) = T *ᵥ (ad L ℚ_[l] y *ᵥ x) := by
    rw [mulVec_mulVec, ← hT.2 y, ← mulVec_mulVec]
  rw [e]
  have h1 := Submodule.mem_map_of_mem (f := T.mulVecLin) (hx y hy)
  rw [hh, Matrix.mulVecLin_apply] at h1
  exact h1

theorem fixed_space_dim_bound (L : structure_alt_jac n) {T : sq_matrix n ℚ_[l]} (hT : almost_complex_lattice_automorphic.Lie.is_good_transform L T) {𝔥 : is_symplectic_form n ℚ_[l]}
    (hh : 𝔥.map T.mulVecLin = 𝔥) (ha : ∃ a, T *ᵥ a - a ∉ top_divides_y0 L 𝔥) :
    Module.finrank ℚ_[l] (LinearMap.ker (T.mulVecLin - LinearMap.id)) -
        Module.finrank ℚ_[l] ↥(LinearMap.ker (T.mulVecLin - LinearMap.id) ⊓ top_divides_y0 L 𝔥) ≤
      Module.finrank ℚ_[l] (vec_2 n ℚ_[l] ⧸ top_divides_y0 L 𝔥) - 1 := by
  set F := LinearMap.ker (T.mulVecLin - LinearMap.id)
  set 𝔫 := top_divides_y0 L 𝔥
  have hlt : F ⊔ 𝔫 < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    obtain ⟨a, ha⟩ := ha
    have hm : a ∈ F ⊔ 𝔫 := htop ▸ Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hm
    apply ha
    have hu' : T *ᵥ u = u := by
      have := LinearMap.mem_ker.1 hu
      rw [LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero] at this
      exact this
    rw [mulVec_add, hu', add_sub_add_left_eq_sub]
    exact 𝔫.sub_mem (t_preserves_ideal L hT hh w hw) hw
  have h1 : Module.finrank ℚ_[l] ↥(F ⊔ 𝔫) + Module.finrank ℚ_[l] ↥(F ⊓ 𝔫) =
      Module.finrank ℚ_[l] F + Module.finrank ℚ_[l] 𝔫 := Submodule.finrank_sup_add_finrank_inf_eq F 𝔫
  have h2 : Module.finrank ℚ_[l] ↥(F ⊔ 𝔫) < Module.finrank ℚ_[l] (vec_2 n ℚ_[l]) := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_top] at this
  have h3 : Module.finrank ℚ_[l] (vec_2 n ℚ_[l] ⧸ 𝔫) + Module.finrank ℚ_[l] 𝔫 = Module.finrank ℚ_[l] (vec_2 n ℚ_[l]) :=
    Submodule.finrank_quotient_add_finrank 𝔫
  show Module.finrank ℚ_[l] F - Module.finrank ℚ_[l] ↥(F ⊓ 𝔫) ≤ Module.finrank ℚ_[l] (vec_2 n ℚ_[l] ⧸ 𝔫) - 1
  omega

end sec_name_2

end almost_complex_lattice_automorphic.lie_adjugation_intertwining

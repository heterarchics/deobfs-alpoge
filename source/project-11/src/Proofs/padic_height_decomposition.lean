import Proofs.padic_lattice_approximation

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace padic_height_vanishing
open _root_.NumberField Matrix Function

theorem padic_norm_eq_coe (q : Nat.Primes) (x : ℚ) : seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) x =
    ((padicNorm (q : ℕ) x : ℚ) : ℝ) := rfl

theorem padic_norm_multiplicative (f_is_additive : seminorm_approximation_pairings.modular_forms_eisenstein_galois.height_and_place_bounds) (w : Option Nat.Primes) (x y : ℚ) :
    seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup w (x * y) = seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup w x * seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup w y := by
  rw [← f_is_additive.1, ← f_is_additive.1, ← f_is_additive.1, map_mul]

theorem padic_norm_pos (f_is_additive : seminorm_approximation_pairings.modular_forms_eisenstein_galois.height_and_place_bounds) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠
    0) :
    0 < seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup w x := by
  rw [← f_is_additive.1]
  exact AbsoluteValue.pos _ hx

theorem padic_log_support_finite (f_is_additive : seminorm_approximation_pairings.modular_forms_eisenstein_galois.height_and_place_bounds) {x : ℚ} (hx : x ≠ 0) :
    (support fun q : Nat.Primes => Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) x)).Finite :=
  (f_is_additive.2.2 x hx).1.preimage (Option.some_injective _).injOn

theorem padic_log_support_finite_composed (f_is_additive : seminorm_approximation_pairings.modular_forms_eisenstein_galois.height_and_place_bounds) {B : Type} [Finite B] (h : B
    → ℚ)
    (J : Nat.Primes → B) : (support fun q : Nat.Primes => Real.log
        (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) (h (J q)))).Finite := by
  have hβ : ∀ β : B, (support
      fun q : Nat.Primes => Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) (h β))).Finite := by
    intro β
    by_cases h0 : h β = 0
    · convert Set.finite_empty
      ext q
      simp [h0, padic_norm_eq_coe]
    · exact padic_log_support_finite f_is_additive h0
  refine (Set.finite_iUnion hβ).subset fun q hq => Set.mem_iUnion.2 ⟨J q, hq⟩

theorem product_formula_padic_norms (f_is_additive : seminorm_approximation_pairings.modular_forms_eisenstein_galois.height_and_place_bounds) {x : ℚ} (hx : x ≠ 0) :
    ∑ᶠ q : Nat.Primes, Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) x) = -Real.log |(x : ℝ)| := by
  have h := (f_is_additive.2.2 x hx).2.1
  rw [finsum_option (f :=
      fun w => Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup w x)) (padic_log_support_finite f_is_additive hx)] at h
  have h0 : seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup none x = |(x : ℝ)| := rfl
  rw [h0] at h
  linarith

open Classical in
def local_height_def {B τ : Type} (j : B → ℚ) (u : B → τ → ℚ) (J : Nat.Primes → B) (q : Nat.Primes) : ℝ :=
  Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) (j (J q))) - if ∃ k, seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) (u (J q) k)
      ≠ 1 then Real.log
      (q : ℕ) else 0

theorem height_decomposition_padic_height_vanishing {B τ : Type} (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some (e w)) x)
    (j : B → ℚ) (u : B → τ → ℚ) (I : B) (J : Nat.Primes → B) :
    bounded_height_framework.V.weighted_log_height j u (fun _ => I) (fun w => J (e w)) = Real.log |(j I : ℝ)| + ∑ᶠ q,
        local_height_def j u J q := by
  classical
  unfold bounded_height_framework.V.weighted_log_height local_height_def
  congr 1
  · simp [Rat.infinitePlace_apply]
  · rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    simp only [(he w).1, (he w).2]

open Classical in
def relevant_primes_finset (M : ℕ) (x : ℚ) : Finset ℕ :=
  (Finset.range (x.num.natAbs * x.den + 1)).filter fun q => q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1

def relevant_primes_product (M : ℕ) (x : ℚ) : ℕ := ∏ q ∈ relevant_primes_finset M x, q

theorem mem_denom_set_implies_prime_not_div_M {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ relevant_primes_finset M x) :
    q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1 := (Finset.mem_filter.1 h).2

theorem prime_not_div_M_padic_ne_one_implies_mem {M : ℕ} {x : ℚ} (hx : x ≠ 0) {q : ℕ} (hq : q.Prime) (hM : ¬ q ∣ M)
    (hn : padicNorm q x ≠ 1) : q ∈ relevant_primes_finset M x := by
  have := Fact.mk hq
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2
      (Nat.lt_succ_of_le (Nat.le_of_dvd ?_ ?_)), hq, hM, hn⟩
  · exact Nat.mul_pos (Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx)) x.den_pos
  · by_contra hd
    apply hn
    rw [hq.dvd_mul, not_or] at hd
    have h1 : padicNorm q (x.num : ℚ) = 1 :=
        (padicNorm.int_eq_one_iff _).2 (fun h => hd.1 (Int.natCast_dvd.1 h))
    have h2 : padicNorm q (x.den : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).2 hd.2
    rw [← Rat.num_div_den x, padicNorm.div, h1, h2, div_one]

theorem denominator_positive_padic_height_vanishing (M : ℕ) (x : ℚ) : 0 < relevant_primes_product M x :=
  Finset.prod_pos fun _ hq => (mem_denom_set_implies_prime_not_div_M hq).1.pos

theorem prime_div_denominator_implies_mem {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (h : q ∣ relevant_primes_product M x) :
    q ∈ relevant_primes_finset M x := by
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (mem_denom_set_implies_prime_not_div_M hp).1).1 hqp]

theorem mem_denom_set_padic_norm_denom {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ relevant_primes_finset M x) :
    padicNorm q (relevant_primes_product M x : ℚ) = (q : ℚ)⁻¹ := by
  have hq := (mem_denom_set_implies_prime_not_div_M h).1
  have := Fact.mk hq
  have hnd : ¬ q ∣ ∏ p ∈ (relevant_primes_finset M x).erase q, p := by
    intro hd
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hd
    exact Finset.ne_of_mem_erase hp ((Nat.prime_dvd_prime_iff_eq hq
      (mem_denom_set_implies_prime_not_div_M (Finset.mem_of_mem_erase hp)).1).1 hqp).symm
  rw [relevant_primes_product, ← Finset.mul_prod_erase _ _ h, Nat.cast_mul, padicNorm.mul,
      padicNorm.padicNorm_p_of_prime,
    (padicNorm.nat_eq_one_iff _).2 hnd, mul_one]

theorem padic_norm_t_over_denom_bound {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (t : ℤ) :
    padicNorm q ((t : ℚ) / relevant_primes_product M x) ≤ if q ∣ M ∨ padicNorm q x = 1 then 1
        else (q : ℚ) := by
  have := Fact.mk hq
  have ht : padicNorm q (t : ℚ) ≤ 1 := padicNorm.of_int t
  rw [padicNorm.div]
  by_cases hS : q ∈ relevant_primes_finset M x
  · have h := mem_denom_set_implies_prime_not_div_M hS
    rw [mem_denom_set_padic_norm_denom hS, if_neg (by tauto), div_inv_eq_mul]
    calc padicNorm q (t : ℚ) * q ≤ 1 * q := by gcongr
      _ = q := one_mul _
  · have hnd : ¬ q ∣ relevant_primes_product M x := fun h => hS (prime_div_denominator_implies_mem hq h)
    rw [(padicNorm.nat_eq_one_iff _).2 hnd, div_one]
    split_ifs
    · exact ht
    · exact ht.trans (by exact_mod_cast hq.one_lt.le)

theorem padic_norm_prime_div_bound {q P : ℕ} (hq : q.Prime) (h : q ∣ P) : padicNorm q (P : ℚ) ≤
    (q : ℚ)⁻¹ := by
  have := Fact.mk hq
  have := (padicNorm.dvd_iff_norm_le (p := q) (n := 1) (z := (P : ℤ))).1
      (by simpa using Int.natCast_dvd_natCast.2 h)
  simpa using this

theorem vanishing_determinant_nontrivial_kernel {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (h : ∀ I, matrix_det_of_places μ I = 0) :
    ∃ v₀ : Fin s → ℚ, v₀ ≠ 0 ∧ ∀ φ, v₀ ⬝ᵥ μ φ = 0 := by
  classical
  have h_deformation : Submodule.span ℚ (Set.range μ) ≠ ⊤ := by
    intro htop
    obtain ⟨t, height_one_spectrum_of_maximal, lin_indep_witness, hli⟩ := exists_linearIndependent ℚ (Set.range μ)
    let b : Module.Basis t ℚ (Fin s → ℚ) :=
        Module.Basis.mk hli (by rw [Subtype.range_coe, lin_indep_witness, htop])
    let e : Fin s ≃ t := (Pi.basisFun ℚ (Fin s)).indexEquiv b
    have hmem : ∀ k, ∃ φ, μ φ = ((e k : t) : Fin s → ℚ) := fun k => height_one_spectrum_of_maximal (e k).2
    choose I hI using hmem
    have h_ring_extension : LinearIndependent ℚ (Matrix.of fun a k => μ (I k) a).col := by
      have heq : (Matrix.of fun a k => μ (I k) a).col = fun k => ((e k : t) : Fin s → ℚ) := by
        ext k a
        simp [Matrix.col, hI]
      rw [heq]
      exact hli.comp e e.injective
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 h_ring_extension)
    exact hd.ne_zero (h I)
  obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h_deformation)
  have key : ∀ x, (fun a => g fun j => if a = j then 1 else 0) ⬝ᵥ x = g x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ g x]
    simp [dotProduct, mul_comm]
  refine ⟨fun a => g fun j => if a = j then 1 else 0, fun h0 => hg0
      (LinearMap.ext fun x => ?_), fun φ => ?_⟩
  · rw [← key x, h0, zero_dotProduct, LinearMap.zero_apply]
  · rw [key]
    exact LinearMap.mem_ker.1 (hg (Submodule.subset_span ⟨φ, rfl⟩))


theorem collision_with_bounded_inner_products {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (μ : Φ → Fin s → ℚ) (M ρ C : ℕ)
    (coloring_exists : (Fin s → ℚ) → Fin C) (h : ∀ I, matrix_det_of_places μ I = 0) :
    ∃ v v', v ≠ v' ∧ coloring_exists v = coloring_exists v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧
      padic_condition_M_f M f μ (v - v') := by
  obtain ⟨v₀, hv₀, h_vanishing_det⟩ := vanishing_determinant_nontrivial_kernel μ h
  obtain ⟨t, t', h_norm_sq_nonneg, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (C + 1) => coloring_exists (((t : ℕ) : ℚ) • v₀)) (by simp)
  refine ⟨((t : ℕ) : ℚ) • v₀, ((t' : ℕ) : ℚ) • v₀, fun heq => h_norm_sq_nonneg (Fin.ext ?_), hcol, fun φ => ?_,
    fun φ q _ => ?_⟩
  · exact_mod_cast smul_left_injective ℚ hv₀ heq
  · simp only [smul_dotProduct, h_vanishing_det, smul_zero, abs_zero, and_self]
    positivity
  · simp only [sub_dotProduct, smul_dotProduct, h_vanishing_det, smul_zero, sub_self, padicNorm.zero]
    split_ifs <;> positivity


def eval_matrix_padic_height_vanishing {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun a k => μ (I k) a

theorem eval_matrix_det_eq_vanishing {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) :
    (eval_matrix_padic_height_vanishing μ I).det = matrix_det_of_places μ I := rfl

theorem inverse_eval_matrix_entry_bound {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ} (hm : matrix_det_of_places μ I₀ ≠ 0)
    (hmax : ∀ I, |matrix_det_of_places μ I| ≤ |matrix_det_of_places μ I₀|) (φ : Φ) (k : Fin s) :
    |((eval_matrix_padic_height_vanishing μ I₀)⁻¹ *ᵥ μ φ) k| ≤ 1 := by
  have hc : (eval_matrix_padic_height_vanishing μ I₀).updateCol k (μ φ) = eval_matrix_padic_height_vanishing μ (Function.update I₀ k φ) := by
    ext a k'
    by_cases hk : k' = k
    · subst hk
      simp [eval_matrix_padic_height_vanishing]
    · simp [eval_matrix_padic_height_vanishing, Matrix.updateCol_ne hk, Function.update_of_ne hk]
  have h1 : ((eval_matrix_padic_height_vanishing μ I₀)⁻¹ *ᵥ μ φ) k = matrix_det_of_places μ (Function.update I₀ k φ) / matrix_det_of_places μ I₀ := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
        Pi.smul_apply, smul_eq_mul,
      Matrix.cramer_apply, hc, Ring.inverse_eq_inv, eval_matrix_det_eq_vanishing, eval_matrix_det_eq_vanishing,
          div_eq_inv_mul]
  rw [h1, abs_div]
  exact (div_le_one (abs_pos.2 hm)).2 (hmax _)

theorem inverse_eval_matrix_column_identity {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ}
    (hm : matrix_det_of_places μ I₀ ≠ 0) (k : Fin s) :
    (eval_matrix_padic_height_vanishing μ I₀)⁻¹ *ᵥ μ (I₀ k) = Pi.single k 1 := by
  have h1 : μ (I₀ k) = eval_matrix_padic_height_vanishing μ I₀ *ᵥ Pi.single k 1 := by
    rw [Matrix.mulVec_single_one]
    ext a
    simp [eval_matrix_padic_height_vanishing, Matrix.col]
  rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (eval_matrix_padic_height_vanishing μ I₀)
    (by rw [eval_matrix_det_eq_vanishing]; exact isUnit_iff_ne_zero.2 hm), Matrix.one_mulVec]

theorem scaled_vanishing_determinant_formula {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I₀ : Fin s → Φ) (r : Φ → ℚ)
    (J : Fin s → Φ) :
    matrix_det_of_places (fun φ a => r φ * ((eval_matrix_padic_height_vanishing μ I₀)⁻¹ *ᵥ μ φ) a) J =
      (∏ k, r (J k)) * ((matrix_det_of_places μ I₀)⁻¹ * matrix_det_of_places μ J) := by
  have left_kernel_of_one_minus_eps : (Matrix.of fun a k => ((eval_matrix_padic_height_vanishing μ I₀)⁻¹ *ᵥ μ (J k)) a) =
      (eval_matrix_padic_height_vanishing μ I₀)⁻¹ * eval_matrix_padic_height_vanishing μ J := by
    ext a k
    simp [eval_matrix_padic_height_vanishing, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h1 := Matrix.det_mul_row (fun k => r (J k))
      (Matrix.of fun a k => ((eval_matrix_padic_height_vanishing μ I₀)⁻¹ *ᵥ μ (J k)) a)
  simp only [Matrix.of_apply] at h1
  rw [matrix_det_of_places, h1, left_kernel_of_one_minus_eps, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, eval_matrix_det_eq_vanishing,
    eval_matrix_det_eq_vanishing]


theorem log_vanishing_upper_bound (f_is_additive : seminorm_approximation_pairings.modular_forms_eisenstein_galois.height_and_place_bounds) {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (hf : ∀ φ, f φ ≠ 0)
    (μ ν : Φ → Fin s → ℚ) {M D : ℕ} (hM : 0 < M) (hD : 0 < D) (I₀ : Fin s → Φ) (hm : matrix_det_of_places μ I₀ ≠ 0)
    (hν : ∀ J, matrix_det_of_places ν J = (∏ k, ((relevant_primes_product M (f (J k)) : ℚ) / D)) *
        ((matrix_det_of_places μ I₀)⁻¹ * matrix_det_of_places μ J))
    (J : Nat.Primes → Fin s → Φ) (left_kernel_of_one_minus_eps : ∀ q, matrix_det_of_places ν (J q) ≠ 0) (h_mv_poly_sub : ∀ q, matrix_det_of_places μ (J q) ≠ 0)
        (q : Nat.Primes) :
    Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) (matrix_det_of_places ν (J q))) ≤
      local_height_def (matrix_det_of_places μ) (fun I k => f (I k)) J q + -Real.log
          (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) ((M : ℚ) * (D : ℚ) ^ s * matrix_det_of_places μ I₀)) := by
  have hq : (q : ℕ).Prime := q.2
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have h_log_height_nonneg_3 : (M : ℚ) * (D : ℚ) ^ s * matrix_det_of_places μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have hq_inv : 0 < M * ∏ k, relevant_primes_product M (f (J q k)) :=
    Nat.mul_pos hM (Finset.prod_pos fun k _ => denominator_positive_padic_height_vanishing _ _)
  have hP0 : ((M * ∏ k, relevant_primes_product M (f (J q k)) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hq_inv.ne'
  have fiber_product_construction : matrix_det_of_places ν (J q) * ((M : ℚ) * (D : ℚ) ^ s * matrix_det_of_places μ I₀) =
      ((M * ∏ k, relevant_primes_product M (f (J q k)) : ℕ) : ℚ) * matrix_det_of_places μ (J q) := by
    rw [hν, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    field_simp
  have habs := congrArg (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q)) fiber_product_construction
  rw [padic_norm_multiplicative f_is_additive (some q) (matrix_det_of_places ν (J q)), padic_norm_multiplicative f_is_additive (some q) _ (matrix_det_of_places μ (J q))] at habs
  have ha := padic_norm_pos f_is_additive (some q) (left_kernel_of_one_minus_eps q)
  have hx := padic_norm_pos f_is_additive (some q) h_log_height_nonneg_3
  have hb := padic_norm_pos f_is_additive (some q) (h_mv_poly_sub q)
  have hp := padic_norm_pos f_is_additive (some q) hP0
  have nonvanishing_log_representation := congrArg Real.log habs
  rw [Real.log_mul ha.ne' hx.ne', Real.log_mul hp.ne' hb.ne'] at nonvanishing_log_representation
  have log_witness_bound : Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) ((M * ∏ k, relevant_primes_product M (f (J q k)) : ℕ) :
      ℚ)) +
      Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) (matrix_det_of_places μ (J q))) ≤ local_height_def (matrix_det_of_places μ)
          (fun I k => f (I k)) J q := by
    unfold local_height_def
    split_ifs with hk
    · obtain ⟨k, hk⟩ := hk
      beta_reduce at hk
      have hdvd : (q : ℕ) ∣ M * ∏ k, relevant_primes_product M (f (J q k)) := by
        by_cases q_in_span_2 : (q : ℕ) ∣ M
        · exact q_in_span_2.mul_right _
        · have hmem : (q : ℕ) ∈ relevant_primes_finset M (f (J q k)) :=
            prime_not_div_M_padic_ne_one_implies_mem (hf _) hq q_in_span_2 (fun h1 => hk (by rw [padic_norm_eq_coe, h1, Rat.cast_one]))
          have h1 : (q : ℕ) ∣ relevant_primes_product M (f (J q k)) :=
              Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
          exact Dvd.dvd.mul_left
              (h1.trans (Finset.dvd_prod_of_mem (fun k => relevant_primes_product M (f (J q k)))
            (Finset.mem_univ k))) _
      have h2 := padic_norm_prime_div_bound hq hdvd
      have h3 : Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) ((M * ∏ k, relevant_primes_product M (f (J q k)) : ℕ) :
          ℚ)) ≤
          -Real.log (q : ℕ) := by
        rw [← Real.log_inv]
        refine Real.log_le_log hp ?_
        rw [padic_norm_eq_coe]
        have h4 := (Rat.cast_le (K := ℝ)).2 h2
        rwa [Rat.cast_inv, Rat.cast_natCast] at h4
      linarith
    · have h3 : Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q)
        ((M * ∏ k, relevant_primes_product M (f (J q k)) : ℕ) : ℚ)) ≤ 0 := by
        refine Real.log_nonpos hp.le ?_
        rw [padic_norm_eq_coe]
        have := Fact.mk hq
        exact ((Rat.cast_le (K := ℝ)).2 (padicNorm.of_nat _)).trans_eq Rat.cast_one
      linarith
  linarith


theorem sum_log_vanishing_determinants_bound (f_is_additive : seminorm_approximation_pairings.modular_forms_eisenstein_galois.height_and_place_bounds) (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some (e w)) x)
    {s : ℕ} {Φ : Type} [Fintype Φ] (f : Φ → ℚ) (hf : ∀ φ, f φ ≠ 0) (μ ν : Φ → Fin s → ℚ)
        {M D : ℕ} (hM : 0 < M)
    (hD : 0 < D) (I₀ : Fin s → Φ) (hm : matrix_det_of_places μ I₀ ≠ 0)
    (hν : ∀ J, matrix_det_of_places ν J = (∏ k, ((relevant_primes_product M (f (J k)) : ℚ) / D)) *
        ((matrix_det_of_places μ I₀)⁻¹ * matrix_det_of_places μ J))
    {V : ℝ} (hV : bounded_by_V f μ V) (J : Nat.Primes → Fin s → Φ) (left_kernel_of_one_minus_eps : ∀ q, matrix_det_of_places ν (J q) ≠ 0) :
    ∑ᶠ q, Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) (matrix_det_of_places ν (J q))) ≤ V + Real.log M + Real.log ((D :
        ℝ) ^ s) := by
  have h_mv_poly_sub : ∀ q, matrix_det_of_places μ (J q) ≠ 0 := fun q h0 => left_kernel_of_one_minus_eps q (by rw [hν, h0, mul_zero, mul_zero])
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have h_log_height_nonneg_3 : (M : ℚ) * (D : ℚ) ^ s * matrix_det_of_places μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have hframe := (height_decomposition_padic_height_vanishing e he (matrix_det_of_places μ) (fun I k => f (I k)) I₀ J).symm.trans_le
    (hV _ _ (fun _ => hm) fun w => h_mv_poly_sub (e w))
  have h_compatibility : (support fun q => local_height_def (matrix_det_of_places μ) (fun I k => f (I k)) J q).Finite := by
    have hind : ∀ k : Fin s, (support fun q : Nat.Primes =>
        Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) ((fun β : Fin s → Φ => f (β k)) (J q)))).Finite :=
      fun k => padic_log_support_finite_composed f_is_additive (fun β => f (β k)) J
    refine ((padic_log_support_finite_composed f_is_additive (matrix_det_of_places μ) J).union (Set.finite_iUnion hind)).subset ?_
    intro q hq
    rw [mem_support] at hq
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, mem_support, not_or, not_exists, not_not] at hno
    have hk : ¬ ∃ k, seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) (f (J q k)) ≠ 1 := by
      push_neg
      exact fun k => Real.eq_one_of_pos_of_log_eq_zero (padic_norm_pos f_is_additive _ (hf _)) (hno.2 k)
    exact hq (by simp only [local_height_def, if_neg hk, hno.1, sub_zero])
  have h_finite_nonsep : (support fun q : Nat.Primes => -Real.log
      (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) ((M : ℚ) * (D : ℚ) ^ s * matrix_det_of_places μ I₀))).Finite :=
    (padic_log_support_finite f_is_additive h_log_height_nonneg_3).subset fun q hq => by simpa [mem_support] using hq
  have h_log_x_ge_one : Real.log |(((M : ℚ) * (D : ℚ) ^ s * matrix_det_of_places μ I₀ : ℚ) : ℝ)| =
      Real.log M + Real.log ((D : ℝ) ^ s) + Real.log |(matrix_det_of_places μ I₀ : ℝ)| := by
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hD' : (D : ℝ) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD.ne')
    have h1 : |(((M : ℚ) * (D : ℚ) ^ s * matrix_det_of_places μ I₀ : ℚ) : ℝ)| = (M : ℝ) *
        (D : ℝ) ^ s * |(matrix_det_of_places μ I₀ : ℝ)| := by
      push_cast
      rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    rw [h1, Real.log_mul (mul_ne_zero hM' hD') (abs_ne_zero.2 (Rat.cast_ne_zero.2 hm)),
        Real.log_mul hM' hD']
  calc ∑ᶠ q, Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) (matrix_det_of_places ν (J q)))
      ≤ ∑ᶠ q, (local_height_def (matrix_det_of_places μ) (fun I k => f (I k)) J q +
          -Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) ((M : ℚ) * (D : ℚ) ^ s * matrix_det_of_places μ I₀))) := by
        refine finsum_le_finsum ?_ ?_ fun q => log_vanishing_upper_bound f_is_additive f hf μ ν hM hD I₀ hm hν J left_kernel_of_one_minus_eps h_mv_poly_sub q
        · exact padic_log_support_finite_composed f_is_additive (matrix_det_of_places ν) J
        · exact (h_compatibility.union h_finite_nonsep).subset (support_add _ _)
    _ = ∑ᶠ q, local_height_def (matrix_det_of_places μ) (fun I k => f (I k)) J q +
          ∑ᶠ q, -Real.log (seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) ((M : ℚ) * (D : ℚ) ^ s * matrix_det_of_places μ I₀)) := by
        apply finsum_add_distrib
        · exact h_compatibility
        · exact h_finite_nonsep
    _ = ∑ᶠ q, local_height_def (matrix_det_of_places μ) (fun I k => f (I k)) J q +
          Real.log |(((M : ℚ) * (D : ℚ) ^ s * matrix_det_of_places μ I₀ : ℚ) : ℝ)| := by
        rw [finsum_neg_distrib, product_formula_padic_norms f_is_additive h_log_height_nonneg_3, neg_neg]
    _ ≤ V + Real.log M + Real.log ((D : ℝ) ^ s) := by
        rw [h_log_x_ge_one]
        linarith

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.padic_height_vanishing

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
open Matrix padic_height_vanishing

theorem main_theorem_statement_implication : padic_height_vanishing := by
  classical
  intro prime_count_in_range f_is_additive dual s Φ _ f μ V M ρ C coloring_exists hf hM hV hC
  by_cases total_coeff_degree : ∀ I, matrix_det_of_places μ I = 0
  · exact collision_with_bounded_inner_products f μ M ρ C coloring_exists total_coeff_degree
  push_neg at total_coeff_degree
  obtain ⟨I₁, hI₁⟩ := total_coeff_degree
  have : Nonempty (Fin s → Φ) := ⟨I₁⟩
  obtain ⟨I₀, hI₀⟩ := Finite.exists_max fun I : Fin s → Φ => |matrix_det_of_places μ I|
  have hm : matrix_det_of_places μ I₀ ≠ 0 := fun h0 =>
    hI₁ (abs_eq_zero.1 (le_antisymm (by simpa [h0] using hI₀ I₁) (abs_nonneg _)))
  obtain ⟨e, he⟩ := prime_count_in_range
  set D : ℕ := ∏ φ, relevant_primes_product M (f φ) with hD
  have discriminant_pos : 0 < D := Finset.prod_pos fun φ _ => denominator_positive_padic_height_vanishing _ _
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast discriminant_pos.ne'
  set ν : Φ → Fin s → ℚ := fun φ a => (relevant_primes_product M (f φ) : ℚ) / D *
      ((eval_matrix_padic_height_vanishing μ I₀)⁻¹ *ᵥ μ φ) a with hν
  have h_inv_power_in_submod : ∀ J, matrix_det_of_places ν J = (∏ k, ((relevant_primes_product M (f (J k)) : ℚ) / D)) *
      ((matrix_det_of_places μ I₀)⁻¹ * matrix_det_of_places μ J) :=
    fun J => scaled_vanishing_determinant_formula μ I₀ (fun φ => (relevant_primes_product M (f φ) : ℚ) / D) J
  have h_deformation : ∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν) := by
    intro a
    have hc0 : (relevant_primes_product M (f (I₀ a)) : ℚ) ≠ 0 :=
        by exact_mod_cast (denominator_positive_padic_height_vanishing _ _).ne'
    have hdvd : relevant_primes_product M (f (I₀ a)) ∣ D :=
      Finset.dvd_prod_of_mem (fun φ => relevant_primes_product M (f φ)) (Finset.mem_univ _)
    have h1 : (Pi.single a 1 : Fin s → ℚ) =
        ((D / relevant_primes_product M (f (I₀ a)) : ℕ) : ℤ) • ν (I₀ a) := by
      ext b
      simp only [hν, inverse_eval_matrix_column_identity μ hm, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
          Nat.cast_div hdvd hc0]
      rw [← mul_assoc, div_mul_div_comm, mul_comm (D : ℚ) _, div_self
          (mul_ne_zero hc0 hD0), one_mul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I₀ a, rfl⟩)
  obtain ⟨C', cl, hC', nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := dual s Φ ν (V + Real.log M + Real.log ((D : ℝ) ^ s)) h_deformation
    fun J left_kernel_of_one_minus_eps => sum_log_vanishing_determinants_bound f_is_additive e he f hf μ ν hM discriminant_pos I₀ hm h_inv_power_in_submod hV J left_kernel_of_one_minus_eps
  obtain ⟨w, hw⟩ : ∃ w : (Fin s → Fin (ρ * D)) → Fin s → ℚ, ∀ y k, w y k = ((y k : ℕ) : ℚ) / D :=
    ⟨_, fun _ _ => rfl⟩
  have v_comp_mu_eq : ∀ y φ, (w y ᵥ* (eval_matrix_padic_height_vanishing μ I₀)⁻¹) ⬝ᵥ μ φ = w y ⬝ᵥ ((eval_matrix_padic_height_vanishing μ I₀)⁻¹ *ᵥ μ φ) :=
    fun y φ => (Matrix.dotProduct_mulVec _ _ _).symm
  have hcard : Fintype.card (Fin C' × Fin C) < Fintype.card (Fin s → Fin (ρ * D)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have norm_quotient_ge_one : (0 : ℝ) < (D : ℝ) ^ s := pow_pos (by exact_mod_cast discriminant_pos) s
    have hE : Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) = M * Real.exp V *
        (D : ℝ) ^ s := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hMr, Real.exp_log norm_quotient_ge_one]
      ring
    have h1 : (C' : ℝ) * C < ((ρ * D : ℕ) : ℝ) ^ s :=
      calc (C' : ℝ) * C ≤ Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) * C := by gcongr
        _ = (C * M * Real.exp V) * (D : ℝ) ^ s := by rw [hE]; ring
        _ < (ρ : ℝ) ^ s * (D : ℝ) ^ s := mul_lt_mul_of_pos_right hC norm_quotient_ge_one
        _ = ((ρ * D : ℕ) : ℝ) ^ s := by push_cast; ring
    exact_mod_cast h1
  obtain ⟨y, y', h_eval_pair, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun y => (cl fun a => ((y a : ℕ) : ℤ), coloring_exists (w y ᵥ* (eval_matrix_padic_height_vanishing μ I₀)⁻¹))) hcard
  have h_psi_prop_2 : cl (fun a => ((y a : ℕ) : ℤ)) = cl fun a => ((y' a : ℕ) : ℤ) := congrArg Prod.fst hF
  have h_cone_matrix : coloring_exists (w y ᵥ* (eval_matrix_padic_height_vanishing μ I₀)⁻¹) = coloring_exists (w y' ᵥ* (eval_matrix_padic_height_vanishing μ I₀)⁻¹) :=
    congrArg Prod.snd hF
  have homogeneous_component_id : ∀ y k, (w y ᵥ* (eval_matrix_padic_height_vanishing μ I₀)⁻¹) ⬝ᵥ μ (I₀ k) = w y k := by
    intro y k
    rw [v_comp_mu_eq, inverse_eval_matrix_column_identity μ hm, dotProduct_single, mul_one]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ y φ, |(w y ᵥ* (eval_matrix_padic_height_vanishing μ I₀)⁻¹) ⬝ᵥ μ φ| ≤ s * ρ := by
    intro y φ
    rw [v_comp_mu_eq, dotProduct]
    calc |∑ k, w y k * ((eval_matrix_padic_height_vanishing μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ∑ k, |w y k *
          ((eval_matrix_padic_height_vanishing μ I₀)⁻¹ *ᵥ μ φ) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin s, (ρ : ℚ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          have h1 : |w y k| ≤ ρ := by
            rw [hw, abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast discriminant_pos)]
            exact_mod_cast (y k).isLt.le
          calc |w y k| * |((eval_matrix_padic_height_vanishing μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ρ * 1 :=
                mul_le_mul h1 (inverse_eval_matrix_entry_bound μ hm hI₀ φ k) (abs_nonneg _) (by positivity)
            _ = ρ := mul_one _
      _ = s * ρ := by simp
  refine ⟨w y ᵥ* (eval_matrix_padic_height_vanishing μ I₀)⁻¹, w y' ᵥ* (eval_matrix_padic_height_vanishing μ I₀)⁻¹,
    fun heq => h_eval_pair (funext fun k => Fin.ext ?_), h_cone_matrix, fun φ => ⟨homogeneous_poly_eval_bound_galois_valuation_analytic_structure y φ, homogeneous_poly_eval_bound_galois_valuation_analytic_structure y' φ⟩,
        fun φ q hq => ?_⟩
  · have h1 := congrArg (· ⬝ᵥ μ (I₀ k)) heq
    simp only [homogeneous_component_id, hw] at h1
    exact_mod_cast (div_left_inj' hD0).1 h1
  · obtain ⟨t, ht⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ _ h_psi_prop_2 φ
    have hc0 : (relevant_primes_product M (f φ) : ℚ) ≠ 0 := by exact_mod_cast (denominator_positive_padic_height_vanishing _ _).ne'
    have heq : (w y ᵥ* (eval_matrix_padic_height_vanishing μ I₀)⁻¹ - w y' ᵥ* (eval_matrix_padic_height_vanishing μ I₀)⁻¹) ⬝ᵥ μ φ =
        (t : ℚ) / relevant_primes_product M (f φ) := by
      rw [eq_div_iff hc0, sub_dotProduct, v_comp_mu_eq, v_comp_mu_eq, ← ht]
      simp only [dotProduct, hν, hw]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast
      ring
    rw [heq, Nat.cast_ite, Nat.cast_one]
    exact padic_norm_t_over_denom_bound hq t

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds

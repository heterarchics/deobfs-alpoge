import Proofs.cone_decomposition_fundamental

noncomputable section

open Set

namespace bounded_height_framework.transcendence_height_bounds

open height_bound_conjectures_2 height_bound_conjectures_2.Cone height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (squared_norm_sum_main_multivariable_approximation valuation_dominance_condition_main_multivariable_approximation)

theorem cone_squared_norm_nonnegativity {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v := Finset.sum_nonneg fun _ _ => by positivity

theorem single_norm_sq_le_sum_sq {ι : Type} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem squared_norm_vector_upper_bound {ι : Type} [Fintype ι] (v : ι → ℂ) {b : ℝ} (h : ∀ i, ‖v i‖ ^ 2 ≤ b) : squared_norm_sum_main_multivariable_approximation v ≤ Fintype.card ι * b :=
  (Finset.sum_le_card_nsmul _ _ b fun i _ => h i).trans_eq (by simp)

theorem quadratic_form_bounded_on_compact {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) : ∃ i, squared_norm_sum_main_multivariable_approximation v ≤ Fintype.card ι * ‖v i‖ ^ 2 :=
  (Finite.exists_max fun i => ‖v i‖ ^ 2).imp fun _ h => squared_norm_vector_upper_bound v h

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K} {n : ℕ}

theorem valuation_val_mul (φ : complex_points_of_subalgebra R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [complex_points_of_subalgebra.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

theorem alg_hom_val_pow (φ : complex_points_of_subalgebra R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [complex_points_of_subalgebra.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

theorem alg_hom_val_one (φ : complex_points_of_subalgebra R) : φ.val (1 : K) = 1 := by
  simp only [complex_points_of_subalgebra.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

theorem alg_hom_val_inv_ne_zero (φ : complex_points_of_subalgebra R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h₀ : s ≠ 0) : φ.val s ≠ 0 :=
  left_ne_zero_of_mul (by rw [← valuation_val_mul φ hs hs', mul_inv_cancel₀ h₀, alg_hom_val_one]; exact one_ne_zero)

theorem norm_pos_on_sphere {ι : Type} [Fintype ι] (φ : complex_points_of_subalgebra R) {w : ι → K} (i : ι) (hs : w i ∈ R) (hs' : (w i)⁻¹ ∈ R)
    (h₀ : w i ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp w) :=
  (pow_pos (norm_pos_iff.2 (alg_hom_val_inv_ne_zero φ hs hs' h₀)) 2).trans_le (single_norm_sq_le_sum_sq (φ.to_int_finsupp w) i)

theorem nonvanishing_in_target_set (A : cone_type k K n) (P : cone_data_cone_fundamental_theory K) (a : Fin A.N → Fin n → ℕ) {U : structure_with_polynomial_data (complex_points_of_subalgebra R) n}
    (c M s r : ℕ) (real : main_hypotheses_bundle_discriminant_height_main U A.next_w A.D) (hA : ∀ i, A.w i ∈ R) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (hω : ∀ b, A.σ b ^ c * cone_weight_ratio A a b ∈ R) (b₀ : Fin A.N) (inv : (A.σ b₀ ^ c * cone_weight_ratio A a b₀)⁻¹ ∈ R)
    (omega_singleton : A.σ b₀ ^ c * cone_weight_ratio A a b₀ ≠ 0) {l₀ : Fin P.len} (w₀ : P.w 0 l₀ ≠ 0) (one : P.w 1 l₀ = 1) {q : K}
    (hq : q ∈ R) (hq' : q⁻¹ ∈ R) (q₀ : q ≠ 0)
    (dom : ∀ z : Fin P.len × Fin (n + 1), valuation_dominance_condition_main_multivariable_approximation k (fun y : Fin A.N × Fin P.len =>
      (A.σ y.1 ^ c * cone_weight_ratio A a y.1) ^ M * P.w 4 y.2 ^ r) (P.w 0 z.1 ^ s * q * A.w (A.o z.2) ^ (c * M))) :
    ∃ h ∈ U.cauchy_bounded_distance (target A P a U c M s 0 r), h ≠ 0 := by
  classical
  choose B hB using fun z : Fin P.len × Fin (n + 1) => real.lift_growth_bounds_height_bound_implication_chain _ _ _
    (fun y => by exact R.mul_mem (R.pow_mem (hω y.1) M) (R.pow_mem (hw 4 y.2).1 r))
    (by exact R.mul_mem (R.mul_mem (R.pow_mem (hw 0 z.1).1 s) hq) (R.pow_mem (hA _) _)) (dom z)
  refine ⟨U.Ω.indicator (complex_points_of_subalgebra.val q), ⟨fun O σ hσ => ((real.weakly_differentiable_of_norm_bounded q hq).1 O σ hσ).congr fun ζ hζ => by
    simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1], fun x hx => indicator_of_notMem hx _,
    (P.len : ℝ) ^ s * (n + 1) ^ (c * M) * ((∑ z, |B z|) * (A.N * P.len)), fun φ hφ => ?_⟩, fun h => ?_⟩
  swap
  · obtain ⟨x, hx⟩ := real.prime_homogeneous_ideal_from_evaluation.2.nonempty
    exact alg_hom_val_inv_ne_zero x hq hq' q₀ ((indicator_of_mem hx _).symm.trans (congrFun h x))
  have : Nonempty (Fin P.len) := ⟨l₀⟩
  have N₀ := norm_pos_on_sphere φ l₀ (hw 0 l₀).1 (hw 0 l₀).2 w₀
  have N₁ : 1 ≤ squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (P.w 1)) := by simpa [complex_points_of_subalgebra.to_int_finsupp, one, alg_hom_val_one] using single_norm_sq_le_sum_sq (φ.to_int_finsupp (P.w 1)) l₀
  have h_norm_sphere := norm_pos_on_sphere φ (w := fun b => A.σ b ^ c * cone_weight_ratio A a b) b₀ (hω b₀) inv omega_singleton
  have N₄ := cone_squared_norm_nonnegativity (φ.to_int_finsupp (P.w 4))
  have h_approx_bound_11 := cone_squared_norm_nonnegativity (φ.to_int_finsupp A.next_w)
  have sum : squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (A.w ∘ A.o)) = 1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp A.next_w) := by
    simp only [squared_norm_sum_main_multivariable_approximation, complex_points_of_subalgebra.to_int_finsupp, Fin.sum_univ_succ, Function.comp, A.one, alg_hom_val_one, norm_one, one_pow]
    rfl
  obtain ⟨l, hl⟩ := quadratic_form_bounded_on_compact (φ.to_int_finsupp (P.w 0))
  obtain ⟨i, hi⟩ := quadratic_form_bounded_on_compact (φ.to_int_finsupp (A.w ∘ A.o))
  rw [sum] at hi
  have fg_implies_finite_span := squared_norm_vector_upper_bound (φ.to_int_finsupp fun y : Fin A.N × Fin P.len => (A.σ y.1 ^ c * cone_weight_ratio A a y.1) ^ M * P.w 4 y.2 ^ r)
    (b := squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp fun b => A.σ b ^ c * cone_weight_ratio A a b) ^ M * (1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (P.w 4))) ^ r) fun y => by
      rw [complex_points_of_subalgebra.to_int_finsupp, valuation_val_mul φ (R.pow_mem (hω _) _) (R.pow_mem (hw 4 _).1 _), alg_hom_val_pow φ (hω _), alg_hom_val_pow φ (hw 4 _).1,
        norm_mul, norm_pow, norm_pow, mul_pow, pow_right_comm _ M, pow_right_comm _ r]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (single_norm_sq_le_sum_sq (φ.to_int_finsupp fun b => A.σ b ^ c * cone_weight_ratio A a b) y.1) M)
        (pow_le_pow_left₀ (by positivity) ((single_norm_sq_le_sum_sq (φ.to_int_finsupp (P.w 4)) y.2).trans (by linarith)) r) (by positivity)
        (by positivity)
  have key := (hB (l, i) φ).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun z => |B z|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _))) fg_implies_finite_span (cone_squared_norm_nonnegativity _) (by positivity))
  rw [valuation_val_mul φ (R.mul_mem (R.pow_mem (hw 0 _).1 _) hq) (R.pow_mem (hA _) _), valuation_val_mul φ (R.pow_mem (hw 0 _).1 _) hq,
    alg_hom_val_pow φ (hw 0 _).1, alg_hom_val_pow φ (hA _), norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow,
    pow_right_comm _ s, pow_right_comm _ (c * M)] at key
  have value : Real.exp (target A P a U c M s 0 r φ) = squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp fun b => A.σ b ^ c * cone_weight_ratio A a b) ^ M *
      (1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (P.w 4))) ^ r * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (P.w 1)) ^ s /
        (squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (P.w 0)) ^ s * (1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp A.next_w)) ^ (c * M)) := by
    refine (congrArg Real.exp ?_).trans (Real.exp_log (by positivity))
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, target, cone_log_valuation_cone_fundamental_theory, cone_data_cone_fundamental_theory.trdeg_eq_via_adjoin_embedding, cone_data_cone_fundamental_theory.sigma_tendsto_at_top, structure_with_polynomial_data.α, real.proj, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [indicator_of_mem hφ, value, mul_div_assoc', le_div_iff₀ (by positivity)]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at key hl hi
  calc _ ≤ ‖φ.val q‖ ^ 2 * ((P.len * ‖φ.val (P.w 0 l)‖ ^ 2) ^ s * ((n + 1) * ‖φ.val (A.w (A.o i))‖ ^ 2) ^ (c * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ N₀.le hl s) (pow_le_pow_left₀ (by positivity) hi _)
          (by positivity) (by positivity)) (by positivity)
    _ = (P.len : ℝ) ^ s * (n + 1) ^ (c * M) * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ s * ‖φ.val q‖ ^ 2 *
          (‖φ.val (A.w (A.o i))‖ ^ 2) ^ (c * M)) * 1 := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left key (by positivity)) (one_le_pow₀ (n := s) N₁) zero_le_one
          (by positivity)).trans_eq (by ring)

end bounded_height_framework.transcendence_height_bounds

import Proofs.char_hom_extension_radical
import Proofs.algebraic_elimination_height

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.K
open Matrix MvPolynomial W W.weighted_homogeneous_constructions A Filter Topology

theorem eval_optionEquivLeft_coeff_zero {τ : Type} (H : MvPolynomial (Option τ) ℂ) (x : τ → ℂ) :
    eval x ((optionEquivLeft ℂ τ H).coeff 0) = eval (fun o : Option τ => o.elim 0 x) H := by
  rw [optionEquivLeft_elim_eval, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
theorem optionEquivLeft_coeff_zero_nonzero {τ R S : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] {φ : S →ₐ[ℂ] R} {g : Option τ → S}
    {H : MvPolynomial (Option τ) ℂ} (H0 : H ≠ 0) (h : ∀ F, φ (aeval g F) = 0 ↔ H ∣ F) (h0 : φ (g none) ≠ 0) :
    (optionEquivLeft ℂ τ H).coeff 0 ≠ 0 := by
  intro e
  rw [← Polynomial.X_dvd_iff, ← optionEquivLeft_X_none, map_dvd_iff] at e
  obtain ⟨F, rfl⟩ := e
  have h1 := (h F).1 ((mul_eq_zero.1 (by simpa only [map_mul, aeval_X] using (h _).2 dvd_rfl)).resolve_left h0)
  nth_rewrite 2 [← one_mul F] at h1
  simpa using map_dvd (eval 0) ((mul_dvd_mul_iff_right (right_ne_zero_of_mul H0)).1 h1)
theorem both {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {a b : E} (ha : f a ≠ 0) (hb : g b ≠ 0) : ∃ x, f x ≠ 0 ∧ g x ≠ 0 := by
  by_contra hn
  have l : Differentiable ℂ fun t : ℂ => a + t • (b - a) := by fun_prop
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := Set.univ) (fun t _ => (hf.comp l).analyticAt t)
    (fun t _ => (hg.comp l).analyticAt t) (fun t _ => by_contra fun h => hn ⟨_, mul_ne_zero_iff.1 h⟩) isPreconnected_univ with h | h
  · exact ha (by simpa using h 0 trivial)
  · exact hb (by simpa using h 1 trivial)
theorem scaled_product_sum {α : Type} [Finite α] (q : MvPolynomial α ℂ) (q0 : q ≠ 0) : ∃ x : α → ℕ, (∀ i, x i ≤ q.totalDegree) ∧
    eval (fun i => (x i : ℂ)) q ≠ 0 := by
  classical
  by_contra hn
  refine q0 (eq_zero_of_eval_zero_at_prod_finset q (fun _ => (Finset.range (q.totalDegree + 1)).image Nat.cast) (fun i => ?_)
    fun x hx => by_contra fun h => hn ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree _ _)
  · choose n n1 shift_two using fun i => Finset.mem_image.1 (hx i)
    exact ⟨n, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (n1 i)), by rwa [funext shift_two]⟩

def transcendental_witness (f : ℝ → ℝ) : Prop := ∀ᶠ c : ℕ in atTop, ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
theorem transcendental_witness.of_exists_and_bound {f : ℝ → ℝ} (c : ℕ) (h : ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) : transcendental_witness f := by
  exact eventually_atTop.2 ⟨c, fun c' hc x hx => (h x hx).trans (pow_le_pow_right₀ (by linarith) hc)⟩
theorem transcendental_witness.identity_is_polynomial_growth : transcendental_witness fun x => x := by
  exact transcendental_witness.of_exists_and_bound 1 fun x hx => by rw [abs_of_nonneg hx]; linarith
theorem transcendental_witness.const (a : ℝ) : transcendental_witness fun _ => a := by
  exact transcendental_witness.of_exists_and_bound ⌈|a|⌉₊ fun x hx => (Nat.le_ceil _).trans (le_trans (by exact_mod_cast (Nat.lt_two_pow_self).le)
    (pow_le_pow_left₀ zero_le_two (by linarith) _))
theorem transcendental_witness.add {f g : ℝ → ℝ} (hf : transcendental_witness f) (hg : transcendental_witness g) : transcendental_witness fun x => f x + g x := by
  obtain ⟨c, a, b⟩ := (hf.and hg).exists
  refine transcendental_witness.of_exists_and_bound (c + 1) fun x hx => (abs_add_le _ _).trans ?_
  rw [pow_succ]
  nlinarith [a x hx, b x hx, mul_nonneg hx ((abs_nonneg _).trans (a x hx))]
theorem transcendental_witness.mul {f g : ℝ → ℝ} (hf : transcendental_witness f) (hg : transcendental_witness g) : transcendental_witness fun x => f x * g x := by
  obtain ⟨c, a, b⟩ := (hf.and hg).exists
  refine transcendental_witness.of_exists_and_bound (c + c) fun x hx => ?_
  rw [abs_mul, pow_add]
  exact mul_le_mul (a x hx) (b x hx) (abs_nonneg _) ((abs_nonneg _).trans (a x hx))
theorem transcendental_witness.pow {f : ℝ → ℝ} (hf : transcendental_witness f) (n : ℕ) : transcendental_witness fun x => f x ^ n := by
  obtain ⟨c, a⟩ := hf.exists
  exact transcendental_witness.of_exists_and_bound (c * n) fun x hx => by rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (a x hx) n
theorem equiv_extension_preserves_injectivity {P : ℕ → ℕ → Prop} (h : ∀ e, ∀ᶠ c in atTop, P e c) (n : ℕ) : ∃ c, ∀ e ≤ n, P e c := by
  exact ((eventually_all_finite (Set.finite_le_nat n)).2 fun e _ => h e).exists
theorem root_bound {B : ℝ} {x : ℂ} {n : ℕ} (n0 : 0 < n) (e_base_sequence : 0 ≤ B) (h : bounded_integral_element_conjecture_hypothesis_coercions B (x ^ n)) : bounded_integral_element_conjecture_hypothesis_coercions B x := by
  refine ⟨h.1.of_pow n0, fun σ => ?_⟩
  rcases le_total ‖σ x‖ 1 with a | a
  · exact a.trans (Real.one_le_exp e_base_sequence)
  · exact (le_self_pow₀ a n0.ne').trans (by simpa using h.2 σ)
theorem scaling_preserves_vanishing_bound {A κ : Type} [Fintype κ] {X : Set A} {B B' : ℝ} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : structure_ambient_group_axioms X B k a b) {d : ℂ}
    (hd : bounded_integral_element_conjecture_hypothesis_coercions B' d) : structure_ambient_group_axioms X (B + B') k (fun y => d * a y) b := by
  exact (algebraic_closure_elimination.algebraic_closure_main_theorem A κ κ X B B' k 1 a b b one_pos h).2.2.2.1 d hd
def block_matrix_assembly (e : ℕ) (n Y B : ℝ) : ℝ := (n * Y + n + 1) ^ (e + 2) +
  (n + 1) * ((n * Y + n + 1) ^ (e + 2) * ((n * Y + n) * B + (n * Y + n + 1) ^ (e + 2)))
theorem main_result_23 {A : Type} {X : Set A} {e Δ Q k n n₀ Y : ℕ} {B : ℝ} {a : A → ℂ} {s : A → Fin (e + 1) → ℂ}
    (h : theta_function_properties_trace_identities_and_valuation_bounds X (option_degree_weight k) (fun y o => o.elim (a y) (s y)) e Δ Q B) (hB : 0 ≤ B) {H : MvPolynomial (Option (Fin (e + 1))) ℂ}
    (m : monic_weighted_homogeneous_structure k n H) (hn : n ≤ n₀) (hk : k ≤ Y) (hQ : n₀ * Y ≤ Q) (h0 : ∀ j F, IsWeightedHomogeneous (option_degree_weight k) F j →
      ((∀ y ∈ X, eval (fun o : Option _ => o.elim (a y) (s y)) F = 0) ↔ H ∣ F)) : ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions (block_matrix_assembly e n₀ Y B) d ∧
        structure_ambient_group_axioms X (block_matrix_assembly e n₀ Y B) k (fun y => d * a y) s ∧ ∀ μ, bounded_integral_element_conjecture_hypothesis_coercions (block_matrix_assembly e n₀ Y B) (d * H.coeff μ) := by
  have e1 : ∀ y, p_lifts_to_ring (fun j i => if j = i then 1 else 0) (s y) = s y := fun y => funext fun j => by simp [p_lifts_to_ring]
  obtain ⟨d, d0, d1, d2, G, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := small h hB (fun j i => if j = i then 1 else 0) n H 0 le_rfl
    (fun j => by simp [apply_ite]) ((Nat.mul_le_mul hn hk).trans hQ) m.pos m.hom m.top.1 m.top.2
    (by simpa only [e1] using (h0 _ H m.hom).2 dvd_rfl) ((n₀ * Y + n₀ + 1) ^ (e + 2)) (by gcongr)
  have integer_null_vector_existence_result := m.is_lift_unique g1 ((h0 _ G fun μ hμ => m.hom (mem_support_iff.1 (g1 (mem_support_iff.2 hμ)))).1 (by simpa only [e1] using analytic_zeta_polynomial_dependence_result))
  have n1 : (n : ℝ) ≤ n₀ := Nat.cast_le.2 hn
  have matrix_right_inverse : (k : ℝ) ≤ Y := Nat.cast_le.2 hk
  rw [zero_add] at d1 d2 eta2_over_eta3_cubed
  push_cast at d1 d2 eta2_over_eta3_cubed
  rw [block_matrix_assembly]
  generalize hρ : ((n₀ : ℝ) * Y + n₀ + 1) ^ (e + 2) = ρ at d1 d2 eta2_over_eta3_cubed
  have height_zero_real : 0 ≤ ρ := by rw [← hρ]; positivity
  have a1 : ρ * ((n * k + n) * B + ρ) ≤ ρ * ((n₀ * Y + n₀) * B + ρ) := by gcongr
  have a2 : n * (ρ * ((n * k + n) * B + ρ)) ≤ n₀ * (ρ * ((n₀ * Y + n₀) * B + ρ)) := by gcongr
  have a3 : 0 ≤ ρ * ((n * k + n) * B + ρ) := by positivity
  have a_le_t_minus_invR_times_J_with_Q : 0 ≤ n * (ρ * ((n * k + n) * B + ρ)) := by positivity
  exact ⟨d, d0, matrix_determinant_and_nullspace.mono d1 (by linarith), dim_monotone_in_subspace d2 (by linarith), fun μ => matrix_determinant_and_nullspace.mono
    (by rw [← coeff_C_mul, ← g2, ← integer_null_vector_existence_result]; exact eta2_over_eta3_cubed μ) (by linarith)⟩
theorem multiplicative_map_preserves_nilpotent {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] (𝔞 : Ideal 𝔄) {e k n : ℕ} {H : MvPolynomial (Option (Fin (e + 1))) ℂ}
    (m : monic_weighted_homogeneous_structure k n H) {a : 𝔄} {s : Fin (e + 1) → 𝔄} (h : aeval (fun o : Option _ => o.elim a s) H = 0) (ha : a ∈ 𝔞)
    (hs : ∀ j : Fin e, s j.succ ∈ 𝔞) (hp : eval (fun o : Option _ => o.elim 0 (Fin.cons 1 0 : Fin (e + 1) → ℂ)) H ≠ 0) {x : 𝔄}
    (hx : x ∈ Ideal.span (Set.range s)) : x ^ (n * k) ∈ 𝔞 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hx
  have h1 := scaled_power_adjoin_integral.scaling (algebraMap ℂ (𝔄 ⧸ 𝔞)) m.hom (Ideal.Quotient.mk 𝔞 (s 0)) fun o =>
    Algebra.ofId ℂ (𝔄 ⧸ 𝔞) (o.elim 0 (Fin.cons 1 0 : Fin (e + 1) → ℂ))
  have h2 := (comp_aeval_apply _ (Ideal.Quotient.mkₐ ℂ 𝔞) H).symm.trans ((congrArg _ h).trans (map_zero _))
  rw [← aeval_def, ← aeval_def, ← comp_aeval_apply, (congrArg (fun x => aeval x H) (funext fun o => ?_)).trans h2, eq_comm,
    ((Ne.isUnit (a := aeval _ H) hp).map _).mul_left_eq_zero] at h1
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, Fin.sum_univ_succ, map_add, Ideal.Quotient.eq_zero_iff_mem.2
      (sum_mem fun j _ => 𝔞.mul_mem_left _ (hs j)), add_zero, map_mul, mul_pow, h1, mul_zero]
  · rcases o with _ | j
    · simp [Ideal.Quotient.eq_zero_iff_mem.2 ha]
    · cases j using Fin.cases <;> simp [Ideal.Quotient.eq_zero_iff_mem.2 (hs _)]

end almost_complex_lattice_automorphic.smoothness_elimination_density.K

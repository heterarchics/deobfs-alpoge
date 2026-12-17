import Proofs.finite_order_roots
import Proofs.theta_determinant_equiv
import Proofs.matrix_analytic_derivative

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix multivariable_power_series_bounds

theorem summability_bound {σ Λ : Type} [Fintype σ] {H : Set (σ → ℂ)} {A B : ℕ} {c : Λ → ℂ} {n : Λ → σ →₀ ℕ}
    (hc : ∀ l, is_sum_of_finite_order_roots (((n l).degree + 2) ^ A) (c l))
    (hn : ∀ d, ∃ s : Finset Λ, s.card ≤ (d.degree + 2) ^ B ∧ ∀ l, n l = d → l ∈ s)
    (hs : ∀ ξ ∈ H, Summable fun l => c l * prod_units_pow (n l) ξ) :
    bounded_order_power_series_expansion H (A + B) fun ξ => ∑' l, c l * prod_units_pow (n l) ξ := by
  choose s hcard hmem using hn
  have hi : ∀ d, Function.Injective fun x : {l // n l = d} => (⟨x.1, hmem d x.1 x.2⟩ : s d) :=
    fun d x y h => Subtype.ext (congrArg (fun z : s d => z.1) h)
  have : ∀ d, Fintype {l // n l = d} := fun d => @Fintype.ofFinite _ (Finite.of_injective _ (hi d))
  refine ⟨fun d => ∑ x : {l // n l = d}, c x, fun ξ hξ => ?_, fun d => ?_⟩
  · refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 (hs ξ hξ).hasSum).sigma fun d => ?_
    convert hasSum_fintype _ using 1
    change (∑ x : {l // n l = d}, c x) * _ = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by simp [x.2]
  · refine (is_sum_of_finite_order_roots.finsum_x (n := (d.degree + 2) ^ A) fun x _ => by simpa [x.2] using hc x.1).mono ?_
    rw [pow_add, mul_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (hcard d))
    simpa using Fintype.card_le_of_injective _ (hi d)

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def sym2_nat_abs_sq (v : ν → ℤ) : Sym2 ν →₀ ℕ := Finsupp.equivFunOnFinite.symm
  (Sym2.lift ⟨fun i j => (v i + v j).natAbs ^ 2, fun i j => by simp only [add_comm]⟩)

omit [DecidableEq ν] in
private theorem sym2_eval (v : ν → ℤ) (i j : ν) : sym2_nat_abs_sq v s(i, j) = (v i + v j).natAbs ^ 2 := rfl

omit [DecidableEq ν] in
private theorem degree_lower_bound_matrix_quadratic_forms (v : ν → ℤ) (i : ν) : (v i).natAbs ≤ (sym2_nat_abs_sq v).degree := by
  refine le_trans ?_ (Finsupp.le_degree s(i, i) _)
  rw [sym2_eval]
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

theorem bilinear_form_identity_matrix_quadratic_forms {M : ℕ} {x : ν → ℂ} {v : ν → ℤ} (h : ∀ i, M * x i = v i) (ξ : Sym2 ν → ℂ) :
    x ⬝ᵥ scaled_symmetric_matrix M ξ *ᵥ x = ∑ s, sym2_nat_abs_sq v s * ξ s := by
  let a : ν × ν → ℂ := fun p => v p.1 * v p.2 + v p.1 ^ 2 + if p.1 = p.2 then 2 * (v p.1 : ℂ) ^ 2 else 0
  have h1 : x ⬝ᵥ scaled_symmetric_matrix M ξ *ᵥ x = ∑ p : ν × ν, a p * ξ s(p.1, p.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [scaled_symmetric_matrix, mulVec, dotProduct, of_apply, a, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite,
      zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← h, Finset.mul_sum, Finset.sum_mul]
    rw [add_assoc, add_comm (∑ k, (M * x i) ^ 2 * ξ s(i, k))]
    congr 2
    · exact funext fun j => by ring
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, ← Finset.sum_fiberwise Finset.univ fun p : ν × ν => s(p.1, p.2)]
  refine Finset.sum_congr rfl fun s _ => ?_
  induction s using Sym2.ind with
  | h i j =>
    have h2 : (Finset.univ.filter fun p : ν × ν => s(p.1, p.2) = s(i, j)) = {(i, j), (j, i)} := by
      ext p
      simp [Prod.ext_iff]
    have h3 : ((sym2_nat_abs_sq v s(i, j) : ℕ) : ℂ) = (v i + v j) ^ 2 := by
      rw [sym2_eval, ← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
      push_cast
      rfl
    rw [h2, h3]
    obtain rfl | hij := eq_or_ne i j
    · simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton, a, ite_true]
      ring
    · rw [Finset.sum_pair fun e => hij (congrArg Prod.fst e)]
      simp only [a, ite_eq_right hij, ite_eq_right hij.symm, Sym2.eq_swap (a := j)]
      ring

omit [DecidableEq ν] in
theorem finite_order_element {M : ℕ} (b : connected_decomposition_group_action ν M) (l : ν → ℤ) :
    IsOfFinOrder (ex ((fun i => 2 * (l i : ℂ) + (scaled_base_point b).1 i) ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point b).2)) := by
  rw [ex, dotProduct, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => ?_
  have h0 := (b.1 i).pos
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I ((2 * l i * M + (b.1 i : ℕ)) * (b.2 i : ℕ))]
  congr 1
  simp only [scaled_base_point, embed_real_to_complex_complex_exponential_fundamentals]
  push_cast
  field_simp

end

theorem bounded_integer_finiteness {g M : ℕ} (b : connected_decomposition_group_action (Fin g) M) (n : ℕ) : ∃ s : Finset (Fin g → ℤ),
    s.card ≤ (n + 2) ^ (2 * g) ∧ ∀ l, (∀ i, (M * l i + (b.1 i : ℕ) : ℤ).natAbs ≤ n) → l ∈ s := by
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n, ?_, fun l hl => ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul, Int.card_Icc]
    refine Nat.pow_le_pow_left (Int.toNat_le.2 ?_) _
    push_cast
    nlinarith [Int.natCast_nonneg n]
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
    have h1 : |M * l i + (b.1 i : ℕ)| ≤ (n : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hl i
    have h2 : ((b.1 i : ℕ) : ℤ) < M := by exact_mod_cast (b.1 i).2
    have h3 : (0 : ℤ) ≤ (b.1 i : ℕ) := Int.natCast_nonneg _
    refine le_trans ?_ h1
    rcases le_or_gt 0 (l i) with h | h
    · rw [abs_of_nonneg h]
      exact le_trans (by nlinarith) (le_abs_self _)
    · rw [abs_of_neg h]
      exact le_trans (by nlinarith) (neg_le_abs _)

theorem summability_with_growth_bound {g M A : ℕ} (b : connected_decomposition_group_action (Fin g) M) {p : (Fin g → ℤ) → ℤ} {w : (Fin g → ℤ) → ℂ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) l, (∀ i, M * prepend_relation (scaled_base_point b) l i = v i) → w l = p v)
    (hs : ∀ Ω, symmetric_positive_definite_imaginary Ω → Summable fun l => w l * term Ω (scaled_base_point b) l) :
    bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} (A + 2 * g) fun ξ => ∑' l, w l * term (scaled_symmetric_matrix M ξ) (scaled_base_point b) l := by
  have hM : ∀ i : Fin g, (M : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (b.1 i).pos.ne'
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ := fun l => p (v l) * ex ((fun i => 2 * (l i : ℂ) + (scaled_base_point b).1 i) ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point b).2)
  have boolean_component_weight : ∀ l i, (M : ℂ) * prepend_relation (scaled_base_point b) l i = v l i := fun l i => by
    have := hM i
    simp only [prepend_relation, scaled_base_point, v]
    push_cast
    field_simp
  have log_height_bound_2 : ∀ ξ l, w l * term (scaled_symmetric_matrix M ξ) (scaled_base_point b) l = c l * prod_units_pow (sym2_nat_abs_sq (v l)) ξ := fun ξ l => by
    rw [hw _ l (boolean_component_weight l), term, bilinear_form_identity_matrix_quadratic_forms (boolean_component_weight l), prod_units_pow, ex, mul_add, Complex.exp_add]
    simp only [c, ex]
    ring
  simp only [log_height_bound_2]
  refine summability_bound (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((is_sum_of_finite_order_roots.valuation_int_cast (p (v l))).mul (.is_of_fin_order_one (finite_order_element b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (degree_lower_bound_matrix_quadratic_forms (v l)))
  · obtain ⟨s, hs, hl⟩ := bounded_integer_finiteness b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ degree_lower_bound_matrix_quadratic_forms (v l) i⟩
  · simpa only [log_height_bound_2] using hs _ hξ

theorem tangent_approximation_property_main : theta_spanning_condition := by
  intro g M b j
  have key := summability_with_growth_bound (A := 2) b (p := fun v => j.elim 1 v)
    (w := fun l => j.elim 1 (fun _ => (M : ℂ)) * j.elim 1 (prepend_relation (scaled_base_point b) l)) (fun v n h => ?_)
    (fun v l h => by cases j <;> simp [h]) fun Ω h => ?_
  · rw [add_comm] at key
    simpa only [mul_assoc, tsum_mul_left, ← basis_map_eq_lifted] using key
  · cases j with
    | none => exact Nat.one_le_pow _ _ (by omega)
    | some i => exact (h i).trans (by nlinarith)
  · simpa only [mul_assoc] using
      (summable_linear_times_theta h.2 (scaled_base_point b) j).of_norm.mul_left (j.elim 1 fun _ => (M : ℂ))

end matrix_quadratic_forms

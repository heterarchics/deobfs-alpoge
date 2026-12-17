module
public import Proofs.height_bound_auxiliary
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.derivation_vanishing_height_bounds
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties

theorem eval_vanishes_monotone {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

theorem approx_monotone_in_bound_v2 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, kernel_nonzero, heq⟩ := hx
  exact ⟨a, b, poly_degree_monotone_algebraic_independence_bounding h ha, poly_degree_monotone_algebraic_independence_bounding h hb, kernel_nonzero, heq⟩

theorem pair_bound_monotone {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : pair_good_condition g P T) : pair_good_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => eval_vanishes_monotone h (hP.2.2.1 b),
    fun j => poly_degree_monotone_algebraic_independence_bounding h (hP.2.2.2 j)⟩

theorem pair_degree_monotone {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {m k N : ℕ} {f : Fin N → P.K} (hf : good_index_and_degree_bound g P T m k f) : good_index_and_degree_bound g' P T m k f :=
  ⟨pair_bound_monotone h hf.1, hf.2.1.trans h, fun i => approx_monotone_in_bound_v2 h (hf.2.2 i)⟩

theorem monotone_in_g_without_type {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (hf : gaussian_space_structure g P m k f) : gaussian_space_structure g' P m k f := by
  obtain ⟨t, ht, u, hu, hfr⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => approx_monotone_in_bound_v2 h (hu l), hfr⟩

theorem ratio_degree_bound {g : ℕ} {τ K : Type} [Field K] {w : τ → K} {J : K} (left_kernel_of_one_minus_eps : J ≠ 0) {m N : ℕ}
    {f : Fin N → K} (hf : ∀ i, bounded_rational_expression g w (f i / J ^ m)) (i j : Fin N) :
    bounded_rational_expression (2 * g) w (f i / f j) := by
  by_cases h0 : f j = 0
  · refine ⟨0, 1, height_zero_algebraic_independence_bounding _, ?_, by simp, by simp [h0]⟩
    have h1 : (1 : ℤ).natAbs ≤ 2 ^ (2 * g) := by simpa using Nat.one_le_two_pow
    simpa using height_constant_algebraic_independence_bounding (σ := τ) h1
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := hf i
  obtain ⟨a', b', ha', hb', b_zero_eq, hab'⟩ := hf j
  have h_in_restrict_support : J ^ m ≠ 0 := pow_ne_zero _ left_kernel_of_one_minus_eps
  have a_ne_zero : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero b_zero_eq (div_ne_zero h0 h_in_restrict_support)
  refine ⟨a * b', b * a', ?_, ?_, by simp [corollary_Q, a_ne_zero], ?_⟩
  · rw [two_mul]; exact height_mul_algebraic_independence_bounding ha hb'
  · rw [two_mul]; exact height_mul_algebraic_independence_bounding hb ha'
  simp only [map_mul, ← hab, ← hab']
  field_simp

theorem lower_bound_quadratic {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : 4 * x ^ 2 + 4 ≤ G x := by
  have h1 : x < (x + 2) ^ x := Nat.lt_pow_self (by omega)
  have h2 : (x + 2) ^ (x + 2) = (x + 2) ^ x * (x + 2) ^ 2 := pow_add _ _ _
  have h3 : 4 * x ^ 2 + 4 ≤ (x + 2) ^ (x + 2) := by rw [h2]; nlinarith
  exact h3.trans (hG.2 x)

theorem function_dominates_linear {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : 3 * x ≤ G x := by
  have := lower_bound_quadratic hG x
  nlinarith

theorem sequence_selector_def {G G' : ℕ → ℕ} (hL : Lift G G') {g d m g' : ℕ} (hm : m ≤ g)
    (hg' : g' + 1 = 2 * G (2 * g)) :
    G (2 * g) ≤ G' g ∧ G g' ≤ G' g ∧ G (2 * g) ≤ G' (g + d) ∧ G (g' + d) ≤ G' (g + d) ∧
      2 * G (2 * g) * m ≤ G' g ∧ 2 * G (2 * g) * (1 + G (g' + d)) ≤ G' (g + d) := by
  have hG := hL.1
  have mono := hG.1
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := function_dominates_linear hG
  have up : ∀ k j b, G^[k] b ≤ G^[k + j] b := fun k j b => by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      exact ih.trans ((bound_on_bind_one_pow_lie_lattice_entry_bounds _).trans' (by omega))
  have lift : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    ((up k (99 - k) b).trans_eq (by rw [Nat.add_sub_cancel' hk])).trans (hL.2 b)
  set c := g + d
  set A := G (2 * g)
  have hA2 : 2 * g ≤ A := (bound_on_bind_one_pow_lie_lattice_entry_bounds _).trans' (by omega)
  have hgA : 2 * g ≤ G g := (bound_on_bind_one_pow_lie_lattice_entry_bounds g).trans' (by omega)
  have power_series_homogenized_eval : 2 * c ≤ G c := (bound_on_bind_one_pow_lie_lattice_entry_bounds c).trans' (by omega)
  have h_mono_bound_3 : A ≤ G (G g) := mono hgA
  have h_mono_bound : A ≤ G (G c) := mono (by omega)
  have g_prime_in_set : g' ≤ 2 * A := by omega
  have e1 : A ≤ G' g := h_mono_bound_3.trans (lift 2 (by norm_num) g)
  have e2 : G g' ≤ G' g := by
    have : g' ≤ G (G (G g)) := by have := bound_on_bind_one_pow_lie_lattice_entry_bounds A; have := mono h_mono_bound_3; omega
    exact (mono this).trans (lift 4 (by norm_num) g)
  have eval_rename_sum_inr_eq_aeval_map : A ≤ G' c := h_mono_bound.trans (lift 2 (by norm_num) c)
  have h_c_le_g : c ≤ G (G c) := by have := bound_on_bind_one_pow_lie_lattice_entry_bounds (G c); omega
  have hB : g' + d ≤ G (G (G c)) := by have := bound_on_bind_one_pow_lie_lattice_entry_bounds (G (G c)); omega
  have bounded_rational_projection_with_lifting_main_implication_chains : G (g' + d) ≤ G' c := (mono hB).trans (lift 4 (by norm_num) c)
  have main_implication_chain_main_implication_chains_2 : 2 * A * m ≤ G' g := by
    have monomial_in_a : m ≤ A := by omega
    have h1 : 2 * A * m ≤ G A := by have := lower_bound_quadratic hG A; nlinarith
    have h2 : G A ≤ G (G (G g)) := mono h_mono_bound_3
    exact h1.trans (h2.trans (lift 3 (by norm_num) g))
  have nonzero_weight_existence_main_implication_chains_2 : 2 * A * (1 + G (g' + d)) ≤ G' c := by
    set x := G (G (G (G c)))
    have hb_ne_zero : G (g' + d) ≤ x := mono hB
    have hAx : A ≤ x := by have := bound_on_bind_one_pow_lie_lattice_entry_bounds (G (G (G c))); have := bound_on_bind_one_pow_lie_lattice_entry_bounds (G (G c)); omega
    have h1 : 2 * A * (1 + G (g' + d)) ≤ G x := by have := lower_bound_quadratic hG x; nlinarith
    exact h1.trans (lift 5 (by norm_num) c)
  exact ⟨e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains, main_implication_chain_main_implication_chains_2, nonzero_weight_existence_main_implication_chains_2⟩

end bounded_height_framework.height_bound_counting_lift.derivation_vanishing_height_bounds

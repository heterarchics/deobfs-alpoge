import Proofs.witt_vector_elementary_matrix

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace teichmuller_approximation_congruence

section Witt
variable {p : ℕ} [Fact p.Prime]

theorem coeff_zero_mod_p_pow_congruence {x y : witt_vector_over_Zp p} {n : ℕ} (hn : 0 < n) (h : (p : witt_vector_over_Zp p) ^ n ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨z, hz⟩ := h
  have e := congrArg WittVector.constantCoeff hz
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hn.ne', zero_mul,
      sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply] at e
  exact e

theorem unit_matrix_entrywise_congruence {A σ : Type} {w w' : Matrix σ A (witt_vector_over_Zp p)} (hw : matrix_submodule_retraction w) {n : ℕ}
    (hn : 0 < n)
    (h : ∀ α l, (p : witt_vector_over_Zp p) ^ n ∣ w α l - w' α l) : matrix_submodule_retraction w' := by
  have e : (fun α l => (w α l).coeff 0) = fun α l => (w' α l).coeff 0 := by
    funext α l
    exact coeff_zero_mod_p_pow_congruence hn (h α l)
  unfold matrix_submodule_retraction
  rw [← e]
  exact hw

theorem teichmuller_unit_matrix {A : Type} {r : A → witt_vector_over_Zp p} (a : A) (ha : r a = 1) :
    matrix_submodule_retraction (witt_vector_col_matrix r) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h a
  simp [witt_vector_col_matrix, ha] at this

theorem approximation_decomposition_existence_teichmuller_approximation_congruence (h_bit_decode_eq : witt_vector_teichmuller_approximation) {A : Type} [Fintype A] [DecidableEq A] (n : ℕ)
    (r : A → witt_vector_over_Zp p) :
    ∃ (L : ℕ) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      (∀ a, (p : witt_vector_over_Zp p) ^ n ∣ r a - weighted_teichmuller_sum k c t a) ∧ ∀ f : A → ℝ, ∑ q, f (k q) = n * ∑ a,
          f a := by
  choose T hT using fun a => h_bit_decode_eq p n (r a)
  let e := Fintype.equivFin (A × Fin n)
  refine ⟨Fintype.card (A × Fin n), fun q => (e.symm q).1, fun q => (e.symm q).2,
    fun q => T (e.symm q).1 (e.symm q).2, fun a => ?_, fun f => ?_⟩
  · have hs : weighted_teichmuller_sum (fun q => (e.symm q).1) (fun q => ((e.symm q).2 : ℕ))
        (fun q => T (e.symm q).1 (e.symm q).2) a =
        ∑ c ∈ Finset.range n, (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p (T a c) := by
      simp only [weighted_teichmuller_sum, Finset.sum_apply]
      rw [Equiv.sum_comp e.symm (fun q : A × Fin n =>
        (Pi.single q.1 ((p : witt_vector_over_Zp p) ^ (q.2 : ℕ) * WittVector.teichmuller p (T q.1 q.2)) : A →
            witt_vector_over_Zp p) a),
        Fintype.sum_prod_type, Finset.sum_eq_single a, ← Fin.sum_univ_eq_sum_range]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [hs]
    exact hT a
  · rw [Equiv.sum_comp e.symm (fun q : A × Fin n => f q.1), Fintype.sum_prod_type]
    simp [Finset.mul_sum]

end Witt

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem distance_sum_inequality {σ : Type} (s : Finset σ) (u v : σ → X) :
    dist (probabilistic_independence_bounds.box_finset_sum s u) (probabilistic_independence_bounds.box_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold probabilistic_independence_bounds.box_finset_sum
  rw [← Finset.sum_map_toList s fun i => dist (u i) (v i)]
  generalize s.toList = m
  induction m with
  | nil => simp
  | cons a m ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (shift_isometry _ _ _ _).trans (add_le_add le_rfl ih)

theorem dist_averaged_product_points_bound {N : ℕ} (x y : Fin (N + 1) → X) {D : ℝ} (h : ∀ i, dist (x i) (y i) ≤ D) :
    dist (probabilistic_independence_bounds.box_finset_sum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • x i)
      (probabilistic_independence_bounds.box_finset_sum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • y i) ≤ D := by
  refine (distance_sum_inequality _ _ _).trans ?_
  simp only [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
  calc ∑ i, (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * dist (x i) (y i)
      ≤ ∑ _i : Fin (N + 1), (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * D :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        push_cast
        field_simp

end Cone

theorem real_bound_limit_lemma {d D B : ℝ}
    (h : ∀ N : ℕ, ∃ a b : ℝ, d ≤ a + D + b ∧ a ^ 2 * ((N : ℝ) + 1) ≤ B ∧ b ^ 2 * ((N : ℝ) + 1) ≤
        B) : d ≤ D := by
  by_contra hlt
  rw [not_le] at hlt
  have he : 0 < d - D := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B / (d - D) ^ 2)
  obtain ⟨a, b, hd, ha, hb⟩ := h N
  have h0 : (d - D) ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ he.le (by linarith) 2
  have h1 : (d - D) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hs : (0 : ℝ) < N + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hs.le
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith

section Rule
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n}
  {ξ : morphism_family_type W n}

theorem sum_elim_eta_property (hT : xi_structure ζ ξ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    (Z : A → product_finite_type → ZMod (p ^ n)) (V : B → product_finite_type → ZMod (p ^ n)) (h_proper_analytic : uniform_random_variable fun ω α => Sum.elim Z V α ω)
    (g : B → witt_vector_over_Zp p) (hg : matrix_submodule_retraction (witt_vector_col_matrix g)) (a : Unit × Fin n → ℝ≥0) :
    ξ (Sum.elim Z V) (witt_vector_col_matrix (Sum.elim 0 g)) a = ξ V (witt_vector_col_matrix g) a := by
  have hV : uniform_random_variable fun ω b => V b ω := h_proper_analytic.sum_option_equiv (i := Sum.inr) Sum.inr_injective
  let M : Matrix B (A ⊕ B) ℤ := Matrix.of fun b γ => if γ = Sum.inr b then 1 else 0
  have eval_at_point_derivation_wronskian_galois_invariance : ∀ b ω, ∑ γ, (M b γ : ZMod (p ^ n)) * Sum.elim Z V γ ω = V b ω := by
    intro b ω
    simp [M]
  have embed_torsion : witt_vector_col_matrix g * M.map (Int.cast : ℤ → witt_vector_over_Zp p) = witt_vector_col_matrix (Sum.elim 0 g) := by
    refine Matrix.ext fun u γ => ?_
    rcases γ with γ | γ <;> simp [M, witt_vector_col_matrix, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  have h := hT.pull (Sum.elim Z V) M (witt_vector_col_matrix g) a h_proper_analytic (by simp only [eval_at_point_derivation_wronskian_galois_invariance]; exact hV) hg
  simp only [eval_at_point_derivation_wronskian_galois_invariance, embed_torsion] at h
  exact h.symm

omit [NeZero p] in
theorem teichmuller_single_elim_identity_teichmuller_approximation_congruence_3 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    witt_vector_col_matrix (Sum.elim (Pi.single k ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t))
        (Pi.single b 1)) =
      pair_indicator_matrix_entry b k c t := by
  refine Matrix.ext fun u x => ?_
  rcases x with x | x <;> simp [witt_vector_col_matrix, pair_indicator_matrix_entry, Pi.single_apply]

theorem distance_bound_sum_elim (hT : xi_structure ζ ξ) {A : Type} [Fintype A] [DecidableEq A]
    (Z Z' : A → product_finite_type → ZMod (p ^ n))
    {N L : ℕ} (V : Fin (N + 1) × Fin L → product_finite_type → ZMod (p ^ n)) (h_proper_analytic : uniform_random_variable fun ω α => Sum.elim Z V α ω)
    (h_proper_action : uniform_random_variable fun ω α => Sum.elim Z' V α ω) (hL : 0 < L) (k : Fin L → A) (c : Fin L → ℕ)
    (t : Fin L → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (j : Fin n) (i : Fin (N + 1)) {D : Fin L → ℝ}
    (hD : ∀ q, dist (ξ (Sum.elim Z V) (pair_indicator_matrix_entry (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1))
      (ξ (Sum.elim Z' V) (pair_indicator_matrix_entry (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1)) ≤ D q) :
    dist (mixed_indexed_bilinear_form ξ Z V k c t j i) (mixed_indexed_bilinear_form ξ Z' V k c t j i) ≤ ∑ q, D q := by
  have hg := teichmuller_unit_matrix
    (r := fun q : Fin (N + 1) × Fin L => if q.1 = i then (1 : witt_vector_over_Zp p) else 0) (i, ⟨0, hL⟩) (by simp)
  unfold mixed_indexed_bilinear_form
  beta_reduce
  rw [sum_elim_eta_property hT Z V h_proper_analytic _ hg, sum_elim_eta_property hT Z' V h_proper_action _ hg]
  refine (shift_isometry _ _ _ _).trans ?_
  rw [dist_self, zero_add]
  refine (distance_sum_inequality _ _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [teichmuller_single_elim_identity_teichmuller_approximation_congruence_3]
  exact hD q

end Rule

end teichmuller_approximation_congruence

theorem conditional_transfer_property_main : teichmuller_approximation_congruence := by
  intro hlim h_bit_decode_eq h_sieve_weight h_extra_12 p _ _ W n ζ ξ κ hn hp hex hT hfr κ₁ l hz A _ _ Z Z' v j morphism_evaluation_at_points hZ' boolean_component_weight
  beta_reduce at hfr hz ⊢
  obtain ⟨L, k, c, t, theorem_implies, hsum⟩ := teichmuller_approximation_congruence.approximation_decomposition_existence_teichmuller_approximation_congruence h_bit_decode_eq n (v ())
  have hcong : ∀ α q, (p : witt_vector_over_Zp p) ^ n ∣ v α q - witt_vector_col_matrix (weighted_teichmuller_sum k c t) α q := fun _ q => theorem_implies q
  have hv' : matrix_submodule_retraction (witt_vector_col_matrix (weighted_teichmuller_sum k c t)) := teichmuller_approximation_congruence.unit_matrix_entrywise_congruence boolean_component_weight hn hcong
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      exact absurd (funext fun q => by simp [witt_vector_col_matrix, weighted_teichmuller_sum]) (hv'.ne_zero ())
    · exact h
  rw [hT.congr Z v _ _ morphism_evaluation_at_points boolean_component_weight hcong, hT.congr Z' v _ _ hZ' boolean_component_weight hcong]
  have e : 4 * ((l : ℝ) * n) * ∑ α, √(probabilistic_independence_bounds.H fun ω => Z α ω - Z' α ω) =
      ∑ q, 4 * (l : ℝ) * √(probabilistic_independence_bounds.H fun ω => Z (k q) ω - Z' (k q) ω) := by
    rw [hsum fun α => 4 * (l : ℝ) * √(probabilistic_independence_bounds.H fun ω => Z α ω - Z' α ω), ← Finset.mul_sum]
    ring
  rw [e]
  refine teichmuller_approximation_congruence.real_bound_limit_lemma (B := L * ((j : ℝ) + 1) * κ) fun N => ?_
  obtain ⟨V, h_proper_analytic, h_proper_action, h_g_d_c⟩ := hT.exists_independent_single_family (B := Fin (N + 1) × Fin L) Z Z' morphism_evaluation_at_points hZ'
  have h1 := h_sieve_weight p W n ζ ξ κ hfr Z N L V k c t j h_proper_analytic hv'
  have h2 := h_sieve_weight p W n ζ ξ κ hfr Z' N L V k c t j h_proper_action hv'
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [le_div_iff₀ hN] at h1 h2
  have hmid := teichmuller_approximation_congruence.dist_averaged_product_points_bound (mixed_indexed_bilinear_form ξ Z V k c t j)
      (mixed_indexed_bilinear_form ξ Z' V k c t j) fun i =>
    teichmuller_approximation_congruence.distance_bound_sum_elim hT Z Z' V h_proper_analytic h_proper_action hL k c t j i
      (D := fun q => 4 * (l : ℝ) * √(probabilistic_independence_bounds.H fun ω => Z (k q) ω - Z' (k q) ω)) fun q =>
        h_extra_12 hlim p W n ζ ξ κ hn hp hex hT hfr κ₁ l hz Z Z' V h_proper_analytic h_proper_action h_g_d_c (i, q) (k q)
            (c q) (t q) j
  refine ⟨_, _, ?_, h1, h2⟩
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add le_rfl hmid)
      (le_of_eq (dist_comm _ _)))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

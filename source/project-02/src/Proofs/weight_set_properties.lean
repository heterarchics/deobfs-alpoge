module
public import Proofs.witt_vector_monomial_eval

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data bounded_height_framework.V.graded_valuation_witt_vectors
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open bounded_height_framework.height_bound_implications.is_fixed (witt_mv_polynomial)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
private theorem valuation_additive_valuation_filtration_graded_ring (ω : ι → ℝ) (a b : grid_index_type dep) : degree_2 p ω (a + b) = degree_2 p ω a + degree_2 p ω b
    := by
  simp [degree_2, map_add]

private theorem set_membership_monotonicity {ω : ι → ℝ} {x y : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x
    ≤ y) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 hQ b hb).trans h

private theorem weight_set_multiplicative {ω : ι → ℝ} {x y : ℝ} {P Q : computable_with_exp_bound K dep} (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x)
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) : P * Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) := by
  classical
  rw [mem_closed_sublevel_iff] at hP hQ ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [valuation_additive_valuation_filtration_graded_ring]
  exact add_le_add (hP b hb) (hQ c hc)

private theorem one_in_filtered_module_at_zero (ω : ι → ℝ) : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  rw [mem_closed_sublevel_iff]
  intro a ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [degree_2]

private theorem weight_set_power {ω : ι → ℝ} {x : ℝ} {P : computable_with_exp_bound K dep} (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (k :
    ℕ) :
    P ^ k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (k * x) := by
  induction k with
  | zero => simpa using one_in_filtered_module_at_zero ω
  | succ k ih =>
    rw [pow_succ]
    have h := weight_set_multiplicative ih hP
    rwa [show (k : ℝ) * x + x = ((k + 1 : ℕ) : ℝ) * x by push_cast; ring] at h

private theorem variable_in_weight_set (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule dep) : (X v : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (ω v.1.1 *
    monomial_weight p v) := by
  rw [mem_closed_sublevel_iff]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  simp [degree_2, Finsupp.weight_apply, Finsupp.sum_single_index]

omit [Fact p.Prime] in
private theorem weight_nonneg_trivial (a : grid_index_type dep) : 0 ≤ degree_2 p (1 : ι → ℝ) a := by
  unfold degree_2
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ =>
    nsmul_nonneg (by simp only [Pi.one_apply, one_mul, monomial_weight]; positivity) _

end Degrees

section Growth
variable {a : ℕ} {G : ℕ → ℕ}

private theorem succ_two_sq_le_G (hG : dominates_tower a G) (x : ℕ) : (x + 2) ^ 2 ≤ G x := by
  calc (x + 2) ^ 2 ≤ (a + x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = tower_growth_function_number_field_approximation_and_witt_vectors a x := rfl
    _ ≤ G x := hG.2 x

private theorem add_mul_le_G (hG : dominates_tower a G) {u v z : ℕ} (hu : u ≤ z) (frame_derivative_formula : v ≤ z) : u + v + u *
    v ≤ G z := by
  have := succ_two_sq_le_G hG z
  nlinarith [Nat.mul_le_mul hu frame_derivative_formula]

private theorem iterate_monotone_teichmuller_lift_construction_3 (hG : dominates_tower a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have reduce_polynomial_identity_to_S : ∀ k z, G^[k] z ≤ G^[k + 1] z := fun k z => by
    rw [Function.iterate_succ_apply']
    have := succ_two_sq_le_G hG (G^[k] z)
    nlinarith
  calc G^[i] x ≤ G^[i] y := (hG.1.iterate i) hxy
    _ ≤ G^[j] y := by
      induction hij with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (reduce_polynomial_identity_to_S _ _)

private theorem le_iterate_imp_apply_le_iterate_succ (hG : dominates_tower a G) {i x y : ℕ} (h : x ≤ G^[i] y) : G x ≤ G^[i + 1] y
    := by
  rw [Function.iterate_succ_apply']
  exact hG.1 h

end Growth

section Points
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ}

private theorem ideal_condition_ring_hom {I : Ideal (MvPolynomial γ ℤ)} {c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hc :
    complex_algebraic_independence_condition I c)
    (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] :
    complex_algebraic_independence_condition I fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g) := by
  intro f hf
  have h := congrArg (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S)) (hc f hf)
  rw [map_zero] at h
  rw [← h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

end Points

section term_xotzue
variable {a : ℕ} {G : ℕ → ℕ}

private theorem add_a_succ_two_pow_four_le_G (hG : dominates_tower a G) (x : ℕ) : (a + x + 2) ^ 4 ≤ G x := by
  calc (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = tower_growth_function_number_field_approximation_and_witt_vectors a x := rfl
    _ ≤ G x := hG.2 x

private theorem iterate_upper_bound_transitivity_teichmuller_lift_construction (hG : dominates_tower a G) {u i j x : ℕ} (h : u ≤ G^[i] x) (hij : i ≤ j) : u
    ≤ G^[j] x :=
  h.trans (iterate_monotone_teichmuller_lift_construction_3 hG hij le_rfl)

private theorem iterate_growth_bound_growing_function_iteration_bounds (hG : dominates_tower a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (frame_derivative_formula : v ≤ G^[i] x) :
    u + v ≤ G^[i + 1] x := by
  have := add_mul_le_G hG hu frame_derivative_formula
  rw [Function.iterate_succ_apply']
  omega

private theorem mul_le_iterate_G_succ (hG : dominates_tower a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (frame_derivative_formula : v ≤ G^[i] x) :
    u * v ≤ G^[i + 1] x := by
  have := add_mul_le_G hG hu frame_derivative_formula
  rw [Function.iterate_succ_apply']
  omega

private theorem le_iterate_G_self (hG : dominates_tower a G) (i x : ℕ) : x ≤ G^[i] x :=
  iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le i) le_rfl

end term_xotzue

section genus_classification
variable {γ Φ : Type} {s : ℕ}

private theorem mv_poly_degree_antitone {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP :
    bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem poly_of_mv_poly_degree_antitone {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h :
    g ≤ g')
    (hq : bounded_univariate_poly_of_mv g q) : bounded_univariate_poly_of_mv g' q :=
  ⟨hq.1.trans h, fun k => mv_poly_degree_antitone h (hq.2 k)⟩

private theorem valuation_degree_antitone [Fintype γ] [Fintype Φ] {𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ Unit} {I : Ideal (MvPolynomial
    γ ℤ)} {g g' : ℕ}
    (hV : good_hypotheses g 𝓜 I) (h : g ≤ g') : good_hypotheses g' 𝓜 I :=
  ⟨hV.1, hV.2.1, hV.2.2.1.trans h, mv_poly_degree_antitone h hV.2.2.2.1, poly_of_mv_poly_degree_antitone h hV.2.2.2.2.1,
    fun f => poly_of_mv_poly_degree_antitone h (hV.2.2.2.2.2.1 f), fun β => mv_poly_degree_antitone h (hV.2.2.2.2.2.2
        β)⟩

private theorem eval2_total_degree_bound_number_field_approximation_and_witt_vectors {σ τ R : Type} [CommRing R] (F : MvPolynomial σ ℤ)
    (x : σ → MvPolynomial τ R) (hx : ∀ i, (x i).totalDegree ≤ 1) :
    (eval₂ (Int.castRingHom _) x F).totalDegree ≤ F.totalDegree := by
  rw [eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  have h0 : ((Int.castRingHom (MvPolynomial τ R)) (F.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial τ R), totalDegree_C]
  calc _ ≤ 0 + ∑ i ∈ d.support, (x i ^ d i).totalDegree :=
        (totalDegree_mul _ _).trans (add_le_add h0.le (totalDegree_finsetProd _ _))
    _ ≤ ∑ i ∈ d.support, d i := by
        rw [zero_add]
        exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by nlinarith [hx i])
    _ ≤ F.totalDegree := le_totalDegree hd

end genus_classification

section Sections
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ Unit}
  {I : Ideal (MvPolynomial γ ℤ)} {𝒞 : computation_structure Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}

private def witt_index_single {ι : Type} (hn : 0 < n) (l : ι) : tree_node_tree_pullback_submodule fun _ : ι => n := ⟨(l, 0), hn⟩

private theorem witt_variable_in_ball {ι : Type} (hn : 0 < n) (l : ι) :
    (X (witt_index_single hn l) : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 / (p : ℝ) ^ (n - 1))
        := by
  have h := variable_in_weight_set (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (1 : ι → ℝ) (witt_index_single (n := n) hn l)
  convert h using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Pi.one_apply, one_mul, monomial_weight, witt_index_single, zero_add, pow_one, Nat.add_sub_cancel]
  congr 1
  rw [one_div, ← inv_pow, eq_div_iff (pow_ne_zero _ hp), inv_pow, pow_succ, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp), one_mul]

private theorem witt_vector_pow_coeff_zero_witt_filtration_predicates {S : Type} [CommRing S] (x : WittVector p S) (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := map_pow WittVector.constantCoeff x k

private theorem congruence_level_monotone {b D k k' : ℕ} {P : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Φ} (hP : periodic_function_structure 𝓜 𝒞 p n c b D
    k P)
    (hk : k ≤ k') : periodic_function_structure 𝓜 𝒞 p n c b D k' P := fun f =>
  let ⟨R, hR, frame_derivative_formula⟩ := hP f
  ⟨R, set_membership_monotonicity hR (by exact_mod_cast hk), frame_derivative_formula⟩

private theorem algebraic_identity_Y_inverse {S : Type} [CommRing S] (A E Y W x₁ x₂ : S) (D r q i N : ℕ) (hN : r *
    q = i + N)
    (hYW : Y * W = 1) : (A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i =
      (A * Y ^ (D + r)) ^ q * (E * ((x₁ * W - x₂ * W) ^ i * W ^ N)) := by
  have key : Y ^ (r * q) * W ^ i * W ^ N = 1 := by
    rw [mul_assoc, ← pow_add, ← hN, ← mul_pow, hYW, one_pow]
  have e1 : (A * Y ^ (D + r)) ^ q = (A * Y ^ D) ^ q * Y ^ (r * q) := by
    rw [pow_add, ← mul_assoc, mul_pow (A * Y ^ D), ← pow_mul]
  have e2 : (x₁ * W - x₂ * W) ^ i = (x₁ - x₂) ^ i * W ^ i := by rw [← sub_mul, mul_pow]
  rw [e1, e2]
  linear_combination (-((A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i)) * key

private theorem congruence_multiply_linear_factor (hn : 0 < n) (hH : implicit_function_property 𝓜 I) (hc : complex_algebraic_independence_condition I c) {b D
    k : ℕ}
    {P : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Φ} (hP : periodic_function_structure 𝓜 𝒞 p n c b D k P) (a₁ a₂ : Φ) {i r : ℕ} (hir : i ≤ r) :
    periodic_function_structure 𝓜 𝒞 p n c b (D + r) (k + r) (P * (X (witt_index_single hn a₁) - X (witt_index_single hn a₂)) ^ i)
        := by
  intro f
  obtain ⟨R, hR, mul_inv_cancel_3⟩ := hP f
  have integral_valued_implies_bounded_denominator : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have i_le_r_p_pow : i ≤ r * p ^ (n - 1) := hir.trans (Nat.le_mul_of_pos_right r integral_valued_implies_bounded_denominator)
  let Z : Option Φ → witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (ζ ⊕ Option Φ) := fun o => X (witt_index_single hn (Sum.inr o))
  refine ⟨R * ((Z (some a₁) - Z (some a₂)) ^ i * Z none ^ (r * p ^ (n - 1) - i)), ?_, ?_⟩
  · have hw := fun o => witt_variable_in_ball (p := p) hn (Sum.inr o : ζ ⊕ Option Φ)
    have h := weight_set_multiplicative hR (weight_set_multiplicative (weight_set_power (Submodule.sub_mem _ (hw (some
        a₁)) (hw (some a₂))) i)
      (weight_set_power (hw none) (r * p ^ (n - 1) - i)))
    refine set_membership_monotonicity h (le_of_eq ?_)
    have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out :
        p.Prime).ne_zero)
    rw [Nat.cast_sub i_le_r_p_pow]
    push_cast
    field_simp
    ring
  · intro S _ _ T Θ v u existence_special_eigenvector
    have hinv := (hH _ _ T Θ v (ideal_condition_ring_hom hc S) existence_special_eigenvector.1 existence_special_eigenvector.2.1 existence_special_eigenvector.2.2).2.1 f.2
    have hYW : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
    obtain ⟨N, hN⟩ : ∃ N, r * p ^ (n - 1) = i + N := ⟨_, (Nat.add_sub_cancel' i_le_r_p_pow).symm⟩
    rw [map_mul, map_pow, map_sub, mul_inv_cancel_3 S T Θ v u existence_special_eigenvector, hN, Nat.add_sub_cancel_left]
    simp only [witt_vector_coefficient_evaluation, computation_structure.eval_powered_monomial_monomial_evaluation_computations, computation_structure.eval_sum_elim, WittVector.mul_coeff_zero,
        witt_vector_pow_coeff_zero_witt_filtration_predicates, Z,
      map_mul, map_pow, map_sub, ev_X_eq_phi]
    simp only [witt_index_single, Sum.elim_inr, Option.elim_some, Option.elim_none,
        WittVector.mul_coeff_zero, one_mul]
    exact algebraic_identity_Y_inverse _ _ _ _ _ _ _ _ _ _ _ hN hYW

end Sections

section Discriminant
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} {n : ℕ}

private def eval_const_coeff_power (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ Unit) (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (q : ℕ) : MvPolynomial (Fin
    s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  eval₂ (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ q)) X) 𝓜.dl

private theorem eval_const_coeff_power_total_degree_bound (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ Unit) (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (q : ℕ) :
    (eval_const_coeff_power 𝓜 c q).totalDegree ≤ 𝓜.dl.totalDegree :=
  eval2_total_degree_bound_number_field_approximation_and_witt_vectors _ _ fun i => by
    cases i with
    | inl g => simp only [Sum.elim_inl, totalDegree_C, zero_le_one]
    | inr l => simp only [Sum.elim_inr, totalDegree_X, le_refl]

private theorem ev_frobenius_aeval_coeff_zero_pow (hn : 0 < n) {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (T : tree_truncation_data p (Fin s)
    S)
    (h : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T (map_stab p (fun _ : Fin s => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h) =
      aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) h := by
  have : (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T).comp (map_stab p (fun _ : Fin s => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
      aeval fun l => (T l).coeff 0 ^ p ^ (n - 1) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, map_stab, aeval_X, aeval_X, map_pow]
    congr 1
    have hu : (teichm_ller_lift p (fun _ : Fin s => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff 0 = X (witt_index_single hn l) := by
      simp [teichm_ller_lift, hn, witt_index_single]
    rw [hu, ev_X_eq_phi]
    rfl
  exact DFunLike.congr_fun this h

private theorem ev_const_coeff_power_coeff_zero (hn : 0 < n) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ Unit) (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) {S
    : Type}
    [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] [CharP S p] (T : tree_truncation_data p (Fin s) S) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T (map_stab p (fun _ : Fin s => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (eval_const_coeff_power 𝓜 c (p ^ (n - 1))))
        =
      (ring_hom_from_pq (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T 𝓜.dl).coeff 0 ^ p ^ (n - 1)
          := by
  have : ExpChar S p := ExpChar.prime (Fact.out : p.Prime)
  rw [ev_frobenius_aeval_coeff_zero_pow hn, eval_const_coeff_power]
  have key : (aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p]
      S).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ p ^ (n - 1))) X)) =
      (iterateFrobenius S p (n - 1)).comp (WittVector.constantCoeff.comp
        (ring_hom_from_pq (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T)) := by
    refine ringHom_ext (fun r => by simp) fun l => ?_
    cases l with
    | inl g => simp [ring_hom_from_pq, iterateFrobenius_def, WittVector.map_coeff]
    | inr l => simp [ring_hom_from_pq, iterateFrobenius_def]
  have := DFunLike.congr_fun key 𝓜.dl
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def] at this
  exact this

end Discriminant

section finsupp_weight_filtration
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ Unit}
  {𝒞 : computation_structure Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}

omit [Fact p.Prime] in
private theorem antidiagonal_val_bound {J : grid_index_type fun _ : Fin s => n}
    {q : (grid_index_type fun _ : Fin s => n) × (grid_index_type fun _ : Fin s => n)} (hq : q ∈
        Finset.HasAntidiagonal.antidiagonal J) : degree_2 p 1 q.1 ≤ degree_2 p 1 J ∧ degree_2 p 1 q.2 ≤ degree_2 p 1 J
        := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [← hq, valuation_additive_valuation_filtration_graded_ring]
  exact ⟨le_add_of_nonneg_right (weight_nonneg_trivial _), le_add_of_nonneg_left (weight_nonneg_trivial _)⟩

private theorem congruence_from_decomposition {Y : Type} [Fintype Y] {b D e : ℕ} (A : Y → witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Fin
    s))
    (P : Y → witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Φ) (h : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h0 : h ≠ 0) (total_coeff_degree : h.totalDegree ≤
        e)
    (hA : ∀ y, A y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e) (hP : ∀ y, periodic_function_structure 𝓜 𝒞 p n c b D e (P y))
    (complex_sign_to_zmod2 : ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] T Θ (v : tree_truncation_data p Φ S), witt_vector_ring_hom 𝓜 p c T Θ v
        →
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (map_stab p (fun _ : Fin s => n) _ h) = ∑ y, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (A y) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (P
          y)) :
    polynomial_combination_property_number_field_approximation_and_witt_vectors 𝓜 𝒞 p n c b D e := by
  let mv_polynomial_split_var_equiv := Fintype.equivFin Y
  refine ⟨Fintype.card Y, fun i => A (mv_polynomial_split_var_equiv.symm i), fun i => P (mv_polynomial_split_var_equiv.symm i), h, h0, total_coeff_degree,
    fun i => ⟨hA _, hP _⟩, ?_⟩
  intro S _ _ T Θ v existence_special_eigenvector
  rw [complex_sign_to_zmod2 S T Θ v existence_special_eigenvector]
  exact (Equiv.sum_comp mv_polynomial_split_var_equiv.symm fun y => ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (A y) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (P y)).symm

end finsupp_weight_filtration

theorem main_result_from_witt_vector_properties : implication_from_multiple_properties := by
  intro h_identity_fixes_period a G G' matrix_reduction hJC h_commute_4 hST h_conjugation γ Φ η ψ ζ _ _ _ _ s 𝓜 I 𝒞 n g hV hn hns
  have hG := matrix_reduction.1
  obtain ⟨hH, ⟨a₁, a₂, f₁, f₂, hΘ⟩, hB⟩ := id hV
  obtain ⟨D', hD', h_filtration_bound⟩ := hST γ Φ s 𝓜 I n (2 * (s + 1) * n) g hV hn
  have hgt : g + n + 2 * (s + 1) * n ≤ G g := by
    have h4 := add_a_succ_two_pow_four_le_G hG g
    have h1 : n ≤ a + g + 2 := by omega
    have h2 : s + 1 ≤ a + g + 2 := by omega
    have h3 : g ≤ a + g + 2 := by omega
    have h5 : 2 ≤ a + g + 2 := by omega
    have reduction_coordinate_height_dichotomy : 2 * (s + 1) * n ≤ 2 * ((a + g + 2) * (a + g + 2)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2 h1)
    have h7 : 2 * (a + g + 2) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul_right _ h5
    have z_sub_x_ne_zero : 4 * ((a + g + 2) * (a + g + 2)) ≤ (a + g + 2) ^ 4 := by
      rw [show (a + g + 2) ^ 4 = ((a + g + 2) * (a + g + 2)) * ((a + g + 2) * (a + g + 2)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 h5)
    omega
  have d_prime_le : D' ≤ G^[2] g := hD'.trans (hG.1 hgt)
  have hg2 : 2 * g + g ≤ G^[2] g := by
    have := succ_two_sq_le_G hG g
    have := iterate_upper_bound_transitivity_teichmuller_lift_construction hG (i := 1) (j := 2) (x := g) (u := G g) le_rfl (by norm_num)
    nlinarith
  refine ⟨2 * g + D' + g, ?_, ?_⟩
  · have h := iterate_growth_bound_growing_function_iteration_bounds hG hg2 d_prime_le
    have h_sub_ne_zero := iterate_upper_bound_transitivity_teichmuller_lift_construction hG h (by norm_num : 2 + 1 ≤ 9)
    have := matrix_reduction.2 g
    omega
  intro b p _ hp c hc h_log_height_8
  have hx0 : g ≤ G^[0] (g + b) := by simp
  have corollary_Q : b ≤ G^[0] (g + b) := by simp
  have hg₁ : b * g + 2 * g ≤ G^[1] (g + b) := by
    have := add_mul_le_G hG (le_refl (g + b)) (le_refl (g + b))
    simp only [Function.iterate_one]
    nlinarith
  have h_iterate_le_7 : G (b * g + 2 * g) ≤ G^[2] (g + b) := le_iterate_imp_apply_le_iterate_succ hG hg₁
  have h_d_le_iterate : D' ≤ G^[2] (g + b) := d_prime_le.trans (iterate_monotone_teichmuller_lift_construction_3 hG le_rfl (by omega))
  have hg₂ : G (b * g + 2 * g) + D' ≤ G^[3] (g + b) := iterate_growth_bound_growing_function_iteration_bounds hG h_iterate_le_7 h_d_le_iterate
  have hgx : ∀ i, g ≤ G^[i] (g + b) := fun i => (by omega : g ≤ g + b).trans (le_iterate_G_self hG i
      _)
  have hfin : ∀ u, u ≤ G^[9] (g + b) → u ≤ G' (g + b) := fun u hu => hu.trans (matrix_reduction.2 _)
  obtain ⟨P, hPdeg, h_mapped_evaluation, result_5⟩ := h_identity_fixes_period γ Φ η ψ ζ s 𝓜 I 𝒞 n g g b hV hn p c hc h_log_height_8
  have h_g_leq : g ≤ b * g + 2 * g := by nlinarith
  obtain ⟨N, h_exists_n_2, P', h_n_exists, valuation_bound_submodule_2, scalar_point_eq_zero⟩ :=
    h_commute_4 γ Φ s 𝓜 I n (b * g + 2 * g) (valuation_degree_antitone hV h_g_leq) hn (by omega) p c hc P hPdeg h_mapped_evaluation
  obtain ⟨e₁, he₁, h_e_three⟩ := h_conjugation s n (G (b * g + 2 * g)) (by omega) hn
  have h_e1_le : e₁ ≤ G^[3] (g + b) := he₁.trans (le_iterate_imp_apply_le_iterate_succ hG h_iterate_le_7)
  have hpe : e₁ < p := (hfin _ (iterate_upper_bound_transitivity_teichmuller_lift_construction hG h_e1_le (by norm_num))).trans_lt hp
  obtain ⟨m, J, A, h, height_bound_with_discriminant_height_and_lattice_definitions, h_middle, scaled_eval_bound_2, comap_eq_p⟩ := h_e_three p hpe (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N valuation_bound_submodule_2 h_exists_n_2
  obtain ⟨Δ, hΔ⟩ := h_filtration_bound p c hc
  have g_le_growth_bound : g ≤ G (b * g + 2 * g) + D' := by
    have h1 : b * g + 2 * g ≤ G (b * g + 2 * g) := by
      have := succ_two_sq_le_G hG (b * g + 2 * g); nlinarith
    omega
  obtain ⟨E, hE, h_main_result_14⟩ := hJC γ Φ s 𝓜 I n (G (b * g + 2 * g) + D') (valuation_degree_antitone hV g_le_growth_bound) hn (by
      omega)
  choose! B h_choice_3 b_witness using h_main_result_14 p c hc
  have h_poly_comb_prop : E ≤ G^[4] (g + b) := hE.trans (le_iterate_imp_apply_le_iterate_succ hG hg₂)
  have h_first_5 : 𝓜.W.natDegree ≤ g := hB.2.2.1.1
  let valuation_embedding_lifting : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Φ := X (witt_index_single hn a₁) - X (witt_index_single hn a₂)
  by_cases hδ : eval_const_coeff_power 𝓜 c (p ^ (n - 1)) = 0
  ·
    refine ⟨0, Fin.elim0, Fin.elim0, 1, one_ne_zero, by simp, fun i => i.elim0, ?_⟩
    intro S _ _ T Θ v existence_special_eigenvector
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
    exfalso
    have hu : IsUnit ((ring_hom_from_pq (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T 𝓜.dl).coeff
        0 ^
        p ^ (n - 1)) := (existence_special_eigenvector.1.map WittVector.constantCoeff).pow _
    rw [← ev_const_coeff_power_coeff_zero hn 𝓜 c T, hδ, map_zero, map_zero] at hu
    exact not_isUnit_zero hu
  refine congruence_from_decomposition (Y := Σ i : Fin m, {q // q ∈ Finset.HasAntidiagonal.antidiagonal (J
      i)} ×
      Fin 𝓜.W.natDegree) (fun y => A y.1 * B (Δ y.2.1.1.2 P') y.2.2) (fun y => Δ y.2.1.1.1 P * valuation_embedding_lifting
          ^ (y.2.2 : ℕ))
    (h * eval_const_coeff_power 𝓜 c (p ^ (n - 1)) ^ E) (mul_ne_zero height_bound_with_discriminant_height_and_lattice_definitions (pow_ne_zero _ hδ)) ?_ ?_ ?_ ?_
  ·
    refine (totalDegree_mul _ _).trans ((add_le_add h_middle ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ ((eval_const_coeff_power_total_degree_bound 𝓜 c _).trans hB.2.1.1)))).trans (hfin _ ?_))
    have h5 := mul_le_iterate_G_succ hG h_poly_comb_prop (hgx 4)
    have reduction_coordinate_height_dichotomy := iterate_growth_bound_growing_function_iteration_bounds hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG h_e1_le (by norm_num : 3 ≤ 5)) h5
    exact iterate_upper_bound_transitivity_teichmuller_lift_construction hG reduction_coordinate_height_dichotomy (by norm_num)
  ·
    intro y
    have hq := antidiagonal_val_bound (p := p) y.2.1.2
    have hmem := (hΔ _ (hq.2.trans (comap_eq_p y.1).1)).1 _ P' h_n_exists
    refine set_membership_monotonicity (weight_set_multiplicative (comap_eq_p y.1).2 (h_choice_3 _ hmem y.2.2)) ?_
    have h4 := le_iterate_imp_apply_le_iterate_succ hG hg₂
    have h5 := iterate_growth_bound_growing_function_iteration_bounds hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG h_e1_le (by norm_num : 3 ≤ 4)) h4
    exact_mod_cast hfin _ (iterate_upper_bound_transitivity_teichmuller_lift_construction hG h5 (by norm_num))
  ·
    intro y
    have hq := antidiagonal_val_bound (p := p) y.2.1.2
    have h1 := (hΔ _ (hq.1.trans (comap_eq_p y.1).1)).2.1 η ψ ζ 𝒞 b (2 * g) (b * g + 2 * g) P result_5
    have h2 := congruence_multiply_linear_factor hn hH hc h1 a₁ a₂ (i := y.2.2) (r := g) (y.2.2.2.le.trans h_first_5)
    refine congruence_level_monotone h2 (hfin _ ?_)
    have h3 := iterate_growth_bound_growing_function_iteration_bounds hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hg₁ (by norm_num : 1 ≤ 2)) h_d_le_iterate
    have h4 := iterate_growth_bound_growing_function_iteration_bounds hG h3 (hgx 3)
    exact iterate_upper_bound_transitivity_teichmuller_lift_construction hG h4 (by norm_num)
  ·
    intro S _ _ T Θ v existence_special_eigenvector
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
    have coeff_zero_eq_4 : Θ.coeff 0 = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v valuation_embedding_lifting := by
      have hd := (hΘ (WittVector p S) _ T Θ v (ideal_condition_ring_hom hc S) existence_special_eigenvector.1 existence_special_eigenvector.2.1 existence_special_eigenvector.2.2).1
      rw [← hd, map_sub, ev_X_eq_phi, ev_X_eq_phi]
      change WittVector.constantCoeff (v a₁ - v a₂) =
        WittVector.constantCoeff (v a₁) - WittVector.constantCoeff (v a₂)
      exact map_sub _ _ _
    rw [map_mul, map_mul, map_pow, map_pow, ev_const_coeff_power_coeff_zero hn 𝓜 c T, scaled_eval_bound_2, map_sum, Finset.sum_mul,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (hΔ (J i) (comap_eq_p i).1).2.2 N P P' scalar_point_eq_zero S T Θ v existence_special_eigenvector, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (J i)), Finset.mul_sum,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq := antidiagonal_val_bound (p := p) q.2
    have h_special_eigvec := b_witness _ ((hΔ _ (hq.2.trans (comap_eq_p i).1)).1 _ P' h_n_exists) S T Θ v existence_special_eigenvector
    calc _ = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (A i) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (Δ q.1.1 P) *
          ((ring_hom_from_pq (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T 𝓜.dl).coeff 0 ^ (E * p
              ^ (n - 1)) *
            ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (Δ q.1.2 P')) := by
          rw [← pow_mul, Nat.mul_comm (p ^ (n - 1)) E]
          ring
      _ = _ := by
          rw [h_special_eigvec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, map_pow, coeff_zero_eq_4]
          ring

end bounded_height_framework.V.four_distinct_indices

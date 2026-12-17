import Proofs.flat_height_bound_proposal
import Proofs.homogeneous_poly_involution

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition (x1_power_division)

namespace flat_key_membership_statement

section differential_operator_structure
variable {K : Type} [Field K]

theorem const_mul_totalDegree_le {σ : Type} (j : ℕ) (x : MvPolynomial σ K) :
    ((j : MvPolynomial σ K) * x).totalDegree ≤ x.totalDegree := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) j]
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

theorem existence_of_root_in_kX {σ : Type} (x y : MvPolynomial σ K) (N d : ℕ) (hx : x.totalDegree ≤ d)
    (hy : y.totalDegree ≤ d) : ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ N * d ∧ x ^ N = y ^ N + (x - y) * Q := by
  refine ⟨∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i), ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    refine (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_pow x i).trans (Nat.mul_le_mul_left i hx)
    have h2 := (totalDegree_pow y (N - 1 - i)).trans (Nat.mul_le_mul_left (N - 1 - i) hy)
    have h3 : i * d + (N - 1 - i) * d ≤ N * d := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have := geom_sum₂_mul x y N
    linear_combination (-1 : MvPolynomial σ K) * this

theorem aeval_surjective_lift {σ : Type} (f : MvPolynomial (Fin 2) K) (u w y : MvPolynomial σ K) (hu : u.totalDegree ≤ 1)
    (hw : w.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1) : ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ f.totalDegree ∧
      aeval ![u, y] f = aeval ![w, y] f + (u - w) * Q := by
  classical
  have key : ∀ (m : Fin 2 →₀ ℕ) (c : K), ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ m 0 + m 1 ∧
      aeval ![u, y] (monomial m c) = aeval ![w, y] (monomial m c) + (u - w) * Q := by
    intro m c
    obtain ⟨Q, hQ, e⟩ := existence_of_root_in_kX u w (m 0) 1 hu hw
    refine ⟨C c * Q * y ^ m 1, ?_, ?_⟩
    · have h1 := (totalDegree_pow y (m 1)).trans (Nat.mul_le_mul_left (m 1) hy)
      have h2 := totalDegree_mul (C c * Q) (y ^ m 1)
      have h3 := totalDegree_mul (C c) Q
      rw [totalDegree_C] at h3
      omega
    · simp only [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, algebraMap_eq]
      rw [e]
      ring
  choose Q hQ e using key
  have total_coeff_degree : ∀ m ∈ f.support, m 0 + m 1 ≤ f.totalDegree := fun m hm => by
    have := le_totalDegree hm
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  refine ⟨∑ m ∈ f.support, Q m (f.coeff m), (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun m hm => (hQ m _).trans (total_coeff_degree m hm)), ?_⟩
  have hs : ∀ v : Fin 2 → MvPolynomial σ K, aeval v f = ∑ m ∈ f.support, aeval v (monomial m (f.coeff m)) := by
    intro v
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs, hs, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => e m _

def shear_map (j : ℕ) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 1 - C (j : K) * X 0, X 0] h

theorem shear_substitution_preserves_nonzero_shear_substitution_decomposition (j : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : shear_map j h ≠ 0 := by
  intro e
  apply h0
  have hc : (aeval ![X 1, X 0 + C (j : K) * X 1]).comp (aeval ![X 1 - C (j : K) * X 0, X 0]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp
  have := DFunLike.congr_fun hc h
  rw [AlgHom.comp_apply, AlgHom.id_apply] at this
  unfold shear_map at e
  rw [e, map_zero] at this
  exact this.symm

theorem shear_substitution_preserves_homogeneous (j : ℕ) {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (shear_map j h).IsHomogeneous δ := by
  have h1 : (X 1 - C (j : K) * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    have hc := (isHomogeneous_C (Fin 2) (j : K)).mul (isHomogeneous_X K (0 : Fin 2))
    rw [zero_add] at hc
    exact (isHomogeneous_X K (1 : Fin 2)).sub hc
  have hg : ∀ i, (![X 1 - C (j : K) * X 0, X 0] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact h1
    · exact isHomogeneous_X K (0 : Fin 2)
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) ![X 1 - C (j : K) * X 0, X 0]
    (fun r => isHomogeneous_C _ r) hg
  rw [one_mul] at this
  unfold shear_map
  rw [aeval_def]
  exact this

end differential_operator_structure

section Identity
variable {K : Type} [Field K]

theorem total_degree_le_degree_of_homogeneous {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (hφ : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem existence_decomposition_with_bounded_degree (j δ G N : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hG : G ≤ N) : ∃ A₁ A₂ : MvPolynomial (Fin 6) K, A₁.totalDegree ≤ 2 * N ∧ A₂.totalDegree ≤ 2 * N + δ - G ∧
      X 2 ^ δ * (X 3 * X 2 + X 4 * X 1) ^ N =
        aeval ![X 2 - C (j : K) * X 1, X 1] h * A₁ + X 2 ^ G * A₂ := by
  have key : ∀ r : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous N ∧ q₂.IsHomogeneous (N + δ - G) ∧
      (r ≤ N → X 1 ^ δ * (X 1 ^ r * X 0 ^ (N - r)) = shear_map j h * q₁ + X 1 ^ G * q₂) := by
    intro r
    by_cases hr : r ≤ N
    · have hF : (X 1 ^ r * X 0 ^ (N - r) : MvPolynomial (Fin 2) K).IsHomogeneous N := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) r).mul (isHomogeneous_X_pow (R := K) (0 : Fin 2) (N - r))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := x1_power_division (shear_substitution_preserves_nonzero_shear_substitution_decomposition j h0) (shear_substitution_preserves_homogeneous j hh) hF hG
      exact ⟨q₁, q₂, h₁, h₂, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hr⟩
  choose q₁ q₂ h₁ h₂ e using key
  set ψ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 6) K := rename ![(1 : Fin 6), 2] with hψ
  have h_approx_cond_2 : ψ (shear_map j h) = aeval ![X 2 - C (j : K) * X 1, X 1] h := by
    have hc : ψ.comp (aeval ![X 1 - C (j : K) * X 0, X 0]) = aeval ![X 2 - C (j : K) * X 1, X 1] := by
      refine algHom_ext fun i => ?_
      fin_cases i <;> simp [hψ]
    exact DFunLike.congr_fun hc h
  have hwt : ∀ r ≤ N, ((N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r))).totalDegree ≤ N := by
    intro r hr
    refine (const_mul_totalDegree_le _ _).trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_X_pow, totalDegree_X_pow]
    omega
  refine ⟨∑ r ∈ Finset.range (N + 1), (N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r)) * ψ (q₁ r),
    ∑ r ∈ Finset.range (N + 1), (N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r)) * ψ (q₂ r),
    ?_, ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr => ?_)
    have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have : (ψ (q₁ r)).totalDegree ≤ N := by
      rw [hψ]
      exact (totalDegree_rename_le _ _).trans (total_degree_le_degree_of_homogeneous (h₁ r))
    exact (totalDegree_mul _ _).trans ((add_le_add (hwt r hr') this).trans (by omega))
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr => ?_)
    have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have : (ψ (q₂ r)).totalDegree ≤ N + δ - G := by
      rw [hψ]
      exact (totalDegree_rename_le _ _).trans (total_degree_le_degree_of_homogeneous (h₂ r))
    exact (totalDegree_mul _ _).trans ((add_le_add (hwt r hr') this).trans (by omega))
  · rw [← h_approx_cond_2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have scaled_lambda := congrArg ψ (e r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
    simp only [map_mul, map_add, map_pow, hψ, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at scaled_lambda
    rw [← hψ] at scaled_lambda
    simp only [mul_pow]
    linear_combination ((N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r))) * scaled_lambda

theorem existence_four_term_decomposition (j δ k G : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ k) : ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (Fin 6) K, Q₁.totalDegree ≤ 2 * G + 3 * k ∧
      Q₂.totalDegree ≤ 2 * G + 3 * k ∧ Q₃.totalDegree ≤ 2 * G + 3 * k ∧ Q₄.totalDegree ≤ 2 * G + 3 * k ∧
      X 2 ^ k * X 5 ^ (G + k) = rename ![(0 : Fin 6), 1] h * Q₁ + X 2 ^ G * Q₂ +
        (X 2 - X 0 - (j : MvPolynomial (Fin 6) K) * X 1) * Q₃ + (X 5 - X 3 * X 2 - X 4 * X 1) * Q₄ := by
  set N := G + k with hN
  have hL : (X 3 * X 2 + X 4 * X 1 : MvPolynomial (Fin 6) K).totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
  have h_iterated_bound_9 : (X 5 : MvPolynomial (Fin 6) K).totalDegree ≤ 2 := by rw [totalDegree_X]; omega
  obtain ⟨type_g, measurable_g, eA⟩ := existence_of_root_in_kX (X 5) (X 3 * X 2 + X 4 * X 1) N 2 h_iterated_bound_9 hL
  obtain ⟨A₁, A₂, hA₁, hA₂, eB⟩ := existence_decomposition_with_bounded_degree (K := K) j δ G N h0 hh (by omega)
  have hu : (X 2 - C (j : K) * X 1 : MvPolynomial (Fin 6) K).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]) ?_)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  obtain ⟨D, hD, scaled_product_param⟩ := aeval_surjective_lift h (X 2 - C (j : K) * X 1) (X 0) (X 1) hu (by rw [totalDegree_X])
    (by rw [totalDegree_X])
  have h_aeval_eq_20 : (rename ![(0 : Fin 6), 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 6) K) =
      aeval ![X 0, X 1] := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp
  have hj : (C (j : K) : MvPolynomial (Fin 6) K) = (j : MvPolynomial (Fin 6) K) := map_natCast C j
  have eval2_hom_from_base : (X 2 : MvPolynomial (Fin 6) K) ^ k = X 2 ^ (k - δ) * X 2 ^ δ := by
    rw [← pow_add]
    congr 1
    omega
  have h_derivative_extension : D.totalDegree ≤ δ := hD.trans (total_degree_le_degree_of_homogeneous hh)
  refine ⟨X 2 ^ (k - δ) * A₁, X 2 ^ (k - δ) * A₂, X 2 ^ (k - δ) * D * A₁, X 2 ^ k * type_g, ?_, ?_, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_mul (X 2 ^ (k - δ) : MvPolynomial (Fin 6) K) D
    rw [totalDegree_X_pow] at this
    omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · rw [DFunLike.congr_fun h_aeval_eq_20 h]
    rw [hj] at eB scaled_product_param
    linear_combination (X 2 ^ k : MvPolynomial (Fin 6) K) * eA + X 2 ^ (k - δ) * eB +
      (X 2 ^ (k - δ) * A₁) * scaled_product_param + (X 3 * X 2 + X 4 * X 1) ^ N * eval2_hom_from_base

end Identity

section combinatorial_structure_probabilistic_independence_bounds_2
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

theorem weighted_sublevel_set_monotone {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : combinatorial_structure_probabilistic_independence_bounds_2 p n ι}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ' :=
  (mem_closed_sublevel_iff (p := p)).2 fun a ha => ((mem_closed_sublevel_iff (p := p)).1 hQ a ha).trans h

theorem map_X_coeff_formula (hn : 0 < n) {ι : Type} (l : ι) :
    map_stab p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) = X (σ := tree_node_tree_pullback_submodule (fun _ : ι => n)) ⟨(l, 0), hn⟩ ^ p ^ (n - 1) := by
  rw [map_stab, aeval_X]
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos hn]

theorem evaluation_single_finsupp_shear_substitution_decomposition (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule (fun _ : ι => n)) (frame_derivative_formula : v.1.2 = 0) :
    degree_2 p ω (Finsupp.single v (p ^ (n - 1))) = ω v.1.1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [degree_2, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [monomial_weight, nsmul_eq_mul, Nat.cast_pow, frame_derivative_formula, zero_add, Nat.add_sub_cancel]
  field_simp
  ring

theorem variable_in_valuation_ball (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (l : ι) :
    map_stab p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (ω l) := by
  classical
  let v : tree_node_tree_pullback_submodule (fun _ : ι => n) := ⟨(l, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)).support = {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  rw [map_X_coeff_formula hn]
  refine (mem_closed_sublevel_iff (p := p)).2 fun a ha => ?_
  change a ∈ (X v ^ p ^ (n - 1) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)).support at ha
  rw [hsupp, Finset.mem_singleton] at ha
  subst ha
  exact (evaluation_single_finsupp_shear_substitution_decomposition hn ω _ rfl).le

theorem symbol_as_eval_two {ι : Type} (f : MvPolynomial ι ℤ) :
    symbol p n f = eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (map (Int.castRingHom (witt_vector_over_Zp p)) f) := by
  rw [symbol, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

theorem ring_hom_ext_on_variables_shear_substitution_decomposition {σ S : Type} [CommRing S] {f g : MvPolynomial σ ℤ →+* S} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) h

theorem equals_coeff_zero_pow {ι : Type} (f : MvPolynomial ι ℤ) : def_witt_coeff_power p n f = (symbol p n f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  haveI : CharP (combinatorial_structure_probabilistic_independence_bounds_2 p n ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (combinatorial_structure_probabilistic_independence_bounds_2 p n ι) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (map_stab p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).toRingHom.comp (map (Int.castRingHom _)) =
      (iterateFrobenius (combinatorial_structure_probabilistic_independence_bounds_2 p n ι) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (eval₂Hom (Int.castRingHom _) (teichm_ller_lift p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))) := by
    refine ring_hom_ext_on_variables_shear_substitution_decomposition fun l => ?_
    simp [map_stab, iterateFrobenius_def, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h f
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_eval₂Hom, iterateFrobenius_def,
    WittVector.constantCoeff_apply] at this
  rw [def_witt_coeff_power, symbol]
  exact this

theorem in_witt_filtration (hn : 0 < n) {ι κ : Type} (k : ℕ) (hk : 1 ≤ k) (r : κ → MvPolynomial ι ℤ) (j : κ) :
    def_witt_coeff_power p n (r j) ∈ evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (fun i => symbol p n (r i)) := by
  classical
  let v : tree_node_tree_pullback_submodule (fun _ : κ => n) := ⟨(j, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n)).support = {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have total_coeff_degree : degree_2 p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := evaluation_single_finsupp_shear_substitution_decomposition hn 1 v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_closed_superlevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact total_coeff_degree.ge
  · refine (mem_closed_sublevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [total_coeff_degree]
    exact_mod_cast hk
  · rw [equals_coeff_zero_pow]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_X_eq_phi]
    rfl

theorem mv_poly_eval_mem_filtered {ι σ : Type} (g : σ → combinatorial_structure_probabilistic_independence_bounds_2 p n ι) (hg : ∀ i, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1)
    (f : MvPolynomial σ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) {d : ℕ} (hf : f.totalDegree ≤ d) :
    aeval g f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 d := by
  classical
  have H_product_rule : ∀ (m : σ →₀ ℕ) (s : Finset σ),
      ∏ i ∈ s, g i ^ m i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (∑ i ∈ s, (m i : ℝ)) := by
    intro m s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      refine (mem_closed_sublevel_iff (p := p)).2 fun a ha => ?_
      have ha0 : a = 0 := by
        by_contra h'
        exact (mem_support_iff.1 ha) (by simp [coeff_one, Ne.symm h'])
      subst ha0
      simp [degree_2]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hg a) (m a)
      rw [mul_one] at this
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 this ih
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (weighted_sublevel_set_monotone ?_ (H_product_rule m m.support))
  have := (le_totalDegree hm).trans hf
  have e : (∑ i ∈ m.support, (m i : ℝ)) = ((m.sum fun _ e => e : ℕ) : ℝ) := by
    rw [Finsupp.sum, Nat.cast_sum]
  rw [e]
  exact_mod_cast this

end combinatorial_structure_probabilistic_independence_bounds_2

end flat_key_membership_statement

open flat_key_membership_statement in
theorem main_flat_result : flat_key_membership_statement := by
  intro p _ n k k₁ k' G j δ ι κ x i₀ i₁ ρ u e τ γ Ω W h hn h0 hh hδ hk' h_q_pow_le_rho h_psi_prop_5 hu he sym_implies hγ hyp
  classical
  obtain ⟨Q₁, Q₂, Q₃, Q₄, hQ₁, hQ₂, h_q3, four_term_decomposition, eq⟩ := existence_four_term_decomposition (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) j δ k G h0 hh hδ
  obtain ⟨g, hg⟩ : ∃ g : Fin 6 → combinatorial_structure_probabilistic_independence_bounds_2 p n ι, g = fun i => map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (x i)) :=
    ⟨_, rfl⟩
  have hg1 : ∀ i, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := fun i => by
    rw [hg]
    simpa using variable_in_valuation_ball (p := p) hn 1 (x i)
  have hX : def_witt_coeff_power p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) =
      def_witt_coeff_power p n Ω * aeval g (X 2 ^ k * X 5 ^ (G + k) : MvPolynomial (Fin 6) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
    simp [def_witt_coeff_power, hg, mul_assoc]
  have hH : aeval g (rename ![(0 : Fin 6), 1] h) =
      map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename ![x 0, x 1] h) := by
    rw [aeval_rename]
    have hc : (map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).comp (rename ![x 0, x 1]) =
        aeval (g ∘ ![(0 : Fin 6), 1]) := by
      refine algHom_ext fun i => ?_
      fin_cases i <;> simp [hg]
    exact (DFunLike.congr_fun hc h).symm
  have hR₀ : aeval g (X 2 - X 0 - (j : MvPolynomial (Fin 6) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * X 1) = def_witt_coeff_power p n (ρ i₀) := by
    rw [h_q_pow_le_rho]
    simp [def_witt_coeff_power, hg]
  have hR₁ : aeval g (X 5 - X 3 * X 2 - X 4 * X 1 : MvPolynomial (Fin 6) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = def_witt_coeff_power p n (ρ i₁) := by
    rw [h_psi_prop_5]
    simp [def_witt_coeff_power, hg]
  have hsplit : def_witt_coeff_power p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) =
      def_witt_coeff_power p n Ω * map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename ![x 0, x 1] h) * aeval g Q₁ +
        g 2 ^ G * (def_witt_coeff_power p n Ω * aeval g Q₂) + def_witt_coeff_power p n (ρ i₀) * (def_witt_coeff_power p n Ω * aeval g Q₃) +
        def_witt_coeff_power p n (ρ i₁) * (def_witt_coeff_power p n Ω * aeval g Q₄) := by
    rw [hX, eq]
    simp only [map_add, map_mul, map_pow, aeval_X]
    rw [hH, hR₀, hR₁]
    ring
  unfold Witt_null_submodule_construction at hyp ⊢
  simp only [← symbol_as_eval_two] at hyp ⊢
  set N₀ := evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' (fun i => symbol p n (ρ i))
  set N₁ := null (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' (fun i => symbol p n (ρ i)) τ γ
    (fun j _ => map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (u j)) ^ e j) 1
  have from_membership : (1 : ℕ) ≤ k' := by omega
  have poly_degree_bound_3 : ∀ Q : MvPolynomial (Fin 6) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), Q.totalDegree ≤ 2 * G + 3 * k →
      def_witt_coeff_power p n Ω * aeval g Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k' := fun Q hQ =>
    weighted_sublevel_set_monotone (by push_cast; exact_mod_cast (show k₁ + (2 * G + 3 * k) ≤ k' by omega))
      (mul_mem_valuation_set_graded_ideal_witt_constructions_2 sym_implies.1 (mv_poly_eval_mem_filtered g hg1 Q hQ))
  have reduce_polynomial_identity_to_S : ∀ P, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k' →
      P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (γ 1) →
      P ∈ (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {g 2 ^ G} ⊔ N₀ ⊔ N₁) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k' →
      P ∈ null (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' (fun i => symbol p n (ρ i)) τ γ
        (fun j _ => map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (u j)) ^ e j) 2 := by
    intro P h1 h2 h3
    have hU : map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (u 1)) ^ e 1 = g 2 ^ G := by rw [hu, he, hg]
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
      (Submodule.mem_iInf _).2 fun _ => ?_⟩)
    simpa only [hU] using h3
  refine reduce_polynomial_identity_to_S _ ?_ ?_ ?_
  · rw [hX]
    have := mv_poly_eval_mem_filtered g hg1 (X 2 ^ k * X 5 ^ (G + k) : MvPolynomial (Fin 6) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (d := k + (G + k)) ((totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]))
    exact weighted_sublevel_set_monotone (by push_cast; exact_mod_cast (show k₁ + (k + (G + k)) ≤ k' by omega)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 sym_implies.1 this)
  · have ha := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_valuation_ball (p := p) hn τ (x 2)) k
    have hM := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_valuation_ball (p := p) hn τ (x 5)) (G + k)
    have := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 sym_implies.2 ha) hM
    simp only [def_witt_coeff_power, map_mul, map_pow, map_X] at this ⊢
    refine weighted_sublevel_set_monotone ?_ this
    push_cast
    linarith
  · rw [hsplit]
    have h_regulator_bound : N₀ ≤ Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {g 2 ^ G} ⊔ N₀ ⊔ N₁ := le_sup_right.trans le_sup_left
    have hS₁ : N₁ ≤ Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {g 2 ^ G} ⊔ N₀ ⊔ N₁ := le_sup_right
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · have hmul : weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k₁ *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((2 * G + 3 * k : ℕ) : ℝ) ≤
          weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k' :=
        Submodule.mul_le.2 fun a ha b hb =>
          weighted_sublevel_set_monotone (by push_cast; exact_mod_cast (show k₁ + (2 * G + 3 * k) ≤ k' by omega)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hb)
      have := Submodule.mul_mem_mul hyp (mv_poly_eval_mem_filtered g hg1 Q₁ hQ₁)
      rw [mul_assoc] at this
      exact (Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul (sup_le h_regulator_bound hS₁ ha) (hmul hb)) this
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self _))) (poly_degree_bound_3 Q₂ hQ₂)
    · exact Submodule.mul_mem_mul (h_regulator_bound (in_witt_filtration hn k' from_membership ρ i₀)) (poly_degree_bound_3 Q₃ h_q3)
    · exact Submodule.mul_mem_mul (h_regulator_bound (in_witt_filtration hn k' from_membership ρ i₁)) (poly_degree_bound_3 Q₄ four_term_decomposition)

end bounded_height_framework.Flat

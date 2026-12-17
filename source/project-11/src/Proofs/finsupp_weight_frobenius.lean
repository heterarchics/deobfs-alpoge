import Proofs.truncation_linear_map
import Proofs.witt_vector_ghost_bounds
import Proofs.frobenius_ball_expansion
import Proofs.graded_ideal_witt_constructions
import Proofs.weight_submodule_monotone
import Proofs.frobenius_lift_filtration
import Proofs.degree_shift_injectivity

open scoped BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

private theorem weight_map_domain_formula {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem finsupp_weight_scale {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem finsupp_weight_map_up {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (weighted_degree_support.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k =>
    rw [weighted_degree_support.finsupp_map_up_single, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul,
      smul_eq_mul]
    ring

private theorem finsupp_weight_monotone_bounds_group {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

section map_stab
variable (p : ℕ) (hn : 0 < n)

private abbrev weight_shift_add_monoid_hom : (variable_index_type_bounds_group ι φ s →₀ ℕ) →+ grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n) :=
  weighted_degree_support.up (weighted_degree_support.app_bot (dep := fun _ : variable_index_type_bounds_group ι φ s => n) fun _ => hn)
    fun _ => p ^ (n - 1)

private theorem frobenius_on_variable_coeff (K : Type) [Field K] (l : variable_index_type_bounds_group ι φ s) :
    map_stab p (fun _ : variable_index_type_bounds_group ι φ s => n) K (X l) =
      X (weighted_degree_support.app_bot (dep := fun _ : variable_index_type_bounds_group ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [map_stab, aeval_X]
  simp only [teichm_ller_lift, WittVector.coeff_mk, hn, ↓reduceDIte]
  rfl

private theorem frobenius_map_monomial_sum_bounds_group (K : Type) [Field K] {α : Type} (S : Finset α)
    (m : α → variable_index_type_bounds_group ι φ s →₀ ℕ) (c : α → ℤ) :
    map_stab p (fun _ : variable_index_type_bounds_group ι φ s => n) K
             (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (weight_shift_add_monoid_hom p hn (m a)) (Int.castRingHom K (c a)) := by
  simp only [map_sum, map_monomial]
  exact Finset.sum_congr rfl fun a _ => weighted_degree_support.alg_hom_sends_monomial_general (frobenius_on_variable_coeff p hn K) _ _

private theorem rename_inl_expansion (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → variable_index_type_bounds_group ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  simp only [map_sum, rename_monomial]

private theorem weight_shift_formula_bounds_group (τ : ι → ℝ) (a : ι →₀ ℕ) :
    weighted_degree_on_finsupp p n k τ (weight_shift_add_monoid_hom (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (ceiling_weighted_value n k τ) a := by
  rw [weighted_degree_on_finsupp, finsupp_weight_map_up, weight_map_domain_formula, ← finsupp_weight_scale]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [weighted_degree_support.app_bot, pow_zero, mul_one]
  rfl

end map_stab

section homogenize
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (hn : 0 < n) (τ : ι → ℝ)

omit [Fact p.Prime] in
private theorem truncation_monomial (N : ℕ) (m : grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n)) (c : K) :
    shift_monomial_support p K n k hn τ N (monomial m c) =
      monomial (m + Finsupp.single (constant_degree_instance n hn) (N - weighted_degree_on_finsupp p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [shift_monomial_support, hc]
  · simp [shift_monomial_support, support_monomial, hc]

private theorem truncation_finset_sum (N : ℕ) {α : Type} (S : Finset α)
    (F : α → computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) :
    shift_monomial_support p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, shift_monomial_support p K n k hn τ N (F a) :=
  map_sum (AddMonoidHom.mk' _ (truncation_additive (hn := hn) (τ := τ) N)) F S

private theorem power_invariance_bounds_group {B : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)} {E : ℕ}
    (hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (vertex_weight_fn n k τ) E) (m : ℕ) :
    shift_monomial_support p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) =
      shift_monomial_support p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, truncation_one, pow_zero]
  | succ m ih =>
    have b_le_approximation := (mem_iff_scaled_bound _ _).1
      (by simpa only [← Nat.cast_mul] using pow_mem_valuation_set_graded_ideal_witt_constructions_2 hB m)
    rw [pow_succ, pow_succ, ← ih, ← truncation_mul_bounds_group b_le_approximation ((mem_iff_scaled_bound _ _).1 hB)]
    congr 1
    ring

variable (p)

private theorem rename_commute_bounds_group (U : MvPolynomial ι ℤ) :
    shift_monomial_support p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (p ^ (n - 1) * max_weight (ceiling_weighted_value n k τ) U)
        (map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (map (Int.castRingHom _) (rename (Sum.inl : ι → variable_index_type_bounds_group ι φ s) U))) =
      map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) (homogenize_from_univariate (s := s) (φ := φ)
        (ceiling_weighted_value n k τ) (max_weight (ceiling_weighted_value n k τ) U) U)) := by
  rw [rename_inl_expansion, homogenize_from_univariate, frobenius_map_monomial_sum_bounds_group p hn, frobenius_map_monomial_sum_bounds_group p hn, truncation_finset_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [truncation_monomial, weight_shift_formula_bounds_group, map_add, weighted_degree_support.finsupp_map_up_single,
    ← mul_tsub]
  rfl

include hn in
private theorem mapped_polynomial_in_ideal (U : MvPolynomial ι ℤ) :
    map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → variable_index_type_bounds_group ι φ s) U)) ∈
      weighted_degree_subgroup p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (p ^ (n - 1) * max_weight (ceiling_weighted_value n k τ) U) := by
  rw [rename_inl_expansion, frobenius_map_monomial_sum_bounds_group p hn]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change weighted_degree_on_finsupp p n k τ _ ≤ _
  rw [weight_shift_formula_bounds_group]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)

include hn in
private theorem bounded_degree_mapped_in_ideal {d : ℕ} (V : MvPolynomial (variable_index_type_bounds_group ι φ s) ℤ)
    (hV : V.totalDegree ≤ d) :
    map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) V) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_bounds_group ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 d := by
  have h := frobenius_map_monomial_sum_bounds_group p hn (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) V.support id V.coeff
  simp only [id, ← V.as_sum] at h
  rw [h]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change field_extension_degree p 1 _ ≤ (d : ℝ)
  rw [weighted_degree_support.weight_of_unit_exponent_embedding_image (fun _ => hn)]
  have h1 : Finsupp.weight (fun _ => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hV
  exact_mod_cast h1

end homogenize

private theorem arithmetic_upper_bounds_bounds_group {c G U : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc : c = (n + 1) * k ^ 2) (hU : U ≤ c * k) :
    G * U + c * k + n * k ≤ teichmuller_scaling_factor n k ∧ G * k + 2 * G + n * k ≤ teichmuller_scaling_factor n k := by
  have hE : teichmuller_scaling_factor n k = 12 * (c * k ^ 3) := by rw [teichmuller_scaling_factor, scaling_factor_bounds_group, hc]; ring
  have transfer_prop_a : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have k_at_least_three : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have norm_inv_two_complex_le_one : k ^ 2 ≤ c := hc ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have e1 : G * U ≤ c * k ^ 3 :=
    calc G * U ≤ k * (c * k) := Nat.mul_le_mul hG hU
      _ = c * k ^ 2 := by ring
      _ ≤ c * k ^ 3 := Nat.mul_le_mul_left _ k_at_least_three
  have e2 : c * k ≤ c * k ^ 3 := Nat.mul_le_mul_left _ (transfer_prop_a.trans k_at_least_three)
  have eval_rename_sum_inr_eq_aeval_map : k ^ 2 ≤ c * k ^ 3 := norm_inv_two_complex_le_one.trans (Nat.le_mul_of_pos_right _ (pow_pos hk 3))
  have bounded_rational_projection_from_linear_map : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have bounded_height_and_index_main_implication : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem main_ideal_membership_and_span (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} (p : ℕ) [Fact p.Prime]
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) {j : ℕ} (hj : j < s) (f : φ)
    (hu : (u j f).totalDegree ≤ k) (hg : g j f ≤ k) {A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) :
    alg_hom_evaluation_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (mapped_polynomial_power p n u g j f * A) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (vertex_weight_fn n k τ) (teichmuller_scaling_factor n k) ∧
      shift_monomial_support_scaled p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (teichmuller_scaling_factor n k)
          (alg_hom_evaluation_map (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (mapped_polynomial_power p n u g j f * A)) ∈
        (Submodule.span _ {variable_power_map (s := s) p n g j f} ⊔
            bounded_height_framework.evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (large_threshold_bounds_group k) (combined_aeval_map (s := s) p n k τ ρ
                u)) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * (teichmuller_scaling_factor n k : ℝ)) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c, hc⟩ : ∃ c, c = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have hw : ∀ l, ceiling_weighted_value n k τ l ≤ c := fun l => by
    rw [ceiling_weighted_value, Nat.ceil_le, hc, scaling_factor_bounds_group]
    push_cast
    nlinarith [(hτ l).2, (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2)]
  set w := ceiling_weighted_value n k τ
  set U := max_weight w (u j f)
  set G := g j f
  have hU : U ≤ c * k := Finset.sup_le fun a ha => by
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hu
    calc Finsupp.weight w a ≤ Finsupp.weight (fun _ => c * 1) a :=
          finsupp_weight_monotone_bounds_group (fun l => by rw [mul_one]; exact hw l) a
      _ = c * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := finsupp_weight_scale c _ a
      _ ≤ c * k := Nat.mul_le_mul_left _ h1
  obtain ⟨h_degree_bound_14, degree_bound_ineq⟩ := arithmetic_upper_bounds_bounds_group hk hnk hg hc hU
  have hGU : G * U ≤ teichmuller_scaling_factor n k := by omega
  have h_submodule_le : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (w l : ℝ)) ((c : ℝ) * k) := by
    refine weight_submodule_polynomial_decomposition.ball_monotone_membership (ω' := fun _ => (c : ℝ)) (fun l => by exact_mod_cast hw l)
      le_rfl (mem_closed_sublevel_iff.2 fun a ha => ?_)
    rw [weight_submodule_polynomial_decomposition.constant_scalar_pullout]
    exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, h_bound_3⟩ := image_weighted_subspace_pair (s := s) (φ := φ) k τ hn hA h_submodule_le
  set Φ := alg_hom_evaluation_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ A
  set B := map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (map (Int.castRingHom _) (rename (Sum.inl : ι → variable_index_type_bounds_group ι φ s) (u j f)))
  have hφ : alg_hom_evaluation_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (mapped_polynomial_power p n u g j f * A) =
      B ^ G * Φ := by
    simp only [mapped_polynomial_power, map_mul, map_pow, map_rename_inl_commute, B, Φ, G]
  have bdd_above_witness := mapped_polynomial_in_ideal (s := s) (φ := φ) (k := k) p hn τ (u j f)
  have hB := (mem_iff_scaled_bound _ _).2 bdd_above_witness
  have scaling_factor_bound : (G : ℝ) * U + c * k + n * k ≤ teichmuller_scaling_factor n k := by exact_mod_cast h_degree_bound_14
  have transition_matrix_existence : (0 : ℝ) ≤ k := k.cast_nonneg
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine weight_submodule_polynomial_decomposition.ball_monotone_membership (fun _ => le_rfl) ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hB G) hφA)
    linarith
  have hΦ : Φ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (vertex_weight_fn n k τ)
      ((teichmuller_scaling_factor n k - G * U : ℕ) : ℝ) := by
    refine weight_submodule_polynomial_decomposition.ball_monotone_membership (fun _ => le_rfl) ?_ hφA
    rw [Nat.cast_sub hGU]
    push_cast
    linarith
  have h_bound_ge : B ^ G ∈ weighted_degree_subgroup p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (p ^ (n - 1) * (G * U)) :=
    (mem_iff_scaled_bound _ _).1 (by simpa only [← Nat.cast_mul] using pow_mem_valuation_set_graded_ideal_witt_constructions_2 hB G)
  have hsplit := truncation_mul_bounds_group (hn := hn) h_bound_ge ((mem_iff_scaled_bound _ _).1 hΦ)
  rw [← mul_add, Nat.add_sub_cancel' hGU] at hsplit
  rw [hφ, shift_monomial_support_scaled, hsplit, power_invariance_bounds_group hn τ hB, rename_commute_bounds_group p hn τ]
  have log_height_division_bound : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  have hH := mem_bound_shifted (k := k) (hn := hn) (τ := τ)
    (N := p ^ (n - 1) * (teichmuller_scaling_factor n k - G * U)) h_bound_3
  rw [log_height_division_bound] at hH
  have hY := mem_bound_shifted (k := k) (hn := hn) (τ := τ) (N := p ^ (n - 1) * U)
    (bounded_degree_mapped_in_ideal p hn (rename (Sum.inl : ι → variable_index_type_bounds_group ι φ s) (u j f))
      ((totalDegree_rename_le _ _).trans hu))
  rw [log_height_division_bound, rename_commute_bounds_group p hn τ] at hY
  have hX : ∀ l : variable_index_type_bounds_group ι φ s, map_stab p (fun _ : variable_index_type_bounds_group ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_bounds_group ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := fun l => by
    simpa using bounded_degree_mapped_in_ideal p hn (X l) (totalDegree_X l).le
  have hrel := coeff_zero_pow_in_range (s := s) (k := k) hn hk τ ρ u p
    (Sum.inr ((⟨j, hj⟩, f), 0))
  rw [coeff_zero_pow_eq_mapped hn τ ρ u p] at hrel
  have h_preservation : polynomial_relation_generator n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      homogenize_from_univariate (s := s) (φ := φ) w U (u j f) -
        X (variable_entry ⟨j, hj⟩ f 0) * X (variable_entry ⟨j, hj⟩ f 1) := rfl
  rw [h_preservation] at hrel
  simp only [map_sub, map_mul, map_X] at hrel
  have pos_log_bound : variable_power_map (s := s) p n g j f =
      map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (variable_entry (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ G := by
    simp only [variable_power_map, conditional_variable_embedding, hj, ↓reduceDIte, map_X, G]
  rw [pos_log_bound]
  generalize map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _)
    (homogenize_from_univariate (s := s) (φ := φ) w U (u j f))) = Y at hY hrel ⊢
  generalize shift_monomial_support p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (p ^ (n - 1) * (teichmuller_scaling_factor n k - G * U))
    Φ = H at hH ⊢
  have boolean_component_weight := hX (variable_entry ⟨j, hj⟩ f 0)
  have he := hX (variable_entry ⟨j, hj⟩ f 1)
  generalize map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (variable_entry (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = v
    at boolean_component_weight hrel ⊢
  generalize map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (variable_entry (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = e
    at he hrel ⊢
  set D : ℝ := k + U + 2
  have h_finite_union_decomp : Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D := weight_submodule_polynomial_decomposition.ball_monotone_membership (fun _ => le_rfl)
    (by simp only [D]; linarith) hY
  have h_weight_mem : v * e ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D := weight_submodule_polynomial_decomposition.ball_monotone_membership (fun _ => le_rfl)
    (by simp only [D]; linarith [(U.cast_nonneg : (0 : ℝ) ≤ U)])
    (mul_mem_valuation_set_graded_ideal_witt_constructions_2 boolean_component_weight he)
  have hQ : ∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (G * D) := by
    refine Submodule.sum_mem _ fun i hi => weight_submodule_polynomial_decomposition.ball_monotone_membership (fun _ => le_rfl) ?_
      (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_finite_union_decomp i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_weight_mem _))
    have hi' : i + (G - 1 - i) ≤ G := by have := Finset.mem_range.1 hi; omega
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (by positivity)
  have heq : Y ^ G * H = v ^ G * (e ^ G * H) +
      (Y - v * e) * ((∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i)) * H) := by
    linear_combination (-H) * geom_sum₂_mul Y (v * e) G
  have hcs : ((teichmuller_scaling_factor n k - G * U : ℕ) : ℝ) = teichmuller_scaling_factor n k - (G : ℝ) * U := by
    rw [Nat.cast_sub hGU, Nat.cast_mul]
  have scaling_bound : (G : ℝ) * k + 2 * G + n * k ≤ teichmuller_scaling_factor n k := by exact_mod_cast degree_bound_ineq
  rw [hcs] at hH
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) ?_)
  · refine weight_submodule_polynomial_decomposition.ball_monotone_membership (fun _ => le_rfl) ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 he _) hH)
    nlinarith [(G.cast_nonneg : (0 : ℝ) ≤ G), (U.cast_nonneg : (0 : ℝ) ≤ U)]
  · refine weight_submodule_polynomial_decomposition.ball_monotone_membership (fun _ => le_rfl) ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hH)
    simp only [D]
    linarith

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations

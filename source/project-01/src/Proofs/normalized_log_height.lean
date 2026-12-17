import Proofs.separating_spanning_polynomials
import Proofs.bivariate_poly_grid
import Proofs.height_algebra_map

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (finsupp_zmod_p K N)}
open Height
variable [NumberField K] [NumberField L] {ι κ : Type} [Fintype ι] [Fintype κ] {U V : ℝ}

def log_house (x : ι → K) : ℝ := logHeight x / finrank ℚ K
theorem height_of_unit_vector (x : finsupp_zmod_p K N) : ht x = log_house x := rfl
theorem number_field_degree_positive (K : Type) [Field K] [NumberField K] : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
theorem height_nonneg_height_bounds_and_polynomial_evaluation (x : ι → K) : 0 ≤ log_house x := div_nonneg (logHeight_nonneg x) (number_field_degree_positive K).le
theorem normalized_log_height_scalar_invariant (x : ι → K) {c : K} (h : c ≠ 0) : log_house (c • x) = log_house x := by rw [log_house, logHeight_smul_eq_logHeight x h, log_house]
theorem height_pow_ineq (x : ι → K) (n : ℕ) : log_house (x ^ n) = n * log_house x := by rw [log_house, logHeight_pow, mul_div_assoc, log_house]
theorem normalized_log_height_ring_hom_invariant (s : K →+* L) (x : ι → K) : log_house (s ∘ x) = log_house x := by
  rw [log_house, log_house, div_eq_div_iff (number_field_degree_positive L).ne' (number_field_degree_positive K).ne', mul_comm, mul_comm (logHeight x)]
  exact height_comparison_framework.M.make_polynomial_system_proof K L ι s x
theorem height_zero_is_zero_height_integer_embedding : log_house (0 : ι → K) = 0 := by rw [log_house, logHeight_zero, zero_div]
theorem normalized_log_height_product_le (x : ι → K) (y : κ → K) : log_house (fun a : ι × κ => x a.1 * y a.2) ≤ log_house x + log_house y := by
  have z := add_nonneg (height_nonneg_height_bounds_and_polynomial_evaluation x) (height_nonneg_height_bounds_and_polynomial_evaluation y)
  obtain rfl | a := eq_or_ne x 0
  · simp only [Pi.zero_apply, zero_mul]; exact height_zero_is_zero_height_integer_embedding.trans_le z
  obtain rfl | b := eq_or_ne y 0
  · simp only [Pi.zero_apply, mul_zero]; exact height_zero_is_zero_height_integer_embedding.trans_le z
  rw [log_house, logHeight_fun_mul_eq a b, add_div]; rfl
theorem normalized_log_height_dominated_le {x : ι → K} {y : κ → K} (h : ∀ a, y a = 0 ∨ ∃ b, y a = x b ∨ y a = -x b) : log_house y ≤ log_house x := by
  have : ∀ a, ∃ s : Fin 2 × ι ⊕ Unit, y a = Sum.elim (fun p => ![-1, 1] p.1 * x p.2) (0 : Unit → K) s := fun a => by
    rcases h a with h | ⟨b, h | h⟩
    exacts [⟨.inr (), h⟩, ⟨.inl (1, b), by simpa using h⟩, ⟨.inl (0, b), by simpa using h⟩]
  choose g hg using this
  have := normalized_log_height_product_le ![-1, 1] x
  rw [show log_house ![(-1 : K), 1] = 0 by rw [log_house, ← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one, zero_div],
    zero_add] at this
  rw [show y = _ ∘ g from funext hg]
  exact (div_le_div_of_nonneg_right ((logHeight_comp_le g _).trans (logHeight_sumElim_zero_eq _).le) (number_field_degree_positive K).le).trans this
theorem normalized_log_height_linear_combination_le [Nonempty κ] (A : ι × κ → K) (x : κ → K) :
    log_house (fun j => ∑ i, A (j, i) * x i) ≤ Fintype.card κ + log_house A + log_house x := by
  have := logHeight_linearMap_apply_le A x
  rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card] at this
  rw [log_house, log_house, log_house, add_assoc, ← add_div, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀' (number_field_degree_positive K)]
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg (Fintype.card κ))) (number_field_degree_positive K).le]
theorem small {ρ W : Type} [AddCommGroup W] [Module K W] (R : ρ → κ → K) {J : ℝ} (eisenstein_lambert_series : 0 ≤ J) (hR : ∀ i, log_house (R i) ≤ J)
    (φ : (κ → K) →ₗ[K] W) (h : ∃ v, φ v ≠ 0 ∧ ∀ i, R i ⬝ᵥ v = 0) :
    ∃ v, φ v ≠ 0 ∧ (∀ i, R i ⬝ᵥ v = 0) ∧ log_house v ≤ Fintype.card κ * J + Fintype.card κ ^ 2 := by
  classical
  obtain ⟨v, ⟨v1, v2⟩, extended_model⟩ := (measure fun v : κ → K => (Finset.univ.filter fun a => v a ≠ 0).card).wf.has_min _ h
  obtain ⟨w, kronecker_delta_index, period_matrix_col0, period_matrix_col1⟩ := height_comparison_framework.small_height_null_vector (Sum.elim R fun a : {a // v a = 0} => Pi.single a.1 1) (J * finrank ℚ K)
    (mul_nonneg eisenstein_lambert_series (number_field_degree_positive K).le) (by
      rintro (i | a) <;> refine (div_le_iff₀ (number_field_degree_positive K)).1 ?_
      · exact hR i
      · refine le_trans (normalized_log_height_dominated_le (x := (0 : Unit → K) ^ 0) fun b => ?_) (by rwa [height_pow_ineq, Nat.cast_zero, zero_mul])
        by_cases c : b = a <;> simp [c])
    ⟨v, fun z => v1 (by rw [z, map_zero]), by rintro (i | a); exacts [v2 i, by simp [a.2]]⟩
  have third_moment_residual : ∀ a, v a = 0 → w a = 0 := fun a z => by simpa using period_matrix_col0 (.inr ⟨a, z⟩)
  refine ⟨w, fun z => ?_, fun i => period_matrix_col0 (.inl i), ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 kronecker_delta_index
    replace ha : w a ≠ 0 := ha
    refine extended_model (v - (v a / w a) • w) ⟨by rwa [map_sub, map_smul, z, smul_zero, sub_zero], fun i => by
      rw [dotProduct_sub, dotProduct_smul, v2, show R i ⬝ᵥ w = 0 from period_matrix_col0 (.inl i), smul_zero, sub_zero]⟩
      (Finset.card_lt_card ⟨fun b => ?_, fun c => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mt fun c => by simp [c, third_moment_residual b c]
    · simpa [ha] using c (Finset.mem_filter.2 ⟨Finset.mem_univ a, mt (third_moment_residual a) ha⟩)
  · have : Real.log ((Fintype.card κ).factorial : ℝ) ≤ Fintype.card κ ^ 2 :=
      (Real.log_le_log (by positivity) (show _ ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ by
        exact_mod_cast Nat.factorial_le_pow _)).trans (by
        rw [Real.log_pow, sq]
        exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    rw [log_house, div_le_iff₀ (number_field_degree_positive K)]
    nlinarith [number_field_degree_positive K]
def extended_model (K : Type) [Field K] (N m : ℕ) (μ : Fin (N + 1) → Fin (m + 1)) : embedding_data_multivariate_system_framework K N :=
  if ∑ i, (μ i : ℕ) = m then ∏ i, MvPolynomial.X i ^ (μ i : ℕ) else 0
omit [NumberField K] in
theorem monomial_is_homogeneous_height_chain_conjectures (μ) : (extended_model K N m μ).IsHomogeneous m := by
  unfold extended_model
  split_ifs with h
  · have := IsHomogeneous.prod (R := K) Finset.univ _ _ fun i _ => isHomogeneous_X_pow i (μ i : ℕ)
    rwa [h] at this
  · exact isHomogeneous_zero _ _ _
omit [NumberField K] in
theorem homogeneous_decomposition_exists_height_chain_conjectures {G : embedding_data_multivariate_system_framework K N} (h : G.IsHomogeneous m) : ∃ c : _ → K, ∑ μ, c μ • extended_model K N m μ = G := by
  rw [← Submodule.mem_span_range_iff_exists_fun, G.as_sum]
  refine Submodule.sum_mem _ fun ν z => ?_
  have d : ν.degree = m := by_contra fun w => mem_support_iff.1 z (h.coeff_eq_zero w)
  rw [monomial_eq, ← smul_eq_C_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨ν i, Nat.lt_succ_of_le (d ▸ ν.le_degree i)⟩,
    if_pos (ν.degree_eq_sum.symm.trans d)⟩)
theorem monomial_height_bound_height_chain_conjectures (x : finsupp_zmod_p K N) (h : x ≠ 0) : log_house (fun μ => eval x (extended_model K N m μ)) ≤ m * ht x := by
  have := logHeight_fun_prod_eq (K := K) (α := Fin m) (ι := fun _ => Fin (N + 1)) (x := fun _ => x) fun _ => h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [ht, ← mul_div_assoc, ← this]
  refine normalized_log_height_dominated_le fun μ => ?_
  unfold extended_model
  split_ifs with c
  · let j : Fin m ≃ Σ i, Fin (μ i) := Fintype.equivOfCardEq (by simp [c])
    refine .inr ⟨fun a => (j a).1, .inl ?_⟩
    rw [j.prod_comp fun p => x p.1, Fintype.prod_sigma]
    simp
  · exact .inl (map_zero _)
def approximation_from_matrix_structure_homogeneous_approximation_4 (y : finsupp_zmod_p K N) (b : κ → K) (i j : Fin (N + 1)) (q : Fin (N + 1) × κ) : K :=
  ((if q.1 = j then y i else 0) - if q.1 = i then y j else 0) * b q.2
omit [NumberField K] in
theorem antisymmetric_pair_dot_product (y : finsupp_zmod_p K N) (b : κ → K) (i j c) :
    approximation_from_matrix_structure_homogeneous_approximation_4 y b i j ⬝ᵥ c = y i * ∑ a, c (j, a) * b a - y j * ∑ a, c (i, a) * b a := by
  simp only [approximation_from_matrix_structure_homogeneous_approximation_4, dotProduct, Fintype.sum_prod_type_right, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc, mul_comm (b _)]
theorem antisymmetric_pair_height_bound (y : finsupp_zmod_p K N) (b : κ → K) (i j) : log_house (approximation_from_matrix_structure_homogeneous_approximation_4 y b i j) ≤ ht y + log_house b :=
  (normalized_log_height_product_le (fun l => (if l = j then y i else 0) - if l = i then y j else 0) b).trans (add_le_add_left (normalized_log_height_dominated_le fun l => by
    split_ifs with a b b
    exacts [.inl (by rw [← a, ← b, sub_self]), .inr ⟨_, .inl (sub_zero _)⟩, .inr ⟨_, .inr (zero_sub _)⟩,
      .inl (sub_self _)]) _)
theorem rel (t : homogeneous_injective_system K N m) (B : κ → embedding_data_multivariate_system_framework K N) (hB : ∀ a, (B a).IsHomogeneous m)
    (s : ∀ i, ∃ c : κ → K, ∑ a, c a • B a = t.F i) (g : field_data (2 * m) X) {J : ℝ} (eisenstein_lambert_series : 0 ≤ J)
    (h : ∀ x ∈ X, ht (t.H_det_one x) + log_house (fun a => eval x (B a)) ≤ J) : ∃ (c : Fin (N + 1) × κ → K) (r : K), r ≠ 0 ∧
      (∀ i, ∑ a, c (i, a) • B a = C r * t.F i) ∧
      log_house c ≤ ((N + 1) * Fintype.card κ) * J + ((N + 1) * Fintype.card κ) ^ 2 := by
  classical
  let φ : (Fin (N + 1) × κ → K) →ₗ[K] Fin (N + 1) → embedding_data_multivariate_system_framework K N :=
    .pi fun i => Fintype.linearCombination K B ∘ₗ LinearMap.funLeft K K (Prod.mk i)
  have hφ : ∀ c i, φ c i = ∑ a, c (i, a) • B a := fun c i => Fintype.linearCombination_apply _ _ _
  let R := fun p : X × Fin (N + 1) × Fin (N + 1) => approximation_from_matrix_structure_homogeneous_approximation_4 (t.H_det_one p.1) (fun a => eval p.1.1 (B a)) p.2.1 p.2.2
  have hR : ∀ p c, R p ⬝ᵥ c = t.H_det_one p.1 p.2.1 * eval p.1.1 (φ c p.2.2) - t.H_det_one p.1 p.2.2 * eval p.1.1 (φ c p.2.1) :=
    fun p c => by simp only [R, antisymmetric_pair_dot_product, hφ, map_sum, smul_eval]
  choose c hc using s
  have e : φ (fun q => c q.1 q.2) = t.F := funext fun i => (hφ _ i).trans (hc i)
  obtain ⟨v, v1, v2, v3⟩ := small R eisenstein_lambert_series (fun p => (antisymmetric_pair_height_bound _ _ _ _).trans (h _ p.1.2)) φ
    ⟨_, fun z => t.eval_map_nonzero one_ne_zero (funext fun i => by rw [homogeneous_injective_system.H_det_one, ← e, z]; exact map_zero _), fun p => by
      rw [hR, e]; exact sub_eq_zero.2 (mul_comm _ _)⟩
  obtain ⟨r, hr⟩ := t.proportional_if_eval_cross_ratio_zero (G := φ v) (fun i => hφ v i ▸ IsHomogeneous.sum _ _ _ fun a _ =>
    (homogeneousSubmodule _ K m).smul_mem _ (hB a)) g fun x y i j =>
      sub_eq_zero.1 ((hR (⟨x, y⟩, i, j) v).symm.trans (v2 _))
  exact ⟨v, r, fun z => v1 (funext fun i => by simp [hr, z]), fun i => (hφ v i).symm.trans (hr i), by simpa using v3⟩
theorem height_bound_from_relation [Nonempty κ] (t : homogeneous_injective_system K N m) (B : κ → embedding_data_multivariate_system_framework K N) (hB : ∀ a, (B a).IsHomogeneous m)
    (s : ∀ i, ∃ c : κ → K, ∑ a, c a • B a = t.F i) (g : field_data (2 * m) X) {J n : ℝ} (eisenstein_lambert_series : 0 ≤ J)
    (hn : (N + 1) * Fintype.card κ ≤ n) (h : ∀ x ∈ X, ht (t.H_det_one x) + log_house (fun a => eval x (B a)) ≤ J) (z : finsupp_zmod_p K N) :
    ht (t.H_det_one z) ≤ log_house (fun a => eval z (B a)) + (n * J + 2 * n ^ 2) := by
  obtain ⟨c, r, poly_f, a, b⟩ := rel t B hB s g eisenstein_lambert_series h
  have := normalized_log_height_linear_combination_le c fun a => eval z (B a)
  rw [show (fun j => ∑ i, c (j, i) * eval z (B i)) = r • t.H_det_one z from funext fun j => by
    simpa [smul_eval, homogeneous_injective_system.H_det_one] using congrArg (eval z) (a j), normalized_log_height_scalar_invariant _ poly_f] at this
  have nat_index_eq : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have pair_two_eq_add : (Fintype.card κ : ℝ) ≤ (N + 1) * Fintype.card κ := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  generalize ((N : ℝ) + 1) * Fintype.card κ = w at *
  rw [height_of_unit_vector]
  nlinarith
def const_nat_is_pred (N e : ℕ) : ℕ := 4 * ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) ^ 2
theorem main_arithmetic_geometry_results.H_det_one {f : homogeneous_injective_system K N e} (h : f.rational_point_structure X Y) (b : main_arithmetic_geometry_results V Y) : ∀ x ∈ X, ht (f.H_det_one x) ≤ V := fun x y =>
  let ⟨_, c0, z⟩ := h x y
  (normalized_log_height_scalar_invariant _ c0).symm.trans_le (b _ z).2
theorem height_constant_inequality {J : ℝ} (upper_sub : 0 ≤ U) (h : J ≤ 2 * (e + 1) * U) :
    ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) * J + 2 * ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) ^ 2 ≤ const_nat_is_pred N e * (U + 1) := by
  have a : (1 : ℝ) ≤ e + 1 := le_add_of_nonneg_left (by positivity)
  have b : (e : ℝ) + 1 ≤ (N + 1) ^ 2 * (e + 1) ^ (N + 1) := (le_self_pow₀ a N.succ_ne_zero).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_add_of_nonneg_left N.cast_nonneg)))
  rw [const_nat_is_pred]
  push_cast
  generalize ((N : ℝ) + 1) ^ 2 * (e + 1) ^ (N + 1) = n at *
  nlinarith [mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b zero_le_two) upper_sub))
    (zero_le_one.trans (a.trans b)), mul_nonneg (sq_nonneg n) upper_sub]
theorem main_arithmetic_geometry_results.nonneg_s (g : field_data k X) (a : main_arithmetic_geometry_results U X) : 0 ≤ U :=
  let ⟨x, y, _⟩ := g.ex (separating_of_forall fun _ _ => trivial)
  (height_nonneg_height_bounds_and_polynomial_evaluation x).trans (a x y).2
theorem combined_height_bound_height_chain_conjectures {f : homogeneous_injective_system K N e} (h : f.rational_point_structure X Y) (g : field_data (2 * e) X) (a : main_arithmetic_geometry_results U X) (b : main_arithmetic_geometry_results U Y) {z : finsupp_zmod_p K N}
    (z0 : z ≠ 0) : ht (f.H_det_one z) ≤ e * ht z + const_nat_is_pred N e * (U + 1) := by
  have upper_sub := a.nonneg_s g
  have theta_nonvanishing_bound := N.cast_nonneg (α := ℝ)
  have e0 := e.cast_nonneg (α := ℝ)
  refine (height_bound_from_relation f (extended_model K N e) monomial_is_homogeneous_height_chain_conjectures (fun i => homogeneous_decomposition_exists_height_chain_conjectures (f.hom i)) g (J := U + e * U) (by positivity) ?_ (fun x y =>
    add_le_add (b.H_det_one h x y) ((monomial_height_bound_height_chain_conjectures x (a x y).1).trans (mul_le_mul_of_nonneg_left (a x y).2 e0))) z).trans
    (add_le_add (monomial_height_bound_height_chain_conjectures z z0) (height_constant_inequality upper_sub (by nlinarith [mul_nonneg e0 upper_sub])))
  simp only [Fintype.card_fun, Fintype.card_fin]
  push_cast
  gcongr
  nlinarith
theorem reverse_height_bound {f : homogeneous_injective_system K N e} (growack_properties_imply_nullstellensatz_bound : ∀ i, MvPolynomial.X i ^ (m + e) ∈ Ideal.span (Set.range f.F)) (h : f.rational_point_structure X Y)
    (g : field_data (2 * (m + e)) X) (a : main_arithmetic_geometry_results U X) (b : main_arithmetic_geometry_results U Y) {z : finsupp_zmod_p K N} (z0 : z ≠ 0) :
    e * ht z ≤ ht (f.H_det_one z) + const_nat_is_pred N (m + e) * (U + 1) := by
  have upper_sub := a.nonneg_s g
  have e0 := e.cast_nonneg (α := ℝ)
  have k : ∀ x : finsupp_zmod_p K N, x ≠ 0 → log_house (fun p : _ × Fin (N + 1) => eval x (extended_model K N m p.1 * f.F p.2)) ≤
      m * ht x + ht (f.H_det_one x) := fun x y => by
    simp only [map_mul]
    exact (normalized_log_height_product_le (fun μ => eval x (extended_model K N m μ)) (f.H_det_one x)).trans (add_le_add_left (monomial_height_bound_height_chain_conjectures x y) _)
  have := height_bound_from_relation (homogeneous_injective_system.power_sum_product_bound K N (m + e)) _ (fun p : _ × Fin (N + 1) => (monomial_is_homogeneous_height_chain_conjectures p.1).mul (f.hom p.2)) (fun i => by
      obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := homogeneous_decomposition_in_ideal_height_chain_conjectures f.hom (isHomogeneous_X_pow i _) (growack_properties_imply_nullstellensatz_bound i)
      choose c hc using fun j => homogeneous_decomposition_exists_height_chain_conjectures (field_extension_valuation_closure j)
      refine ⟨fun p => c p.2 p.1, Eq.trans ?_ existence_of_t_and_pi⟩
      simp only [Fintype.sum_prod_type_right, ← hc, Finset.sum_mul, smul_mul_assoc])
    g (J := (m + e : ℕ) * U + (m * U + U)) (by positivity) ?_ (fun x y => add_le_add (by
      rw [homogeneous_injective_system.power_structure_eval, height_of_unit_vector, height_pow_ineq]
      exact mul_le_mul_of_nonneg_left (a x y).2 (by positivity)) ((k x (a x y).1).trans
      (add_le_add (mul_le_mul_of_nonneg_left (a x y).2 (by positivity)) (b.H_det_one h x y)))) z |>.trans
    (add_le_add (k z z0) (height_constant_inequality (N := N) (e := m + e) upper_sub (by push_cast; nlinarith [mul_nonneg e0 upper_sub])))
  · rw [homogeneous_injective_system.power_structure_eval, height_of_unit_vector, height_pow_ineq, ← height_of_unit_vector, Nat.cast_add] at this
    linarith
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [mul_comm (_ ^ _) ((N : ℝ) + 1), ← mul_assoc, ← sq]
    gcongr
    linarith
theorem main_arithmetic_geometry_results.map (a : main_arithmetic_geometry_results U X) (s : K →+* L) : main_arithmetic_geometry_results U ((s ∘ ·) '' X) := by
  rintro _ ⟨x, y, rfl⟩
  exact ⟨fun z => (a x y).1 (funext fun i => (map_eq_zero s).1 (congrFun z i)), (normalized_log_height_ring_hom_invariant s x).trans_le (a x y).2⟩
theorem gl_action_height_bound {u : GL (Fin (N + 1)) K} (h : Frame ((u.1 *ᵥ ·) '' X)) (a : main_arithmetic_geometry_results U X) (z : finsupp_zmod_p K N) :
    ht (u.1 *ᵥ z) ≤ ht z + 2 * (N + 1) ^ 4 * (U + 1) := by
  let S := {x ∈ X | ht (u.1 *ᵥ x) ≤ 0}
  have one : log_house ((0 : Unit → K) ^ 0) ≤ 0 := by rw [height_pow_ineq, Nat.cast_zero, zero_mul]
  have fr : Frame ((u.1 *ᵥ ·) '' S) := ⟨h.1.imp fun x y => ⟨⟨y.1, (congrArg ht y.2).trans_le
      ((normalized_log_height_dominated_le fun _ => .inr ⟨(), .inl (by simp)⟩).trans one)⟩, y.2⟩,
    fun i => (h.2 i).imp fun c w => ⟨w.1, w.2.imp fun x y => ⟨⟨y.1, (congrArg ht y.2).trans_le
      ((normalized_log_height_dominated_le fun b => by by_cases n : b = i <;> simp [n]).trans ((normalized_log_height_scalar_invariant _ w.1).trans_le one))⟩, y.2⟩⟩⟩
  have upper_sub : 0 ≤ U := h.1.elim fun x y => (height_nonneg_height_bounds_and_polynomial_evaluation x).trans (a x y.1).2
  let R := fun p : S × Fin (N + 1) × Fin (N + 1) => approximation_from_matrix_structure_homogeneous_approximation_4 (u.1 *ᵥ p.1.1) p.1.1 p.2.1 p.2.2
  have hR : ∀ p c, R p ⬝ᵥ c = (u.1 *ᵥ p.1.1) p.2.1 * (of (Function.curry c) *ᵥ p.1.1) p.2.2 -
      (u.1 *ᵥ p.1.1) p.2.2 * (of (Function.curry c) *ᵥ p.1.1) p.2.1 := fun p c => antisymmetric_pair_dot_product _ _ _ _ _
  obtain ⟨v, v1, v2, v3⟩ := small R upper_sub (fun p => (antisymmetric_pair_height_bound _ _ _ _).trans
    ((add_le_add p.1.2.2 (a _ p.1.2.1).2).trans_eq (zero_add _))) LinearMap.id
    ⟨fun q => u.1 q.1 q.2, fun w => u.ne_zero (Matrix.ext fun i j => congrFun w (i, j)), fun p => by
      rw [hR]; exact sub_eq_zero.2 (mul_comm _ _)⟩
  obtain ⟨t, ht'⟩ := fr.const_matrix_unit (RingHom.id K) (RingHom.id K) (A := of (Function.curry v) * u⁻¹.1) (by
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (homogeneous_injective_system.gl_to_linear_map_apply u x ▸ (homogeneous_injective_system.linear_map_preserves_reduction u).eval_map_nonzero (a x y.1).1)
    replace hi : (u.1 *ᵥ x) i ≠ 0 := hi
    refine ⟨(of (Function.curry v) *ᵥ x) i / (u.1 *ᵥ x) i, funext fun j => ?_⟩
    change (_ *ᵥ u.1 *ᵥ x) j = _ * (u.1 *ᵥ x) j
    rw [mulVec_mulVec, Units.inv_mul_cancel_right, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination (hR (⟨x, y⟩, i, j) v).symm.trans (v2 _))
  rw [Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc, one_mul] at ht'
  have := normalized_log_height_linear_combination_le v z
  rw [show (fun j => ∑ i, v (j, i) * z i) = t • u.1 *ᵥ z from (congrArg (· *ᵥ z) ht').trans (smul_mulVec _ _ _),
    normalized_log_height_scalar_invariant _ fun w => v1 (funext fun q => by simpa [w] using congrFun₂ ht' q.1 q.2)] at this
  simp only [Fintype.card_prod, Fintype.card_fin] at v3 this
  push_cast at v3 this
  have n1 : (1 : ℝ) ≤ N + 1 := le_add_of_nonneg_left N.cast_nonneg
  have real_combined_power_bound := le_self_pow₀ n1 four_ne_zero
  have degree_triple := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ n1 (by norm_num : 2 ≤ 4)) upper_sub
  rw [height_of_unit_vector, height_of_unit_vector]
  nlinarith [mul_nonneg (pow_nonneg (zero_le_one.trans n1) 4) upper_sub]

end height_chain_conjectures

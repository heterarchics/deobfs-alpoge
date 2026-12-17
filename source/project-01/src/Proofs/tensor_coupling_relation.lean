module

public import Proofs.entropy_valuation_growth
import Auxiliary.cut_rank_doubling

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant.main_implication_framework

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def auxiliary_structure_for_height_bound (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  approximation_data_structure_inner_product_convergence S (kronecker_2 (constant_on_finset_indicator (A := Fin J) univ) T)

omit [∀ v, Fintype (X v)] in
theorem equiv_of_same_cardinality_instance {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (h : Fintype.card A = J) :
    approximation_data_structure_inner_product_convergence (constant_on_finset_indicator (A := A) (univ : Finset V)) (constant_on_finset_indicator (A := Fin J) univ) :=
  approximation_data_structure_inner_product_convergence.sub' (fun _ => Fintype.equivFinOfCardEq h) fun x => by simp [constant_on_finset_indicator]

theorem auxiliary_structure_for_height_bound.tensor_coupling_of_equiv {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : approximation_data_structure_inner_product_convergence S (kronecker_2 (constant_on_finset_indicator (A := A) univ) T)) : auxiliary_structure_for_height_bound J S T :=
  h.trans ((equiv_of_same_cardinality_instance hA).kronecker_2 (approximation_data_structure_inner_product_convergence.Le_refl T))

theorem auxiliary_structure_for_height_bound.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h' : approximation_data_structure_inner_product_convergence S' S)
    (h : auxiliary_structure_for_height_bound J S T) : auxiliary_structure_for_height_bound J S' T := h'.trans h

theorem auxiliary_structure_for_height_bound.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : auxiliary_structure_for_height_bound J S T)
    (h' : approximation_data_structure_inner_product_convergence T T') : auxiliary_structure_for_height_bound J S T' := h.trans ((approximation_data_structure_inner_product_convergence.Le_refl _).kronecker_2 h')

protected theorem auxiliary_structure_for_height_bound.kronecker_2 {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : auxiliary_structure_for_height_bound J S T) (h' : auxiliary_structure_for_height_bound J' S' T') : auxiliary_structure_for_height_bound (J * J') (kronecker_2 S S') (kronecker_2 T T') := by
  refine auxiliary_structure_for_height_bound.tensor_coupling_of_equiv (A := Fin J × Fin J') (by simp) ((approximation_data_structure_inner_product_convergence.kronecker_2 h h').trans ?_)
  refine approximation_data_structure_inner_product_convergence.trans (T := kronecker_2 (kronecker_2 (constant_on_finset_indicator (A := Fin J) univ) (constant_on_finset_indicator (A := Fin J') univ)) (kronecker_2 T T')) ?_
    ((product_type_eq univ).1.project_x.kronecker_2 (approximation_data_structure_inner_product_convergence.Le_refl _))
  exact approximation_data_structure_inner_product_convergence.sub' (fun _ z => ((z.1.1, z.2.1), z.1.2, z.2.2)) fun x => by simp only [kronecker_2]; ring

protected theorem auxiliary_structure_for_height_bound.power_sum_product_bound {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : auxiliary_structure_for_height_bound J S T) (n : ℕ) :
    auxiliary_structure_for_height_bound (J ^ n) (power_sum_product_bound n S) (power_sum_product_bound n T) :=
  auxiliary_structure_for_height_bound.tensor_coupling_of_equiv (A := Fin n → Fin J) (by simp) <| (approximation_data_structure_inner_product_convergence.power_sum_product_bound h n).trans <| (shift_mul_compat _ _ n).1.project_x.trans <|
    (fin_arrow_eq univ n).1.project_x.kronecker_2 (approximation_data_structure_inner_product_convergence.Le_refl _)

theorem auxiliary_structure_for_height_bound.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    auxiliary_structure_for_height_bound (Fintype.card (∀ v, X v)) S T := by
  classical
  refine auxiliary_structure_for_height_bound.tensor_coupling_of_equiv (A := ∀ v, X v) rfl ((approximation_data_structure_inner_product_convergence.mem_and_inv_mem_implies_reduction_nonzero S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have one : approximation_data_structure_inner_product_convergence (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := approximation_data_structure_inner_product_convergence.product_equiv_nonzero (fun _ _ => 1) hT
  refine approximation_data_structure_inner_product_convergence.trans (T := kronecker_2 (constant_on_finset_indicator (A := ∀ v, X v) univ) fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) ?_
    ((approximation_data_structure_inner_product_convergence.Le_refl _).kronecker_2 one)
  exact approximation_data_structure_inner_product_convergence.sub' (fun _ a => (a, ())) fun x => by simp [kronecker_2]

theorem push_equiv_self (S : (∀ v, X v) → ℚ) : approximation_data_structure_inner_product_convergence S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  · exact approximation_data_structure_inner_product_convergence.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem push_id_equiv_self (S : (∀ v, X v) → ℚ) : approximation_data_structure_inner_product_convergence (push id S) S := approximation_data_structure_inner_product_convergence.sub' (fun v z => z v) fun _ => rfl

theorem monotone_functional_inequality [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_2 V, F.val (approx_of_leq_R S id) ≤ F.val (approx_of_leq_R T id)) {φ : cone_color_count.indexed_function ℚ V → ℝ} (hφ : cone_color_count.multiplicative_submultiplicative φ) :
    φ (cone_color_count.matrix_power (push id S)) ≤ φ (cone_color_count.matrix_power (push id T)) := by
  obtain ⟨F, hF⟩ := valuation_class_entropy_decomposition_determinant_2.log_from_psd hφ
  have nonvanishing_log_representation := h F
  rw [hF, hF] at nonvanishing_log_representation
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_nonzero h0 (id : V → V))
  have hT := hφ.lam_ge_1 _ t ht
  rcases (hφ.nonneg_s (cone_color_count.matrix_power (push id S))).eq_or_lt with hS | hS
  · linarith
  · exact (Real.log_le_log_iff hS (by linarith)).1 nonvanishing_log_representation

theorem existence_bounded_coupling [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_2 V, F.val (approx_of_leq_R S id) ≤ F.val (approx_of_leq_R T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ auxiliary_structure_for_height_bound J (power_sum_product_bound (m * k) S) (power_sum_product_bound (m * k) T) := by
  inhabit V
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (tensor_power_nonzero_in_good_family (push_nonzero h0 (id : V → V)) k)
  obtain ⟨m, J, hm, left_kernel_of_one_minus_eps, R, hR, hsum⟩ := cone_color_count.global_map (cone_color_count.power_sum_product_bound k (push id S)) (cone_color_count.power_sum_product_bound k (push id T)) ht
    fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.nonneg_s _) (monotone_functional_inequality h0 h hφ) k
  refine ⟨m, J, hm, left_kernel_of_one_minus_eps, ?_⟩
  have val_compatibility : auxiliary_structure_for_height_bound J (power_sum_product_bound m (power_sum_product_bound k (push id S))) (power_sum_product_bound m (power_sum_product_bound k (push id T))) := by
    have := approximation_data_structure_inner_product_convergence.G_sum (S := R) (T := power_sum_product_bound m (power_sum_product_bound k (push id T))) hR
    rw [← hsum] at this
    exact this
  exact (val_compatibility.left ((submodule_power_mul S m k).1.project_x.trans (((push_equiv_self S).power_sum_product_bound k).power_sum_product_bound m))).right
    ((((push_id_equiv_self T).power_sum_product_bound k).power_sum_product_bound m).trans (submodule_power_mul T m k).2.project_x)

theorem auxiliary_structure_for_height_bound.fin_curry_equiv [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : auxiliary_structure_for_height_bound J (power_sum_product_bound N S) (power_sum_product_bound N T)) (l r : ℕ) :
    auxiliary_structure_for_height_bound (J ^ l * Fintype.card (∀ v, X v) ^ r) (power_sum_product_bound (l * N + r) S) (power_sum_product_bound (l * N + r) T) :=
  ((((h.power_sum_product_bound l).left (submodule_power_mul S l N).1.project_x).right (submodule_power_mul T l N).2.project_x).kronecker_2 ((auxiliary_structure_for_height_bound.card S h0).power_sum_product_bound r)).left
    (sum_le_exp_ge_two S _ r).1.project_x |>.right (sum_le_exp_ge_two T _ r).2.project_x

theorem pow_le_exp_mul {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (left_kernel_of_one_minus_eps : J ≤ 2 ^ m) (hn : l * (m * k) ≤ n) :
    ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by
    by_contra hη
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ ((2 : ℝ) ^ m) ^ l := by exact_mod_cast Nat.pow_le_pow_left left_kernel_of_one_minus_eps l
    _ ≤ (Real.exp 1 ^ m) ^ l := by gcongr
    _ = Real.exp (l * m) := by rw [← pow_mul, ← Real.exp_nat_mul, mul_one, Nat.cast_mul, mul_comm]
    _ ≤ Real.exp (η * n) := by
      refine Real.exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_left hn' hη))
      nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg m))]

theorem eventually_exists_small_J_bound [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_2 V, F.val (approx_of_leq_R S id) ≤ F.val (approx_of_leq_R T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ auxiliary_structure_for_height_bound J (power_sum_product_bound n S) (power_sum_product_bound n T) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (η / 2))
  rw [div_le_iff₀' (by positivity)] at hk
  have var_index_eq : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
  obtain ⟨m, J, m0, left_kernel_of_one_minus_eps, hcov⟩ := existence_bounded_coupling h0 h k
  set c := Fintype.card (∀ v, X v)
  have h_prod_bound : ∀ᶠ n : ℕ in atTop, ((c + 1 : ℝ) ^ (m * k)) ≤ Real.exp (η / 2 * n) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop _
  filter_upwards [h_prod_bound] with n hn
  have log_height_division_bound : n / (m * k) * (m * k) + n % (m * k) = n := Nat.div_add_mod' n (m * k)
  refine ⟨_, ?_, log_height_division_bound ▸ hcov.fin_curry_equiv h0 (n / (m * k)) (n % (m * k))⟩
  have h1 := pow_le_exp_mul (l := n / (m * k)) hk left_kernel_of_one_minus_eps (Nat.div_mul_le_self n (m * k))
  have h2 : ((c ^ (n % (m * k)) : ℕ) : ℝ) ≤ (c + 1 : ℝ) ^ (m * k) := by
    have := (Nat.pow_le_pow_left (Nat.le_succ c) (n % (m * k))).trans
      (Nat.pow_le_pow_right c.succ_pos (Nat.mod_lt n (Nat.mul_pos m0 var_index_eq)).le)
    exact_mod_cast this
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul h1 (h2.trans hn) (by positivity) (by positivity)

end entropy_decomposition_determinant.main_implication_framework

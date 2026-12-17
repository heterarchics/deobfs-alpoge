module

public import Proofs.entropy_valuation_growth
import Auxiliary.cut_rank_doubling

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant.main_implication_framework

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def measurable_fibration_structure (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  approximation_data_structure_inner_product_convergence S (add_params (constant_on_finset_indicator (A := Fin J) univ) T)

omit [∀ v, Fintype (X v)] in
theorem equiv_of_same_cardinality_instance {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (h : Fintype.card A = J) :
    approximation_data_structure_inner_product_convergence (constant_on_finset_indicator (A := A) (univ : Finset V)) (constant_on_finset_indicator (A := Fin J) univ) :=
  approximation_data_structure_inner_product_convergence.sub' (fun _ => Fintype.equivFinOfCardEq h) fun x => by simp [constant_on_finset_indicator]

theorem measurable_fibration_structure.tensor_coupling_of_equiv {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : approximation_data_structure_inner_product_convergence S (add_params (constant_on_finset_indicator (A := A) univ) T)) : measurable_fibration_structure J S T :=
  h.trans ((equiv_of_same_cardinality_instance hA).add_params (approximation_data_structure_inner_product_convergence.Le_refl T))

theorem measurable_fibration_structure.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h' : approximation_data_structure_inner_product_convergence S' S)
    (h : measurable_fibration_structure J S T) : measurable_fibration_structure J S' T := h'.trans h

theorem measurable_fibration_structure.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : measurable_fibration_structure J S T)
    (h' : approximation_data_structure_inner_product_convergence T T') : measurable_fibration_structure J S T' := h.trans ((approximation_data_structure_inner_product_convergence.Le_refl _).add_params h')

protected theorem measurable_fibration_structure.add_params {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : measurable_fibration_structure J S T) (h' : measurable_fibration_structure J' S' T') : measurable_fibration_structure (J * J') (add_params S S') (add_params T T') := by
  refine measurable_fibration_structure.tensor_coupling_of_equiv (A := Fin J × Fin J') (by simp) ((approximation_data_structure_inner_product_convergence.add_params h h').trans ?_)
  refine approximation_data_structure_inner_product_convergence.trans (T := add_params (add_params (constant_on_finset_indicator (A := Fin J) univ) (constant_on_finset_indicator (A := Fin J') univ)) (add_params T T')) ?_
    ((product_type_eq univ).1.project_2.add_params (approximation_data_structure_inner_product_convergence.Le_refl _))
  exact approximation_data_structure_inner_product_convergence.sub' (fun _ z => ((z.1.1, z.2.1), z.1.2, z.2.2)) fun x => by simp only [add_params]; ring

protected theorem measurable_fibration_structure.power_2 {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : measurable_fibration_structure J S T) (n : ℕ) :
    measurable_fibration_structure (J ^ n) (power_2 n S) (power_2 n T) :=
  measurable_fibration_structure.tensor_coupling_of_equiv (A := Fin n → Fin J) (by simp) <| (approximation_data_structure_inner_product_convergence.power_2 h n).trans <| (shift_mul_compat _ _ n).1.project_2.trans <|
    (fin_arrow_eq univ n).1.project_2.add_params (approximation_data_structure_inner_product_convergence.Le_refl _)

theorem measurable_fibration_structure.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    measurable_fibration_structure (Fintype.card (∀ v, X v)) S T := by
  classical
  refine measurable_fibration_structure.tensor_coupling_of_equiv (A := ∀ v, X v) rfl ((approximation_data_structure_inner_product_convergence.mem_and_inv_mem_implies_reduction_nonzero S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have one : approximation_data_structure_inner_product_convergence (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := approximation_data_structure_inner_product_convergence.product_equiv_nonzero (fun _ _ => 1) hT
  refine approximation_data_structure_inner_product_convergence.trans (T := add_params (constant_on_finset_indicator (A := ∀ v, X v) univ) fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) ?_
    ((approximation_data_structure_inner_product_convergence.Le_refl _).add_params one)
  exact approximation_data_structure_inner_product_convergence.sub' (fun _ a => (a, ())) fun x => by simp [add_params]

theorem push_equiv_self (S : (∀ v, X v) → ℚ) : approximation_data_structure_inner_product_convergence S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  · exact approximation_data_structure_inner_product_convergence.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem push_id_equiv_self (S : (∀ v, X v) → ℚ) : approximation_data_structure_inner_product_convergence (push id S) S := approximation_data_structure_inner_product_convergence.sub' (fun v z => z v) fun _ => rfl

theorem monotone_functional_inequality [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_2 V, F.val (mk_valuation_data_entropy_decomposition_determinant S id) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T id)) {φ : cone_color_count.indexed_function ℚ V → ℝ} (hφ : cone_color_count.multiplicative_submultiplicative φ) :
    φ (cone_color_count.mk_indexed_function (push id S)) ≤ φ (cone_color_count.mk_indexed_function (push id T)) := by
  obtain ⟨F, hF⟩ := valuation_class_entropy_decomposition_determinant_2.log_from_psd hφ
  have nonvanishing_log_representation := h F
  rw [hF, hF] at nonvanishing_log_representation
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_nonzero h0 (id : V → V))
  have hT := hφ.lam_ge_1 _ t ht
  rcases (hφ.nonneg_s (cone_color_count.mk_indexed_function (push id S))).eq_or_lt with hS | hS
  · linarith
  · exact (Real.log_le_log_iff hS (by linarith)).1 nonvanishing_log_representation

theorem existence_bounded_coupling [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_2 V, F.val (mk_valuation_data_entropy_decomposition_determinant S id) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ measurable_fibration_structure J (power_2 (m * k) S) (power_2 (m * k) T) := by
  inhabit V
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (tensor_power_nonzero_in_good_family (push_nonzero h0 (id : V → V)) k)
  obtain ⟨m, J, hm, left_kernel_of_one_minus_eps, R, hR, hsum⟩ := cone_color_count.global_map (cone_color_count.power_2 k (push id S)) (cone_color_count.power_2 k (push id T)) ht
    fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.nonneg_s _) (monotone_functional_inequality h0 h hφ) k
  refine ⟨m, J, hm, left_kernel_of_one_minus_eps, ?_⟩
  have block_to_move_alt : measurable_fibration_structure J (power_2 m (power_2 k (push id S))) (power_2 m (power_2 k (push id T))) := by
    have := approximation_data_structure_inner_product_convergence.growth_bound_finset_sum (S := R) (T := power_2 m (power_2 k (push id T))) hR
    rw [← hsum] at this
    exact this
  exact (block_to_move_alt.left ((power_multiplicative_equiv S m k).1.project_2.trans (((push_equiv_self S).power_2 k).power_2 m))).right
    ((((push_id_equiv_self T).power_2 k).power_2 m).trans (power_multiplicative_equiv T m k).2.project_2)

theorem measurable_fibration_structure.fin_curry_equiv [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : measurable_fibration_structure J (power_2 N S) (power_2 N T)) (l r : ℕ) :
    measurable_fibration_structure (J ^ l * Fintype.card (∀ v, X v) ^ r) (power_2 (l * N + r) S) (power_2 (l * N + r) T) :=
  ((((h.power_2 l).left (power_multiplicative_equiv S l N).1.project_2).right (power_multiplicative_equiv T l N).2.project_2).add_params ((measurable_fibration_structure.card S h0).power_2 r)).left
    (power_additive_equiv S _ r).1.project_2 |>.right (power_additive_equiv T _ r).2.project_2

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
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_2 V, F.val (mk_valuation_data_entropy_decomposition_determinant S id) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ measurable_fibration_structure J (power_2 n S) (power_2 n T) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (η / 2))
  rw [div_le_iff₀' (by positivity)] at hk
  have drop_first_var_aeval : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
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
      (Nat.pow_le_pow_right c.succ_pos (Nat.mod_lt n (Nat.mul_pos m0 drop_first_var_aeval)).le)
    exact_mod_cast this
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul h1 (h2.trans hn) (by positivity) (by positivity)

end entropy_decomposition_determinant.main_implication_framework

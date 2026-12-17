module
public import Proofs.outer_measure_probability
public import Proofs.empty_module_10
public import Proofs.agreement_on_index_sets

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace entropy_decomposition_determinant
set_option warn.classDefReducibility false

def pair_index_type_entropy_decomposition_determinant.eval_sum_x (n : pair_index_type_entropy_decomposition_determinant) (j : ℕ) : Nat_index_type := Nat.pair (Nat.pair n.1 n.2) j
def pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity (k : ℕ) (ω : coordinate_function_space Nat_index_type) (n : pair_index_type_entropy_decomposition_determinant) : ℕ :=
  ∑ j ∈ Finset.range k, (ω (n.eval_sum_x j) : ℕ) * 2 ^ (k - 1 - j)

namespace approximation_probability_convergence
def fin_function_to_fin_equiv_approximation_probability_convergence (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

theorem evaluation_formula_approximation_probability_convergence (k : ℕ) (ω : coordinate_function_space Nat_index_type) (n : pair_index_type_entropy_decomposition_determinant) :
    pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k ω n = fin_function_to_fin_equiv_approximation_probability_convergence k fun j => ω (n.eval_sum_x j) := by
  rw [pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity, Finset.sum_range fun j => (ω (n.eval_sum_x j) : ℕ) * 2 ^ (k - 1 - j), fin_function_to_fin_equiv_approximation_probability_convergence,
      Equiv.trans_apply,
    finFunctionFinEquiv_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  show _ = (ω (n.eval_sum_x (Fin.rev (Fin.rev j) : ℕ)) : ℕ) * 2 ^ (Fin.rev j : ℕ)
  rw [Fin.rev_rev, Fin.val_rev]
  congr 2
  omega

theorem mul_add_lt (k : ℕ) (ω : coordinate_function_space Nat_index_type) (n : pair_index_type_entropy_decomposition_determinant) : pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k ω n < 2 ^ k :=
  evaluation_formula_approximation_probability_convergence k ω n ▸ Fin.isLt _
end approximation_probability_convergence

theorem pair_index_type_entropy_decomposition_determinant.normalized_strict_bound (k : ℕ) (ω : coordinate_function_space Nat_index_type) (n : pair_index_type_entropy_decomposition_determinant) :
    class_with_size_at_least_two.size n * pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k ω n / 2 ^ k < class_with_size_at_least_two.size n := by
  have h2 := class_with_size_at_least_two.two_le n
  have hd := approximation_probability_convergence.mul_add_lt k ω n
  exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by nlinarith)

def pair_index_type_entropy_decomposition_determinant.approx (k : ℕ) (ω : coordinate_function_space Nat_index_type) : coordinate_function_space pair_index_type_entropy_decomposition_determinant := fun n => ⟨_, pair_index_type_entropy_decomposition_determinant.normalized_strict_bound k ω n⟩
def pair_index_type_entropy_decomposition_determinant.function_from_p (k : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) : Finset Nat_index_type := I.biUnion fun n =>
    (Finset.range k).image n.eval_sum_x
def path_x.pull (k : ℕ) (x : path_x pair_index_type_entropy_decomposition_determinant) : path_x Nat_index_type :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (pair_index_type_entropy_decomposition_determinant.approx k) (x t)

namespace approximation_probability_convergence
open holomorphic_function
variable {I I' : Finset pair_index_type_entropy_decomposition_determinant} {J : Finset Nat_index_type} {k k' : ℕ}

theorem child_index_injective {n n' : pair_index_type_entropy_decomposition_determinant} {j j' : ℕ} (h : n.eval_sum_x j = n'.eval_sum_x j') : n = n' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.1 h1
  exact ⟨Prod.ext h3 h4, h2⟩

theorem mem_approx_index_set_iff {b : Nat_index_type} : b ∈ pair_index_type_entropy_decomposition_determinant.function_from_p k I ↔ ∃ n ∈ I, ∃ j < k, n.eval_sum_x j = b := by
  simp only [pair_index_type_entropy_decomposition_determinant.function_from_p, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]

theorem approx_index_set_mono (hk : k ≤ k') (hI : I ⊆ I') : pair_index_type_entropy_decomposition_determinant.function_from_p k I ⊆ pair_index_type_entropy_decomposition_determinant.function_from_p k' I' := by
  intro b hb
  obtain ⟨n, hn, j, hj, rfl⟩ := mem_approx_index_set_iff.1 hb
  exact mem_approx_index_set_iff.2 ⟨n, hI hn, j, hj.trans_le hk, rfl⟩

theorem approx_index_set_covers_measure (left_kernel_of_one_minus_eps : pair_index_type_entropy_decomposition_determinant.function_from_p k I ⊆ J) : submodule_family_from_aux J ≤
    Setoid.comap (pair_index_type_entropy_decomposition_determinant.approx k) (submodule_family_from_aux I) := by
  intro ω ω' h
  rw [Setoid.comap_rel, nonzero_eval_subtype.agree_on_set_iff]
  intro n hn
  have hd : pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k ω n = pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k ω' n :=
    Finset.sum_congr rfl fun j hj => by
      rw [nonzero_eval_subtype.agree_on_set_iff.1 h _ (left_kernel_of_one_minus_eps (mem_approx_index_set_iff.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  exact Fin.ext (by simp only [pair_index_type_entropy_decomposition_determinant.approx, hd])

def approx_probability {N : Type} [class_with_size_at_least_two N] [DecidableEq N] (J : Finset N) (p : coordinate_function_space N → Prop) : ℝ :=
  probability_x fun a : (n : J) → Fin (class_with_size_at_least_two.size (n : N)) => p (extend_2 J a)

private def approx_index_embedding (left_kernel_of_one_minus_eps : pair_index_type_entropy_decomposition_determinant.function_from_p k I ⊆ J) : (J → Fin 2) →+ (I → Fin k → Fin 2) where
  toFun a i j := a ⟨i.1.eval_sum_x j, left_kernel_of_one_minus_eps (mem_approx_index_set_iff.2 ⟨i.1, i.2, j, j.2, rfl⟩)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem approx_index_embedding_surjective (left_kernel_of_one_minus_eps : pair_index_type_entropy_decomposition_determinant.function_from_p k I ⊆ J) : Function.Surjective (approx_index_embedding left_kernel_of_one_minus_eps) := by
  intro c
  have hinj : Function.Injective fun p : I × Fin k =>
      (⟨p.1.1.eval_sum_x p.2, left_kernel_of_one_minus_eps (mem_approx_index_set_iff.2 ⟨p.1.1, p.1.2, p.2, p.2.2, rfl⟩)⟩ : J) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨h1, h2⟩ := child_index_injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext h1) (Fin.ext h2)
  obtain ⟨a, ha⟩ := hinj.surjective_comp_right fun p => c p.1 p.2
  exact ⟨a, funext fun i => funext fun j => congrFun ha (i, j)⟩

private theorem approx_decode_commutes (left_kernel_of_one_minus_eps : pair_index_type_entropy_decomposition_determinant.function_from_p k I ⊆ J) (a : J → Fin 2) (i : I) :
    pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k (extend_2 J a) i = fin_function_to_fin_equiv_approximation_probability_convergence k (approx_index_embedding left_kernel_of_one_minus_eps a i) := by
  rw [evaluation_formula_approximation_probability_convergence]
  congr 2
  funext j
  have hb : (i : pair_index_type_entropy_decomposition_determinant).eval_sum_x j ∈ J := left_kernel_of_one_minus_eps (mem_approx_index_set_iff.2 ⟨i.1, i.2, j, j.2, rfl⟩)
  simp [extend_2, approx_index_embedding, hb]

private theorem fin_filter_card_eq_range_filter_card (m : ℕ) (g : ℕ → Prop) [DecidablePred g] :
    #(univ.filter fun d : Fin m => g d) = #((range m).filter g) := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, filter_map, card_map]
  rfl

theorem approx_measure_product_formula (left_kernel_of_one_minus_eps : pair_index_type_entropy_decomposition_determinant.function_from_p k I ⊆ J) (p : pair_index_type_entropy_decomposition_determinant → ℕ → Prop) :
    approx_probability J (fun ω => ∀ n ∈ I, p n (pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k ω n)) = ∏ n ∈ I, probability_x fun d : Fin (2 ^ k) =>
        p n d := by
  show probability_x (fun a : J → Fin 2 => ∀ n ∈ I, p n (pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k (extend_2 J a) n)) = _
  have key : ∀ a : J → Fin 2, (∀ n ∈ I, p n (pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k (extend_2 J a) n)) ↔
      ∀ i : I, p i (fin_function_to_fin_equiv_approximation_probability_convergence k (approx_index_embedding left_kernel_of_one_minus_eps a i)) := fun a =>
    ⟨fun h i => approx_decode_commutes left_kernel_of_one_minus_eps a i ▸ h i i.2, fun h n hn =>
        approx_decode_commutes left_kernel_of_one_minus_eps a ⟨n, hn⟩ ▸ h ⟨n, hn⟩⟩
  rw [probability_congr key]
  refine (outer_measure_surjective_group_hom_invariant (approx_index_embedding left_kernel_of_one_minus_eps) (approx_index_embedding_surjective left_kernel_of_one_minus_eps) fun c => ∀ i : I,
      p i (fin_function_to_fin_equiv_approximation_probability_convergence k (c i))).trans ?_
  refine (outer_measure_equiv_invariant (Equiv.piCongrRight fun _ : I => fin_function_to_fin_equiv_approximation_probability_convergence k) fun d => ∀ i : I,
      p i (d i)).trans ?_
  exact (outer_measure_independent_product fun (i : I) (d : Fin (2 ^ k)) => p i d).trans
    (Finset.prod_coe_sort I fun n => probability_x fun d : Fin (2 ^ k) => p n d)

private theorem nat_div_eq_iff_ceil_bound {q m c d : ℕ} (hm : 0 < m) (hq : 0 < q) :
    q * d / m = c ↔ ⌈(c / q : ℝ) * m⌉₊ ≤ d ∧ d < ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : (c : ℝ) * m ≤ d * q ↔ c * m ≤ q * d := by
    norm_cast
    rw [mul_comm d]
  have e2 : (d : ℝ) * q < ((c + 1 : ℕ) : ℝ) * m ↔ q * d < (c + 1) * m := by
    norm_cast
    rw [mul_comm d]
  rw [Nat.ceil_le, Nat.lt_ceil, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hq',
      lt_div_iff₀ hq', e1, e2,
    ← Nat.le_div_iff_mul_le hm, ← Nat.div_lt_iff_lt_mul hm]
  generalize q * d / m = x
  omega

theorem frac_prob_formula {q m c : ℕ} (hm : 0 < m) (hc : c < q) : probability_x (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : 0 < q := by omega
  have hB : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m :=
      Nat.ceil_le.2 <| mul_le_of_le_one_left (Nat.cast_nonneg _)
    (div_le_one_of_le₀ (by exact_mod_cast hc) (Nat.cast_nonneg _))
  have hAB : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ :=
      Nat.ceil_mono (by gcongr; exact_mod_cast c.le_succ)
  have hcard : #(univ.filter fun d : Fin m => q * (d : ℕ) / m = c) =
      ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ - ⌈(c / q : ℝ) * m⌉₊ := by
    rw [fin_filter_card_eq_range_filter_card m fun d => q * d / m = c, ← Nat.card_Ico]
    congr 1
    ext d
    simp only [mem_filter, mem_range, mem_Ico, nat_div_eq_iff_ceil_bound hm hq]
    omega
  rw [indicator_eq_sum, hcard, Fintype.card_fin, Nat.cast_sub hAB, sub_div]

theorem frac_prob_tendsto_one_over_q {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => probability_x fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have key := ((tendsto_nat_ceil_mul_div_atTop (a := ((c + 1 : ℕ) / q : ℝ))
      (by positivity)).comp h2).sub
    ((tendsto_nat_ceil_mul_div_atTop (a := (c / q : ℝ)) (by positivity)).comp h2)
  have e : ((c + 1 : ℕ) / q : ℝ) - c / q = 1 / q := by
    push_cast
    ring
  rw [e] at key
  refine key.congr fun k => ?_
  simp [frac_prob_formula (by positivity : 0 < 2 ^ k) hc]

theorem approx_measure_tendsto_uniform (I : Finset pair_index_type_entropy_decomposition_determinant) (omega_singleton : coordinate_function_space pair_index_type_entropy_decomposition_determinant) :
    Tendsto (fun k => approx_probability (pair_index_type_entropy_decomposition_determinant.function_from_p k I) fun ω => submodule_family_from_aux I (pair_index_type_entropy_decomposition_determinant.approx k ω) omega_singleton) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))))) := by
  have h : ∀ k, approx_probability (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (fun ω => submodule_family_from_aux I (pair_index_type_entropy_decomposition_determinant.approx k ω) omega_singleton) =
      ∏ n ∈ I, probability_x fun d : Fin (2 ^ k) => class_with_size_at_least_two.size n * (d : ℕ) / 2 ^ k = omega_singleton n := fun k =>
    (probability_congr fun a => by simp only [nonzero_eval_subtype.agree_on_set_iff, Fin.ext_iff, pair_index_type_entropy_decomposition_determinant.approx]).trans
      (approx_measure_product_formula subset_rfl fun n d => class_with_size_at_least_two.size n * d / 2 ^ k = omega_singleton n)
  have hc : (1 / Fintype.card ((n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))) : ℝ) =
      ∏ n ∈ I, 1 / (class_with_size_at_least_two.size n : ℝ) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, one_div, Finset.prod_inv_distrib]
    rw [Finset.prod_coe_sort I fun n => (class_with_size_at_least_two.size n : ℝ)]
  rw [hc]
  exact (tendsto_finsetProd I fun n _ => frac_prob_tendsto_one_over_q (omega_singleton n).isLt).congr fun k => (h k).symm

theorem approx_decode_succ (k : ℕ) (ω : coordinate_function_space Nat_index_type) (n : pair_index_type_entropy_decomposition_determinant) :
    pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity (k + 1) ω n = 2 * pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k ω n + ω (n.eval_sum_x k) := by
  simp only [pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity, Finset.sum_range_succ, Finset.mul_sum, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero,
    mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show k - j = k - 1 - j + 1 by have := Finset.mem_range.1 hj; omega, pow_succ]
  ring

theorem approx_decode_growth_bound (k i : ℕ) (ω : coordinate_function_space Nat_index_type) (n : pair_index_type_entropy_decomposition_determinant) : pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k ω n * 2 ^ i ≤
    pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity (k + i) ω n ∧
    pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity (k + i) ω n < (pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, approx_decode_succ, pow_succ]
    have hb : (ω (n.eval_sum_x (k + i)) : ℕ) < 2 := (ω _).isLt
    constructor <;> nlinarith [ih.1, ih.2]

theorem monotone_jump_count_bound_approximation_probability_convergence_3 {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hm := hf (Nat.le_add_right m 1)
    split_ifs with h
    · have := lt_of_le_of_ne hm h
      exact (Finset.card_insert_le _ _).trans (by omega)
    · exact ih.trans hm

theorem approx_disagreement_measure_bound (hk : k ≤ k') {n : pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : pair_index_type_entropy_decomposition_determinant.function_from_p k {n} ⊆ J) :
    approx_probability J (fun ω => pair_index_type_entropy_decomposition_determinant.approx k ω n ≠ pair_index_type_entropy_decomposition_determinant.approx k' ω n) ≤ class_with_size_at_least_two.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hf : Monotone fun d => class_with_size_at_least_two.size n * d / 2 ^ k :=
    fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have key : ∀ ω : coordinate_function_space Nat_index_type, pair_index_type_entropy_decomposition_determinant.approx k ω n ≠ pair_index_type_entropy_decomposition_determinant.approx (k + i) ω n →
      class_with_size_at_least_two.size n * pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k ω n / 2 ^ k ≠
          class_with_size_at_least_two.size n * (pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k ω n + 1) / 2 ^ k := by
    intro ω kernel_nonzero heq
    obtain ⟨h1, h2⟩ := approx_decode_growth_bound k i ω n
    refine kernel_nonzero (Fin.ext (le_antisymm ?_ ?_))
    all_goals
      simp only [pair_index_type_entropy_decomposition_determinant.approx]
      rw [show 2 ^ (k + i) = 2 ^ i * 2 ^ k by rw [pow_add, mul_comm], ← Nat.div_div_eq_div_mul]
    · refine Nat.div_le_div_right ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ h1
    · refine (Nat.div_le_div_right (Nat.div_le_of_le_mul ?_)).trans heq.ge
      have := Nat.mul_le_mul_left (class_with_size_at_least_two.size n) h2.le
      linarith
  calc approx_probability J (fun ω => pair_index_type_entropy_decomposition_determinant.approx k ω n ≠ pair_index_type_entropy_decomposition_determinant.approx (k + i) ω n)
      ≤ approx_probability J (fun ω => ∀ m ∈ ({n} : Finset pair_index_type_entropy_decomposition_determinant), class_with_size_at_least_two.size n * pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k ω m / 2 ^ k ≠
          class_with_size_at_least_two.size n * (pair_index_type_entropy_decomposition_determinant.scaled_convolution_partition_identity k ω m + 1) / 2 ^ k) :=
        density_monotone_equidistribution_zeta_properties_3 fun a h => by simpa only [Finset.mem_singleton, forall_eq] using key _ h
    _ = probability_x fun d : Fin (2 ^ k) => class_with_size_at_least_two.size n * (d : ℕ) / 2 ^ k ≠
        class_with_size_at_least_two.size n * (d + 1) / 2 ^ k :=
        (approx_measure_product_formula left_kernel_of_one_minus_eps fun _ d => class_with_size_at_least_two.size n * d / 2 ^ k ≠
            class_with_size_at_least_two.size n * (d + 1) / 2 ^ k).trans
          (Finset.prod_singleton _ _)
    _ ≤ class_with_size_at_least_two.size n / 2 ^ k := by
        rw [indicator_eq_sum, fin_filter_card_eq_range_filter_card (2 ^ k) fun d => class_with_size_at_least_two.size n * d / 2 ^ k ≠
            class_with_size_at_least_two.size n * (d + 1) / 2 ^ k,
          Fintype.card_fin]
        have h := monotone_jump_count_bound_approximation_probability_convergence_3 hf (2 ^ k)
        rw [Nat.mul_div_cancel _ (by positivity)] at h
        push_cast
        exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem approx_disagreement_sum_bound (hk : k ≤ k') (left_kernel_of_one_minus_eps : pair_index_type_entropy_decomposition_determinant.function_from_p k I ⊆ J) :
    approx_probability J (fun ω => ¬ submodule_family_from_aux I (pair_index_type_entropy_decomposition_determinant.approx k ω) (pair_index_type_entropy_decomposition_determinant.approx k' ω)) ≤
        (∑ n ∈ I, class_with_size_at_least_two.size n : ℝ) / 2 ^ k := by
  calc approx_probability J (fun ω => ¬ submodule_family_from_aux I (pair_index_type_entropy_decomposition_determinant.approx k ω) (pair_index_type_entropy_decomposition_determinant.approx k' ω))
      ≤ ∑ n ∈ I, approx_probability J fun ω => pair_index_type_entropy_decomposition_determinant.approx k ω n ≠ pair_index_type_entropy_decomposition_determinant.approx k' ω n := by
        refine (density_monotone_equidistribution_zeta_properties_3 fun a h => ?_).trans
          (outer_measure_subadditivity_2 I fun n a => pair_index_type_entropy_decomposition_determinant.approx k (extend_2 J a) n ≠ pair_index_type_entropy_decomposition_determinant.approx k' (extend_2 J a) n)
        simpa [nonzero_eval_subtype.agree_on_set_iff] using h
    _ ≤ ∑ n ∈ I, (class_with_size_at_least_two.size n : ℝ) / 2 ^ k := Finset.sum_le_sum fun n hn =>
        approx_disagreement_measure_bound hk ((approx_index_set_mono le_rfl (Finset.singleton_subset_iff.2 hn)).trans left_kernel_of_one_minus_eps)
    _ = _ := by simp [Finset.sum_div]

end approximation_probability_convergence
end entropy_decomposition_determinant

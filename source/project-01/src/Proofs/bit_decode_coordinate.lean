module

public import Proofs.finite_probability_bounds
public import Proofs.empty_module_16
public import Proofs.index_agreement_congruence

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace entropy_decomposition_determinant
set_option warn.classDefReducibility false

def pair_index_type_entropy_decomposition_determinant.eval_sum_x (n : pair_index_type_entropy_decomposition_determinant) (j : ℕ) : Nat_index_type := Nat.pair (Nat.pair n.1 n.2) j
def pair_index_type_entropy_decomposition_determinant.bit_decode (k : ℕ) (ω : coordinate_function_space Nat_index_type) (n : pair_index_type_entropy_decomposition_determinant) : ℕ :=
  ∑ j ∈ Finset.range k, (ω (n.eval_sum_x j) : ℕ) * 2 ^ (k - 1 - j)

namespace approximation_probability_convergence
def fin_function_to_fin_equiv_approximation_probability_convergence (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

theorem bit_decode_equiv_commutes (k : ℕ) (ω : coordinate_function_space Nat_index_type) (n : pair_index_type_entropy_decomposition_determinant) :
    pair_index_type_entropy_decomposition_determinant.bit_decode k ω n = fin_function_to_fin_equiv_approximation_probability_convergence k fun j => ω (n.eval_sum_x j) := by
  rw [pair_index_type_entropy_decomposition_determinant.bit_decode, fin_function_to_fin_equiv_approximation_probability_convergence, Equiv.trans_apply, finFunctionFinEquiv_apply, ← Finset.sum_range_reflect,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e₁ : k - 1 - (k - 1 - j) = j := by omega
  have e₂ : k - 1 - j = j.rev := by rw [Fin.val_rev]; omega
  rw [e₁, e₂]
  rfl

theorem bit_decode_bounded (k : ℕ) (ω : coordinate_function_space Nat_index_type) (n : pair_index_type_entropy_decomposition_determinant) : pair_index_type_entropy_decomposition_determinant.bit_decode k ω n < 2 ^ k := by
  rw [bit_decode_equiv_commutes]; exact Fin.is_lt _
end approximation_probability_convergence

theorem pair_index_type_entropy_decomposition_determinant.scaled_bit_decode_bounded (k : ℕ) (ω : coordinate_function_space Nat_index_type) (n : pair_index_type_entropy_decomposition_determinant) :
    class_with_size_at_least_two.size n * pair_index_type_entropy_decomposition_determinant.bit_decode k ω n / 2 ^ k < class_with_size_at_least_two.size n :=
  Nat.div_lt_of_lt_mul (by
    rw [mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_left (approximation_probability_convergence.bit_decode_bounded k ω n) (Nat.pos_of_ne_zero (NeZero.ne _)))
def pair_index_type_entropy_decomposition_determinant.approx (k : ℕ) (ω : coordinate_function_space Nat_index_type) : coordinate_function_space pair_index_type_entropy_decomposition_determinant := fun n => ⟨_, pair_index_type_entropy_decomposition_determinant.scaled_bit_decode_bounded k ω n⟩
def pair_index_type_entropy_decomposition_determinant.function_from_p (k : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) : Finset Nat_index_type := I.biUnion fun n => (Finset.range k).image n.eval_sum_x
def path_2.pull (k : ℕ) (x : path_2 pair_index_type_entropy_decomposition_determinant) : path_2 Nat_index_type :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (pair_index_type_entropy_decomposition_determinant.approx k) (x t)

namespace approximation_probability_convergence
open holomorphic_function
variable {I I' : Finset pair_index_type_entropy_decomposition_determinant} {J : Finset Nat_index_type} {k k' : ℕ}

theorem approx_index_injective {n n' : pair_index_type_entropy_decomposition_determinant} {j j' : ℕ} (h : n.eval_sum_x j = n'.eval_sum_x j') : n = n' ∧ j = j' := by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h₃, h₄⟩ := Nat.pair_eq_pair.1 h₁
  exact ⟨Prod.ext h₃ h₄, h₂⟩

theorem mem_approx_set_iff {b : Nat_index_type} : b ∈ pair_index_type_entropy_decomposition_determinant.function_from_p k I ↔ ∃ n ∈ I, ∃ j < k, n.eval_sum_x j = b := by
  simp [pair_index_type_entropy_decomposition_determinant.function_from_p]

theorem approx_set_monotone (hk : k ≤ k') (hI : I ⊆ I') : pair_index_type_entropy_decomposition_determinant.function_from_p k I ⊆ pair_index_type_entropy_decomposition_determinant.function_from_p k' I' := fun _ hb =>
  let ⟨n, hn, j, hj, e⟩ := mem_approx_set_iff.1 hb
  mem_approx_set_iff.2 ⟨n, hI hn, j, hj.trans_le hk, e⟩

theorem approx_set_le_comap_measure (left_kernel_of_one_minus_eps : pair_index_type_entropy_decomposition_determinant.function_from_p k I ⊆ J) : submodule_family_from_aux J ≤ Setoid.comap (pair_index_type_entropy_decomposition_determinant.approx k) (submodule_family_from_aux I) := by
  intro ω ω' e
  refine theta_non_degenerate.agrees_on_finset_iff.2 fun n hn => Fin.ext ?_
  have : pair_index_type_entropy_decomposition_determinant.bit_decode k ω n = pair_index_type_entropy_decomposition_determinant.bit_decode k ω' n := Finset.sum_congr rfl fun j hj => by
    rw [theta_non_degenerate.agrees_on_finset_iff.1 e _ (left_kernel_of_one_minus_eps (mem_approx_set_iff.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  simp only [pair_index_type_entropy_decomposition_determinant.approx, this]

def approx_probability {N : Type} [class_with_size_at_least_two N] [DecidableEq N] (J : Finset N) (p : coordinate_function_space N → Prop) : ℝ :=
  probability_x fun a : (n : J) → Fin (class_with_size_at_least_two.size (n : N)) => p (embedding_difference_extension J a)

theorem approx_independent_product (left_kernel_of_one_minus_eps : pair_index_type_entropy_decomposition_determinant.function_from_p k I ⊆ J) (p : pair_index_type_entropy_decomposition_determinant → ℕ → Prop) :
    approx_probability J (fun ω => ∀ n ∈ I, p n (pair_index_type_entropy_decomposition_determinant.bit_decode k ω n)) = ∏ n ∈ I, probability_x fun d : Fin (2 ^ k) => p n d := by
  have mem : ∀ (n : I) (j : Fin k), (n : pair_index_type_entropy_decomposition_determinant).eval_sum_x j ∈ J := fun n j => left_kernel_of_one_minus_eps (mem_approx_set_iff.2 ⟨n, n.2, j, j.2, rfl⟩)
  let e : I × Fin k → J := fun q => ⟨_, mem q.1 q.2⟩
  have inj : Function.Injective e := fun q q' h =>
    have := approx_index_injective (congrArg Subtype.val h)
    Prod.ext (Subtype.ext this.1) (Fin.ext this.2)
  let f : (J → Fin 2) →+ (I → Fin k → Fin 2) := ⟨⟨fun a n j => a (e (n, j)), rfl⟩, fun _ _ => rfl⟩
  have surj : Function.Surjective f := fun u =>
    ⟨Function.extend e (fun q => u q.1 q.2) 0, funext₂ fun n j => inj.extend_apply (fun q => u q.1 q.2) 0 (n, j)⟩
  rw [← Finset.prod_coe_sort I]
  simp only [fun n : I => (prob_equiv_invariant_approximation_probability_convergence (fin_function_to_fin_equiv_approximation_probability_convergence k) fun d => p n d).symm]
  rw [← prob_independent_events, ← prob_surjective_group_hom f surj]
  refine prob_congr_modular_update_probability_2 fun a => ?_
  refine Subtype.forall'.trans (forall_congr' fun n => ?_)
  rw [bit_decode_equiv_commutes]
  have : (fun j : Fin k => embedding_difference_extension J a ((n : pair_index_type_entropy_decomposition_determinant).eval_sum_x j)) = f a n := funext fun j => dite_eq_left (mem n j)
  rw [this]

theorem floor_division_count_formula {q m c : ℕ} (hm : 0 < m) (hc : c < q) : probability_x (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le c).trans_lt hc
  have key : ∀ a d : ℕ, ⌈(a / q : ℝ) * m⌉₊ ≤ d ↔ a ≤ q * d / m := fun a d => by
    rw [Nat.ceil_le, Nat.le_div_iff_mul_le hm, div_mul_eq_mul_div, div_le_iff₀ hq, mul_comm q]
    norm_cast
  have le : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := Nat.ceil_mono (by gcongr; omega)
  have top : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m := (key _ _).2 (by rw [Nat.mul_div_cancel _ hm]; omega)
  rw [indicator_eq_sum, Fintype.card_fin, ← sub_div, ← Nat.cast_sub le, ← Nat.card_Ico]
  congr 2
  refine Finset.card_bij (fun d _ => (d : ℕ)) (fun d hd => ?_) (fun _ _ _ _ e => Fin.ext e) fun d hd => ?_
  · rw [Finset.mem_Ico, ← not_le, key, key, (Finset.mem_filter.1 hd).2]
    omega
  · have hd' := Finset.mem_Ico.1 hd
    refine ⟨⟨d, hd'.2.trans_le top⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← not_le, key, key] at hd'
    change q * d / m = c
    omega

theorem approx_freq_tends_to_one_over_q {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => probability_x fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have pow : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have lim : ∀ a : ℕ, Tendsto (fun k : ℕ => (⌈(a / q : ℝ) * (2 ^ k : ℕ)⌉₊ : ℝ) / (2 ^ k : ℕ)) atTop
      (𝓝 (a / q)) := fun a => (tendsto_nat_ceil_mul_div_atTop (by positivity)).comp pow
  simp only [fun k => floor_division_count_formula (Nat.two_pow_pos k) hc]
  convert (lim (c + 1)).sub (lim c) using 2
  push_cast
  ring

theorem approx_joint_tends_to_uniform (I : Finset pair_index_type_entropy_decomposition_determinant) (omega_singleton : coordinate_function_space pair_index_type_entropy_decomposition_determinant) :
    Tendsto (fun k => approx_probability (pair_index_type_entropy_decomposition_determinant.function_from_p k I) fun ω => submodule_family_from_aux I (pair_index_type_entropy_decomposition_determinant.approx k ω) omega_singleton) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))))) := by
  have : ∀ k, (approx_probability (pair_index_type_entropy_decomposition_determinant.function_from_p k I) fun ω => submodule_family_from_aux I (pair_index_type_entropy_decomposition_determinant.approx k ω) omega_singleton) =
      ∏ n ∈ I, probability_x fun d : Fin (2 ^ k) => class_with_size_at_least_two.size n * d / 2 ^ k = omega_singleton n := fun k => by
    rw [← approx_independent_product subset_rfl fun n d => class_with_size_at_least_two.size n * d / 2 ^ k = omega_singleton n]
    exact prob_congr_modular_update_probability_2 fun a => theta_non_degenerate.agrees_on_finset_iff.trans (forall₂_congr fun n _ => Fin.ext_iff)
  simp only [this]
  convert tendsto_finsetProd I fun n _ => approx_freq_tends_to_one_over_q (omega_singleton n).2 using 2
  rw [← Finset.prod_coe_sort I]
  simp

theorem approx_succ_recurrence (k : ℕ) (ω : coordinate_function_space Nat_index_type) (n : pair_index_type_entropy_decomposition_determinant) :
    pair_index_type_entropy_decomposition_determinant.bit_decode (k + 1) ω n = 2 * pair_index_type_entropy_decomposition_determinant.bit_decode k ω n + ω (n.eval_sum_x k) := by
  rw [pair_index_type_entropy_decomposition_determinant.bit_decode, Finset.sum_range_succ, pair_index_type_entropy_decomposition_determinant.bit_decode, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have : k + 1 - 1 - j = k - 1 - j + 1 := by have := Finset.mem_range.1 hj; omega
    rw [this]
    ring
  · simp

theorem approx_growth_bounds (k i : ℕ) (ω : coordinate_function_space Nat_index_type) (n : pair_index_type_entropy_decomposition_determinant) : pair_index_type_entropy_decomposition_determinant.bit_decode k ω n * 2 ^ i ≤ pair_index_type_entropy_decomposition_determinant.bit_decode (k + i) ω n ∧
    pair_index_type_entropy_decomposition_determinant.bit_decode (k + i) ω n < (pair_index_type_entropy_decomposition_determinant.bit_decode k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : (ω (n.eval_sum_x (k + i)) : ℕ) < 2 := Fin.is_lt _
    rw [← add_assoc, approx_succ_recurrence, pow_succ, ← mul_assoc, ← mul_assoc]
    omega

theorem monotone_jump_count_bound_approximation_probability_convergence_2 {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := hf (Nat.le_succ m)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · exact (Finset.card_insert_le _ _).trans (by simp only [Nat.succ_eq_add_one] at this; omega)
    · exact ih.trans this

theorem single_node_approx_disagreement_bound (hk : k ≤ k') {n : pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : pair_index_type_entropy_decomposition_determinant.function_from_p k {n} ⊆ J) :
    approx_probability J (fun ω => pair_index_type_entropy_decomposition_determinant.approx k ω n ≠ pair_index_type_entropy_decomposition_determinant.approx k' ω n) ≤ class_with_size_at_least_two.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  set f : ℕ → ℕ := fun d => class_with_size_at_least_two.size n * d / 2 ^ k with hf
  have mono : Monotone f := fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have scale : ∀ d, f d = class_with_size_at_least_two.size n * (d * 2 ^ i) / 2 ^ (k + i) := fun d => by
    rw [pow_add, ← mul_assoc, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos i)]
  calc approx_probability J (fun ω => pair_index_type_entropy_decomposition_determinant.approx k ω n ≠ pair_index_type_entropy_decomposition_determinant.approx (k + i) ω n)
      ≤ approx_probability J fun ω => ∀ n' ∈ ({n} : Finset pair_index_type_entropy_decomposition_determinant), f (pair_index_type_entropy_decomposition_determinant.bit_decode k ω n') ≠ f (pair_index_type_entropy_decomposition_determinant.bit_decode k ω n' + 1) := by
        refine prob_mono_modular_update_probability fun a ne n' hn' e => ne (Fin.ext ?_)
        obtain rfl := Finset.mem_singleton.1 hn'
        obtain ⟨h₁, h₂⟩ := approx_growth_bounds k i (embedding_difference_extension J a) n'
        refine le_antisymm ((scale _).trans_le ?_) (le_trans ?_ ((scale _).symm.trans e.symm).le)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₁)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₂.le)
    _ = probability_x fun d : Fin (2 ^ k) => f d ≠ f (d + 1) := by
        rw [approx_independent_product left_kernel_of_one_minus_eps fun _ d => f d ≠ f (d + 1), Finset.prod_singleton]
    _ ≤ class_with_size_at_least_two.size n / 2 ^ k := by
        have := monotone_jump_count_bound_approximation_probability_convergence_2 mono (2 ^ k)
        rw [show f (2 ^ k) = class_with_size_at_least_two.size n from Nat.mul_div_cancel _ (Nat.two_pow_pos k),
          Finset.card_filter, Finset.sum_range, ← Finset.card_filter] at this
        rw [indicator_eq_sum, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        gcongr

theorem multi_node_approx_disagreement_bound (hk : k ≤ k') (left_kernel_of_one_minus_eps : pair_index_type_entropy_decomposition_determinant.function_from_p k I ⊆ J) :
    approx_probability J (fun ω => ¬ submodule_family_from_aux I (pair_index_type_entropy_decomposition_determinant.approx k ω) (pair_index_type_entropy_decomposition_determinant.approx k' ω)) ≤ (∑ n ∈ I, class_with_size_at_least_two.size n : ℝ) / 2 ^ k := by
  rw [Finset.sum_div]
  refine le_trans (prob_mono_modular_update_probability fun a h => ?_) ((prob_union_bound_approximation_probability_convergence I fun n a =>
    pair_index_type_entropy_decomposition_determinant.approx k (embedding_difference_extension J a) n ≠ pair_index_type_entropy_decomposition_determinant.approx k' (embedding_difference_extension J a) n).trans (Finset.sum_le_sum fun n hn =>
      single_node_approx_disagreement_bound hk ((approx_set_monotone le_rfl (Finset.singleton_subset_iff.2 hn)).trans left_kernel_of_one_minus_eps)))
  simpa [theta_non_degenerate.agrees_on_finset_iff] using h

end approximation_probability_convergence
end entropy_decomposition_determinant

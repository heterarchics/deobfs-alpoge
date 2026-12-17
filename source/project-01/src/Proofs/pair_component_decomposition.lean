import Proofs.witt_frobenius_weighted

open MvPolynomial
open scoped ENNReal

noncomputable section
namespace bounded_height_framework_2.witt_vector_weighted_frobenius
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

namespace witt_vector_pair_decomposition

variable {m : ℕ}

def coeff_in_W_of_sum_mem (l : Fin 2) (j : Fin (m + 1)) : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) := ⟨(l, j), j.2⟩

def component_extraction_at (b : spanning_communicator_condition (const_fin_fun 2 (m + 1))) (l : Fin 2) (j : Fin (m + 1)) : ℕ := b (coeff_in_W_of_sum_mem l j)

def pair_of_cons_construction (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) : spanning_communicator_condition (const_fin_fun 2 (m + 1)) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    (![(Fin.cons c α : Fin (m + 1) → ℕ), (Fin.cons c' α' : Fin (m + 1) → ℕ)] v.1.1) ⟨v.1.2, v.2⟩

theorem first_component_recovery (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    component_extraction_at (pair_of_cons_construction c α c' α') 0 = Fin.cons c α := rfl

theorem second_component_recovery (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    component_extraction_at (pair_of_cons_construction c α c' α') 1 = Fin.cons c' α' := rfl

theorem componentwise_injectivity {b b' : spanning_communicator_condition (const_fin_fun 2 (m + 1))} (h : ∀ l, component_extraction_at b l = component_extraction_at b' l) : b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem pair_decomposition_witt_vector_pair_decomposition (b : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    b = pair_of_cons_construction (component_extraction_at b 0 0) (Fin.tail (component_extraction_at b 0)) (component_extraction_at b 1 0) (Fin.tail (component_extraction_at b 1)) := by
  refine componentwise_injectivity fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (component_extraction_at b 0)).symm
  · exact (Fin.cons_self_tail (component_extraction_at b 1)).symm

theorem finsupp_weight_column_sum_eq {M : Type*} [AddCommMonoid M] (w : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → M) (b : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    Finsupp.weight w b = ∑ l : Fin 2, ∑ j : Fin (m + 1), component_extraction_at b l j • w (coeff_in_W_of_sum_mem l j) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem eval_as_polynomial_sum (p : ℕ) (b : spanning_communicator_condition (const_fin_fun 2 (m + 1))) (l : Fin 2) :
    iterated_power_tower_bounded_height_finiteness p b l = ∑ j : Fin (m + 1), component_extraction_at b l j * p ^ (j : ℕ) := by
  rw [iterated_power_tower_bounded_height_finiteness, finsupp_weight_column_sum_eq]
  fin_cases l <;> simp [coeff_in_W_of_sum_mem]

theorem eval_split_head_tail (p : ℕ) (b : spanning_communicator_condition (const_fin_fun 2 (m + 1))) (l : Fin 2) :
    iterated_power_tower_bounded_height_finiteness p b l = component_extraction_at b l 0 + digit_value p (Fin.tail (component_extraction_at b l)) := by
  rw [eval_as_polynomial_sum, Fin.sum_univ_succ, digit_value]
  simp [Fin.tail, mul_comm]

theorem eval_of_cons_pair (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    iterated_power_tower_bounded_height_finiteness p (pair_of_cons_construction c α c' α') 0 = c + digit_value p α ∧ iterated_power_tower_bounded_height_finiteness p (pair_of_cons_construction c α c' α') 1 = c' + digit_value p α' := by
  refine ⟨?_, ?_⟩ <;> simp only [eval_split_head_tail, first_component_recovery, second_component_recovery, Fin.cons_zero, Fin.tail_cons]

theorem weight_split_tail (p : ℕ) (b : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    weighted_finsupp_weight_witt_vector_weighted_frobenius p m b = ratio_mod_p p (Fin.tail (component_extraction_at b 0)) + ratio_mod_p p (Fin.tail (component_extraction_at b 1)) := by
  rw [weighted_finsupp_weight_witt_vector_weighted_frobenius, finsupp_weight_column_sum_eq, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [ratio_mod_p, Fin.tail, coeff_in_W_of_sum_mem, mul_comm]

theorem weight_of_cons_pair (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    weighted_finsupp_weight_witt_vector_weighted_frobenius p m (pair_of_cons_construction c α c' α') = ratio_mod_p p α + ratio_mod_p p α' := by
  rw [weight_split_tail, first_component_recovery, second_component_recovery, Fin.tail_cons, Fin.tail_cons]

theorem finsupp_degree_eq_sum_monomial_lemmas (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    degree_2 p ω b = (ω 0 * iterated_power_tower_bounded_height_finiteness p b 0 + ω 1 * iterated_power_tower_bounded_height_finiteness p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [degree_2, finsupp_weight_column_sum_eq, eval_as_polynomial_sum, eval_as_polynomial_sum, Fin.sum_univ_two]
  simp only [adjugate_times_eval, const_fin_fun, coeff_in_W_of_sum_mem, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring


theorem digit_zero_at_zero (b : spanning_communicator_condition (const_fin_fun 2 (m + 1))) : component_extraction_at b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := by
  simp [component_extraction_at, coeff_in_W_of_sum_mem]

theorem cons_tail_inverse (b : spanning_communicator_condition (const_fin_fun 2 (m + 1))) {c c' : ℕ} (hc : c = component_extraction_at b 0 0) (hc' : c' = component_extraction_at b 1 0) :
    pair_of_cons_construction c (Fin.tail (component_extraction_at b 0)) c' (Fin.tail (component_extraction_at b 1)) = b := by
  subst hc hc'
  exact (pair_decomposition_witt_vector_pair_decomposition b).symm

theorem arithmetic_inequality_bound_witt_vector_pair_decomposition_2 {indexed_family_data inner_product_def c s u e0 : ℕ} (hcs : c = indexed_family_data + inner_product_def + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * indexed_family_data + (c + u)) : indexed_family_data + (e0 + 2) * (inner_product_def + s) < u := by
  subst hcs
  have he : e0 + 2 - 1 = e0 + 1 := rfl
  rw [he] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem linear_map_monomial_coeff {A : Type*} (f : computable_with_exp_bound K dep →ₗ[K] computable_with_exp_bound K dep) (u : A →₀ K) (g : A → spanning_communicator_condition dep) (b : spanning_communicator_condition dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b = u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : monomial (g a) (u a) = u a • monomial (g a) (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

theorem support_of_image_bounded (f : computable_with_exp_bound K dep →ₗ[K] computable_with_exp_bound K dep) (Q : computable_with_exp_bound K dep) {b : spanning_communicator_condition dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  have hQ : f Q = ∑ a ∈ Q.support, Q.coeff a • f (monomial a 1) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [mem_support_iff, hQ, coeff_sum] at hb
  obtain ⟨a, ha, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [coeff_smul, smul_eq_mul] at kernel_nonzero
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul kernel_nonzero)⟩

end Linear

end witt_vector_pair_decomposition

open witt_vector_pair_decomposition

theorem main_chain_implication_witt_vector_weighted_frobenius : chain_implication_first := by
  intro count frame frame_step_component_bound_holds p _ K _ _ m q D i N T B' hq hT hm hi lemma_nat_inequality
  classical
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have hy0 : 0 < boltzmann_factor p m T := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hy1 : boltzmann_factor p m T < 1 := by
    refine ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 ?_)
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hT (pow_pos (Nat.cast_pos.2 hp.pos) m))
  let spanning_comm_fn : variable_type_a p m N → spanning_communicator_condition (const_fin_fun 2 (m + 1)) := fun a =>
    pair_of_cons_construction a.1.1 a.1.2.1 (N * p ^ m - a.1.1 - digit_value p a.1.2.1 - digit_value p a.1.2.2) a.1.2.2
  let M : Fin q × (main_arithmetic_geometry_results p m D i ⊕ cross_term_type p m D i) → variable_type_a p m N → K := fun c a =>
    Sum.elim
      (fun x => (pc_pr_decomposition p K m (B' c.1) (monomial (spanning_comm_fn a) 1)).coeff
        (pair_of_cons_construction x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - digit_value p x.1.2.1 - digit_value p x.1.2.2) x.1.2.2))
      (fun x => (fin2_decompose p K m (x.1.1.1 + 2) (pc_pr_decomposition p K m (B' c.1) (monomial (spanning_comm_fn a) 1))).coeff
        (pair_of_cons_construction (D * p ^ m + i * p ^ m + x.1.1.2) x.1.2.1
          (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.1.2) - digit_value p x.1.2.2) x.1.2.2)) c.2
  let level : Fin q × (main_arithmetic_geometry_results p m D i ⊕ cross_term_type p m D i) → ℕ := fun c =>
    Sum.elim (fun x => ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2) (fun x => ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2) c.2
  have h_factorization_13 : ∑' c, boltzmann_factor p m T ^ level c <
      ∑' a : variable_type_a p m N, boltzmann_factor p m T ^ (ratio_mod_p p a.1.2.1 + ratio_mod_p p a.1.2.2) := by
    refine lt_of_eq_of_lt ?_ (count q p m D i N T hq hp.two_le hT hm hi lemma_nat_inequality)
    have hs : ∀ v : Fin q, ∑' s : main_arithmetic_geometry_results p m D i ⊕ cross_term_type p m D i, boltzmann_factor p m T ^ level (v, s) =
        ∑' x : main_arithmetic_geometry_results p m D i, boltzmann_factor p m T ^ (ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2) +
          ∑' x : cross_term_type p m D i, boltzmann_factor p m T ^ (ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2) := fun _ =>
      Summable.tsum_sum ENNReal.summable ENNReal.summable
    rw [ENNReal.tsum_prod', tsum_congr hs, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hM : ∀ c a, M c a ≠ 0 → level c ≤ ratio_mod_p p a.1.2.1 + ratio_mod_p p a.1.2.2 := by
    rintro ⟨v, x | x⟩ a h
    · have hb := mem_support_iff.2 h
      have := (frame p K m (B' v) (spanning_comm_fn a) _ hb).2
      show ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2 ≤ _
      simpa only [spanning_comm_fn, weight_of_cons_pair] using this
    · have hb := mem_support_iff.2 h
      obtain ⟨b', hb', hb⟩ := support_of_image_bounded (fin2_decompose p K m (x.1.1.1 + 2)).toLinearMap _ hb
      have h1 := ((frame_step_component_bound_holds p K m (x.1.1.1 + 2) b').1 _ hb).2.2
      have h2 := (frame p K m (B' v) (spanning_comm_fn a) b' hb').2
      show ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2 ≤ _
      simpa only [spanning_comm_fn, weight_of_cons_pair] using h1.trans h2
  obtain ⟨u, hu0, hu⟩ := valuation_weight_filtration.torsion_fixed_subgroup (k := K) (fun a : variable_type_a p m N => ratio_mod_p p a.1.2.1 + ratio_mod_p p a.1.2.2)
    level hy0 hy1 h_factorization_13 M hM
  set P : computable_with_exp_bound K (const_fin_fun 2 (m + 1)) := u.sum fun a t => monomial (spanning_comm_fn a) t with hP
  have hcoeff : ∀ (f : computable_with_exp_bound K (const_fin_fun 2 (m + 1)) →ₗ[K] computable_with_exp_bound K (const_fin_fun 2 (m + 1))) b,
      (f P).coeff b = u.sum fun a t => t * (f (monomial (spanning_comm_fn a) 1)).coeff b :=
    fun f b => linear_map_monomial_coeff f u spanning_comm_fn b
  have ideal_restriction_norm_bound : ∀ v (x : main_arithmetic_geometry_results p m D i),
      (pc_pr_decomposition p K m (B' v) P).coeff
        (pair_of_cons_construction x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - digit_value p x.1.2.1 - digit_value p x.1.2.2) x.1.2.2) = 0 := fun v x =>
    (hcoeff (pc_pr_decomposition p K m (B' v)).toLinearMap _).trans (hu (v, .inl x))
  have degree_bound_eq_3 : ∀ v (x : cross_term_type p m D i),
      (fin2_decompose p K m (x.1.1.1 + 2) (pc_pr_decomposition p K m (B' v) P)).coeff
        (pair_of_cons_construction (D * p ^ m + i * p ^ m + x.1.1.2) x.1.2.1
          (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.1.2) - digit_value p x.1.2.2) x.1.2.2) = 0 := fun v x =>
    (hcoeff ((fin2_decompose p K m (x.1.1.1 + 2)).comp (pc_pr_decomposition p K m (B' v))).toLinearMap _).trans (hu (v, .inr x))
  have h_injective_7 : Function.Injective spanning_comm_fn := by
    intro a a' h
    have h0 := congrArg (fun b => component_extraction_at b 0) h
    have h1 := congrArg (fun b => component_extraction_at b 1) h
    simp only [spanning_comm_fn, first_component_recovery, second_component_recovery, Fin.cons_inj] at h0 h1
    exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))
  have h_support_exists : ∀ b ∈ P.support, ∃ a, b = spanning_comm_fn a := by
    intro b hb
    rw [mem_support_iff, show P.coeff b = _ from hcoeff LinearMap.id b, Finsupp.sum] at hb
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    refine ⟨a, ?_⟩
    by_contra kernel_nonzero
    simp [coeff_monomial, Ne.symm kernel_nonzero] at ha
  have hP0 : P ≠ 0 := by
    obtain ⟨a0, ha0⟩ : ∃ a, u a ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (Finsupp.ext h)
    intro h
    have := hcoeff LinearMap.id (spanning_comm_fn a0)
    rw [LinearMap.id_apply, h, Finsupp.sum, Finset.sum_eq_single a0] at this
    · simp at this
      exact ha0 this.symm
    · intro a _ kernel_nonzero
      simp [coeff_monomial, h_injective_7.ne kernel_nonzero]
    · intro h'
      simp [Finsupp.notMem_support_iff.1 h']
  have hiso : ∀ b ∈ P.support, iterated_power_tower_bounded_height_finiteness p b 0 + iterated_power_tower_bounded_height_finiteness p b 1 = N * p ^ m := by
    intro b hb
    obtain ⟨a, rfl⟩ := h_support_exists b hb
    obtain ⟨h0, h1⟩ := eval_of_cons_pair p a.1.1 a.1.2.1 (N * p ^ m - a.1.1 - digit_value p a.1.2.1 - digit_value p a.1.2.2) a.1.2.2
    simp only [spanning_comm_fn]
    rw [h0, h1]
    have := a.2
    omega
  have filtered_submodule_sum : ∀ v, ∀ b ∈ (pc_pr_decomposition p K m (B' v) P).support, iterated_power_tower_bounded_height_finiteness p b 0 + iterated_power_tower_bounded_height_finiteness p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := support_of_image_bounded (pc_pr_decomposition p K m (B' v)).toLinearMap P hb
    rw [(frame p K m (B' v) a b hb).1]
    exact hiso a ha
  have pc_decomp_support_bound : ∀ v, ∀ b ∈ (pc_pr_decomposition p K m (B' v) P).support, (D + i) * p ^ m ≤ iterated_power_tower_bounded_height_finiteness p b 0 := by
    intro v b hb
    by_contra hlt
    push Not at hlt
    have hbt := filtered_submodule_sum v b hb
    rw [eval_split_head_tail] at hlt
    have h0 := ideal_restriction_norm_bound v ⟨(component_extraction_at b 0 0, Fin.tail (component_extraction_at b 0), Fin.tail (component_extraction_at b 1)), hlt⟩
    have hc' : N * p ^ m - component_extraction_at b 0 0 - digit_value p (Fin.tail (component_extraction_at b 0)) - digit_value p (Fin.tail (component_extraction_at b 1)) = component_extraction_at b 1 0 := by
      rw [eval_split_head_tail, eval_split_head_tail] at hbt
      omega
    rw [cons_tail_inverse b rfl hc'] at h0
    exact (mem_support_iff.1 hb) h0
  refine ⟨P, hP0, ?_, fun v => ⟨?_, ?_⟩⟩
  · rw [weight_eq_submodule, mem_restrictSupport_iff]
    intro b hb
    have h' : (iterated_power_tower_bounded_height_finiteness p b 0 : ℝ) + iterated_power_tower_bounded_height_finiteness p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b (Finset.mem_coe.1 hb)
    show degree_2 p 1 b = N
    rw [finsupp_degree_eq_sum_monomial_lemmas p hp0]
    simp only [Pi.one_apply, one_mul]
    rw [h']
    field_simp
  · rw [weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
    intro b hb
    have h := pc_decomp_support_bound v b (Finset.mem_coe.1 hb)
    show _ ≤ degree_2 p (indicator_function_graded_ideal_witt_constructions {0}) b
    rw [finsupp_degree_eq_sum_monomial_lemmas p hp0, le_div_iff₀ (by positivity)]
    simp [indicator_function_graded_ideal_witt_constructions]
    exact_mod_cast h
  · intro e he b hb
    obtain ⟨a, ha, hb'⟩ := support_of_image_bounded (fin2_decompose p K m e).toLinearMap _ hb
    obtain ⟨hc, h1, -⟩ := (frame_step_component_bound_holds p K m e a).1 b hb'
    rcases Nat.lt_or_ge e 2 with e2_intertwining | e2_intertwining
    · obtain rfl : e = 1 := by omega
      simpa using (frame_step_component_bound_holds p K  m 1 a).2 b hb'
    · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
      have hlo : D * p ^ m + i * p ^ m ≤ iterated_power_tower_bounded_height_finiteness p a 0 := by
        rw [← add_mul]
        exact pc_decomp_support_bound v a ha
      have hia := filtered_submodule_sum v a ha
      rw [← digit_zero_at_zero] at hc ⊢
      obtain ⟨s, hs⟩ : ∃ s, component_extraction_at b 0 0 = D * p ^ m + i * p ^ m + s :=
        ⟨iterated_power_tower_bounded_height_finiteness p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
      by_contra hlt
      push Not at hlt
      rw [eval_split_head_tail p b 0] at hlt
      have intertwining_structured_decomposition_partition_3 := arithmetic_inequality_bound_witt_vector_pair_decomposition_2 hs hlt
      have h0 := degree_bound_eq_3 v ⟨((e0, s), Fin.tail (component_extraction_at b 0), Fin.tail (component_extraction_at b 1)), intertwining_structured_decomposition_partition_3⟩
      dsimp only at h0
      have hb1 := eval_split_head_tail p b 1
      have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - digit_value p (Fin.tail (component_extraction_at b 1)) = component_extraction_at b 1 0 := by
        omega
      rw [cons_tail_inverse b hs.symm hc'] at h0
      exact (mem_support_iff.1 hb) h0

end bounded_height_framework_2.witt_vector_weighted_frobenius

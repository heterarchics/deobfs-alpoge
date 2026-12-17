import Proofs.number_field_approximation
import Proofs.diophantine_dichotomy_valuation
import Proofs.finsupp_weighted_map
import Proofs.witt_vector_evaluation
import Proofs.house_bound_embeddings
import Proofs.witt_vector_p_adic
import Proofs.height_log_norm_identity

section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

namespace witt_vector_filtration_frobenius
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem poly_weight_monotone {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : witt_mv_polynomial K n ι} (h : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω x)
    (hxy : x ≤ y) :
    A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω y := mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hxy

theorem norm_ball_product {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → witt_mv_polynomial K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (d i)) : ∏ i ∈ s, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem power_in_filtration_scaled {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → witt_mv_polynomial K n ι)
    (h : ∀ j, A j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ) : ∏ j, A j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (a * γ) := by
  have := norm_ball_product Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem mul_mem_span_mul_ball_add {ι : Type} {M : Submodule K (witt_mv_polynomial K n ι)} {c c' : ℝ} {x y : witt_mv_polynomial K n ι}
    (hx : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c') : x * y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem norm_ball_monotone_both {ι κ : Type} (r : tree_lift_data p κ (witt_mv_polynomial K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') :
    evaluation_submodule_bounded_height_framework p K n b r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ≤ evaluation_submodule_bounded_height_framework p K n k r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
      poly_weight_monotone h (by exact_mod_cast hb)))
    fun _ h => poly_weight_monotone h hc

def embed_option_sigma {ι : Type} (l : ι) (j : ℕ) (h : j < n) : tree_node_tree_pullback_submodule fun _ : ι => n := ⟨(l, j), h⟩

def witt_vector_coefficient_power (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : witt_mv_polynomial K n ι :=
  (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def frobenius_comp_const_coeff (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem frobenius_coeff_formula_witt_vector_filtration_frobenius {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    frobenius_comp_const_coeff p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem teichmuller_in_unit_ball {ι : Type} (hn : 0 < n) (l : ι) : witt_vector_coefficient_power p K n l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 = (X (embed_option_sigma l 0 hn) : witt_mv_polynomial K n ι) := dif_pos hn
  rw [witt_vector_coefficient_power, hu, X_pow_eq_monomial]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), degree_2, Finsupp.weight_apply,
      Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [monomial_weight, embed_option_sigma, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem pull_commutes_with_inl_coeff {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((teichm_ller_lift p (fun _ : α => n) K a).coeff j) =
      (teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (teichm_ller_lift p (fun _ : α => n) K a).coeff j = X (embed_option_sigma a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (teichm_ller_lift p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem norm_product_difference {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → witt_mv_polynomial K n (α ⊕ β)) (g : witt_mv_polynomial K n (α ⊕ β))
    (h : ∀ j, vanishing_on_rational_points p K n den num (P j - g * R j)) :
    vanishing_on_rational_points p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
      Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem norm_power_difference {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : witt_mv_polynomial K n (α ⊕ β)} (a : ℕ) (h : vanishing_on_rational_points p K n den num (Y - Z)) :
    vanishing_on_rational_points p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem witt_map_eq_pull_inl {α β : Type} (u : α) :
    localized_power p K n (β := β) u = pull p K n Sum.inl (witt_vector_coefficient_power p K n u) := by
  rw [witt_vector_coefficient_power, map_pow, pull_commutes_with_inl_coeff]
  rfl

theorem norm_coefficient_formula {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    denominator_power_element p K n (β := β) den =
      pull p K n Sum.inl ((witt_vector_eval_hom p K (teichm_ller_lift p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, denominator_power_element]
  congr 1
  have is_unit_preserved_under_ring_map : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (witt_vector_eval_hom p K (teichm_ller_lift p (fun _ : α => n) K)) = witt_vector_eval_hom p K fun a =>
          teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [witt_vector_eval_hom, comp_eval₂Hom, witt_vector_eval_hom]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact pull_commutes_with_inl_coeff a j
  rw [← is_unit_preserved_under_ring_map, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem norm_bounded_by_degree {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : denominator_power_element p K n (β := β) den ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
    (fun _ : α ⊕ β => n) K 1 N := by
  have key : denominator_power_element p K n (β := β) den =
      ((frobenius_comp_const_coeff p n (witt_mv_polynomial K n (α ⊕ β))).comp
          (witt_vector_eval_hom p K fun a => teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, witt_vector_eval_hom, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((frobenius_comp_const_coeff p n (witt_mv_polynomial K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (witt_mv_polynomial K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (witt_mv_polynomial K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, frobenius_coeff_formula_witt_vector_filtration_frobenius, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (poly_weight_monotone (norm_ball_product _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (teichmuller_in_unit_ball (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end witt_vector_filtration_frobenius

end bounded_height_framework.V.number_field_p_adic_transfer

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem

section T_structure_bundle
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def index_pair_embedding_frobenius_twist_valuation_ideal_membership (m : ℕ) (l : ι) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem coeff_zero_equals_X (m : ℕ) (l : ι) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0 = X (index_pair_embedding_frobenius_twist_valuation_ideal_membership m l) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem frobenius_power_identity_frobenius_twist_valuation_ideal_membership (m : ℕ) (l : ι) :
    map_stab p (fun _ : ι => m + 1) K (X l) = X (index_pair_embedding_frobenius_twist_valuation_ideal_membership m l) ^ p ^ m := by
  rw [map_stab, aeval_X, coeff_zero_equals_X, Nat.add_sub_cancel]

theorem valuation_scaling_identity_frobenius_twist_valuation_ideal_membership (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * monomial_weight p (index_pair_embedding_frobenius_twist_valuation_ideal_membership m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [monomial_weight, index_pair_embedding_frobenius_twist_valuation_ideal_membership, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem coeff_zero_power_in_norm_ball (m : ℕ) {κ : Type} (r : tree_lift_data p κ (computable_with_exp_bound K fun _ : ι => m + 1))
    (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ evaluation_submodule_bounded_height_framework p K (m + 1) k r := by
  have hd : degree_2 p (1 : κ → ℝ)
      (Finsupp.single (index_pair_embedding_frobenius_twist_valuation_ideal_membership m i) (p ^ m)) = 1 := by
    rw [degree_2, Finsupp.weight_single, nsmul_eq_mul]
    exact valuation_scaling_identity_frobenius_twist_valuation_ideal_membership m 1 i
  have hs : ∀ a ∈ (X (index_pair_embedding_frobenius_twist_valuation_ideal_membership m i) ^ p ^ m :
      computable_with_exp_bound K fun _ : κ => m + 1).support, a = Finsupp.single (index_pair_embedding_frobenius_twist_valuation_ideal_membership m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (index_pair_embedding_frobenius_twist_valuation_ideal_membership m i) ^ p ^ m,
      Submodule.mem_inf.2 ⟨mem_closed_superlevel_iff.2 fun a ha => ?_, mem_closed_sublevel_iff.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (index_pair_embedding_frobenius_twist_valuation_ideal_membership m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

theorem polynomial_norm_bound_frobenius_twist_valuation_ideal_membership (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    map_stab p (fun _ : ι => m + 1) K F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := weighted_degree_support.support_of_image_bounded
    (f := fun l => index_pair_embedding_frobenius_twist_valuation_ideal_membership m l) (e := fun _ => p ^ m)
    (fun l => frobenius_power_identity_frobenius_twist_valuation_ideal_membership m l) hb
  have hw : degree_2 p τ (weighted_degree_support.up (fun l => index_pair_embedding_frobenius_twist_valuation_ideal_membership m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    weighted_degree_support.finsupp_weight_up_mul (fun l => valuation_scaling_identity_frobenius_twist_valuation_ideal_membership m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end T_structure_bundle

section frobenius
variable {p : ℕ} [Fact p.Prime]

def frobenius_iterate_composed_with_constant_coeff (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem frobenius_iterate_composed_constant_coeff_eval (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    frobenius_iterate_composed_with_constant_coeff R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem eval2_rename_commute {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    frobenius_iterate_composed_with_constant_coeff (computable_with_exp_bound K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : ι => m + 1) K (y l)) P) =
      map_stab p (fun _ : ι => m + 1) K (rename y (map (frobenius_iterate_composed_with_constant_coeff K m) P)) := by
  have h : (frobenius_iterate_composed_with_constant_coeff (computable_with_exp_bound K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => teichm_ller_lift p (fun _ : ι => m + 1) K (y l)) =
      (map_stab p (fun _ : ι => m + 1) K).toRingHom.comp
          ((rename y).toRingHom.comp (map (frobenius_iterate_composed_with_constant_coeff K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, frobenius_iterate_composed_constant_coeff_eval,
          WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, map_stab, aeval_C,
            MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', frobenius_iterate_composed_constant_coeff_eval, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, map_stab, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem ghost_component_map_rename {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    denominator_power_element p K (m + 1) (β := β) den = map_stab p _ K (rename Sum.inl (map (frobenius_iterate_composed_with_constant_coeff K m) den)) := by
  rw [← eval2_rename_commute m Sum.inl den, frobenius_iterate_composed_constant_coeff_eval, denominator_power_element, witt_vector_eval_hom, MvPolynomial.algebraMap_eq,
      Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem ghost_component_of_variable_frobenius_twist_valuation_ideal_membership {α β : Type} (n : ℕ) (a : α) : localized_power p K n (β := β) a =
    map_stab p _ K (X (.inl a)) := by
  rw [localized_power, map_stab, aeval_X]

theorem ghost_rename_in_ideal_membership {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k)
    (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    map_stab p (fun _ : ι => m + 1) K (rename (y q) (map (frobenius_iterate_composed_with_constant_coeff K m) (Rel q))) ∈
      evaluation_submodule_bounded_height_framework p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : ι => m + 1) K (y q l))
            (Rel q)) := by
  rw [← eval2_rename_commute, frobenius_iterate_composed_constant_coeff_eval]
  exact coeff_zero_power_in_norm_ball m _ k q hk

theorem map_totalDegree_le_frobenius_twist_valuation_ideal_membership {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem constant_poly_membership {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    map_stab p (fun _ : ι => m + 1) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (τ l) := by
  have h := polynomial_norm_bound_frobenius_twist_valuation_ideal_membership (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pull_constant_is_constant {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem pull_map_ghost_component {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (teichm_ller_lift p (fun _ : σ => n) K l) =
        teichm_ller_lift p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (teichm_ller_lift p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [teichm_ller_lift, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact ev_coeff_at_X _ _
  · simp only [teichm_ller_lift, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem pull_map_eval2_ghost {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, pull_constant_is_constant]
  · funext l
    exact pull_map_ghost_component n e (y l)
end pull

section frame_span_set
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem degree_at_least_pow_diff {M : Submodule K (computable_with_exp_bound K dep)} {x y : computable_with_exp_bound K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c)
    (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
        x ^ E - y ^ E ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine filter_monotone_in_gamma ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

end frame_span_set

end bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership

end

end

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F diophantine_approximation_height_bounds

theorem height_bound_by_max_number_field_p_adic_transfer {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ log_house x := by
  have h := height_log_norm_identity_main F x 1 one_ne_zero
  have h_deformation : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : normalized_norm (1 : 𝓞 F) = 0 := by simp [normalized_norm]
  rw [h_deformation, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * log_house x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold log_house
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (place_le_house_algebraic_height_and_house_bound w _))
  rw [← Finset.sum_mul, sum_multiplicities_eq_degree_algebraic_height_and_house_bound] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * log_house x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem valuation_of_algebraic_norm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    negation_vector (Algebra.norm ℤ x) = normalized_norm x := by
  unfold negation_vector normalized_norm
  rw [max_eq_right (house_function_and_height_multiplicativity.norm_ge_one_for_nonzero_integer x hx)]

theorem height_function_axioms_number_field_p_adic_transfer_3 : house_bound_and_subadditive_height := by
  intro F _ _
  refine ⟨house_lower_bound_one, fun x y => ?_⟩
  obtain ⟨hmul, bound_add_diophantine_approximation_bounds_7, hneg, hnn, log_height_division_bound, hnorm, -, hint⟩ := height_axioms_prop_algebraic_height_and_house_bound_2 F x y
  refine ⟨hmul, bound_add_diophantine_approximation_bounds_7, hneg, hnn, log_height_division_bound, height_bound_by_max_number_field_p_adic_transfer x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * log_house (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [negation_vector] using this
    · rw [valuation_of_algebraic_norm x hx]
      exact (hnorm hx).2
  · intro hx
    rw [valuation_of_algebraic_norm x hx, sum_log_places_equals_height x hx]
  · intro L hL
    refine ⟨fun h w => ?_, house_log_bound_algebraic_height_and_house_bound hL⟩
    have h1 : w (x : F) ≤ Real.exp (log_house x) := by
      unfold log_house
      rw [Real.exp_log (by positivity)]
      exact (place_le_house_algebraic_height_and_house_bound w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

end bounded_height_framework.V.number_field_p_adic_transfer

end

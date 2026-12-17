module
public import Proofs.number_field_p_adic
public import Proofs.filtered_submodule_product
public import Proofs.finsupp_weighted_embedding
public import Proofs.witt_vector_evaluation_2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.rational_point_def bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem

section T_structure_bundle
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def index_pair_embedding_frobenius_twist_valuation_ideal_membership (m : ℕ) (l : ι) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem coeff_zero_equals_X (m : ℕ) (l : ι) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0 = X (index_pair_embedding_frobenius_twist_valuation_ideal_membership m l) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem frobenius_power_identity_frobenius_twist_valuation_ideal_membership (m : ℕ) (l : ι) :
    conjugate_tau p (fun _ : ι => m + 1) K (X l) = X (index_pair_embedding_frobenius_twist_valuation_ideal_membership m l) ^ p ^ m := by
  rw [conjugate_tau, aeval_X, coeff_zero_equals_X, Nat.add_sub_cancel]

theorem valuation_scaling_identity_frobenius_twist_valuation_ideal_membership (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * dvd_map p (index_pair_embedding_frobenius_twist_valuation_ideal_membership m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [dvd_map, index_pair_embedding_frobenius_twist_valuation_ideal_membership, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem coeff_zero_pow_prime_membership (m : ℕ) {κ : Type} (r : triplet_structure p κ (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => m + 1)) (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ evaluation_submodule_bounded_height_framework p K (m + 1) k r := by
  have hd : degree_2 p (1 : κ → ℝ)
      (Finsupp.single (index_pair_embedding_frobenius_twist_valuation_ideal_membership m i) (p ^ m)) = 1 := by
    rw [degree_2, Finsupp.weight_single, nsmul_eq_mul]
    exact valuation_scaling_identity_frobenius_twist_valuation_ideal_membership m 1 i
  have hs : ∀ a ∈ (X (index_pair_embedding_frobenius_twist_valuation_ideal_membership m i) ^ p ^ m :
      main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : κ => m + 1).support, a = Finsupp.single (index_pair_embedding_frobenius_twist_valuation_ideal_membership m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (index_pair_embedding_frobenius_twist_valuation_ideal_membership m i) ^ p ^ m, Submodule.mem_inf.2 ⟨mem_closed_superlevel_iff.2 fun a ha => ?_, mem_closed_sublevel_iff.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (index_pair_embedding_frobenius_twist_valuation_ideal_membership m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

theorem frobenius_twist_valuation_bound (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    conjugate_tau p (fun _ : ι => m + 1) K F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := weighted_degree_support.up_support_preimage
    (f := fun l => index_pair_embedding_frobenius_twist_valuation_ideal_membership m l) (e := fun _ => p ^ m)
    (fun l => frobenius_power_identity_frobenius_twist_valuation_ideal_membership m l) hb
  have hw : degree_2 p τ (weighted_degree_support.up (fun l => index_pair_embedding_frobenius_twist_valuation_ideal_membership m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    weighted_degree_support.finsupp_weight_up (fun l => valuation_scaling_identity_frobenius_twist_valuation_ideal_membership m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end T_structure_bundle

section frobenius
variable {p : ℕ} [Fact p.Prime]

def frobenius_iterate_composed_with_constant_coeff (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem frobenius_iterate_composed_constant_coeff_eval (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    frobenius_iterate_composed_with_constant_coeff R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem eval2_commutes_with_frobenius_rename {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    frobenius_iterate_composed_with_constant_coeff (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : ι => m + 1) K (y l)) P) =
      conjugate_tau p (fun _ : ι => m + 1) K (rename y (map (frobenius_iterate_composed_with_constant_coeff K m) P)) := by
  have h : (frobenius_iterate_composed_with_constant_coeff (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => teichm_ller_lift p (fun _ : ι => m + 1) K (y l)) =
      (conjugate_tau p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (frobenius_iterate_composed_with_constant_coeff K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, frobenius_iterate_composed_constant_coeff_eval, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, conjugate_tau, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', frobenius_iterate_composed_constant_coeff_eval, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, conjugate_tau, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem teichmuller_expansion_via_frobenius_rename {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    witt_denominator_power p K (m + 1) (β := β) den = conjugate_tau p _ K (rename Sum.inl (map (frobenius_iterate_composed_with_constant_coeff K m) den)) := by
  rw [← eval2_commutes_with_frobenius_rename m Sum.inl den, frobenius_iterate_composed_constant_coeff_eval, witt_denominator_power, witt_eval_hom_witt_vector_polynomial_idioms, MvPolynomial.algebraMap_eq, Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem teichmuller_on_variable_eq_frobenius_variable {α β : Type} (n : ℕ) (a : α) : localized_power p K n (β := β) a = conjugate_tau p _ K (X (.inl a)) := by
  rw [localized_power, conjugate_tau, aeval_X]

theorem frobenius_twist_eval2_compatibility {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k) (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    conjugate_tau p (fun _ : ι => m + 1) K (rename (y q) (map (frobenius_iterate_composed_with_constant_coeff K m) (Rel q))) ∈
      evaluation_submodule_bounded_height_framework p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : ι => m + 1) K (y q l)) (Rel q)) := by
  rw [← eval2_commutes_with_frobenius_rename, frobenius_iterate_composed_constant_coeff_eval]
  exact coeff_zero_pow_prime_membership m _ k q hk

theorem map_totalDegree_le_tower_exponential_bounds {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem variable_in_unit_module {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    conjugate_tau p (fun _ : ι => m + 1) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (τ l) := by
  have h := frobenius_twist_valuation_bound (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pull_constant_is_constant {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem pull_commutes_with_ghost_component {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (teichm_ller_lift p (fun _ : σ => n) K l) = teichm_ller_lift p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (teichm_ller_lift p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [teichm_ller_lift, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact ev_coeff _ _
  · simp only [teichm_ller_lift, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem pull_commutes_with_eval2 {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ) (P : MvPolynomial γ (WittVector p K)) :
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
    exact pull_commutes_with_ghost_component n e (y l)
end pull

section frame_span_set
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem finset_prod_valuation {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (b i)) : ∏ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_in_filtered_module_at_zero le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mem_set_mul_add_grade (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem product_difference_in_ideal {ι' : Type} {M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} (S : Finset ι') (f g : ι' → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) {c s : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (hg : ∀ i ∈ S, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hf' : ∀ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ S, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfg' : ∀ i ∈ S, f i - g i ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 s := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have h_bound_instance : ∏ i ∈ S, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (S.card * c) := by
      have := finset_prod_valuation S g (fun _ => c) hg'
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have e : f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i := by ring
    rw [e]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem ?_ ?_
    · refine mixed_submodule_monotone le_rfl ?_ (submodule_valuation_mul (ih hf' hg' hfg') (hf j (Finset.mem_insert_self j S)))
      push_cast
      linarith
    · refine mixed_submodule_monotone le_rfl ?_ (submodule_valuation_mul (hfg j (Finset.mem_insert_self j S)) h_bound_instance)
      push_cast
      linarith

theorem power_difference_in_ideal {M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} {x y : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c)
    (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine filter_monotone_in_gamma ?_ (mem_set_mul_add_grade (mem_set_mul_pow_grade hx i) (mem_set_mul_pow_grade hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

theorem span_mul_valuation_inequality {M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} {y : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {s t : ℝ} (hy : y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 s) :
    Submodule.span K {y} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 t ≤ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (submodule_valuation_mul hy hb)

theorem product_update_factorization_frobenius_twist_valuation_ideal_membership {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (j : ι') (y : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  have h1 : ∀ y' : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep,
      ∏ i, g i * Function.update z j y' i = g j * y' * ∏ i ∈ Finset.univ.erase j, g i * z i := by
    intro y'
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h1 y, h1 1]
  ring

theorem product_membership_with_partial_submodule_control {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep))
    (N Z : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) (g : ι' → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₁) (hg : ∀ i, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₂)
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ q : ι' → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep, (∀ i, z i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₁) → (∀ i ∈ S, z i ∈ (V i ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) →
      (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈ (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    refine submodule_in_filtered_product_nonneg (by simpa using hA) (Submodule.mem_sup_left (one_point_weighted_sum_probabilistic_independence_bounds z fun i => hz i ?_))
    exact Finset.notMem_empty i
  | insert j S hj ih =>
    intro z hz₁ h_witness_4 hzV
    have hφ : ∏ i, g i * Function.update z j 1 i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := finset_prod_valuation Finset.univ (fun i => g i * Function.update z j 1 i) (fun _ => c₂ + c₁) fun i _ => by
        refine mem_set_mul_add_grade (hg i) ?_
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          exact one_in_filtered_module_at_zero hc₁
        · rw [Function.update_of_ne hij]
          exact hz₁ i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rwa [add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have key : z j * ∏ i, g i * Function.update z j 1 i ∈
        (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)) := by
      refine Submodule.mul_induction_on (C := fun y => y * ∏ i, g i * Function.update z j 1 i ∈
          (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
        (h_witness_4 j (Finset.mem_insert_self j S)) (fun v boolean_component_weight b hb => ?_) (fun x y hx hy => ?_)
      · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 boolean_component_weight
        have e : (v₁ + n₁) * b * ∏ i, g i * Function.update z j 1 i =
            (v₁ * ∏ i, g i * Function.update z j 1 i) * b + (n₁ * ∏ i, g i * Function.update z j 1 i) * b := by
          ring
        rw [e]
        refine add_mem ?_ ?_
        · have h1 : v₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
            rw [← product_update_factorization_frobenius_twist_valuation_ideal_membership]
            refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hV i hv₁
              · rw [Function.update_of_ne hij]
                exact hz₁ i
            · have hij : i ≠ j := fun h => hj (h ▸ hi)
              rw [Function.update_of_ne hij]
              exact h_witness_4 i (Finset.mem_insert_of_mem hi)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hv₁
              · rw [Function.update_of_ne hij]
                exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
          refine mixed_submodule_monotone le_rfl ?_ (submodule_valuation_mul h1 hb)
          rw [hcard]
          linarith
        · have h2 : n₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
            mixed_submodule_monotone le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
          refine mixed_submodule_monotone le_rfl ?_ (submodule_valuation_mul h2 hb)
          rw [hcard]
          linarith
      · rw [add_mul]
        exact add_mem hx hy
    have e : ∏ i, g i * z i = z j * ∏ i, g i * Function.update z j 1 i := by
      rw [← product_update_factorization_frobenius_twist_valuation_ideal_membership, Function.update_eq_self]
    rw [e]
    exact key

theorem product_membership_uniform_submodule_bound {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep))
    (N Z : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) (g z : ι' → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₁) (hg : ∀ i, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₂)
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ q : ι' → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (hz₁ : ∀ i, z i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := product_membership_with_partial_submodule_control V N Z g hc hc₁ hc₂ hV hg one_point_weighted_sum_probabilistic_independence_bounds Finset.univ z hz₁ (fun i _ => hz i)
    (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  refine mixed_submodule_monotone le_rfl (le_of_eq ?_) h
  ring
end frame_span_set

end bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership

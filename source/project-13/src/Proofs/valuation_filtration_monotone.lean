import Proofs.witt_vector_filtration_poly
import Proofs.iterated_map_product_bound
import Proofs.witt_vector_truncation_valuation

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

variable {p : ℕ} [Fact p.Prime]

private def sum_inr_inl_embedding {ι ι' : Type} (n : ℕ) (f : ι → ι') (v : tree_node_tree_pullback_submodule fun _ : ι => n) :
    tree_node_tree_pullback_submodule fun _ : ι' => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

private theorem reindex_finsupp_injective {ι ι' : Type} (n : ℕ) {f : ι → ι'} (hf : Function.Injective f) :
    Function.Injective (sum_inr_inl_embedding n f) := by
  rintro ⟨⟨a, j⟩, hj⟩ ⟨⟨b, l⟩, hl⟩ h
  have h' := congrArg Subtype.val h
  simp only [sum_inr_inl_embedding, Prod.mk.injEq] at h'
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  exact ⟨hf h'.1, h'.2⟩

omit [Fact p.Prime] in
private theorem witt_map_domain_scaling {ι ι' : Type} (n : ℕ) (f : ι → ι') (a : grid_index_type fun _ : ι => n) :
    degree_2 p 1 (Finsupp.mapDomain (sum_inr_inl_embedding n f) a) = degree_2 p 1 a := by
  simp only [degree_2, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

omit [Fact p.Prime] in
private theorem valuation_lattice_monotone_injective (K : Type) [Field K] (n : ℕ) {κ κ' S : Type} [CommRing S]
    [Algebra K S] (f : κ → κ') (hf : Function.Injective f) (r : tree_lift_data p κ S) (r' : tree_lift_data p κ' S)
    (h : ∀ i, r' (f i) = r i) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 a ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 b).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ' => n) K 1 a' ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ' => n) K 1 b').map
        (ev K (fun _ : κ' => n) r').toLinearMap := by
  classical
  rintro _ ⟨P, hP, rfl⟩
  have hsupp := support_rename_of_injective (f := sum_inr_inl_embedding n f) (p := P) (reindex_finsupp_injective n hf)
  obtain ⟨h1, h2⟩ := hP
  refine ⟨rename (sum_inr_inl_embedding n f) P, ⟨?_, ?_⟩, ?_⟩
  · simp only [SetLike.mem_coe, weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at h1 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have h_aeval_invariance := h1 he
    simp only [Set.mem_ofPred_eq, witt_map_domain_scaling] at h_aeval_invariance ⊢
    exact ha.trans h_aeval_invariance
  · simp only [SetLike.mem_coe, weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at h2 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have h2_applied := h2 he
    simp only [Set.mem_ofPred_eq, witt_map_domain_scaling] at h2_applied ⊢
    exact h2_applied.trans hb
  · simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
    exact congrArg (fun g => aeval g P) (funext fun v => by simp [sum_inr_inl_embedding, h])

section has_rational_expansion
variable {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

private theorem witt_vector_norm_subadditivity (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (a b : ℝ) :
    witt_vector_weight_submodule p K n w a * witt_vector_weight_submodule p K n w b ≤ witt_vector_weight_submodule p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (sl_condition p K n η S w).2.2.1 a b _ _ hy hz

private theorem valuation_module_product (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S)
    (M : Submodule K S) {a b : ℝ} {y z : S} (hy : y ∈ M * witt_vector_weight_submodule p K n w a)
    (hz : z ∈ witt_vector_weight_submodule p K n w b) : z * y ∈ M * witt_vector_weight_submodule p K n w (a + b) := by
  have h1 : z * y ∈ witt_vector_weight_submodule p K n w b * (M * witt_vector_weight_submodule p K n w a) := Submodule.mul_mem_mul hz hy
  rw [mul_left_comm] at h1
  have h2 : witt_vector_weight_submodule p K n w b * witt_vector_weight_submodule p K n w a ≤ witt_vector_weight_submodule p K n w (a + b) := by
    rw [add_comm a b]
    exact witt_vector_norm_subadditivity sl_condition w b a
  exact mul_le_mul' le_rfl h2 h1

private theorem valuation_module_antitone (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S)
    {M M' : Submodule K S} {a b : ℝ} (hM : M ≤ M') (hab : a ≤ b) :
    M * witt_vector_weight_submodule p K n w a ≤ M' * witt_vector_weight_submodule p K n w b :=
  mul_le_mul' hM ((sl_condition p K n η S w).1 hab)

private theorem predicate_monotone_real_bound (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c c' : ℝ}
    (hc : c ≤ c') {a : WittVector p S} (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) : coeff_bound_witt_vector_valuation_filtration_2 p K n w c' a := by
  intro j hj
  refine (sl_condition p K n η S w).1 ?_ (ha j hj)
  gcongr

private theorem norm_map_le_x (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (b : WittVector p K) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w 0 (WittVector.map (algebraMap K S) b) := by
  intro j _
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (sl_condition p K n η S w).2.1

private theorem witt_vector_approximation_pow (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c : ℕ}
    {a : WittVector p S} (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) (e : ℕ) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w (e * c : ℕ) (a ^ e) := by
  obtain ⟨-, -, -, -, hint, -, hmul, -⟩ := sl_condition p K n η S w
  induction e with
  | zero => simpa using hint 1
  | succ e ih =>
    rw [pow_succ, show (e + 1) * c = e * c + c by ring]
    exact hmul _ _ _ _ ih ha

private theorem valuation_filter_mv_poly_eval (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {ι : Type}
    {c d : ℕ} (x : ι → WittVector p S) (hx : ∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K n w c (x l))
    (f : MvPolynomial ι (WittVector p K)) (hf : f.totalDegree ≤ d) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w (d * c : ℕ) (witt_vector_eval_hom p K x f) := by
  classical
  obtain ⟨-, -, -, -, hint, bound_add_diophantine_approximation_bounds_7, hmul, -⟩ := sl_condition p K n η S w
  have house_zero_eq_zero_house_function_and_theta_polynomials : coeff_bound_witt_vector_valuation_filtration_2 p K n w (d * c : ℕ) 0 :=
    predicate_monotone_real_bound sl_condition w (by positivity) (by simpa using hint 0)
  rw [witt_vector_eval_hom, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_induction _ (coeff_bound_witt_vector_valuation_filtration_2 p K n w (d * c : ℕ)) (fun a b ha hb => (bound_add_diophantine_approximation_bounds_7 _ a b ha hb).1)
    house_zero_eq_zero_house_function_and_theta_polynomials fun s hs => ?_
  have key : ∀ t : Finset ι, coeff_bound_witt_vector_valuation_filtration_2 p K n w ((∑ i ∈ t, s i) * c : ℕ) (∏ i ∈ t, x i ^ s i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hint 1
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, add_mul]
      exact hmul _ _ _ _ (witt_vector_approximation_pow sl_condition w (hx a) (s a)) ih
  have h1 := hmul 0 _ _ _ (by simpa using norm_map_le_x sl_condition w (f.coeff s)) (key s.support)
  refine predicate_monotone_real_bound sl_condition w ?_ h1
  have hs' : (∑ i ∈ s.support, s i) ≤ d := (le_totalDegree hs).trans hf
  have : (∑ i ∈ s.support, s i) * c ≤ d * c := Nat.mul_le_mul_right c hs'
  exact_mod_cast (by omega : 0 + (∑ i ∈ s.support, s i) * c ≤ d * c)

end has_rational_expansion

omit [Fact p.Prime] in
private theorem pderiv_total_degree_bound_witt_vector_valuation_filtration_3_3 {σ R : Type} [CommRing R] (P : MvPolynomial σ R) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _)
    |>.trans' (Finset.sum_le_sum fun j _ => by simp)

omit [Fact p.Prime] in
private theorem index_bound_double_sum {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (I : grid_index_type fun _ : κ => m + 1) : 2 * ∑ a, level_weight p I a ≤ index p m Γ I := by
  simp only [level_weight, index, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hj : v.1.2 < m + 1 := v.2
  have h2 : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := by gcongr

omit [Fact p.Prime] in
private theorem ev_coeff_expand_support {m : ℕ} {ι κ S : Type} [CommRing S]
    (y : tree_lift_data p ι (computable_with_exp_bound S fun _ : κ => m + 1)) (P : computable_with_exp_bound S fun _ : ι => m + 1)
    (I : grid_index_type fun _ : κ => m + 1) :
    (ev S (fun _ : ι => m + 1) y P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S (fun _ : ι => m + 1) y (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  have h : monomial I' (P.coeff I') = P.coeff I' • monomial I' (1 : S) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

private theorem nat_pow_inequality_witt_vector_valuation_filtration_3 (c k : ℕ) :
    (c + k + 2) ^ 6 + (k * c + c) * k + (c + k + 2) ^ 4 ≤ (c + k + 2) ^ 10 := by
  set N := c + k + 2 with hN
  have h2 : 2 ≤ N := by omega
  have e1 : (k * c + c) * k ≤ N ^ 6 := by
    have : (k * c + c) * k = (k + 1) * c * k := by ring
    rw [this]
    calc (k + 1) * c * k ≤ N * N * N := by gcongr <;> omega
      _ = N ^ 3 := by ring
      _ ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e2 : N ^ 4 ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have eval_rename_sum_inr_eq_aeval_map : 3 * N ^ 6 ≤ N ^ 10 := by
    have : 3 ≤ N ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
    calc 3 * N ^ 6 ≤ N ^ 4 * N ^ 6 := Nat.mul_le_mul_right _ this
      _ = N ^ 10 := by ring
  omega

private theorem nat_trichotomy_bound {q θ t k a b u i s : ℕ} (hq : 0 < q) (main_approximation_existence_e7_padic_matrix_and_dense_action : t ≤ k)
    (hab : a + b ≤ i + s + u)
    (hi : i < (θ + 1) * q) (hs : s + 3 * q ≤ t * q) :
    q ≤ u ∨ (b + q ≤ t * q ∧ a ≤ (θ + k + 1) * q) ∨ a < θ * q := by
  have hk : t * q ≤ k * q := Nat.mul_le_mul_right q main_approximation_existence_e7_padic_matrix_and_dense_action
  have e1 : (θ + 1) * q = θ * q + q := by ring
  have e2 : (θ + k + 1) * q = θ * q + k * q + q := by ring
  rw [e1] at hi
  rw [e2]
  omega

theorem main_result_combined_witt_vector_valuation_filtration_3_3 : main_result_combined_witt_vector_valuation_filtration_3_2 := by
  intro sl_condition hB hT hS p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v A w 𝔅 I hΓ hk main_approximation_existence_e7_padic_matrix_and_dense_action
    hρ hQ hxv hg ideal_restriction_norm_bound add_order_eq_n hI hA
  have zero_character_bounded_denominator : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have q_ne_zero_x : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast zero_character_bounded_denominator
  rw [hT p m Γ θ k ((c + k + 2) ^ 4) K S σ ν κ η ρ Q x g v w I hΓ hk hρ hQ hg hI,
    ev_coeff_expand_support]
  refine Submodule.sum_mem _ fun I' _ => ?_
  have hsub := hS p m Γ θ c k K S σ ν κ η ρ x v A w I' I hΓ hk hρ hxv hI
  obtain ⟨-, -, -, -, hint, bound_add_diophantine_approximation_bounds_7, hmul, diophantine_last⟩ := sl_condition p K (m + 1) η S w
  have hτ : ∀ i, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((k * c + c : ℕ) : ℝ) (partial_derivative_matrix_product p ρ x v A i) := by
    intro i
    unfold partial_derivative_matrix_product
    refine Finset.sum_induction _ (coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((k * c + c : ℕ) : ℝ))
      (fun a b ha hb => (bound_add_diophantine_approximation_bounds_7 _ a b ha hb).1)
      (predicate_monotone_real_bound sl_condition w (by positivity) (by simpa using hint 0)) fun l _ => ?_
    exact hmul (k * c) c _ _ (valuation_filter_mv_poly_eval sl_condition w x (fun l => (hxv l).1) _
      ((pderiv_total_degree_bound_witt_vector_valuation_filtration_3_3 _ _).trans (hρ i.1))) ((hxv l).2 i.2)
  have index_bound_double_sum_2 := index_bound_double_sum (p := p) hΓ I
  have hsplit := Finset.sum_compl_add_sum A (fun a => level_weight p I a)
  have h_mul_le_pow : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have e1 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have e2 : (θ + k + 1) * p ^ m = θ * p ^ m + k * p ^ m + p ^ m := by ring
  have h_sum_log_bound : ((c + k + 2) ^ 6 : ℕ) + ((k * c + c) * k : ℕ) + ((c + k + 2) ^ 4 : ℕ) ≤
      ((c + k + 2) ^ 10 : ℕ) := nat_pow_inequality_witt_vector_valuation_filtration_3 c k
  have h_expr : (((c + k + 2) ^ 6 : ℕ) : ℝ) + ((k * c + c : ℕ) : ℝ) * k +
      (((c + k + 2) ^ 4 : ℕ) : ℝ) ≤ (((c + k + 2) ^ 10 : ℕ) : ℝ) := by exact_mod_cast h_sum_log_bound
  rw [← LinearMap.mulLeft_apply (R := K) (A := S), ← Submodule.mem_comap]
  refine SetLike.le_def.mp (iSup₂_le fun U hU => ?_) hsub
  intro e he
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
  obtain ⟨extension_defect, threshold_bound_indexing_construction⟩ := hU
  have h_upper_bound_2 : U ≤ k * p ^ m := by omega
  have ratio_upper_bound : (U : ℝ) / (p : ℝ) ^ m ≤ k := by
    rw [div_le_iff₀ q_ne_zero_x]
    exact_mod_cast h_upper_bound_2
  have e_in_filter_submodule : e ∈ witt_vector_weight_submodule p K (m + 1) w (((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) +
      (((c + k + 2) ^ 4 : ℕ) : ℝ)) := by
    refine (mul_le_mul' ?_ le_rfl |>.trans (witt_vector_norm_subadditivity sl_condition w _ _)) he
    exact (Submodule.map_mono inf_le_right).trans (diophantine_last _ _ _ _ hτ)
  have h_mul_le_6 : ((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) ≤ ((k * c + c : ℕ) : ℝ) * k :=
    mul_le_mul_of_nonneg_left ratio_upper_bound (by positivity)
  rcases nat_trichotomy_bound zero_character_bounded_denominator main_approximation_existence_e7_padic_matrix_and_dense_action extension_defect hI hA with h1 | ⟨h2, h3⟩ | h3
  ·
    have h_index_bound : index p m Γ I' ≤ (θ + k + 1) * p ^ m := by omega
    have hc := hB p m Γ θ c k ((θ + k + 1) * p ^ m) K S σ ν η ρ Q x g w I' hΓ hk hQ
      (fun l => (hxv l).1) hg h_index_bound
    have coroot_commutes_with_other_e : e ∈ eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : ν × Option A =>
        i.2.elim (witt_vector_eval_hom p K x (ρ i.1)) fun a => ∑ l, witt_vector_eval_hom p K x (pderiv l (ρ i.1)) * v l a) *
        witt_vector_weight_submodule p K (m + 1) w (((c + k + 2) ^ 4 : ℕ) : ℝ) := by
      have hinj : Function.Injective (fun i : ν × A => (i.1, (some i.2 : Option A))) := by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        rw [h.1, h.2]
      have h_one_le_u_div : (1 : ℝ) ≤ (U : ℝ) / (p : ℝ) ^ m := by
        rw [le_div_iff₀ q_ne_zero_x, one_mul]
        exact_mod_cast h1
      have hle : bounded_submodule_from_evaluation p m ρ x v A U ≤ eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : ν × Option A =>
          i.2.elim (witt_vector_eval_hom p K x (ρ i.1)) fun a =>
            ∑ l, witt_vector_eval_hom p K x (pderiv l (ρ i.1)) * v l a) := by
        unfold bounded_submodule_from_evaluation eigenform_submodule_witt_vector_valuation_filtration_3
        exact valuation_lattice_monotone_injective K (m + 1) _ hinj (partial_derivative_matrix_product p ρ x v A) _
          (fun i => by simp [partial_derivative_matrix_product]) h_one_le_u_div ratio_upper_bound
      exact valuation_module_antitone sl_condition w hle le_rfl he
    have := valuation_module_product sl_condition w _ coroot_commutes_with_other_e hc
    refine valuation_module_antitone sl_condition w le_sup_right ?_ this
    have h0 : (0 : ℝ) ≤ ((k * c + c : ℕ) : ℝ) * k := by positivity
    linarith
  ·
    have hc := add_order_eq_n I' h3 h2
    have := valuation_module_product sl_condition w _ hc e_in_filter_submodule
    rw [mul_comm e] at this
    refine valuation_module_antitone sl_condition w ?_ ?_ this
    · refine le_trans ?_ le_sup_right
      exact valuation_lattice_monotone_injective K (m + 1) (fun i : ν => (i, (none : Option A)))
        (fun i j h => (Prod.mk.inj h).1) _ _ (fun i => by simp) le_rfl le_rfl
    · linarith
  ·
    have hc := ideal_restriction_norm_bound I' h3
    have := valuation_module_product sl_condition w _ hc e_in_filter_submodule
    rw [mul_comm e] at this
    exact valuation_module_antitone sl_condition w le_sup_left (by linarith) this

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

namespace index_sum_polynomial_inequalities

theorem sum_equals_finsupp_weight_finsupp_weight_graded_submodule {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : grid_index_type dep) :
    ∑ l, level_weight p b l = Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) b := by
  simp only [level_weight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem index_lower_bound_index_sum_polynomial_inequalities {p m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : grid_index_type fun _ : κ => m + 1) :
    (Γ - 2 * m) * ∑ l, level_weight p I l ≤ index p m Γ I := by
  rw [sum_equals_finsupp_weight_finsupp_weight_graded_submodule]
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have boolean_component_weight : v.1.2 < m + 1 := v.2
  calc (Γ - 2 * m) * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * (Γ - 2 * m)) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem polynomial_system_property {s r : ℕ} {φ : Type} (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) {p m W T θ g : ℕ}
    (hnum : P.parameter_constraints_structure_lattice_approximation_construction W T θ g)
    (I : grid_index_type fun _ : Fin (s + r) => m + 1) (hN : ∑ k, level_weight p I k ≤ ((s + r - 1) * T + 3) * p ^ m) :
    P.index_trichotomy p m T P.j₁ I := by
  obtain ⟨hj1, hjs, -, -, -, -, a, ha, hG⟩ := hnum
  unfold elimination_data_witt_vector_valuation_filtration_3.index_trichotomy
  by_cases h1 : ∃ k, T * p ^ m ≤ level_weight p I k
  · exact Or.inl h1
  by_cases h2 : ∑ k : Fin (s + r) with P.j₁ ≤ k.val,
      level_weight p I k + P.y P.j₁ * p ^ m < (s + r - P.j₁) * T * p ^ m
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  push Not at h1 h2
  set q := p ^ m with hq
  set L := Finset.univ.filter fun k : Fin (s + r) => k.val < P.j₁ with hL
  set U := Finset.univ.filter fun k : Fin (s + r) => P.j₁ ≤ k.val with hU
  have hLc : L.card = P.j₁ := by rw [hL, Fin.card_filter_val_lt]; omega
  have h_intro_43 : U = Finset.univ.filter fun k : Fin (s + r) => ¬ k.val < P.j₁ := by
    rw [hU]; simp only [not_lt]
  have hUc : U.card = s + r - P.j₁ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (s + r))))
      (fun k : Fin (s + r) => k.val < P.j₁)
    rw [← hL, ← h_intro_43, hLc, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsplit : ∑ k ∈ L, level_weight p I k + ∑ k ∈ U, level_weight p I k = ∑ k, level_weight p I k := by
    rw [h_intro_43, hL]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  set X : ℤ := ∑ k ∈ L, ((T * q : ℕ) - (level_weight p I k : ℤ)) with h_ratio_quantity_eq
  have hX : X = (P.j₁ : ℤ) * T * q - ∑ k ∈ L, (level_weight p I k : ℤ) := by
    rw [h_ratio_quantity_eq, Finset.sum_sub_distrib, Finset.sum_const, hLc]; push_cast; ring
  have h_exp_le_x : ((T : ℤ) - 3 - P.y P.j₁) * q ≤ X := by
    have e1 : ((∑ k ∈ L, level_weight p I k : ℕ) : ℤ) + ((∑ k ∈ U, level_weight p I k : ℕ) : ℤ) =
        ((∑ k, level_weight p I k : ℕ) : ℤ) := by
      exact_mod_cast hsplit
    have e2 : ((s + r - P.j₁) * T * q : ℕ) ≤ ((∑ k ∈ U, level_weight p I k + P.y P.j₁ * q : ℕ) : ℤ) := by
      exact_mod_cast h2
    have eval_rename_sum_inr_eq_aeval_map : ((∑ k, level_weight p I k : ℕ) : ℤ) ≤ (((s + r - 1) * T + 3) * q : ℕ) := by exact_mod_cast hN
    have c1 : ((s + r - P.j₁ : ℕ) : ℤ) = (s : ℤ) + r - P.j₁ := by
      push_cast [show P.j₁ ≤ s + r by omega]; ring
    have c2 : ((s + r - 1 : ℕ) : ℤ) = (s : ℤ) + r - 1 := by
      push_cast [show 1 ≤ s + r by omega]; ring
    push_cast [c1, c2] at e1 e2 eval_rename_sum_inr_eq_aeval_map
    rw [hX]
    linarith
  have hsum : ∑ k, ((P.σ P.j₁ k : ℤ) * level_weight p I k) =
      (T * q : ℤ) * ∑ k, (P.σ P.j₁ k : ℤ) - ∑ k,
          (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (level_weight p I k : ℤ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; push_cast; ring_nf
  have ideal_restriction_norm_bound : (a : ℤ) * X ≤ ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (level_weight p I k : ℤ)) := by
    have hnn : ∀ k, (0 : ℤ) ≤ (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (level_weight p I k : ℤ)) := fun k => by
      have := h1 k; push_cast; nlinarith
    calc (a : ℤ) * X = ∑ k ∈ L, (a : ℤ) * ((T * q : ℕ) - (level_weight p I k : ℤ)) := by
          rw [h_ratio_quantity_eq, Finset.mul_sum]
      _ ≤ ∑ k ∈ L, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (level_weight p I k : ℤ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k.val < P.j₁ := (Finset.mem_filter.1 hk).2
        have := h1 k
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha k hk') (by push_cast; linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have zero_character_bounded_denominator : (0 : ℤ) ≤ q := by positivity
  have h3 : (a : ℤ) * (((T : ℤ) - 3 - P.y P.j₁) * q) ≤ a * X := mul_le_mul_of_nonneg_left h_exp_le_x ha0
  have hG' : ((T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a : ℕ) : ℤ) * q ≤
      ((P.G P.j₁ + T * a : ℕ) : ℤ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hG) zero_character_bounded_denominator
  zify
  push_cast at hG' hsum ideal_restriction_norm_bound ⊢
  rw [hsum]
  linarith

theorem sum_bound_from_index_bound {p m D T Γ θ' n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (hD : D + 1 ≤ T)
    (hΓ : Γ = gamma_bound m D n) (hθ : θ' ≤ theta_prime_bound_witt_vector_valuation_filtration_3_3 m D n) (I : grid_index_type fun _ : κ => m + 1)
    (hI : index p m Γ I < (θ' + 1) * p ^ m) : ∑ k, level_weight p I k ≤ ((n - 1) * T + 3) * p ^ m := by
  set E := (n - 1) * (D + 1) with hE
  have hsplit : 2 * m * (E + 3) = 2 * m * (E + 2) + 2 * m := by ring
  have hG : Γ - 2 * m = 2 * m * (E + 2) + 2 := by
    rw [hΓ, gamma_bound, ← hE, hsplit]; omega
  have hlast : θ' + 1 ≤ (E + 3) * (Γ - 2 * m) := by
    have h0 : θ' + 1 ≤ Γ * (E + 1) + 1 := by
      have : theta_prime_bound_witt_vector_valuation_filtration_3_3 m D n = Γ * (E + 1) := by rw [theta_prime_bound_witt_vector_valuation_filtration_3_3, hΓ]
      omega
    have h_step_infimum : Γ = 2 * m * (E + 3) + 2 := by rw [hΓ, gamma_bound]
    rw [hG]
    refine h0.trans ?_
    rw [h_step_infimum]
    nlinarith
  have h1 := index_lower_bound_index_sum_polynomial_inequalities (p := p) (Γ := Γ) I
  have h2 : (Γ - 2 * m) * ∑ k, level_weight p I k < (Γ - 2 * m) * ((E + 3) * p ^ m) := by
    calc (Γ - 2 * m) * ∑ k, level_weight p I k < (θ' + 1) * p ^ m := lt_of_le_of_lt h1 hI
      _ ≤ (E + 3) * (Γ - 2 * m) * p ^ m := Nat.mul_le_mul_right _ hlast
      _ = (Γ - 2 * m) * ((E + 3) * p ^ m) := by ring
  have h3 := (Nat.lt_of_mul_lt_mul_left h2).le
  refine h3.trans (Nat.mul_le_mul_right _ ?_)
  have : E ≤ (n - 1) * T := Nat.mul_le_mul_left _ hD
  omega

theorem power_inequality_cubic_quintic {g k θ' : ℕ} (hk : θ' ≤ k) : (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : θ' + 1 ≤ (g + k + 2) ^ 2 := le_trans (by omega : θ' + 1 ≤ g + k + 2)
      (Nat.le_self_pow (by norm_num) _)
  calc (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 3 * (g + k + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (g + k + 2) ^ 5 := by rw [← pow_add]

end index_sum_polynomial_inequalities

open index_sum_polynomial_inequalities in
theorem main_theorem_assembly_witt_vector_valuation_filtration_3 : index_sum_polynomial_inequalities := by
  intro sl_condition h_local_bound a_in_o h_intro_15 hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 hC hΓ hθ hk
      h_forall_b_y I hI
  have hjs : P.j₁ ≤ s := hC.lattice_invariant_bounds.2.1
  obtain ⟨M, -, h_span_insert, h_last_4⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨P.j₁, by omega⟩ hC
  have h_std_index_eq : P.scaled_matrix_column_entry z P.j₁ * M = 1 := h_span_insert
  have h_two_m_plus_one_le_gamma : 2 * m + 1 ≤ Γ := by
    have : 2 * m ≤ 2 * m * ((s + r - 1) * (D + 1) + 3) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hΓ, gamma_bound]; omega
  obtain ⟨height_bound_exponent_core_height_inequality, combined_geometry_hyp, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h_local_bound p m Γ K (Fin (s + r)) (Fin s ⊕ Fin r) (by omega)
  have h_approx_cond_2 : (shift p m z.x Q).coeff I = (edge_point p m z.x (P.scaled_matrix_column_entry z P.j₁ * M) Q).coeff I := by
    rw [h_std_index_eq, a_in_o]
  rw [h_approx_cond_2, (homogeneous_form_eval_diophantine_approximation_main_2 S M I).1 _ z.x (P.scaled_matrix_column_entry z P.j₁) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h0 : height_bound_exponent_core_height_inequality I' I = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h0)
  obtain ⟨-, -, hind⟩ := combined_geometry_hyp I' I b hb
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hmem : (edge_point p m z.x (P.scaled_matrix_column_entry z P.j₁) Q).coeff I' ∈ 𝔅 :=
    h_forall_b_y ⟨I', hI', polynomial_system_property P hC.lattice_invariant_bounds I' (sum_bound_from_index_bound hC.degree_lt hΓ hθ I' hI'), rfl⟩
  have h_mem_ideal_4 : ∑ l, level_weight p I l ≤ (θ' + 1) * p ^ m := by
    have := index_lower_bound_index_sum_polynomial_inequalities (p := p) (Γ := Γ) I
    have h1 : 1 ≤ Γ - 2 * m := by omega
    nlinarith
  have hd : height_bound_exponent_core_height_inequality I' I ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((θ' + 1 : ℕ) : ℝ) := by
    refine h_intro_15 p m K (Fin (s + r) × (Fin s ⊕ Fin r)) (height_bound_exponent_core_height_inequality I' I) (θ' + 1) fun b' hb' => ?_
    obtain ⟨-, h_const_apply, -⟩ := combined_geometry_hyp I' I b' hb'
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [h_const_apply] using h_mem_ideal_4
  have hJ1 : ev K _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) (height_bound_exponent_core_height_inequality I' I) ∈
      witt_vector_weight_submodule p K (m + 1) (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) ((θ' + 1 : ℕ) : ℝ) :=
    Submodule.mem_map_of_mem hd
  have hJ2 := (sl_condition p K (m + 1) η S w).2.2.2.2.2.2.2 _
      (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2)
    ((g + 2) ^ 3) ((θ' + 1 : ℕ) : ℝ) (fun q => h_last_4 q.1 q.2) hJ1
  have hle : (((g + 2) ^ 3 : ℕ) : ℝ) * ((θ' + 1 : ℕ) : ℝ) ≤ (((g + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast power_inequality_cubic_quintic (by omega)
  exact Submodule.mul_mem_mul hmem ((sl_condition p K (m + 1) η S w).1 hle hJ2)

end bounded_height_framework.witt_vector_valuation_filtration

end

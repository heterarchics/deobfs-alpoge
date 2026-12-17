module
public import Proofs.rational_approx_witt_vector

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.height_bound_implications.Core

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem norm_monotone_upper_witt_vector_filtration_and_weighted_graded {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : witt_mv_polynomial K n ι} (h : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω x)
    (hxy : x ≤ y) : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω y :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hxy

private theorem norm_product_bound_witt_vector_filtration_and_weighted_graded {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → witt_mv_polynomial K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (d i)) : ∏ i ∈ s, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem norm_submodule_mul_bound {ι : Type} {M : Submodule K (witt_mv_polynomial K n ι)} {c c' : ℝ} {x y : witt_mv_polynomial K n ι}
    (hx : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c') : x * y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

private theorem witt_poly_norm_monotone {ι κ : Type} (r : tree_truncation_data p κ (witt_mv_polynomial K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') : evaluation_submodule_bounded_height_framework p K n b r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ≤ evaluation_submodule_bounded_height_framework p K n k r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => norm_monotone_upper_witt_vector_filtration_and_weighted_graded h (by exact_mod_cast hb)))
    fun _ h => norm_monotone_upper_witt_vector_filtration_and_weighted_graded h hc

private theorem witt_poly_trunc_norm_monotone {ι κ : Type} (r : tree_truncation_data p κ (witt_mv_polynomial K n ι)) (t : ℝ) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') : perturbed_point p K n t b r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ≤ perturbed_point p K n t k r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => norm_monotone_upper_witt_vector_filtration_and_weighted_graded h (by exact_mod_cast hb)))
    fun _ h => norm_monotone_upper_witt_vector_filtration_and_weighted_graded h hc

private def embed_option_sigma {ι : Type} (l : ι) (j : ℕ) (h : j < n) : tree_node_tree_pullback_submodule fun _ : ι => n := ⟨(l, j), h⟩

private theorem witt_poly_coeff_zero_norm_bound {ι : Type} (hn : 0 < n) (l : ι) :
    (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 = (X (embed_option_sigma l 0 hn) : witt_mv_polynomial K n ι) := dif_pos hn
  rw [hu, X_pow_eq_monomial]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), dual_vector_sum_formula, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [monomial_weight, embed_option_sigma, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

private theorem witt_poly_sum_inl_coeff {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((teichm_ller_lift p (fun _ : α => n) K a).coeff j) =
      (teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (teichm_ller_lift p (fun _ : α => n) K a).coeff j = X (embed_option_sigma a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (teichm_ller_lift p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

private def witt_frobenius_norm_map (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

private theorem witt_frobenius_norm_map_eval {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    witt_frobenius_norm_map p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

private theorem mv_poly_witt_norm_bound [CharP K p] {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) : witt_denominator_power p K n (β := β) den ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 N := by
  have key : witt_denominator_power p K n (β := β) den = ((witt_frobenius_norm_map p n (witt_mv_polynomial K n (α ⊕ β))).comp
      (witt_eval_hom_witt_vector_polynomial_idioms p K fun a => teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, witt_eval_hom_witt_vector_polynomial_idioms, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((witt_frobenius_norm_map p n (witt_mv_polynomial K n (α ⊕ β))).comp (WittVector.map (algebraMap K (witt_mv_polynomial K n (α ⊕ β)))))
      (den.coeff m) = algebraMap K (witt_mv_polynomial K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, witt_frobenius_norm_map_eval, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (norm_monotone_upper_witt_vector_filtration_and_weighted_graded (norm_product_bound_witt_vector_filtration_and_weighted_graded _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_poly_coeff_zero_norm_bound (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

theorem main_approximation_lemma_witt_vector_filtration_and_weighted_graded_3 : main_approximation_lemma_witt_vector_filtration_and_weighted_graded_2 := by
  intro n k θ a p _ K _ _ α β _ _ den num T P R u₀ _ collective_hypotheses_height_bound_implications iterated_exp_hyp hn hθ hden hnum _ spec hP hR hV E k' hE hk' X hX
  obtain ⟨c, rfl⟩ : ∃ c, θ = c + 1 := ⟨θ - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (a + (c + 1)) * (k + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = n * (b - (c + 1)) * (c + 1) := ⟨_, rfl⟩
  have hloc : product_formula_nktheta n k (c + 1) a = n * b * (c + 1) := by rw [product_formula_nktheta, hb]
  have total_coeff_degree : expanded_product_formula n k (c + 1) a =
      (k + 2) * (b * (n * k + 1)) + a + (a + (c + 1)) * k + (n * k + k + 2) * (c + 1) := by rw [expanded_product_formula, hb]
  rw [total_coeff_degree] at hk'
  have theta_shift_ne_zero : c + 1 ≤ b := by
    rw [hb]
    exact le_trans (Nat.le_add_left _ a) (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  have hbc : b ≤ b * (n * k + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos _)
  have computable_expression : e ≤ E := by
    rw [he]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) ?_
    rw [← hloc]
    exact hE
  have val_transform_under_rational_map : k * (n * (b - (c + 1))) * (c + 1) + (E - e) * k = k * E := by
    have h1 : k * (n * (b - (c + 1))) * (c + 1) = k * e := by rw [he]; ring
    rw [h1, mul_comm (E - e) k, ← Nat.mul_add, Nat.add_sub_cancel' computable_expression]
  have h2 : (n * k + k + 2) * (c + 1) = (n * k + k + 1) * (c + 1) + (c + 1) := by ring
  have hU : localized_power p K n (β := β) u₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 := witt_poly_coeff_zero_norm_bound (p := p) (K := K) hn (Sum.inl u₀ : α ⊕ β)
  have h_clearable_product : witt_denominator_power p K n (β := β) den ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := mv_poly_witt_norm_bound hn hden
  have pullback_pos_def_instance : localized_power p K n (β := β) u₀ = pull p K n Sum.inl ((teichm_ller_lift p (fun _ : α => n) K u₀).coeff 0 ^ p ^ (n - 1)) := by
    show (teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl u₀)).coeff 0 ^ p ^ (n - 1) = _
    rw [map_pow, witt_poly_sum_inl_coeff]
  have hg : (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : α ⊕ β => n) K) (MvPolynomial.X (Sum.inl u₀))).coeff 0 ^ p ^ (n - 1) =
      localized_power p K n (β := β) u₀ := by
    show _ = (teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl u₀)).coeff 0 ^ p ^ (n - 1)
    rw [witt_eval_hom_witt_vector_polynomial_idioms, eval₂Hom_X']
  have h_assumption : witt_vanishing_criterion p K n den num
      (P ^ (a + (c + 1)) - localized_power p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) := by
    intro S _ _ x h0 hrel
    have h := hV S x h0 hrel
    rw [map_sub, sub_eq_zero] at h
    simp only [map_sub, map_mul, map_pow, h, mul_pow, sub_self]
  have h_total_degree_le : P ^ (a + (c + 1)) - localized_power p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1)) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b : ℝ) := by
    have h1 : (a + (c + 1)) * k ≤ b := by rw [hb]; exact Nat.mul_le_mul_left _ (Nat.le_succ k)
    have h3 : (a + (c + 1)) * 1 + (a + (c + 1)) * k ≤ b := le_of_eq (by rw [hb]; ring)
    refine sub_mem (norm_monotone_upper_witt_vector_filtration_and_weighted_graded (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hP _) ?_) (norm_monotone_upper_witt_vector_filtration_and_weighted_graded (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hU _) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hR _)) ?_)
    · exact_mod_cast h1
    · exact_mod_cast h3
  have h_quad_relation : T (P ^ (a + (c + 1)) - localized_power p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) =
      T (P ^ (a + (c + 1))) - localized_power p K n (β := β) u₀ ^ (a + (c + 1)) * T (R ^ (a + (c + 1))) := by
    rw [map_sub, pullback_pos_def_instance, ← map_pow (pull p K n (Sum.inl : α → α ⊕ β)), spec.pull]
  have analytic_approx := spec.perturbed_point b _ theta_shift_ne_zero h_total_degree_le h_assumption
  have h_eval_le_perturbed : witt_denominator_power p K n (β := β) den ^ (n * (b - (c + 1))) *
      T (P ^ (a + (c + 1)) - localized_power p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) - 0 * 0 ∈
      perturbed_point p K n ((c + 1 : ℕ) : ℝ) (b * (n * k + 1)) (rel p K n den num) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((b * (n * k + 1) : ℕ) : ℝ) := by
    rw [mul_zero, sub_zero]
    exact witt_poly_trunc_norm_monotone _ _ hbc (by exact_mod_cast (le_of_eq (by ring) : b + n * k * b ≤ b * (n * k + 1))) analytic_approx
  have hW := spec.deg 1 1 _ (R ^ (a + (c + 1))) zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hR _)
  have gen : ∀ I : grid_index_type fun _ : α ⊕ β => n, dual_vector_sum_formula p 1 I ≤ ((c + 1 : ℕ) : ℝ) - 1 →
      ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k', localized_power p K n (β := β) u₀ ^ a * B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' ∧
        witt_denominator_power p K n (β := β) den ^ E * (D p K I (T (P ^ (a + (c + 1)))) - localized_power p K n (β := β) u₀ ^ a * B) ∈
          evaluation_submodule_bounded_height_framework p K n k' (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' := by
    intro I hI
    have hIc : dual_vector_sum_formula p 1 I ≤ (c : ℝ) := by push_cast at hI; linarith
    have h_pairing_bound : dual_vector_sum_formula p 1 I < ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hC := iterated_exp_hyp collective_hypotheses_height_bound_implications p K n α β den num k (n * (b - (c + 1))) c (b * (n * k + 1)) _ 0 0 I hn hden hnum
      (zero_mem _) h_eval_le_perturbed hIc
    have hC' := (mul_le_mul' (sup_le (show Submodule.span K _ ≤ evaluation_submodule_bounded_height_framework p K n (b * (n * k + 1)) (rel p K n den num) by
      rw [Submodule.span_le]
      rintro x ⟨I', -, rfl⟩
      rw [map_zero]
      exact zero_mem _) le_rfl) le_rfl) hC
    obtain ⟨-, h_alg_indep_basis⟩ := (collective_hypotheses_height_bound_implications p K n).2.2.1 (MvPolynomial.X (Sum.inl u₀) : MvPolynomial (α ⊕ β) (WittVector p K)) 1
      (c + 1) (T (R ^ (a + (c + 1)))) I hn (totalDegree_X _).le h_pairing_bound
    have h3 := h_alg_indep_basis a _ hW
    rw [hg] at h3
    obtain ⟨B, hB, h_bound_exponent_eq⟩ := Submodule.mem_span_singleton_mul.1 h3
    have hb_cast_k : (a + (c + 1)) * k + 1 * ((n * k + k + 1) * (c + 1)) + 1 * (c + 1) ≤ k' := by omega
    refine ⟨B, norm_monotone_upper_witt_vector_filtration_and_weighted_graded hB (by exact_mod_cast hb_cast_k), norm_monotone_upper_witt_vector_filtration_and_weighted_graded (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hU a) hB) ?_, ?_⟩
    · have h4 : a * 1 + ((a + (c + 1)) * k + 1 * ((n * k + k + 1) * (c + 1)) + 1 * (c + 1)) ≤ k' := by omega
      exact_mod_cast h4
    have hX : D p K I (T (P ^ (a + (c + 1)))) - localized_power p K n (β := β) u₀ ^ a * B =
        D p K I (T (P ^ (a + (c + 1)) - localized_power p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1)))) := by
      rw [h_bound_exponent_eq, h_quad_relation, map_sub]
    have hsplit : ∀ Y : witt_mv_polynomial K n (α ⊕ β), witt_denominator_power p K n (β := β) den ^ E * Y =
        witt_denominator_power p K n (β := β) den ^ (n * (b - (c + 1)) * (c + 1)) * Y * witt_denominator_power p K n (β := β) den ^ (E - e) := by
      intro Y
      rw [he] at computable_expression ⊢
      rw [mul_comm _ (witt_denominator_power p K n (β := β) den ^ (E - _)), ← mul_assoc, ← pow_add, Nat.sub_add_cancel computable_expression]
    rw [hX, hsplit]
    have h5 : (k + 2) * (b * (n * k + 1)) + k * (n * (b - (c + 1))) * (c + 1) + (E - e) * k ≤ k' := by
      rw [add_assoc, val_transform_under_rational_map]
      exact le_trans (by omega) hk'
    have h_dim_bound : b * (n * k + 1) ≤ k' :=
      le_trans (Nat.le_mul_of_pos_left (b * (n * k + 1)) (by omega : 0 < k + 2)) (le_trans (by omega) hk')
    refine witt_poly_norm_monotone _ h_dim_bound ?_ (norm_submodule_mul_bound hC' (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_clearable_product _))
    exact_mod_cast h5
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    exact gen I hI
  | zero =>
    refine ⟨0, zero_mem _, by rw [mul_zero]; exact zero_mem _, ?_⟩
    rw [mul_zero, sub_zero, mul_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨B₁, hB₁, hU₁, h₁⟩ := hx
    obtain ⟨B₂, hB₂, hU₂, h₂⟩ := hy
    refine ⟨B₁ + B₂, add_mem hB₁ hB₂, by rw [mul_add]; exact add_mem hU₁ hU₂, ?_⟩
    have e' : witt_denominator_power p K n (β := β) den ^ E * (x + y - localized_power p K n (β := β) u₀ ^ a * (B₁ + B₂)) =
        witt_denominator_power p K n (β := β) den ^ E * (x - localized_power p K n (β := β) u₀ ^ a * B₁) +
          witt_denominator_power p K n (β := β) den ^ E * (y - localized_power p K n (β := β) u₀ ^ a * B₂) := by ring
    rw [e']
    exact add_mem h₁ h₂
  | smul r x _ hx =>
    obtain ⟨B, hB, hU', h⟩ := hx
    refine ⟨r • B, Submodule.smul_mem _ r hB, by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hU', ?_⟩
    rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
    exact Submodule.smul_mem _ r h

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring

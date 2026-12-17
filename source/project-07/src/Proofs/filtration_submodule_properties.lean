module
public import Proofs.witt_filtration_axioms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial

namespace lattice_reduction_core

theorem aeval_poly_in_filtered_submodule {K R σ : Type} [Field K] [CommRing R] [Algebra K R] (F : ℝ → Submodule K R)
    (hF : Monotone F) (h1 : (1 : R) ∈ F 0) (hmul : ∀ a b (y z : R), y ∈ F a → z ∈ F b → y * z ∈ F (a + b))
    (w : σ → ℝ) (f : σ → R) (hf : ∀ v, f v ∈ F (w v)) (Q : MvPolynomial σ K) (γ : ℝ)
    (hQ : ∀ m ∈ Q.support, Finsupp.weight w m ≤ γ) : MvPolynomial.aeval f Q ∈ F γ := by
  have house_pow_le_pow_house : ∀ v (k : ℕ), f v ^ k ∈ F (k * w v) := by
    intro v k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * w v = k * w v + w v := by push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih (hf v)
  have h_nat_degree_bound : ∀ m : σ →₀ ℕ, m.prod (fun v k => f v ^ k) ∈ F (Finsupp.weight w m) := by
    intro m
    refine Finsupp.induction m ?_ ?_
    · simpa using h1
    · intro v k m _ _ ih
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x k => f x ^ k) (pow_zero _), map_add, Finsupp.weight_single,
        nsmul_eq_mul]
      exact hmul _ _ _ _ (house_pow_le_pow_house v k) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hF (hQ m hm) (h_nat_degree_bound m))

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem valuation_monotone_witt_vector_valuation_filtration_2 : Monotone (witt_filter_submodule p K n x) := by
  intro a b hab y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨Q, mem_closed_sublevel_iff.2 fun m hm => (mem_closed_sublevel_iff.1 hQ m hm).trans hab, rfl⟩

theorem valuation_set_mul_closure {a b : ℝ} {y z : S} (hy : y ∈ witt_filter_submodule p K n x a) (hz : z ∈ witt_filter_submodule p K n x b) :
    y * z ∈ witt_filter_submodule p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hz
  exact Submodule.mem_map.2 ⟨Q * R, mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hR, by simp⟩

theorem one_in_filtration_zero_filtration_submodule_properties : (1 : S) ∈ witt_filter_submodule p K n x 0 := by
  classical
  refine Submodule.mem_map.2 ⟨1, mem_closed_sublevel_iff.2 fun m hm => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp [dual_vector_sum_formula]
  · exact absurd rfl hm

theorem int_mul_preserves_filtration (m : ℤ) {γ : ℝ} {y : S} (hy : y ∈ witt_filter_submodule p K n x γ) :
    (m : S) * y ∈ witt_filter_submodule p K n x γ := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem coeff_in_filtration_filtration_submodule_properties (v : tree_node_tree_pullback_submodule fun _ : η => n) : (x v.1.1).coeff v.1.2 ∈ witt_filter_submodule p K n x (monomial_weight p v) := by
  classical
  refine Submodule.mem_map.2 ⟨MvPolynomial.X v, mem_closed_sublevel_iff.2 fun m hm => ?_, by simp [ev]⟩
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [dual_vector_sum_formula, Finsupp.weight_single]

theorem esymm_eval_in_filtration {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ witt_filter_submodule p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with h_b_le_n | h_b_le_n
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by rw [hcard]; exact h_b_le_n)]
    simp
  · have H_product_rule : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
      rw [hs, Multiset.map_map]; rfl
    have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
    rw [H_product_rule, hcard, Nat.sub_sub_self h_b_le_n] at hc
    obtain ⟨l, hl⟩ := he (N - b) (by omega)
    have quadratic_form_bound_by_rank : s.esymm b = (-1) ^ b * (x l).coeff 0 := by
      rw [← hl, hc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨b, rfl⟩, one_mul]
    rw [quadratic_form_bound_by_rank]
    have boolean_component_weight : (x l).coeff 0 ∈ witt_filter_submodule p K n x ((p : ℝ) / p ^ n) := by
      simpa [monomial_weight] using coeff_in_filtration_filtration_submodule_properties (K := K) x (⟨(l, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : η => n)
    rcases neg_one_pow_eq_or S b with h | h <;> rw [h]
    · simpa using boolean_component_weight
    · simpa using neg_mem boolean_component_weight

theorem power_sum_in_filtration {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ witt_filter_submodule p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  have key : ∀ a : ℕ, MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      witt_filter_submodule p K n x (a * ((p : ℝ) / p ^ n)) := by
    intro a
    refine Nat.strong_induction_on a fun a ih => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h := int_mul_preserves_filtration x (N : ℤ) (one_in_filtration_zero_filtration_submodule_properties (K := K) (n := n) x)
      simpa [MvPolynomial.psum] using h
    · rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
      simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
      · have h := int_mul_preserves_filtration x ((-1) ^ (a + 1) * a) (esymm_eval_in_filtration (K := K) x e hn he ha)
        push_cast at h
        refine valuation_monotone_witt_vector_valuation_filtration_2 (K := K) (n := n) x ?_ h
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha
        nlinarith
      · obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := Finset.mem_filter.1 hc
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
        have h_c_sq_bound_2 : 0 < c.1 ∧ c.1 < a := by simpa using norm_inv_two_complex_le_one
        have h := int_mul_preserves_filtration x ((-1) ^ c.1)
          (valuation_set_mul_closure x (esymm_eval_in_filtration (K := K) x e hn he h_c_sq_bound_2.1) (ih c.2 (by omega)))
        push_cast at h
        rw [← mul_assoc] at h
        refine valuation_monotone_witt_vector_valuation_filtration_2 (K := K) (n := n) x ?_ h
        have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
        nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]
  simpa [MvPolynomial.psum] using key a

variable (K n) in
def span_filtration_module {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ witt_filter_submodule p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}

theorem span_filtration_monotone {N : ℕ} (e : Fin N → S) : Monotone (span_filtration_module K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, valuation_monotone_witt_vector_valuation_filtration_2 x (by linarith) hs, rfl⟩

theorem one_in_span_filtration_zero {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ span_filtration_module K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using one_in_filtration_zero_filtration_submodule_properties (K := K) (n := n) x, by funext i; simp⟩

theorem span_filtration_mul_closed {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ span_filtration_module K n x e a) (hg : g ∈ span_filtration_module K n x e b) : f * g ∈ span_filtration_module K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold span_filtration_module at h
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t, valuation_monotone_witt_vector_valuation_filtration_2 x (le_of_eq ?_) (valuation_set_mul_closure x hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring

theorem sum_of_filtration_element {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ span_filtration_module K n x e γ) : ∑ i, f i ∈ witt_filter_submodule p K n x γ := by
  let L : (Fin N → S) →ₗ[K] S :=
    { toFun := fun f => ∑ i, f i
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  suffices h : span_filtration_module K n x e γ ≤ (witt_filter_submodule p K n x γ).comap L from h hf
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, s, hs, rfl⟩
  have h := valuation_set_mul_closure x hs (power_sum_in_filtration (K := K) x e hn he a)
  rw [sub_add_cancel] at h
  change ∑ i, e i ^ a * s ∈ witt_filter_submodule p K n x γ
  rw [← Finset.sum_mul, mul_comm]
  exact h

end

end lattice_reduction_core

open lattice_reduction_core in
theorem splitting_field_filtration_membership : splitting_field_filtration := by
  intro p _ K _ _ n N η S _ _ x e k hn he y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine sum_of_filtration_element x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine aeval_poly_in_filtered_submodule (span_filtration_module K n x e) (span_filtration_monotone x e) (one_in_span_filtration_zero x e)
    (fun a b f g => span_filtration_mul_closed x e) (fun v => (1 : Option η → ℝ) v.1.1 * monomial_weight p v) _ ?_ Q k
    fun m hm => mem_closed_sublevel_iff.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, valuation_monotone_witt_vector_valuation_filtration_2 x (le_of_eq (by simp [monomial_weight]))
        (one_in_filtration_zero_filtration_submodule_properties (K := K) (n := n) x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by simpa [monomial_weight] using coeff_in_filtration_filtration_submodule_properties (K := K) x ⟨(l, j), hj⟩,
      by funext i; simp⟩

end bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization

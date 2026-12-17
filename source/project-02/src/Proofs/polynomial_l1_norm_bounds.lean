import Proofs.generic_det_polynomials

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.implication_to_2

open MvPolynomial V.extended_scheme_height_properties V.algebraic_independence_bounding

def sum_nat_abs_coeffs_height_bounds_transfer {τ : Type} (P : MvPolynomial τ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem l1_norm_support_subset {τ : Type} (P : MvPolynomial τ ℤ) {s : Finset (τ →₀ ℕ)} (h : P.support ⊆ s) :
    sum_nat_abs_coeffs_height_bounds_transfer P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem nat_abs_sum_le {τ : Type} (P Q : MvPolynomial τ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (P + Q) ≤ sum_nat_abs_coeffs_height_bounds_transfer P + sum_nat_abs_coeffs_height_bounds_transfer Q := by
  classical
  have h1 := l1_norm_support_subset P (Finset.subset_union_left (s₂ := Q.support))
  have h2 := l1_norm_support_subset Q (Finset.subset_union_right (s₁ := P.support))
  rw [l1_norm_support_subset (P + Q) support_add, h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]
    exact Int.natAbs_add_le _ _

theorem l1_norm_neg {τ : Type} (P : MvPolynomial τ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (-P) = sum_nat_abs_coeffs_height_bounds_transfer P := by
  simp [sum_nat_abs_coeffs_height_bounds_transfer]

theorem norm_monomial {τ : Type} (d : τ →₀ ℕ) : sum_nat_abs_coeffs_height_bounds_transfer (monomial d (1 : ℤ)) = 1 := by
  classical
  simp [sum_nat_abs_coeffs_height_bounds_transfer, support_monomial]

theorem l1_norm_rename_injective {τ τ' : Type} {f : τ → τ'} (hf : Function.Injective f) (H : MvPolynomial τ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (rename f H) = sum_nat_abs_coeffs_height_bounds_transfer H := by
  classical
  unfold sum_nat_abs_coeffs_height_bounds_transfer
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain f hf]

theorem product_of_vars_or_zero {τ : Type} (v : ℕ → MvPolynomial τ ℤ) (frame_derivative_formula : ∀ i, v i = 0 ∨ ∃ t, v i = X t)
    (L : List ℕ) : (L.map v).prod = 0 ∨
      ∃ d : τ →₀ ℕ, (L.map v).prod = monomial d 1 ∧ (d.sum fun _ e => e) = L.length := by
  induction L with
  | nil => exact Or.inr ⟨0, by simp, by simp⟩
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    rcases frame_derivative_formula i with h | ⟨t, ht⟩
    · exact Or.inl (by simp [h])
    rcases ih with h | ⟨d, hd, total_coeff_degree⟩
    · exact Or.inl (by simp [h])
    refine Or.inr ⟨Finsupp.single t 1 + d, by rw [ht, hd, X, monomial_mul_monomial, one_mul], ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), total_coeff_degree, Finsupp.sum_single_index rfl,
      List.length_cons]
    omega

theorem signed_prod_degree_bounds {τ : Type} (v : ℕ → MvPolynomial τ ℤ) (frame_derivative_formula : ∀ i, v i = 0 ∨ ∃ t, v i = X t)
    (b : Bool) (L : List ℕ) :
    ((if b then -1 else 1) * (L.map v).prod).totalDegree ≤ L.length ∧
      sum_nat_abs_coeffs_height_bounds_transfer ((if b then -1 else 1) * (L.map v).prod) ≤ 1 := by
  have bounded_dep_constant : ∀ q : MvPolynomial τ ℤ, (if b then -1 else 1) * q = if b then -q else q := fun q => by
    cases b <;> simp
  rw [bounded_dep_constant]
  rcases product_of_vars_or_zero v frame_derivative_formula L with h | ⟨d, hd, total_coeff_degree⟩
  · rw [h]; cases b <;> simp [sum_nat_abs_coeffs_height_bounds_transfer]
  · rw [hd]
    have h1 : (monomial d (1 : ℤ)).totalDegree ≤ L.length := by
      rw [totalDegree_monomial d one_ne_zero, total_coeff_degree]
    cases b
    · exact ⟨h1, (norm_monomial d).le⟩
    · simp only [ite_true]
      rw [totalDegree_neg, l1_norm_neg]
      exact ⟨h1, (norm_monomial d).le⟩

theorem size_val_satisfies_predicate {τ : Type} (c : signed_nat_list) (v : ℕ → MvPolynomial τ ℤ) (frame_derivative_formula : ∀ i, v i = 0 ∨ ∃ t, v i = X t) :
    bounded_height_number_field_structure (computable_polynomial_axioms_and_schanuel.size c) (c.val v) := by
  have key : ∀ c : signed_nat_list, (c.val v).totalDegree ≤ computable_polynomial_axioms_and_schanuel.size c ∧ sum_nat_abs_coeffs_height_bounds_transfer (c.val v) ≤ computable_polynomial_axioms_and_schanuel.size c := by
    intro c
    induction c with
    | nil => simp [signed_nat_list.val, computable_polynomial_axioms_and_schanuel.size, sum_nat_abs_coeffs_height_bounds_transfer]
    | cons m c ih =>
      have hv' : signed_nat_list.val v (m :: c) = (if m.1 then -1 else 1) * (m.2.map v).prod + signed_nat_list.val v c := by
        simp [signed_nat_list.val]
      have hs : computable_polynomial_axioms_and_schanuel.size (m :: c) = m.2.length + 1 + computable_polynomial_axioms_and_schanuel.size c := by
        simp [computable_polynomial_axioms_and_schanuel.size]
      obtain ⟨t1, t2⟩ := signed_prod_degree_bounds v frame_derivative_formula m.1 m.2
      rw [hv', hs]
      refine ⟨(totalDegree_add _ _).trans (max_le (by omega) (by omega)), (nat_abs_sum_le _ _).trans (by omega)⟩
  exact ⟨(key c).1, (key c).2.trans (Nat.lt_two_pow_self).le⟩

theorem existence_computable_cover (hC : eval_ring_homomorphism_properties) (hE : computable_relation_axioms) : ∃ l : ℕ → List signed_nat_list, Computable l ∧
    ∀ s, ∀ n ≤ s, ∀ H : MvPolynomial (Fin n) ℤ, bounded_height_number_field_structure s H → ∃ c ∈ l s, c.val X = rename Fin.val H := by
  obtain ⟨t1, height_eq_one_when_in_ring, val_eq_one_x⟩ := hE.list_prefixes_n (β := ℕ)
  obtain ⟨t2, height_of_pair_u_one, height_bound_8⟩ := hE.list_prefixes_n (β := Bool × List ℕ)
  refine ⟨fun s => (List.range (2 ^ s + 1)).flatMap fun k => t2 ([false, true].flatMap fun b =>
    ((List.range (s + 1)).flatMap fun k => t1 (List.range s, k)).map fun w => (b, w), k), by fun_prop, ?_⟩
  intro s n hn H hH
  obtain ⟨r, hr, hlen, hsupp⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val H)
  refine ⟨r, ?_, hr⟩
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨r.length, ?_, (height_bound_8 _ _ _).2 ⟨rfl, fun m hm => ?_⟩⟩
  · rw [hlen]
    have := l1_norm_rename_injective Fin.val_injective H
    unfold sum_nat_abs_coeffs_height_bounds_transfer at this
    rw [this]
    exact Nat.lt_succ_of_le hH.2
  · obtain ⟨b, w⟩ := m
    have hm' := hsupp _ hm
    have edge_length_bound : w.length ≤ s := by
      have h1 := le_totalDegree hm'
      rw [show ((Multiset.toFinsupp (w : Multiset ℕ)).sum fun _ e => e) = w.length from
        Multiset.toFinsupp_sum_eq _] at h1
      exact h1.trans ((totalDegree_rename_le _ _).trans hH.1)
    have hw : ∀ i ∈ w, i < s := by
      classical
      intro i hi
      have hiv : i ∈ (rename Fin.val H).vars :=
        (mem_vars_iff_mem_support i).2 ⟨_, hm', by rw [Multiset.toFinsupp_support]; simpa using hi⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename Fin.val H hiv)
      exact j.isLt.trans_le hn
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_range]
    exact ⟨b, by cases b <;> simp, w, ⟨w.length, Nat.lt_succ_of_le edge_length_bound,
      (val_eq_one_x _ _ _).2 ⟨rfl, fun i hi => List.mem_range.2 (hw i hi)⟩⟩, rfl⟩

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.implication_to_2

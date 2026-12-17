module
public import Proofs.polynomial_reduction_system

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

private noncomputable def mv_polynomial_to_sparse_list {n : ℕ} (f : MvPolynomial (Fin n) ℤ) : sparse_poly_ops :=
  f.support.toList.map fun m => (List.ofFn fun i : Fin n => m i, f.coeff m)

private theorem of_fn_getD_eq_apply {n : ℕ} (m : Fin n →₀ ℕ) (i : Fin n) :
    (List.ofFn fun j : Fin n => m j).getD i 0 = m i := by
  simp

private theorem sparse_list_roundtrip {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    (mv_polynomial_to_sparse_list f).mv_to_poly_equiv n = f := by
  unfold mv_polynomial_to_sparse_list sparse_poly_ops.mv_to_poly_equiv
  rw [List.map_map, Finset.sum_map_toList]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp_apply, of_fn_getD_eq_apply, monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (X i : MvPolynomial (Fin n) ℤ))]

private theorem sparse_list_exponent_from_support {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    ∀ t ∈ mv_polynomial_to_sparse_list f, ∃ m ∈ f.support, ∀ i : Fin n, t.1.getD i 0 = m i := by
  intro t ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ht
  exact ⟨m, Finset.mem_toList.1 hm, of_fn_getD_eq_apply m⟩

private theorem ideal_membership_sparse_coefficient (h_hom_props : mv_poly_eval_ring_hom_properties) {n : ℕ} :
    ∀ (l : List sparse_poly_ops) (f : MvPolynomial (Fin n) ℤ),
      f ∈ Ideal.ofList (l.map (sparse_poly_ops.mv_to_poly_equiv n)) →
      ∃ cs : List sparse_poly_ops, cs.length = l.length ∧ (sparse_poly_ops.sparse_poly_sum_products (cs.zip l)).mv_to_poly_equiv n = f
  | [], f, hf => by
    have rational_in_zmultiples_implies_zero : f = 0 := by simpa [Ideal.ofList] using hf
    exact ⟨[], rfl, by simp [rational_in_zmultiples_implies_zero, sparse_poly_ops.sparse_poly_sum_products, sparse_poly_ops.mv_to_poly_equiv]⟩
  | a :: l, f, hf => by
    have h_set_eq_singleton : {x | x ∈ (a :: l).map (sparse_poly_ops.mv_to_poly_equiv n)} =
        insert (a.mv_to_poly_equiv n) {x | x ∈ l.map (sparse_poly_ops.mv_to_poly_equiv n)} := by
      ext x
      simp
    rw [Ideal.ofList, h_set_eq_singleton, Ideal.mem_span_insert] at hf
    obtain ⟨b, z, hz, rfl⟩ := hf
    obtain ⟨cs, hlen, hcs⟩ := ideal_membership_sparse_coefficient h_hom_props l z hz
    refine ⟨mv_polynomial_to_sparse_list b :: cs, by simp [hlen], ?_⟩
    have hsum := h_hom_props.2.2.2.2.2.2.2.2.2.1 n
    rw [hsum, List.zip_cons_cons, List.map_cons, List.sum_cons, ← hsum, hcs,
      sparse_list_roundtrip]

theorem coefficient_extraction_main : coefficient_extraction_gaussian_theta_transformations := fun h_hom_props =>
  ⟨fun _ f => ⟨mv_polynomial_to_sparse_list f, sparse_list_roundtrip f, sparse_list_exponent_from_support f⟩,
    fun _ l f hf => ideal_membership_sparse_coefficient h_hom_props l f hf⟩

end bounded_height_framework_2.gaussian_theta_transformations

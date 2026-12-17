import Proofs.finsupp_weight_bound
import Proofs.witt_vector_variables

open MvPolynomial
namespace bounded_height_framework.witt_vector_weighted_frobenius
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem power_of_zeroth_zero_witt_is_iterated_verschiebung [CharP S p] {w : WittVector p S}
    (hw : w.coeff 0 = 0) (k : ℕ) : ∃ y, w ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have h_witness_16 : w = WittVector.verschiebung^[1] (w.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hw
    have h := WittVector.iterate_verschiebung_mul y (w.shift 1) k 1
    rw [← h_witness_16, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

private theorem truncate_verschiebung_product_zero_witt_vector_weighted_frobenius_3 (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 :=
  RingHom.mem_ker.1 <| (WittVector.mem_ker_truncate n _).2 fun j hj => by
    rw [WittVector.iterate_verschiebung_mul_left,
      WittVector.iterate_verschiebung_coeff_eq_zero _ hj]

private theorem teichmuller_power_truncation [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hw : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := power_of_zeroth_zero_witt_is_iterated_verschiebung hw (m + 1)
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, truncate_verschiebung_product_zero_witt_vector_weighted_frobenius_3, add_zero, mul_comm c]

private theorem map_truncate_commute {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ}
    {a b : WittVector p S} (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 h j hj]

end Witt

section scale_params
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

private theorem teichmuller_monomial_evaluation_witt_vector_weighted_frobenius_3 {ι : Type} {dep : ι → ℕ} (a : S) (J : grid_index_type dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a) * teichm_ller_lift p dep S l) (monomial J 1) =
      monomial J (a ^ matrix_witt_frobenius_action.wt p J) := by
  have h : ∀ v : tree_node_tree_pullback_submodule dep, (WittVector.teichmuller p (C a) * teichm_ller_lift p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [valuation_weight_filtration.teichmuller_times_witt_coeff, variable_filtration_witt_coefficient.coeff_of_witt_poly]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, matrix_witt_frobenius_action.wt, Finsupp.weight_apply, Finsupp.sum,
    Finset.prod_pow_eq_pow_sum]
  simp only [smul_eq_mul, mul_comm]

private theorem matrix_scalar_mul_commute {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K))
    (t : WittVector p S) (z : Fin n → WittVector p S) :
    valuation_weight_filtration.base_tag_true B (fun i => t * z i) = fun i => t * valuation_weight_filtration.base_tag_true B z i :=
  Matrix.mulVec_smul _ t z

end scale_params

section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

private abbrev witt_poly_ring_level (K : Type) [Field K] (m : ℕ) : Type := computable_with_exp_bound K (const_fin_fun 3 (m + 1))

private abbrev iterated_witt_poly_ring_level (K : Type) [Field K] (m : ℕ) : Type :=
  computable_with_exp_bound (witt_poly_ring_level K m) (const_fin_fun 2 (m + 1))

private theorem witt_vector_alg_hom_evaluation_identity (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : witt_poly_ring_level K m →ₐ[K] iterated_witt_poly_ring_level K m,
      φ (X (canonical_index_one_zero m)) = C (X (canonical_index_one_zero m)) ∧ ∀ Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1)),
        φ (ev K _ (valuation_weight_filtration.base_tag_true B' (lifted_data_construction p K m e)) Q) =
          ev K _ (witt_vector_family.map (IsScalarTower.toAlgHom K (witt_poly_ring_level K m) (iterated_witt_poly_ring_level K m) : _ →+* _)
                (valuation_weight_filtration.base_tag_true B' (lifted_data_construction p K m e)) +
            fun l => WittVector.teichmuller p (C (X (canonical_index_one_zero m) ^ (e + m)) : iterated_witt_poly_ring_level K m) *
              teichm_ller_lift p (const_fin_fun 2 (m + 1)) (witt_poly_ring_level K m) l) Q := by
  obtain ⟨c, hc⟩ := teichmuller_power_truncation (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1) e m
  have hu : (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1).coeff 0 = X (canonical_index_one_zero m) := variable_filtration_witt_coefficient.coeff_of_witt_poly (canonical_index_one_zero m)
  rw [hu] at hc
  set incl : witt_poly_ring_level K m →+* iterated_witt_poly_ring_level K m :=
    ↑(IsScalarTower.toAlgHom K (witt_poly_ring_level K m) (iterated_witt_poly_ring_level K m)) with hincl
  set ε := teichm_ller_lift p (const_fin_fun 2 (m + 1)) (witt_poly_ring_level K m)
  set t := WittVector.teichmuller p (C (X (canonical_index_one_zero m) ^ (e + m)) : iterated_witt_poly_ring_level K m) with ht
  have h_diag_approx : WittVector.truncate (m + 1) t = WittVector.truncate (m + 1)
      (WittVector.map incl (teichm_ller_lift p _ K 1) ^ e * WittVector.map incl c) := by
    have h := map_truncate_commute incl hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [hincl, algebraMap_eq]
  set z : witt_vector_family p (Fin 3) (iterated_witt_poly_ring_level K m) :=
    ![WittVector.map incl (teichm_ller_lift p _ K 0) + t * valuation_weight_filtration.base_tag_true B ε 1,
      WittVector.map incl (teichm_ller_lift p _ K 1),
      WittVector.map incl (teichm_ller_lift p _ K 2) + WittVector.map incl c * valuation_weight_filtration.base_tag_true B ε 0] with hz
  have h_truncate_witt : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (ev K (const_fin_fun 3 (m + 1)) z : witt_poly_ring_level K m →+* _) (teichm_ller_lift p _ K l)) =
        WittVector.truncate (m + 1) (z l) := truncate_map_ev_teichmuller z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [ev_witt_X_is_coeff]
    simp [canonical_index_one_zero, hz, WittVector.map_coeff, hu, hincl]
  rw [ev_map_commute]
  refine DFunLike.congr_fun (ev_witt_truncation_invariant fun l => ?_) Q
  simp only [witt_vector_family.map, Pi.add_apply, const_fin_fun]
  have hshift : t * ε l = valuation_weight_filtration.base_tag_true B' (fun i => t * valuation_weight_filtration.base_tag_true B ε i) l := by
    rw [matrix_scalar_mul_commute, valuation_weight_filtration.matrix_apply_mul, hB, valuation_weight_filtration.mulVec_one_x]
  rw [valuation_weight_filtration.matrix_apply_map_commute, valuation_weight_filtration.matrix_apply_map_commute, hshift, ← congrFun (valuation_weight_filtration.mulVec_add_2 B' _ _) l]
  refine valuation_weight_filtration.matrix_apply_truncate_congruence B' (fun i => ?_) l
  fin_cases i
  · simp only [Fin.zero_eta, lifted_data_construction, Matrix.cons_val_zero, map_mul, map_pow, map_add, h_truncate_witt,
      h_diag_approx]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero, map_add, map_mul]
    ring
  · simp only [Fin.mk_one, lifted_data_construction, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h_truncate_witt, hz]
    rfl

end Subst

theorem derivative_divisibility_preservation_witt_vector_weighted_frobenius_3 : derivative_divisibility_preservation_witt_vector_weighted_frobenius_2 := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, h_phi_coeff_eq, hφ⟩ := witt_vector_alg_hom_evaluation_identity (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, h_phi_coeff_eq, hφ P, truncated_binomial_matrix _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← ev_map_commute, teichmuller_monomial_evaluation_witt_vector_weighted_frobenius_3, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [← binary_digit_weight_sum, ← pow_mul, mul_comm] at h
  · rw [D_eq_coeff, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end bounded_height_framework.witt_vector_weighted_frobenius

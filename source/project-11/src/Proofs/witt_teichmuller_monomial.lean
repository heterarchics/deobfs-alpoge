import Proofs.witt_vector_height_bounds
import Proofs.witt_vector_truncation_6
import Proofs.witt_vector_evaluation_3
import Proofs.witt_vector_variables
import Auxiliary.witt_teichmuller_twist
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def weighted_finsupp_weight_height_and_lattice_definitions (p : ℕ) {ι : Type} {dep : ι → ℕ} (s : ι → ℕ) (a : grid_index_type dep) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => s v.1.1 * p ^ v.1.2) a

abbrev iterated_poly_ring (K : Type) [Field K] (m N : ℕ) : Type := Polynomial (computable_with_exp_bound K fun _ : Fin N => m + 1)

abbrev doubly_iterated_poly_ring (K : Type) [Field K] (m N : ℕ) : Type := computable_with_exp_bound (iterated_poly_ring K m N) fun _ : Fin N => m + 1

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def teichmuller_lift_element (m N : ℕ) (j : Fin N) : witt_vector_family p (Fin N) (iterated_poly_ring K m N) := fun l =>
  WittVector.teichmuller p (Polynomial.X : iterated_poly_ring K m N) ^ (Pi.single j 1 : Fin N → ℕ) l *
    witt_vector_family.map ((Polynomial.CAlgHom : (computable_with_exp_bound K fun _ : Fin N => m + 1) →ₐ[K] iterated_poly_ring K m N) :
      (computable_with_exp_bound K fun _ : Fin N => m + 1) →+* iterated_poly_ring K m N) (teichm_ller_lift p (fun _ : Fin N => m + 1) K) l

theorem teichmuller_monomial_scaling {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (τ : B) (s : ι → ℕ) (V : witt_vector_family p ι B) (a : grid_index_type dep) :
    ev K dep (fun l => WittVector.teichmuller p τ ^ s l * V l) (monomial a 1) =
      τ ^ weighted_finsupp_weight_height_and_lattice_definitions p s a * ev K dep V (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [weighted_finsupp_weight_height_and_lattice_definitions]
  | add a b ha hb =>
    have h : (monomial (a + b) 1 : computable_with_exp_bound K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have hw : weighted_finsupp_weight_height_and_lattice_definitions p s (a + b) = weighted_finsupp_weight_height_and_lattice_definitions p s a + weighted_finsupp_weight_height_and_lattice_definitions p s b := map_add _ _ _
    rw [h, map_mul, map_mul, ha, hb, hw, pow_add]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial]
    simp only [map_pow, ev_witt_X_is_coeff]
    rw [show WittVector.teichmuller p τ ^ s v.1.1 = WittVector.teichmuller p (τ ^ s v.1.1) from
      (map_pow _ _ _).symm, valuation_weight_filtration.teichmuller_times_witt_coeff]
    simp only [weighted_finsupp_weight_height_and_lattice_definitions, Finsupp.weight_single, smul_eq_mul]
    ring

omit [Fact p.Prime] in
theorem ev_monomial_identity {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (a : grid_index_type
    dep) :
    ev K dep (teichm_ller_lift p dep B) (monomial a 1 : computable_with_exp_bound K dep) = monomial a 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : computable_with_exp_bound K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have h : (monomial (a + b) 1 : computable_with_exp_bound B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    rw [hK, h, map_mul, ha, hb]
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, ev_witt_X_is_coeff, variable_filtration_witt_coefficient.coeff_of_witt_poly]

theorem coeff_real_cast_mul_pow {ι : Type} {m : ℕ} (s : ι → ℕ) (a : grid_index_type fun _ : ι => m + 1) :
    (weighted_finsupp_weight_height_and_lattice_definitions p s a : ℝ) = field_extension_degree p (fun l => (s l : ℝ)) a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [weighted_finsupp_weight_height_and_lattice_definitions, field_extension_degree]
  | add a b ha hb =>
    have h1 : weighted_finsupp_weight_height_and_lattice_definitions p s (a + b) = weighted_finsupp_weight_height_and_lattice_definitions p s a + weighted_finsupp_weight_height_and_lattice_definitions p s b := map_add _ _ _
    have h2 : field_extension_degree p (fun l => (s l : ℝ)) (a + b) = field_extension_degree p (fun l => (s l : ℝ)) a + field_extension_degree p (fun l =>
        (s l : ℝ)) b :=
      map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [weighted_finsupp_weight_height_and_lattice_definitions, field_extension_degree, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, monomial_weight]
    push_cast
    field_simp
    ring

theorem ev_monomial_eq_C_mul_X_pow {m N : ℕ} (j : Fin N) (b : grid_index_type fun _ : Fin N => m + 1) (r : K) :
    ev K _ (teichmuller_lift_element (p := p) (K := K) m N j) (monomial b r) =
      Polynomial.C (monomial b r) * Polynomial.X ^ weighted_finsupp_weight_height_and_lattice_definitions p (Pi.single j 1 : Fin N →
          ℕ) b := by
  have h1 : (monomial b r : computable_with_exp_bound K fun _ : Fin N => m + 1) = C r * monomial b 1 := by
      rw [C_mul_monomial, mul_one]
  have h2 : ev K _ (teichmuller_lift_element (p := p) (K := K) m N j) (monomial b 1) =
      Polynomial.X ^ weighted_finsupp_weight_height_and_lattice_definitions p (Pi.single j 1 : Fin N → ℕ) b *
        ev K _ (witt_vector_family.map ((Polynomial.CAlgHom : (computable_with_exp_bound K fun _ : Fin N => m + 1) →ₐ[K] iterated_poly_ring K m N) :
          (computable_with_exp_bound K fun _ : Fin N => m + 1) →+* iterated_poly_ring K m N) (teichm_ller_lift p (fun _ : Fin N => m + 1)
              K)) (monomial b 1) :=
    teichmuller_monomial_scaling _ _ _ _
  have h3 : ev K _ (teichmuller_lift_element (p := p) (K := K) m N j) (C r) = algebraMap K (iterated_poly_ring K m N) r :=
    (ev K (fun _ : Fin N => m + 1) _).commutes r
  rw [h1, map_mul, h2, h3, ← ev_map_commute, ev_teichmuller_id, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq,
    Polynomial.CAlgHom_apply, Polynomial.C_mul]
  ring

theorem coeff_ev_lift_identity {m N : ℕ} (j : Fin N) (R : computable_with_exp_bound K fun _ : Fin N => m + 1)
    (a : grid_index_type fun _ : Fin N => m + 1) :
    (Polynomial.coeff (ev K _ (teichmuller_lift_element (p := p) (K := K) m N j) R)
      (weighted_finsupp_weight_height_and_lattice_definitions p (Pi.single j 1 : Fin N → ℕ) a)).coeff a = R.coeff a := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [ev_monomial_eq_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b _ hba
    split_ifs <;> simp [coeff_monomial, hba]
  · intro ha
    simp [notMem_support_iff.1 ha]

end

theorem differential_operator_height_bound_polynomial_system_degree_bounds_2 : differential_operator_height_bound_polynomial_system_degree_bounds_3 := by
  intro p _ K _ _ N m galois_orbit_finiteness_2 P δ c det_bound_divisibility hP I hI j
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hsj : (fun l => ((Pi.single j 1 : Fin N → ℕ) l : ℝ)) = indicator_function_graded_ideal_witt_constructions {j} := by
    funext l
    simp only [indicator_function_graded_ideal_witt_constructions, Finset.mem_singleton, Pi.single_apply]
    split_ifs <;> simp
  have h1f : (fun _ : Fin N => ((1 : ℕ) : ℝ)) = 1 := by
    funext l
    simp
  set k := ⌈δ * (p : ℝ) ^ m⌉₊ with hk
  set ι₂ : iterated_poly_ring K m N →ₐ[K] doubly_iterated_poly_ring K m N := IsScalarTower.toAlgHom K _ _ with hι₂
  have h_involves_eq : ∀ b, ι₂ b = C b := fun b => rfl
  set finrank_eigenspace_bound_and_ker_condition : doubly_iterated_poly_ring K m N := C Polynomial.X with all_t_in_e
  set τ : WittVector p (doubly_iterated_poly_ring K m N) := WittVector.teichmuller p finrank_eigenspace_bound_and_ker_condition with hτ
  set x_i_in_e : witt_vector_family p (Fin N) (doubly_iterated_poly_ring K m N) :=
    witt_vector_family.map (ι₂ : iterated_poly_ring K m N →+* doubly_iterated_poly_ring K m N) (teichmuller_lift_element (p := p) (K := K) m N
        j) with hxE
  set bounded_degree_nonvanishing_2 : Matrix (Fin N) (Fin N) (WittVector p (doubly_iterated_poly_ring K m N)) :=
    galois_orbit_finiteness_2.map (WittVector.map (algebraMap K (doubly_iterated_poly_ring K m N))) with index_membership
  set ε : witt_vector_family p (Fin N) (doubly_iterated_poly_ring K m N) := teichm_ller_lift p (fun _ : Fin N => m + 1) (iterated_poly_ring K m N) with hε
  set ε' : Fin N → WittVector p (doubly_iterated_poly_ring K m N) := Matrix.mulVec bounded_degree_nonvanishing_2⁻¹ ε with hε'
  set η : witt_vector_family p (Fin N) (doubly_iterated_poly_ring K m N) := fun l => τ * ε l with hη
  set h_z_mem_e : witt_vector_family p (Fin N) (doubly_iterated_poly_ring K m N) :=
    witt_vector_family.map (ev K (fun _ : Fin N => m + 1) x_i_in_e : (computable_with_exp_bound K fun _ : Fin N => m + 1) →+* doubly_iterated_poly_ring K m N)
      (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) with h_z_bounded
  set V : witt_vector_family p (Fin N) (doubly_iterated_poly_ring K m N) := fun l =>
    WittVector.map (ι₂ : iterated_poly_ring K m N →+* doubly_iterated_poly_ring K m N)
        (witt_vector_family.map ((Polynomial.CAlgHom : (computable_with_exp_bound K fun _ : Fin N => m + 1) →ₐ[K] iterated_poly_ring K m N) :
          (computable_with_exp_bound K fun _ : Fin N => m + 1) →+* iterated_poly_ring K m N) (teichm_ller_lift p (fun _ : Fin N => m + 1) K) l) +
      (if l = j then 1 else τ) * ε' l with hV
  set W : witt_vector_family p (Fin N) (doubly_iterated_poly_ring K m N) := fun l => τ ^ (Pi.single j 1 : Fin N →
      ℕ) l * V l with hW
  have hWx : ∀ l, W l = x_i_in_e l + τ * ε' l := by
    intro l
    simp only [hW, hV, hxE, witt_vector_family.map, teichmuller_lift_element, map_mul, map_pow, WittVector.map_teichmuller,
      RingHom.coe_coe, h_involves_eq, Pi.single_apply]
    split_ifs <;> ring
  have hunit : IsUnit bounded_degree_nonvanishing_2.det := by
    have h : bounded_degree_nonvanishing_2.det = WittVector.map (algebraMap K (doubly_iterated_poly_ring K m
        N)) galois_orbit_finiteness_2.det := (RingHom.map_det _ galois_orbit_finiteness_2).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ det_bound_divisibility).map _
  have hinv : ∀ i, ∑ j', bounded_degree_nonvanishing_2 i j' * ε' j' = ε i := by
    intro i
    have h : Matrix.mulVec bounded_degree_nonvanishing_2 ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have existence_special_eigenvector : ∀ i, WittVector.truncate (m + 1)
      (witt_vector_family.map (ev K (fun _ : Fin N => m + 1) W : (computable_with_exp_bound K fun _ : Fin N => m + 1) →+* doubly_iterated_poly_ring K m N)
        (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) i) = WittVector.truncate (m + 1) ((h_z_mem_e + η) i) := by
    intro i
    rw [Pi.add_apply, map_add, h_z_bounded, truncate_map_matrix_witt_vector, truncate_map_matrix_witt_vector, ← map_add]
    congr 1
    simp only [hWx, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [hη]
    beta_reduce
    rw [← hinv i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [index_membership, Matrix.map_apply]
    ring
  have hG : ev K _ W (ev K _ (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) P) = ev K (fun _ : Fin N => m + 1) (h_z_mem_e +
      η) P := by
    rw [ev_map_commute]
    exact DFunLike.congr_fun (ev_witt_truncation_invariant existence_special_eigenvector) P
  have subgroup_le : ev K _ W (ev K _ (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) P) ∈ Ideal.span {finrank_eigenspace_bound_and_ker_condition ^ k} := by
    set Q := ev K (fun _ : Fin N => m + 1) (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) P with hQ
    rw [Q.as_sum, map_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have hka : k ≤ weighted_finsupp_weight_height_and_lattice_definitions p (Pi.single j 1 : Fin N → ℕ) a := by
      have h1 : δ ≤ field_extension_degree p (indicator_function_graded_ideal_witt_constructions {j}) a := by
        have h := hP j
        rw [weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at h
        exact h (Finset.mem_coe.2 ha)
      have h2 := coeff_real_cast_mul_pow (p := p) (Pi.single j 1 : Fin N → ℕ) a
      rw [hsj] at h2
      exact Nat.ceil_le.2 (by rw [h2]; exact mul_le_mul_of_nonneg_right h1 hp.le)
    have applied : ev K _ W (monomial a 1) = finrank_eigenspace_bound_and_ker_condition ^ weighted_finsupp_weight_height_and_lattice_definitions p (Pi.single j 1 : Fin N →
        ℕ) a * ev K _ V (monomial a 1) :=
      teichmuller_monomial_scaling finrank_eigenspace_bound_and_ker_condition _ V a
    rw [show (monomial a (Q.coeff a) : computable_with_exp_bound K fun _ : Fin N => m + 1) = C (Q.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one], map_mul, applied, ← Nat.add_sub_cancel' hka, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton_self _)))
  have log_height_bound : ∀ J, ev K (fun _ : Fin N => m + 1) h_z_mem_e (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (teichmuller_lift_element (p := p) (K := K) m N j) (ev K _ (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) (D p
          K J P)) *
        Polynomial.X ^ weighted_finsupp_weight_height_and_lattice_definitions p (fun _ : Fin N => 1) J) := by
    intro J
    have eta_le_one : ev K _ η (monomial J 1) = finrank_eigenspace_bound_and_ker_condition ^ weighted_finsupp_weight_height_and_lattice_definitions p (fun _ : Fin N =>
        1) J * ev K _ ε (monomial J 1) := by
      have h := teichmuller_monomial_scaling (p := p) (K := K) finrank_eigenspace_bound_and_ker_condition (fun _ : Fin N => 1) ε J
      simpa only [pow_one] using h
    rw [h_z_bounded, ← ev_map_commute, hxE, ← ev_map_commute, eta_le_one, hε, ev_monomial_identity, h_involves_eq, all_t_in_e, ← C_pow, ← mul_assoc, ←
        C_mul,
      C_mul_monomial, mul_one]
  have h_deg : (ev K (fun _ : Fin N => m + 1) (h_z_mem_e + η) P).coeff I =
      ev K _ (teichmuller_lift_element (p := p) (K := K) m N j) (ev K _ (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) (D p K I P)) *
        Polynomial.X ^ weighted_finsupp_weight_height_and_lattice_definitions p (fun _ : Fin N => 1) I := by
    rw [truncated_binomial_matrix h_z_mem_e η P (Finset.subset_insert I _), coeff_sum]
    simp only [log_height_bound, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]
  obtain ⟨G, h_log_height_bound_6⟩ := Ideal.mem_span_singleton.1 (hG ▸ subgroup_le)
  have h_bound_23 : ev K _ (teichmuller_lift_element (p := p) (K := K) m N j) (ev K _ (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) (D p K
      I P)) *
      Polynomial.X ^ weighted_finsupp_weight_height_and_lattice_definitions p (fun _ : Fin N => 1) I = Polynomial.X ^ k * G.coeff I := by
    rw [← h_deg, h_log_height_bound_6, all_t_in_e, ← C_pow, coeff_C_mul]
  rw [weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
  intro a ha
  have ha' : (ev K _ (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) (D p K I P)).coeff a ≠ 0 := mem_support_iff.1
      (Finset.mem_coe.1 ha)
  have transfer_prop_a : k ≤ weighted_finsupp_weight_height_and_lattice_definitions p (Pi.single j 1 : Fin N → ℕ) a + weighted_finsupp_weight_height_and_lattice_definitions p (fun _ : Fin N =>
      1) I := by
    by_contra hlt
    have h := congrArg (fun f => Polynomial.coeff f
      (weighted_finsupp_weight_height_and_lattice_definitions p (Pi.single j 1 : Fin N → ℕ) a + weighted_finsupp_weight_height_and_lattice_definitions p (fun _ : Fin N => 1) I)) h_bound_23
    simp only at h
    rw [Polynomial.coeff_mul_X_pow, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
      if_neg hlt] at h
    apply ha'
    rw [← coeff_ev_lift_identity (p := p) j, h]
    simp
  have h3 := coeff_real_cast_mul_pow (p := p) (Pi.single j 1 : Fin N → ℕ) a
  have h4 := coeff_real_cast_mul_pow (p := p) (fun _ : Fin N => 1) I
  rw [hsj] at h3
  rw [h1f] at h4
  have h5 : δ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have reduction_coordinate_height_dichotomy : (k : ℝ) ≤ (field_extension_degree p (indicator_function_graded_ideal_witt_constructions {j}) a + field_extension_degree p 1 I) * (p : ℝ) ^ m := by
    have h := (Nat.cast_le (α := ℝ)).2 transfer_prop_a
    rw [Nat.cast_add, h3, h4] at h
    linarith
  have h7 : δ ≤ field_extension_degree p (indicator_function_graded_ideal_witt_constructions {j}) a + field_extension_degree p 1 I := le_of_mul_le_mul_right (h5.trans reduction_coordinate_height_dichotomy) hp
  change δ - c ≤ field_extension_degree p (indicator_function_graded_ideal_witt_constructions {j}) a
  linarith

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds

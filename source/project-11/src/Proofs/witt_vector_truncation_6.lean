import Proofs.witt_vector_height_bounds
import Proofs.witt_verschiebung_coefficients
import Proofs.witt_vector_evaluation_3
import Proofs.witt_vector_variables
import Auxiliary.witt_teichmuller_twist
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

abbrev witt_vector_with_dependency_N1 (K : Type) [Field K] (m N : ℕ) : Type := computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1

abbrev witt_vector_with_dependency_N (K : Type) [Field K] (m N : ℕ) : Type := computable_with_exp_bound (witt_vector_with_dependency_N1 K m N) fun _ : Fin N => m + 1

def zero_element_witt_vector_dep (m N : ℕ) : tree_node_tree_pullback_submodule fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

def witt_weight_height_and_lattice_definitions (p : ℕ) {ι : Type} {dep : ι → ℕ} (J : grid_index_type dep) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) J

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_vector_coefficient_formula_polynomial_system_degree_bounds {ι : Type} {m : ℕ} (a : grid_index_type fun _ : ι => m + 1) :
    (witt_weight_height_and_lattice_definitions p a : ℝ) = field_extension_degree p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [witt_weight_height_and_lattice_definitions, field_extension_degree]
  | add a b ha hb =>
    have h1 : witt_weight_height_and_lattice_definitions p (a + b) = witt_weight_height_and_lattice_definitions p a + witt_weight_height_and_lattice_definitions p b := map_add _ _ _
    have h2 : field_extension_degree p 1 (a + b) = field_extension_degree p 1 a + field_extension_degree p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [witt_weight_height_and_lattice_definitions, field_extension_degree, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
        one_mul, monomial_weight]
    push_cast
    field_simp
    ring

theorem teichmuller_evaluation_monomial {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (c : B) (J : grid_index_type dep) :
    ev K dep (fun l => WittVector.teichmuller p (C c : computable_with_exp_bound B dep) * teichm_ller_lift p dep B l) (monomial J 1) =
      C (c ^ witt_weight_height_and_lattice_definitions p J) * monomial J 1 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [witt_weight_height_and_lattice_definitions]
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : computable_with_exp_bound K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have h : (monomial (a + b) 1 : computable_with_exp_bound B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have hw : witt_weight_height_and_lattice_definitions p (a + b) = witt_weight_height_and_lattice_definitions p a + witt_weight_height_and_lattice_definitions p b := map_add _ _ _
    rw [hK, h, map_mul, ha, hb, hw, pow_add, map_mul]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial]
    simp only [map_pow, ev_witt_X_is_coeff]
    rw [valuation_weight_filtration.teichmuller_times_witt_coeff, variable_filtration_witt_coefficient.coeff_of_witt_poly]
    simp only [witt_weight_height_and_lattice_definitions, Finsupp.weight_single, smul_eq_mul, map_pow]
    ring

theorem truncate_map_matrix_witt_vector {N m : ℕ} {S : Type} [CommRing S] [Algebra K S]
    (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K)) (x : witt_vector_family p (Fin N) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (witt_vector_family.map (ev K (fun _ : Fin N => m + 1) x : (computable_with_exp_bound K fun _ : Fin N => m + 1) →+* S)
          (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) i) =
      WittVector.truncate (m + 1) (∑ j, WittVector.map (algebraMap K S) (galois_orbit_finiteness_2 i j) * x j) := by
  have hC : ∀ c : WittVector p K,
      WittVector.map (ev K (fun _ : Fin N => m + 1) x : (computable_with_exp_bound K fun _ : Fin N => m + 1) →+* S)
        (WittVector.map (C : K →+* computable_with_exp_bound K fun _ : Fin N => m + 1) c) = WittVector.map (algebraMap K
            S) c := by
    intro c
    ext n
    simp only [WittVector.map_coeff, RingHom.coe_coe]
    exact (ev K (fun _ : Fin N => m + 1) x).commutes _
  simp only [witt_vector_family.map, matrix_witt_vector_eval, map_sum, map_mul, hC]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact truncate_map_ev_teichmuller (K := K) (dep := fun _ : Fin N => m + 1) x j

theorem truncate_map_special_element {N m : ℕ} {S : Type} [CommRing S] [Algebra K S] (e : Fin N → ℕ)
    (W : witt_vector_family p (Fin (N + 1)) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (witt_vector_family.map (ev K (fun _ : Fin (N + 1) => m + 1) W : (computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1) →+* S)
          (monomial_witt_vector p K m N e) i) =
      WittVector.truncate (m + 1) (W 0 ^ e i * W i.succ) := by
  simp only [witt_vector_family.map, monomial_witt_vector, map_mul, map_pow]
  congr 1
  · exact congrArg (· ^ e i) (truncate_map_ev_teichmuller (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W 0)
  · exact truncate_map_ev_teichmuller (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W i.succ

end

theorem derivative_height_bound_polynomial_system_degree_bounds_3 : derivative_height_bound_polynomial_system_degree_bounds_2 := by
  intro p _ K _ _ N r₁ m c galois_orbit_finiteness_2 e P σ det_bound_divisibility he hQ I hI
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  set R := (m + 1) * r₁ with hR
  set k := ⌈σ * (p : ℝ) ^ m⌉₊
  set t : witt_vector_with_dependency_N1 K m N := X (zero_element_witt_vector_dep m N) with ht
  set Q : witt_vector_with_dependency_N1 K m N := ev K _ (monomial_witt_vector p K m N e) (ev K _ (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) P) with q_zero_eq
  have hQa : Q ∈ Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (zero_element_witt_vector_dep m N) k}) := by
    rw [mem_ideal_span_monomial_image]
    rw [support_restriction_submodule, mem_restrictSupport_iff] at hQ
    intro a ha
    refine ⟨_, rfl, Finsupp.single_le_iff.2 (Nat.ceil_le.2 ?_)⟩
    have h := hQ (Finset.mem_coe.2 ha)
    exact (le_div_iff₀ hp).1 h
  set ι₀ : witt_vector_with_dependency_N1 K m N →ₐ[K] witt_vector_with_dependency_N K m N := IsScalarTower.toAlgHom K _ _
  have h_iota_eq_c : ∀ b, ι₀ b = C b := fun b => rfl
  set sub_zero_one : WittVector p (witt_vector_with_dependency_N K m N) :=
    WittVector.map (ι₀ : witt_vector_with_dependency_N1 K m N →+* witt_vector_with_dependency_N K m N) (teichm_ller_lift p (fun _ : Fin (N + 1) => m + 1) K
        0) with u_exists_x
  set im_norm_product_bound : Fin N → WittVector p (witt_vector_with_dependency_N K m N) := fun j =>
    WittVector.map (ι₀ : witt_vector_with_dependency_N1 K m N →+* witt_vector_with_dependency_N K m N) (teichm_ller_lift p (fun _ : Fin (N + 1) => m + 1) K
        j.succ)
  set τ : WittVector p (witt_vector_with_dependency_N K m N) := WittVector.teichmuller p (ι₀ t) with hτ
  set bounded_degree_nonvanishing_2 : Matrix (Fin N) (Fin N) (WittVector p (witt_vector_with_dependency_N K m N)) :=
    galois_orbit_finiteness_2.map (WittVector.map (algebraMap K (witt_vector_with_dependency_N K m N)))
  set ε : witt_vector_family p (Fin N) (witt_vector_with_dependency_N K m N) := teichm_ller_lift p (fun _ : Fin N => m + 1) (witt_vector_with_dependency_N1 K m N)
  set ε' : Fin N → WittVector p (witt_vector_with_dependency_N K m N) := Matrix.mulVec bounded_degree_nonvanishing_2⁻¹ ε with hε'
  set Y : Fin N → WittVector p (witt_vector_with_dependency_N K m N) := fun j =>
    im_norm_product_bound j + τ ^ ((m + 1) * (r₁ - e j)) * teichmuller_geometric_partial_sum p (m + 1) sub_zero_one ^ e j * ε' j with hY
  set W : witt_vector_family p (Fin (N + 1)) (witt_vector_with_dependency_N K m N) := Fin.cons sub_zero_one Y
  set η : witt_vector_family p (Fin N) (witt_vector_with_dependency_N K m N) := fun l =>
    WittVector.teichmuller p (C (t ^ R) : witt_vector_with_dependency_N K m N) * teichm_ller_lift p (fun _ : Fin N => m + 1) (witt_vector_with_dependency_N1 K
        m N) l with hη
  set h_z_mem_e : witt_vector_family p (Fin N) (witt_vector_with_dependency_N K m N) :=
    witt_vector_family.map (ev K (fun _ : Fin N => m + 1) (witt_vector_family.map (ι₀ : witt_vector_with_dependency_N1 K m N →+* witt_vector_with_dependency_N K m N) (monomial_witt_vector p K
        m N e)) :
      (computable_with_exp_bound K fun _ : Fin N => m + 1) →+* witt_vector_with_dependency_N K m N) (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) with h_z_bounded
  have h_coeff_zero : sub_zero_one.coeff 0 = ι₀ t := by
    rw [u_exists_x, WittVector.map_coeff, ht]
    exact congrArg _ (variable_filtration_witt_coefficient.coeff_of_witt_poly (p := p) (K := K) (zero_element_witt_vector_dep m N))
  have h_nonzero_points_sum : WittVector.truncate (m + 1) sub_zero_one * WittVector.truncate (m + 1) (teichmuller_geometric_partial_sum p (m + 1)
      sub_zero_one) =
      WittVector.truncate (m + 1) τ ^ (m + 1) := by
    rw [← map_mul, ← map_pow, variable_filtration_witt_coefficient.witt_truncate_eq_iff]
    intro j hj
    rw [teichmuller_power_coefficient_agreement_holds p _ (m + 1) sub_zero_one j hj, h_coeff_zero, hτ]
  have hunit : IsUnit bounded_degree_nonvanishing_2.det := by
    have h : bounded_degree_nonvanishing_2.det = WittVector.map (algebraMap K (witt_vector_with_dependency_N K m N)) galois_orbit_finiteness_2.det := (RingHom.map_det _
        galois_orbit_finiteness_2).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ det_bound_divisibility).map _
  have hinv : ∀ i, ∑ j, bounded_degree_nonvanishing_2 i j * ε' j = ε i := by
    intro i
    have h : Matrix.mulVec bounded_degree_nonvanishing_2 ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have log_height_bound : ∀ j, WittVector.truncate (m + 1) (sub_zero_one ^ e j * Y j) =
      WittVector.truncate (m + 1) (sub_zero_one ^ e j * im_norm_product_bound j) +
        WittVector.truncate (m + 1) (τ ^ R) * WittVector.truncate (m + 1) (ε' j) := by
    intro j
    have has_fderiv_proj : R = (m + 1) * e j + (m + 1) * (r₁ - e j) := by
      rw [hR, ← mul_add, Nat.add_sub_cancel' (he j)]
    have h_tau_commutes : WittVector.truncate (m + 1) τ ^ R =
        (WittVector.truncate (m + 1) sub_zero_one * WittVector.truncate (m + 1) (teichmuller_geometric_partial_sum p (m + 1)
            sub_zero_one)) ^ e j *
          WittVector.truncate (m + 1) τ ^ ((m + 1) * (r₁ - e j)) := by
      rw [h_nonzero_points_sum, ← pow_mul, ← pow_add, ← has_fderiv_proj]
    simp only [hY, mul_add, map_add, map_mul, map_pow]
    rw [h_tau_commutes]
    ring
  have h_tau_commutes : WittVector.teichmuller p (C (t ^ R) : witt_vector_with_dependency_N K m N) = τ ^ R := by
    have h : (C (t ^ R) : witt_vector_with_dependency_N K m N) = ι₀ t ^ R := by rw [h_iota_eq_c, map_pow]
    rw [h, map_pow]
  have existence_special_eigenvector : ∀ i, WittVector.truncate (m + 1)
      (witt_vector_family.map (ev K (fun _ : Fin N => m + 1)
        (witt_vector_family.map (ev K (fun _ : Fin (N + 1) => m + 1) W : witt_vector_with_dependency_N1 K m N →+* witt_vector_with_dependency_N K m N) (monomial_witt_vector p
            K m N e)) :
          (computable_with_exp_bound K fun _ : Fin N => m + 1) →+* witt_vector_with_dependency_N K m N) (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) i) =
      WittVector.truncate (m + 1) ((h_z_mem_e + η) i) := by
    intro i
    have hz : WittVector.truncate (m + 1) (h_z_mem_e i) =
        ∑ j, WittVector.truncate (m + 1) (bounded_degree_nonvanishing_2 i j) * WittVector.truncate (m + 1) (sub_zero_one ^ e j * im_norm_product_bound
            j) := by
      rw [h_z_bounded, truncate_map_matrix_witt_vector, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      simp only [witt_vector_family.map, monomial_witt_vector, map_mul, map_pow]
      rfl
    have eta_bound : η i = τ ^ R * ε i := by rw [hη, h_tau_commutes]
    calc _ = ∑ j, WittVector.truncate (m + 1) (bounded_degree_nonvanishing_2 i j) * WittVector.truncate (m + 1) (sub_zero_one ^ e j * Y
           j) := by
          rw [truncate_map_matrix_witt_vector, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, truncate_map_special_element]
          rfl
      _ = ∑ j, (WittVector.truncate (m + 1) (bounded_degree_nonvanishing_2 i j) * WittVector.truncate (m + 1) (sub_zero_one ^ e j * im_norm_product_bound
          j) +
            WittVector.truncate (m + 1) (τ ^ R) *
              (WittVector.truncate (m + 1) (bounded_degree_nonvanishing_2 i j) * WittVector.truncate (m + 1) (ε' j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [log_height_bound j]
          ring
      _ = WittVector.truncate (m + 1) ((h_z_mem_e + η) i) := by
          rw [Pi.add_apply, map_add, hz, eta_bound, map_mul, ← hinv i, map_sum, Finset.sum_add_distrib,
              Finset.mul_sum]
          simp only [map_mul]
  have hG : ev K (fun _ : Fin (N + 1) => m + 1) W Q = ev K (fun _ : Fin N => m + 1) (h_z_mem_e + η) P := by
    rw [q_zero_eq, ev_map_commute, ev_map_commute]
    exact DFunLike.congr_fun (ev_witt_truncation_invariant existence_special_eigenvector) P
  have hgen : ev K (fun _ : Fin (N + 1) => m + 1) W (monomial (Finsupp.single (zero_element_witt_vector_dep m N) k) 1) =
      C (monomial (Finsupp.single (zero_element_witt_vector_dep m N) k) 1) := by
    rw [← X_pow_eq_monomial, map_pow, map_pow, ev_witt_X_is_coeff]
    congr 1
  have h_prime_data : ev K (fun _ : Fin N => m + 1) (h_z_mem_e + η) P ∈
      Ideal.map (C : witt_vector_with_dependency_N1 K m N →+* witt_vector_with_dependency_N K m N)
        (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (zero_element_witt_vector_dep m N) k})) := by
    have subgroup_le : ev K (fun _ : Fin (N + 1) => m + 1) W Q ∈
        Ideal.map (C : witt_vector_with_dependency_N1 K m N →+* witt_vector_with_dependency_N K m N)
          (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (zero_element_witt_vector_dep m N) k})) := by
      have hQs : Q ∈ Ideal.span {(monomial (Finsupp.single (zero_element_witt_vector_dep m N) k) 1 : witt_vector_with_dependency_N1 K m N)} := by
        rw [← Set.image_singleton (f := fun s => monomial s (1 : K))]
        exact hQa
      obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 hQs
      rw [show Q = f * monomial (Finsupp.single (zero_element_witt_vector_dep m N) k) 1 from hf.symm, map_mul, hgen]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl, rfl⟩))
    exact hG ▸ subgroup_le
  have eval_at_shifted : ∀ J, ev K (fun _ : Fin N => m + 1) h_z_mem_e (D p K J P) =
      ι₀ (ev K _ (monomial_witt_vector p K m N e) (ev K _ (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) (D p K J P))) := by
    intro J
    rw [ev_map_commute ι₀ (monomial_witt_vector p K m N e), ev_map_commute]
  have h_ratio_bound_3 : ∀ J, ev K (fun _ : Fin N => m + 1) h_z_mem_e (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (monomial_witt_vector p K m N e) (ev K _ (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) (D p K J P)) *
        (t ^ R) ^ witt_weight_height_and_lattice_definitions p J) := by
    intro J
    rw [eval_at_shifted, hη, teichmuller_evaluation_monomial, h_iota_eq_c, ← mul_assoc, ← map_mul, C_mul_monomial,
        mul_one]
  have h_deg : (ev K (fun _ : Fin N => m + 1) (h_z_mem_e + η) P).coeff I =
      ev K _ (monomial_witt_vector p K m N e) (ev K _ (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) (D p K I P)) * (t ^
          R) ^ witt_weight_height_and_lattice_definitions p I := by
    rw [truncated_binomial_matrix h_z_mem_e η P (Finset.subset_insert I _), coeff_sum]
    simp only [h_ratio_bound_3, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, if_true]
  have weighted_sum_def := MvPolynomial.mem_map_C_iff.1 h_prime_data I
  rw [h_deg, mem_ideal_span_monomial_image] at weighted_sum_def
  rw [support_restriction_submodule, mem_restrictSupport_iff]
  intro a ha
  have hmem : a + Finsupp.single (zero_element_witt_vector_dep m N) (R * witt_weight_height_and_lattice_definitions p I) ∈
      (ev K _ (monomial_witt_vector p K m N e) (ev K _ (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) (D p K I P)) *
        (t ^ R) ^ witt_weight_height_and_lattice_definitions p I).support := by
    rw [mem_support_iff, ← pow_mul, ht, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
    exact mem_support_iff.1 ha
  obtain ⟨s, hs, hle⟩ := weighted_sum_def _ hmem
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have hk' : k ≤ a (zero_element_witt_vector_dep m N) + R * witt_weight_height_and_lattice_definitions p I := by
    simpa using Finsupp.single_le_iff.1 hle
  have h1 : σ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have h2 : (k : ℝ) ≤ a (zero_element_witt_vector_dep m N) + ((m : ℝ) + 1) * r₁ * (field_extension_degree p 1 I * (p : ℝ) ^ m) := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    rw [Nat.cast_add, Nat.cast_mul, witt_vector_coefficient_formula_polynomial_system_degree_bounds, hR] at h
    push_cast at h
    linarith
  have total_coeff_degree : ((m : ℝ) + 1) * r₁ * field_extension_degree p 1 I ≤ (m + 1) * (r₁ + 1) * c := by
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * r₁ := by positivity
    calc ((m : ℝ) + 1) * r₁ * field_extension_degree p 1 I ≤ ((m : ℝ) + 1) * r₁ * c := mul_le_mul_of_nonneg_left hI h0
      _ ≤ _ := by nlinarith
  change _ ≤ (a (zero_element_witt_vector_dep m N) : ℝ) / (p : ℝ) ^ m
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right total_coeff_degree hp.le]

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds

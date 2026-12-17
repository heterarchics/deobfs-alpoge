import Proofs.stalk_image_subring_closure
import Proofs.coordinate_derivations_basis

noncomputable section

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : cone_data_transcendence_cone_existence k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

def scaled_dual_vector (D : IdealSheafDataStructure Y₀ Y g d b₀) (b : Fin (Y.M + 1)) (i : Fin D.R) : derivation_with_scalar_type k K :=
  (Y.x b ^ (D.e - 1))⁻¹ • D.ν i

def scaled_dual_covector (D : IdealSheafDataStructure Y₀ Y g d b₀) (b : Fin (Y.M + 1)) (a : Fin D.P) :
    Module.Dual K (derivation_with_scalar_type k K) :=
  (Y.x b ^ (D.kf + 1))⁻¹ • D.ω a

variable (D : IdealSheafDataStructure Y₀ Y g d b₀) (b : Fin (Y.M + 1))

theorem scaled_dual_vector_in_submodule (i : Fin D.R) : scaled_dual_vector D b i ∈ associated_submodule Y₀ Y g d b₀ b := by
  rw [D.assoc_submodule_eq b]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem scaled_dual_covector_in_submodule (a : Fin D.P) : scaled_dual_covector D b a ∈ dual_submodule_at_branch Y₀ Y g d b₀ b := by
  rw [D.kaehler_span_eq b]
  exact Submodule.subset_span ⟨a, rfl⟩

theorem unscale_dual_vector (i : Fin D.R) : D.ν i = Y.x b ^ (D.e - 1) • scaled_dual_vector D b i :=
  (smul_inv_smul₀ (pow_ne_zero _ (Y.x_ne b)) _).symm

theorem unscale_dual_covector (a : Fin D.P) : D.ω a = Y.x b ^ (D.kf + 1) • scaled_dual_covector D b a :=
  (smul_inv_smul₀ (pow_ne_zero _ (Y.x_ne b)) _).symm

theorem submodule_as_span_of_scaled_vectors :
    associated_submodule Y₀ Y g d b₀ b = Submodule.span (Y.fin2_decompose b) (Set.range (scaled_dual_vector D b)) :=
  D.assoc_submodule_eq b

theorem dual_submodule_as_span_of_scaled_covectors :
    dual_submodule_at_branch Y₀ Y g d b₀ b = Submodule.span (Y.fin2_decompose b) (Set.range (scaled_dual_covector D b)) :=
  D.kaehler_span_eq b

variable {q : PrimeSpectrum (Y.fin2_decompose b)} {v : Module.Basis (Fin (n + 1)) K (derivation_with_scalar_type k K)}

theorem aeval_sigma_div_formula (i : Fin D.R) (l : Fin (Y.M + 1)) :
    aeval Y.x (D.σ i l) / Y.x b ^ D.e =
      ∑ m, v.repr (scaled_dual_vector D b i) m * (apply_derivation_with_scalar (v m) (Y.x l) / Y.x b) := by
  have hxb := Y.x_ne b
  have h2 : derivation_pair_is_linear_map (Y.x l) (scaled_dual_vector D b i) =
      ∑ m, v.repr (scaled_dual_vector D b i) m * apply_derivation_with_scalar (v m) (Y.x l) := by
    conv_lhs => rw [← v.sum_repr (scaled_dual_vector D b i)]
    simp only [map_sum, map_smul, derivation_pair_linear_map_apply, smul_eq_mul]
  have he : Y.x b ^ D.e = Y.x b ^ (D.e - 1) * Y.x b := by
    rw [← pow_succ, Nat.sub_add_cancel D.e_at_least_one]
  rw [D.witt_vector_eval_eq, ← derivation_pair_linear_map_apply, unscale_dual_vector D b i, map_smul, h2, he, smul_eq_mul,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

theorem aeval_theta_div_formula (i : Fin D.R) (a : Fin D.P) :
    aeval Y.x (D.θ i a) / Y.x b ^ (D.e + D.kf) =
      ∑ m, v.repr (scaled_dual_vector D b i) m * scaled_dual_covector D b a (v m) := by
  have hxb := Y.x_ne b
  have h2 : scaled_dual_covector D b a (scaled_dual_vector D b i) =
      ∑ m, v.repr (scaled_dual_vector D b i) m * scaled_dual_covector D b a (v m) := by
    conv_lhs => rw [← v.sum_repr (scaled_dual_vector D b i)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have he : Y.x b ^ (D.e + D.kf) = Y.x b ^ (D.kf + 1) * Y.x b ^ (D.e - 1) := by
    rw [← pow_add]
    congr 1
    have := D.e_at_least_one
    omega
  rw [D.aeval_theta_eq_omega, unscale_dual_covector D b a, unscale_dual_vector D b i, LinearMap.smul_apply, map_smul, h2, he,
    smul_eq_mul, smul_eq_mul]
  field_simp

variable {z : Fin n → K} {a : Fin n → ℕ} {data_structure_height_bounds_and_theta_series_approximation : Fin n → Derivation k K K}

theorem aeval_u_div_formula (ratio_le_sum_cross : ⇑v = extended_basis_from_derivations (log_barrier_function z a) data_structure_height_bounds_and_theta_series_approximation (Y.x b)) (c : Fin D.P) :
    aeval Y.x (D.u c) / Y.x b ^ (D.kf + 1) = scaled_dual_covector D b c (v 0) := by
  have hxb := Y.x_ne b
  rw [D.valuation_of_one_minus_product, unscale_dual_covector D b c, ratio_le_sum_cross]
  simp only [extended_basis_from_derivations, Fin.cons_zero, LinearMap.smul_apply, smul_eq_mul]
  field_simp

theorem v_zero_ratio_identity (ratio_le_sum_cross : ⇑v = extended_basis_from_derivations (log_barrier_function z a) data_structure_height_bounds_and_theta_series_approximation (Y.x b)) (l : Fin (Y.M + 1)) :
    apply_derivation_with_scalar (v 0) (Y.x l) / Y.x b = Y.x l / Y.x b := by
  rw [ratio_le_sum_cross]
  simp [extended_basis_from_derivations, apply_derivation_with_scalar]

theorem v_succ_ratio_identity (ratio_le_sum_cross : ⇑v = extended_basis_from_derivations (log_barrier_function z a) data_structure_height_bounds_and_theta_series_approximation (Y.x b)) (m : Fin n)
    (l : Fin (Y.M + 1)) :
    apply_derivation_with_scalar (v m.succ) (Y.x l) / Y.x b = log_barrier_function z a m * data_structure_height_bounds_and_theta_series_approximation m (Y.x l / Y.x b) := by
  have hxb := Y.x_ne b
  rw [ratio_le_sum_cross, Derivation.leibniz_div]
  simp only [extended_basis_from_derivations, Fin.cons_succ, apply_derivation_with_scalar, Derivation.smul_apply, smul_eq_mul]
  field_simp
  ring

section Regular

variable (ht : ∀ m, ∃ t : Y.fin2_decompose b, t ∉ q.asIdeal ∧ (t : K) • v m ∈ associated_submodule Y₀ Y g d b₀ b)
  (hreg : ∀ w ∈ associated_submodule Y₀ Y g d b₀ b, ∀ m, v.repr w m ∈ Y.germ_image_set b q)

include hreg in
theorem repr_scaled_vector_in_lattice (i : Fin D.R) (m : Fin (n + 1)) :
    v.repr (scaled_dual_vector D b i) m ∈ Y.germ_image_set b q :=
  hreg _ (scaled_dual_vector_in_submodule D b i) m

include ht in
theorem covector_eval_in_lattice (c : Fin D.P) (m : Fin (n + 1)) :
    scaled_dual_covector D b c (v m) ∈ Y.germ_image_set b q := by
  obtain ⟨t, helper_prop_in_P, htv⟩ := ht m
  refine ⟨t, helper_prop_in_P, ?_⟩
  have := dual_module_membership_char.mp (scaled_dual_covector_in_submodule D b c) _ htv
  simpa only [map_smul, smul_eq_mul] using this

include ht in
theorem ratio_in_lattice (m : Fin (n + 1)) (l : Fin (Y.M + 1)) :
    apply_derivation_with_scalar (v m) (Y.x l) / Y.x b ∈ Y.germ_image_set b q := by
  obtain ⟨t, helper_prop_in_P, htv⟩ := ht m
  refine ⟨t, helper_prop_in_P, ?_⟩
  have := derivation_pair_coordinate_membership htv l
  rw [← derivation_pair_linear_map_apply, map_smul, smul_eq_mul, derivation_pair_linear_map_apply, mul_div_assoc] at this
  exact this

include ht in
theorem exists_idempotent_repr_decomposition (m : Fin (n + 1)) : ∃ t : Y.fin2_decompose b, t ∉ q.asIdeal ∧
    ∃ r : Fin D.R → Y.fin2_decompose b, ∀ m', ∑ i, (r i : K) * v.repr (scaled_dual_vector D b i) m' =
      if m = m' then (t : K) else 0 := by
  obtain ⟨t, helper_prop_in_P, htv⟩ := ht m
  rw [submodule_as_span_of_scaled_vectors D b] at htv
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.fin2_decompose b)).mp htv
  refine ⟨t, helper_prop_in_P, r, fun m' => ?_⟩
  have := congrArg (fun w => v.repr w m') hr
  simp only [map_sum, Subalgebra.smul_def, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at this
  rw [this, mul_ite, mul_one, mul_zero]

include hreg in
theorem exists_idempotent_dual_decomposition : ∃ t : Y.fin2_decompose b, t ∉ q.asIdeal ∧ ∀ m, ∃ r : Fin D.P → Y.fin2_decompose b,
    ∀ m', ∑ c, (r c : K) * scaled_dual_covector D b c (v m') = if m' = m then (t : K) else 0 := by
  classical
  have hP := fun i m => repr_scaled_vector_in_lattice D b hreg i m
  choose s hsq hsP using hP
  let t : Y.fin2_decompose b := ∏ i, ∏ m, s i m
  have helper_prop_in_P : t ∉ q.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    obtain ⟨m, -, hm⟩ := Ideal.IsPrime.prod_mem_iff.mp hi
    exact hsq i m hm
  have htP : ∀ i m, (t : K) * v.repr (scaled_dual_vector D b i) m ∈ Y.fin2_decompose b := by
    intro i m
    obtain ⟨c, hc⟩ : s i m ∣ t :=
      (Finset.dvd_prod_of_mem (fun m => s i m) (Finset.mem_univ m)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ m, s i m) (Finset.mem_univ i))
    rw [hc, Subalgebra.coe_mul, mul_comm (s i m : K), mul_assoc]
    exact mul_mem c.2 (hsP i m)
  refine ⟨t, helper_prop_in_P, fun m => ?_⟩
  have group_convolution_form : (t : K) • v.coord m ∈ dual_submodule_at_branch Y₀ Y g d b₀ b := by
    rw [dual_module_membership_char]
    intro w hw
    rw [submodule_as_span_of_scaled_vectors D b] at hw
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.fin2_decompose b)).mp hw
    simp only [LinearMap.smul_apply, map_sum, Subalgebra.smul_def, map_smul,
      Module.Basis.coord_apply, smul_eq_mul]
    exact sum_mem fun i _ => mul_mem (r i).2 (htP i m)
  rw [dual_submodule_as_span_of_scaled_covectors D b] at group_convolution_form
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.fin2_decompose b)).mp group_convolution_form
  refine ⟨r, fun m' => ?_⟩
  have := congrArg (fun f : Module.Dual K (derivation_with_scalar_type k K) => f (v m')) hr
  simp only [LinearMap.sum_apply, Subalgebra.smul_def, LinearMap.smul_apply,
    smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at this
  rw [this, mul_ite, mul_one, mul_zero]

end Regular

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

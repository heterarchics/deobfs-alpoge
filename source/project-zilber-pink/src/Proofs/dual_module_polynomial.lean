module
public import Proofs.divided_power_coefficients
public import Proofs.weighted_finsupp_ideal

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.sl2_representation_data
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem poly_eq_of_eval_eq [Infinite K] {P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (h : ∀ y : triplet_structure p ι K, ev K dep y P = ev K dep y Q) :
    P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : triplet_structure p ι K := fun l => WittVector.mk p fun j => if hj : j < dep l then x ⟨(l, j), hj⟩ else 0
  have hx : (fun v : tree_node_tree_pullback_submodule dep => (y v.1.1).coeff v.1.2) = x := funext fun v => by
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have hy := h y
  rw [ev, hx] at hy
  exact hy

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : spanning_communicator_condition dep →₀ E}

def to_mvpolynomial (t : spanning_communicator_condition dep →₀ E) (φ : Module.Dual K E) : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem dual_basis_coeff (φ : Module.Dual K E) (I : spanning_communicator_condition dep) : (to_mvpolynomial t φ).coeff I = φ (t I) := by
  classical
  rw [to_mvpolynomial, coeff_sum, Finset.sum_eq_single I (fun J _ left_kernel_of_one_minus_eps => by rw [coeff_monomial, if_neg left_kernel_of_one_minus_eps])
    fun hI => by rw [coeff_monomial, if_pos rfl, Finsupp.notMem_support_iff.mp hI, map_zero],
    coeff_monomial, if_pos rfl]

theorem dual_basis_support_subset (φ : Module.Dual K E) : (to_mvpolynomial t φ).support ⊆ t.support := fun I hI => by
  by_contra h
  rw [mem_support_iff, dual_basis_coeff, Finsupp.notMem_support_iff.mp h, map_zero] at hI
  exact hI rfl

omit [Fact p.Prime] in
theorem monic_polynomial_lifts_to_subring (φ : Module.Dual K E) (y : triplet_structure p ι K) : ev K dep y (to_mvpolynomial t φ) = φ (val t y) := by
  rw [to_mvpolynomial, map_sum, val, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : monomial I (φ (t I)) = φ (t I) • monomial I (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem poly_map_id (y : triplet_structure p ι K) : triplet_structure.map (algebraMap K K) y = y := by
  funext l
  simp only [triplet_structure.map, Algebra.algebraMap_self, WittVector.map_id, RingHom.id_apply]

theorem zmod_lift_decomposition {A : Type} [CommRing A] (t : spanning_communicator_condition dep →₀ E) (f : A →+* E)
    (hf : Function.Injective f) (h : ∀ I, ∃ a, f a = t I) :
    ∃ T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  refine ⟨∑ L ∈ t.support, monomial L (a L), support_sum.trans (Finset.biUnion_subset.mpr
    fun L hL => support_monomial_subset.trans (Finset.singleton_subset_iff.mpr hL)), fun I => ?_⟩
  rw [coeff_sum, Finset.sum_eq_single I (fun J _ left_kernel_of_one_minus_eps => by rw [coeff_monomial, if_neg left_kernel_of_one_minus_eps])
    fun hI => by rw [coeff_monomial, if_pos rfl]; exact hf (by
      rw [ha, map_zero, Finsupp.notMem_support_iff.mp hI]), coeff_monomial, if_pos rfl, ha]

variable [Infinite K]

theorem derivative_mul_left (h : multiplicative_homomorphism_structure p K t) (φ : Module.Dual K E) (y : triplet_structure p ι K) :
    transpose_2 dep K y (to_mvpolynomial t φ) = to_mvpolynomial t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  poly_eq_of_eval_eq (p := p) fun x => by
    simp only [artin_hasse_schubert_evaluation, poly_map_id, monic_polynomial_lifts_to_subring, h.add, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]

theorem derivative_mul_right (h : multiplicative_homomorphism_structure p K t) (φ : Module.Dual K E) (J : spanning_communicator_condition dep) :
    D p K J (to_mvpolynomial t φ) = to_mvpolynomial t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  poly_eq_of_eval_eq (p := p) fun y => by
    simp only [← ahs_coeff_via_evaluation, derivative_mul_left h, dual_basis_coeff, monic_polynomial_lifts_to_subring, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

theorem product_expansion_dual_module_derivation_divided_power (h : multiplicative_homomorphism_structure p K t) (I J : spanning_communicator_condition dep) :
    t I * t J = ∑ L ∈ t.support, scaled_matrix p I J L • t L := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K _).mp fun φ => ?_)
  have hc := divergence_coeff_formula (p := p) I J (to_mvpolynomial t φ) (dual_basis_support_subset φ)
  simp only [derivative_mul_right h, dual_basis_coeff, LinearMap.comp_apply, LinearMap.mulRight_apply] at hc
  rw [map_sub, hc, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun L _ => (map_zsmul φ _ _).symm

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem derivative_reduces_gamma_bound {γ : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (I : spanning_communicator_condition dep) (h : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) :
    D p K I Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 (γ - degree_2 p 1 I) := mem_open_sublevel_iff.mpr fun a ha => by
  obtain ⟨b, hb, hw⟩ := derivation_support_bound ha
  have hd : degree_2 p 1 b = degree_2 p 1 a + degree_2 p 1 I := by
    rw [weight_one_eval_formula, weight_one_eval_formula, weight_one_eval_formula, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hw, Pi.add_apply, Nat.cast_add]
    ring
  linarith [mem_open_sublevel_iff.mp h b hb]

theorem derivative_preserves_N_bound {N : ℝ} (I : spanning_communicator_condition dep) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (h : Q ∈ forall_D_t_T_o_m_x_R p dep K N) :
    D p K I Q ∈ forall_D_t_T_o_m_x_R p dep K N := mem_open_sublevel_iff.mpr fun a ha =>
  (mem_open_sublevel_iff.mp (derivative_reduces_gamma_bound I h) a ha).trans_le (sub_le_self _ (weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I))

theorem derivative_vanishes_below_threshold {N : ℝ} {I : spanning_communicator_condition dep} (hI : N < degree_2 p 1 I) {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (h : Q ∈ forall_D_t_T_o_m_x_R p dep K N) : D p K I Q = 0 := by
  by_contra kernel_nonzero
  obtain ⟨a, ha⟩ := ne_zero_iff.mp kernel_nonzero
  have h1 := mem_open_sublevel_iff.mp (derivative_reduces_gamma_bound I h) a (mem_support_iff.mpr ha)
  linarith [weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := 1) (fun _ => zero_le_one) a]

variable (p dep K) in
def at_4 (N : ℝ) : spanning_communicator_condition dep →₀ Module.End K (forall_D_t_T_o_m_x_R p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (derivative_preserves_N_bound I)) <|
    (sublevel_set_finite_graded_ideal_witt_constructions_4 (p := p) N).subset fun I hI => not_lt.mp fun hlt =>
      hI (LinearMap.ext fun Q => Subtype.ext (derivative_vanishes_below_threshold hlt Q.2))

theorem derivative_endo_coeq {N : ℝ} (I : spanning_communicator_condition dep) (Q : forall_D_t_T_o_m_x_R p dep K N) :
    (at_4 p dep K N I Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) = D p K I Q := rfl

theorem iterated_map_power_equals_D_power {N : ℝ} (I : spanning_communicator_condition dep) (k : ℕ) (Q : forall_D_t_T_o_m_x_R p dep K N) :
    ((at_4 p dep K N I ^ k) Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) = (D p K I ^ k) Q := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, derivative_endo_coeq]

theorem map_value_equals_opaque_function {N : ℝ} (y : triplet_structure p ι K) (Q : forall_D_t_T_o_m_x_R p dep K N) :
    (val (at_4 p dep K N) y Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) = transpose_2 dep K y Q := by
  have hs : (distance_bound_for_approximants_probabilistic_independence_bounds p dep K (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)).support ⊆ (at_4 p dep K N).support := fun I hI =>
    Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (by
      rw [← d_eq_coeff_of, ← derivative_endo_coeq, h0]
      rfl)
  rw [transpose_2, add_comm, ev_add_eq_sum_D _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, derivative_endo_coeq, Algebra.smul_def, ev_of_teichmuller,
    ← algebraMap_eq, eval_commutes_with_algebra_map_dual_module_derivation_divided_power_3, mul_comm]

theorem map_satisfies_structural_property (N : ℝ) : multiplicative_homomorphism_structure p K (at_4 p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext ((derivative_endo_coeq 0 Q).trans (by rw [D_zero]; rfl))
  add y y' := LinearMap.ext fun Q => Subtype.ext (by
    simp only [Module.End.mul_apply, map_value_equals_opaque_function, ahs_additive])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem element_has_real_bound (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) : ∃ N : ℝ, Q ∈ forall_D_t_T_o_m_x_R p dep K N := by
  exact ⟨∑ a ∈ Q.support, |degree_2 p 1 a| + 1, fun a ha => show degree_2 p 1 a < _ by
    linarith [Finset.single_le_sum (s := Q.support) (f := (|degree_2 p 1 ·|))
      (fun b _ => abs_nonneg _) ha, le_abs_self (degree_2 p 1 a)]⟩

end regular

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.sl2_representation_data

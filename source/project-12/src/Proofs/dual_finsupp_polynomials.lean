module
public import Proofs.divided_power_coefficients
public import Proofs.weighted_finsupp_ideal

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.sl2_representation_data
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem polynomial_identity_on_infinite_field [Infinite K] {P Q : computable_with_exp_bound K dep} (h : ∀ y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K, ev K dep y P = ev K dep y Q) : P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hy : ev K dep y = aeval x := by
    refine algHom_ext fun v => ?_
    rw [ev_X_eq_coeff, aeval_X]
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h y
  rwa [hy] at this

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : grid_index_type dep →₀ E}

def binomial_poly_def (t : grid_index_type dep →₀ E) (φ : Module.Dual K E) : computable_with_exp_bound K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem dual_finsupp_coeff_eq_phi (φ : Module.Dual K E) (I : grid_index_type dep) : (binomial_poly_def t φ).coeff I = φ (t I) := by
  classical
  rw [binomial_poly_def, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

theorem dual_finsupp_support_subset (φ : Module.Dual K E) : (binomial_poly_def t φ).support ⊆ t.support := fun I hI => by
  rw [mem_support_iff, dual_finsupp_coeff_eq_phi] at hI
  exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h, map_zero])

omit [Fact p.Prime] in
theorem dual_finsupp_eval_eq_phi_val (φ : Module.Dual K E) (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) : ev K dep y (binomial_poly_def t φ) = φ (val t y) := by
  rw [eval_as_sum_over_monomials y _ (dual_finsupp_support_subset φ), val, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [dual_finsupp_coeff_eq_phi, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem poly_map_id_eq_id (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) : main_hypothesis_structure_valuation_geometric_conditions_2.map (algebraMap K K) y = y := by
  funext l
  ext j
  simp [main_hypothesis_structure_valuation_geometric_conditions_2.map]

theorem gen_sub_iterate {A : Type} [CommRing A] (t : grid_index_type dep →₀ E) (f : A →+* E) (hf : Function.Injective f)
    (h : ∀ I, ∃ a, f a = t I) : ∃ T : computable_with_exp_bound A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  have hT : ∀ I, f ((∑ L ∈ t.support, monomial L (a L) : computable_with_exp_bound A dep).coeff I) = t I := fun I => by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hI
    · exact ha I
    · rw [Finsupp.notMem_support_iff.mp hI, map_zero]
  refine ⟨_, fun I hI => Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (hf ?_), hT⟩
  rw [hT, h0, map_zero]

variable [Infinite K]

theorem eval_dual_finsupp_eq_compose_mulLeft (h : multiplicative_homomorphism_structure p K t) (φ : Module.Dual K E) (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) :
    alg_ev_map dep K y (binomial_poly_def t φ) = binomial_poly_def t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  polynomial_identity_on_infinite_field (p := p) fun x => by
    rw [aeval_aeval_rename, poly_map_id_eq_id, dual_finsupp_eval_eq_phi_val, dual_finsupp_eval_eq_phi_val, h.add]
    rfl

theorem derivation_dual_finsupp_eq_compose_mulRight (h : multiplicative_homomorphism_structure p K t) (φ : Module.Dual K E) (J : grid_index_type dep) :
    D p K J (binomial_poly_def t φ) = binomial_poly_def t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  polynomial_identity_on_infinite_field (p := p) fun y => by
    rw [← teichmuller_coeff_equals_ev, eval_dual_finsupp_eq_compose_mulLeft h, dual_finsupp_coeff_eq_phi, dual_finsupp_eval_eq_phi_val]
    rfl

theorem product_expansion_via_structure_constants (h : multiplicative_homomorphism_structure p K t) (I J : grid_index_type dep) : t I * t J = ∑ L ∈ t.support, min_pair_ratio p I J L • t L := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h1 := divided_power_coeff_formula (p := p) I J (binomial_poly_def t φ) (dual_finsupp_support_subset φ)
  rw [derivation_dual_finsupp_eq_compose_mulRight h, dual_finsupp_coeff_eq_phi] at h1
  rw [map_sub, map_sum, sub_eq_zero]
  refine h1.trans (Finset.sum_congr rfl fun L _ => ?_)
  rw [dual_finsupp_coeff_eq_phi, map_zsmul]

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem derivation_decreases_weight {γ : ℝ} {Q : computable_with_exp_bound K dep} (I : grid_index_type dep) (h : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) :
    D p K I Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 (γ - dual_vector_sum_formula p 1 I) := by
  refine mem_open_sublevel_iff.mpr fun a ha => ?_
  obtain ⟨b, hb, hw⟩ := hasse_derivative_support_weight_bound ha
  have total_coeff_degree : dual_vector_sum_formula p 1 b = dual_vector_sum_formula p 1 a + dual_vector_sum_formula p 1 I := by
    rw [← support_sum_bound_add, weighted_sum_fintype_formula, weighted_sum_fintype_formula, hw]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [level_weight, map_add, Pi.add_apply]
  have := mem_open_sublevel_iff.mp h b hb
  linarith

theorem derivation_preserves_weight_bound {N : ℝ} (I : grid_index_type dep) (Q : computable_with_exp_bound K dep) (h : Q ∈ filtration_submodule_graded_ideal_witt_constructions p dep K N) : D p K I Q ∈ filtration_submodule_graded_ideal_witt_constructions p dep K N := by
  refine mem_open_sublevel_iff.mpr fun a ha => ?_
  have h1 := mem_open_sublevel_iff.mp (derivation_decreases_weight I h) a ha
  have h2 : 0 ≤ dual_vector_sum_formula p 1 I := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I
  linarith

theorem derivation_vanishes_below_weight {N : ℝ} {I : grid_index_type dep} (hI : N < dual_vector_sum_formula p 1 I) {Q : computable_with_exp_bound K dep} (h : Q ∈ filtration_submodule_graded_ideal_witt_constructions p dep K N) :
    D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := mem_open_sublevel_iff.mp (derivation_decreases_weight I h) a ha
  have h2 : 0 ≤ dual_vector_sum_formula p 1 a := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) a
  linarith

variable (p dep K) in
def truncated_weighted_vector (N : ℝ) : grid_index_type dep →₀ Module.End K (filtration_submodule_graded_ideal_witt_constructions p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (derivation_preserves_weight_bound I)) <|
    (sublevel_set_finite_graded_ideal_witt_constructions_3 (p := p) N).subset fun I hI => by
      by_contra hlt
      exact hI (LinearMap.ext fun Q => Subtype.ext (derivation_vanishes_below_weight (not_le.mp hlt) Q.2))

theorem derivation_endo_apply_eq_D {N : ℝ} (I : grid_index_type dep) (Q : filtration_submodule_graded_ideal_witt_constructions p dep K N) : (truncated_weighted_vector p dep K N I Q : computable_with_exp_bound K dep) = D p K I Q := rfl

theorem derivation_endo_pow_eq_D_pow {N : ℝ} (I : grid_index_type dep) (k : ℕ) (Q : filtration_submodule_graded_ideal_witt_constructions p dep K N) :
    ((truncated_weighted_vector p dep K N I ^ k) Q : computable_with_exp_bound K dep) = (D p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, derivation_endo_apply_eq_D, ih]

theorem val_derivation_endo_eq {N : ℝ} (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) (Q : filtration_submodule_graded_ideal_witt_constructions p dep K N) :
    (val (truncated_weighted_vector p dep K N) y Q : computable_with_exp_bound K dep) = alg_ev_map dep K y Q := by
  have hs : (frobenius_composition p dep K (Q : computable_with_exp_bound K dep)).support ⊆ (truncated_weighted_vector p dep K N).support := fun I hI => by
    rw [mem_support_iff, ← D_eq_coeff, ← derivation_endo_apply_eq_D] at hI
    exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h]; rfl)
  rw [alg_ev_map, add_comm, truncated_binomial_matrix _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [ev_teichmuller_id, ← algebraMap_eq, eval_commutes_with_algebra_map_dual_module_derivation_divided_power_2, LinearMap.smul_apply, Submodule.coe_smul, derivation_endo_apply_eq_D, mul_comm,
    Algebra.smul_def]

theorem derivation_finsupp_is_basis (N : ℝ) : multiplicative_homomorphism_structure p K (truncated_weighted_vector p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext (by rw [derivation_endo_apply_eq_D, diameter_zero]; rfl)
  add y y' := LinearMap.ext fun Q => Subtype.ext (by rw [Module.End.mul_apply, val_derivation_endo_eq, val_derivation_endo_eq, val_derivation_endo_eq, teichmuller_add_composition])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem vertical_submodule_filtration_bound (Q : computable_with_exp_bound K dep) : ∃ N : ℝ, Q ∈ filtration_submodule_graded_ideal_witt_constructions p dep K N := by
  obtain ⟨M, hM⟩ := (Q.support.image (dual_vector_sum_formula p 1)).bddAbove
  refine ⟨M + 1, fun a ha => ?_⟩
  have : dual_vector_sum_formula p 1 a ≤ M := hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  exact lt_of_le_of_lt this (lt_add_one M)

end regular

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.sl2_representation_data

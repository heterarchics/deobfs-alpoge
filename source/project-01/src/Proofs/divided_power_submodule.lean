module
public import Proofs.graded_ideal_witt_constructions
public import Proofs.weighted_finsupp_ideal
import Proofs.witt_vector_frobenius_4
import Proofs.dual_finsupp_polynomials

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p) in
structure multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 {A : Type} [CommRing A] (T : computable_with_exp_bound A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : valuation_ring_structure p ι S), ev A dep (x + y) T = ev A dep x T * ev A dep y T

variable (p) in
def divided_power_coefficient_submodule (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A] (T : computable_with_exp_bound A dep) (w : ι → ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ I, iterated_power_tower_bounded_height_finiteness p I = w ∧ x = T.coeff I}

section comm
variable {A : Type} [CommRing A] {T : computable_with_exp_bound A dep}

theorem multiplicative_evaluation_structure_graded_ideal_witt_constructions_2.divided_power_deriv_eq_coeff_mul (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) (I : spanning_communicator_condition dep) : D p A I T = C (T.coeff I) * T := by
  exact sl2_representation_data.multiplicative_eval_implies_divided_power_formula (h.add _) I

theorem multiplicative_evaluation_structure_graded_ideal_witt_constructions_2.mul_mem_weierstrass_pow (K : Type) [CommRing K] [Algebra K A] (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ divided_power_coefficient_submodule p K T w) (hy : y ∈ divided_power_coefficient_submodule p K T w') : x * y ∈ divided_power_coefficient_submodule p K T (w + w') := by
  refine sl2_representation_data.span_absorption_by_generator ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  have hc := sl2_representation_data.divided_power_coeff_formula (p := p) I J T (Finset.Subset.refl _)
  rw [h.divided_power_deriv_eq_coeff_mul, coeff_C_mul, mul_comm] at hc
  rw [hc]
  exact sl2_representation_data.sum_in_submodule_via_degree_condition I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

theorem multiplicative_evaluation_structure_graded_ideal_witt_constructions_2.divided_power_coeff_p_frobenius (hp : (p : A) = 0) (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p = T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have h1 := sl2_representation_data.wit_frobenius_coeff h.zero (h.add _) ⟨(l, i), Nat.lt_of_succ_lt hi⟩ s
  have h2 := congrArg (Polynomial.coeff · (s * p)) (sl2_representation_data.ev_expand_commute (p := p) ⟨(l, i + 1), hi⟩ p T)
  simp only [Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos] at h2
  exact h1.symm.trans (h2.trans (sl2_representation_data.coeff_single_var_eval ⟨(l, i + 1), hi⟩ T s))

theorem multiplicative_evaluation_structure_graded_ideal_witt_constructions_2.divided_power_coeff_p_vanishes_at_max (hp : (p : A) = 0) (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) (v : tree_node_tree_pullback_submodule dep) (ratio_le_sum_cross : v.1.2 + 1 = dep v.1.1) {s : ℕ}
    (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← sl2_representation_data.wit_frobenius_coeff h.zero (h.add _), ratio_le_sum_cross, sl2_representation_data.ev_wit_top_level, Polynomial.algebraMap_apply,
    Polynomial.coeff_C_of_ne_zero (mul_ne_zero hs (Fact.out : p.Prime).ne_zero)]
end comm

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : spanning_communicator_condition dep →₀ E}

theorem multiplicative_homomorphism_structure.over_commute (h : multiplicative_homomorphism_structure p K t) (I J : spanning_communicator_condition dep) : Commute (t I) (t J) := by
  rw [Commute, SemiconjBy, sl2_representation_data.product_expansion_via_structure_constants h, sl2_representation_data.product_expansion_via_structure_constants h]
  exact Finset.sum_congr rfl fun L _ => by rw [sl2_representation_data.structure_constant_symmetric_first_two_args]

theorem multiplicative_homomorphism_structure.mul_mem_weierstrass_pow (h : multiplicative_homomorphism_structure p K t) {S S' S'' : (ι → ℕ) → Prop} (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ span_power p K t S) (hy : y ∈ span_power p K t S') : x * y ∈ span_power p K t S'' := by
  refine sl2_representation_data.span_absorption_by_generator ?_ hx hy
  rintro _ ⟨I, hI, rfl⟩ _ ⟨J, left_kernel_of_one_minus_eps, rfl⟩
  rw [sl2_representation_data.product_expansion_via_structure_constants h]
  exact sl2_representation_data.sum_in_submodule_via_degree_condition I J _ fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ hI left_kernel_of_one_minus_eps, rfl⟩

theorem multiplicative_homomorphism_structure.divided_power_lift_existence (h : multiplicative_homomorphism_structure p K t) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (f : A →ₐ[K] E)
    (T : computable_with_exp_bound A dep), Function.Injective f ∧ multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : valuation_ring_structure p ι K, f (ev A dep (valuation_ring_structure.map (algebraMap K A) y) T) = val t y := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range t)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact h.over_commute I J
  let A : Type := Algebra.adjoin K (Set.range t)
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := hcomm.is_comm.comm }
  let f : A →ₐ[K] E := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := sl2_representation_data.gen_sub_iterate t (f : A →+* E) hf fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  replace hT : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨A, inferInstance, inferInstance, f, T, hf, ⟨hf ?_, fun S _ _ => sl2_representation_data.divided_power_formula_implies_multiplicative_eval fun J => ?_⟩, hT, fun y => ?_⟩
  · rw [constantCoeff_eq, hT, h.zero, map_one]
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    rw [sl2_representation_data.divided_power_coeff_formula I J T hs, coeff_C_mul, mul_comm, map_mul, hT, hT, sl2_representation_data.product_expansion_via_structure_constants h, map_sum]
    exact Finset.sum_congr rfl fun L _ => by rw [map_zsmul, hT]
  · rw [sl2_representation_data.eval_expansion_as_sum _ T hs, map_sum, val, Finsupp.sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [sl2_representation_data.eval_commutes_with_algebra_map_dual_module_derivation_divided_power_2, smul_eq_mul, mul_comm, map_mul, hT, AlgHom.commutes, Algebra.smul_def]

theorem divided_power_module_end_realization (N : ℝ) : ∃ t : spanning_communicator_condition dep →₀ Module.End K (filtration_submodule_graded_ideal_witt_constructions p dep K N), multiplicative_homomorphism_structure p K t ∧
    (∀ I Q, (t I Q : computable_with_exp_bound K dep) = D p K I Q) ∧ ∀ (y : valuation_ring_structure p ι K) Q, (val t y Q : computable_with_exp_bound K dep) = sqrt_eight_lambda_eta dep K y Q := by
  exact ⟨sl2_representation_data.algebraic_elements_are_base p dep K N, sl2_representation_data.derivation_finsupp_is_basis N, sl2_representation_data.derivation_endo_apply_eq_D, sl2_representation_data.val_derivation_endo_eq⟩

theorem divided_power_operator_frobenius [CharP K p] (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    D p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ : tree_node_tree_pullback_submodule dep) s) ^ p =
      D p K (Finsupp.single (⟨(l, i + 1), hi⟩ : tree_node_tree_pullback_submodule dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := sl2_representation_data.vertical_submodule_filtration_bound (p := p) Q
  obtain ⟨A, _, _, f, T, -, hT, hf, -⟩ := (sl2_representation_data.derivation_finsupp_is_basis (p := p) (dep := dep) (K := K) N).divided_power_lift_existence
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have house_pow_le_pow_house := congrArg f (hT.divided_power_coeff_p_frobenius hp l i s hi)
  rw [map_pow, hf, hf] at house_pow_le_pow_house
  exact (sl2_representation_data.derivation_endo_pow_eq_D_pow _ p ⟨Q, hN⟩).symm.trans (by rw [house_pow_le_pow_house, sl2_representation_data.derivation_endo_apply_eq_D])

theorem deriv_pow_mem_span_mul_ball (I : spanning_communicator_condition dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : spanning_communicator_condition dep, iterated_power_tower_bounded_height_finiteness p J = k • iterated_power_tower_bounded_height_finiteness p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by funext l; simp [iterated_power_tower_bounded_height_finiteness], by rw [pow_zero, D_zero]⟩
  | succ k ih =>
    rw [pow_succ]
    refine sl2_representation_data.span_absorption_by_generator (s' := {D p K I}) ?_ ih (Submodule.subset_span rfl)
    rintro _ ⟨J, left_kernel_of_one_minus_eps, rfl⟩ _ rfl
    rw [hasse_derivative_product_formula]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ?_, rfl⟩)
    rw [succ_nsmul, ← left_kernel_of_one_minus_eps]
    simpa using hL

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

module
public import Proofs.weighted_degree_components
public import Proofs.weighted_finsupp_ideal
import Proofs.frobenius_witt_vector_coeff
import Proofs.dual_module_polynomial

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p) in
structure multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 {A : Type} [CommRing A] (T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : triplet_structure p ι S),
    ev A dep (x + y) T = ev A dep x T * ev A dep y T

variable (p) in
def coefficient_submodule (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A] (T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) (w : ι → ℕ) :
    Submodule K A :=
  Submodule.span K {x | ∃ I, iterated_power_tower_bounded_height_finiteness p I = w ∧ x = T.coeff I}

section comm
variable {A : Type} [CommRing A] {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep}

theorem multiplicative_evaluation_structure_graded_ideal_witt_constructions_3.derivation_product_rule_on_fraction_ring (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) (I : spanning_communicator_condition dep) : D p A I T = C (T.coeff I) * T :=
  sl2_representation_data.divergence_factorization_from_multiplicative_eval (h.add _) I

theorem multiplicative_evaluation_structure_graded_ideal_witt_constructions_3.mul_mem_weierstrass_pow (K : Type) [CommRing K] [Algebra K A] (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ coefficient_submodule p K T w) (hy : y ∈ coefficient_submodule p K T w') : x * y ∈ coefficient_submodule p K T (w + w') := by
  refine sl2_representation_data.span_product_in_submodule ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  rw [mul_comm, ← coeff_C_mul, ← h.derivation_product_rule_on_fraction_ring, sl2_representation_data.divergence_coeff_formula I J T subset_rfl]
  exact sl2_representation_data.weighted_sum_in_submodule I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

theorem multiplicative_evaluation_structure_graded_ideal_witt_constructions_3.frobenius_coeff_shift (hp : (p : A) = 0) (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p =
      T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  nontriviality A
  haveI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← sl2_representation_data.ev_frobenius_coeff_pow h.zero (h.add _) ⟨(l, i), by dsimp only; omega⟩ s]
  exact (congrArg (Polynomial.coeff · (s * p)) (sl2_representation_data.ev_frobenius_single_expand (p := p) ⟨(l, i + 1), hi⟩ p T)).trans
    ((Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos _ s).trans (sl2_representation_data.aeval_single_var_coeff_dual_module_derivation_divided_power _ T s))

theorem multiplicative_evaluation_structure_graded_ideal_witt_constructions_3.frobenius_coeff_top_zero (hp : (p : A) = 0) (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) (v : tree_node_tree_pullback_submodule dep)
    (boolean_component_weight : v.1.2 + 1 = dep v.1.1) {s : ℕ} (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  nontriviality A
  haveI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← sl2_representation_data.ev_frobenius_coeff_pow h.zero (h.add _), boolean_component_weight, sl2_representation_data.ev_frobenius_single_dep]
  simp [Polynomial.algebraMap_apply, Polynomial.coeff_C, hs, (Fact.out : p.Prime).ne_zero]
end comm

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : spanning_communicator_condition dep →₀ E}

theorem multiplicative_homomorphism_structure.over_implies_commute (h : multiplicative_homomorphism_structure p K t) (I J : spanning_communicator_condition dep) : Commute (t I) (t J) := by
  simp only [Commute, SemiconjBy, sl2_representation_data.product_expansion_dual_module_derivation_divided_power h, sl2_representation_data.commuting_operator_commutation I J]

theorem multiplicative_homomorphism_structure.mul_mem_weierstrass_pow (h : multiplicative_homomorphism_structure p K t) {S S' S'' : (ι → ℕ) → Prop}
    (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ span_power p K t S) (hy : y ∈ span_power p K t S') : x * y ∈ span_power p K t S'' := by
  refine sl2_representation_data.span_product_in_submodule ?_ hx hy
  rintro _ ⟨I, a, rfl⟩ _ ⟨J, b, rfl⟩
  rw [sl2_representation_data.product_expansion_dual_module_derivation_divided_power h]
  exact sl2_representation_data.weighted_sum_in_submodule I J _ fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ a b, rfl⟩

theorem multiplicative_homomorphism_structure.commuting_family_realization (h : multiplicative_homomorphism_structure p K t) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
    (f : A →ₐ[K] E) (T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep), Function.Injective f ∧ multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : triplet_structure p ι K, f (ev A dep (triplet_structure.map (algebraMap K A) y) T) = val t y := by
  have hc : IsMulCommutative (Algebra.adjoin K (Set.range t)) :=
    Algebra.isMulCommutative_adjoin K (by rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ -; exact h.over_implies_commute I J)
  letI : CommRing (Algebra.adjoin K (Set.range t)) :=
    { (inferInstance : Ring (Algebra.adjoin K (Set.range t))) with mul_comm := hc.is_comm.comm }
  let f := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := sl2_representation_data.zmod_lift_decomposition t f.toRingHom hf
    fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  have hT' : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨_, inferInstance, inferInstance, f, T, hf,
    ⟨hf ((hT' 0).trans (h.zero.trans (map_one f).symm)),
      fun S _ _ => sl2_representation_data.multiplicative_eval_from_divergence_factorization fun J => ?_⟩,
    hT', fun y => ?_⟩
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    simp only [sl2_representation_data.divergence_coeff_formula I J T hs, coeff_C_mul, map_sum, map_mul, map_zsmul, hT',
      sl2_representation_data.product_expansion_dual_module_derivation_divided_power h, sl2_representation_data.commuting_operator_commutation I J]
  · simp only [sl2_representation_data.eval_as_monomial_sum _ T hs, map_sum, val, Finsupp.sum, sl2_representation_data.eval_commutes_with_algebra_map_dual_module_derivation_divided_power_3,
      smul_eq_mul, map_mul, hT', AlgHom.commutes, Algebra.smul_def (A := E), Algebra.commutes]

theorem commuting_family_endomorphism_realization (N : ℝ) : ∃ t : spanning_communicator_condition dep →₀ Module.End K (forall_D_t_T_o_m_x_R p dep K N), multiplicative_homomorphism_structure p K t ∧
    (∀ I Q, (t I Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) = D p K I Q) ∧
      ∀ (y : triplet_structure p ι K) Q, (val t y Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) = transpose_2 dep K y Q :=
  ⟨_, sl2_representation_data.map_satisfies_structural_property N, sl2_representation_data.derivative_endo_coeq, sl2_representation_data.map_value_equals_opaque_function⟩

theorem frobenius_div_power_coeff [CharP K p] (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    D p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ : tree_node_tree_pullback_submodule dep) s) ^ p =
      D p K (Finsupp.single (⟨(l, i + 1), hi⟩ : tree_node_tree_pullback_submodule dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := sl2_representation_data.element_has_real_bound (p := p) Q
  obtain ⟨A, _, _, f, T, -, hT, hf, -⟩ :=
    (sl2_representation_data.map_satisfies_structural_property (p := p) (dep := dep) (K := K) N).commuting_family_realization
  have key := congrArg f (hT.frobenius_coeff_shift (by simp [← map_natCast (algebraMap K A)]) l i s hi)
  rw [map_pow, hf, hf] at key
  exact (sl2_representation_data.iterated_map_power_equals_D_power _ p ⟨Q, hN⟩).symm.trans (by rw [key, sl2_representation_data.derivative_endo_coeq])

theorem div_power_span_property (I : spanning_communicator_condition dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : spanning_communicator_condition dep, iterated_power_tower_bounded_height_finiteness p J = k • iterated_power_tower_bounded_height_finiteness p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by ext; simp [iterated_power_tower_bounded_height_finiteness], by rw [pow_zero, D_zero]⟩
  | succ k ih =>
    rw [pow_succ']
    refine sl2_representation_data.span_product_in_submodule (s := {D p K I}) ?_ (Submodule.subset_span rfl) ih
    rintro _ rfl _ ⟨J, left_kernel_of_one_minus_eps, rfl⟩
    rw [derivation_product_formula_graded_ideal_witt_constructions]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨L, by rw [succ_nsmul', ← left_kernel_of_one_minus_eps]; simpa using hL, rfl⟩)

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

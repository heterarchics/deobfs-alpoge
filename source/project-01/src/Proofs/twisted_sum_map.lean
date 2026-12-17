module

public import Proofs.witt_vector_evaluation_3

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.twisted_sum_maps
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

abbrev sigma_fst_is_type_fn (ξ : graded_ideal_witt_constructions.valuation_ring_structure p ι K) (I : graded_ideal_witt_constructions.spanning_communicator_condition dep) : K := graded_ideal_witt_constructions.ev K dep ξ (monomial I 1)

def family_restrict_to_inl (ξ : graded_ideal_witt_constructions.valuation_ring_structure p ι K) : (graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V) →ₗ[K] V := Finsupp.lsum K fun I => sigma_fst_is_type_fn ξ I • LinearMap.id

omit [Fact p.Prime] in
theorem twisted_sum_map_apply (ξ : graded_ideal_witt_constructions.valuation_ring_structure p ι K) (x : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V) : family_restrict_to_inl ξ x = x.sum fun I v => sigma_fst_is_type_fn ξ I • v := rfl

omit [Fact p.Prime] in
theorem twisted_sum_map_single (ξ : graded_ideal_witt_constructions.valuation_ring_structure p ι K) (I : graded_ideal_witt_constructions.spanning_communicator_condition dep) (v : V) : family_restrict_to_inl ξ (Finsupp.single I v) = sigma_fst_is_type_fn ξ I • v := by
  rw [twisted_sum_map_apply]
  exact Finsupp.sum_single_index (smul_zero _)

omit [Fact p.Prime] in
theorem twisted_sum_map_on_finset (ξ : graded_ideal_witt_constructions.valuation_ring_structure p ι K) (s : Finset (graded_ideal_witt_constructions.spanning_communicator_condition dep)) (f : graded_ideal_witt_constructions.spanning_communicator_condition dep → V) (h : ∀ I, f I ≠ 0 → I ∈ s) :
    family_restrict_to_inl ξ (Finsupp.onFinset s f h) = ∑ I ∈ s, sigma_fst_is_type_fn ξ I • f I := by
  rw [twisted_sum_map_apply, Finsupp.onFinset_sum _ fun _ => smul_zero _]

omit [Fact p.Prime] in
theorem twisted_sum_map_commutes_with_linear_map (φ : V →ₗ[K] V') (ξ : graded_ideal_witt_constructions.valuation_ring_structure p ι K) (x : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V) :
    φ (family_restrict_to_inl ξ x) = family_restrict_to_inl ξ (Finsupp.mapRange φ (map_zero φ) x) := by
  rw [twisted_sum_map_apply, twisted_sum_map_apply, Finsupp.sum_mapRange_index fun _ => smul_zero _, map_finsuppSum]
  simp only [map_smul]

omit [Fact p.Prime] in
theorem twisted_sum_map_mem_submodule {N : Submodule K V} (φ : V' →ₗ[K] V) {x : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V'} (h : ∀ I, φ (x I) ∈ N)
    (ξ : graded_ideal_witt_constructions.valuation_ring_structure p ι K) : φ (family_restrict_to_inl ξ x) ∈ N := by
  rw [twisted_sum_map_apply, map_finsuppSum]
  exact N.sum_mem fun I _ => by simpa only [map_smul] using N.smul_mem _ (h I)

theorem twisted_sum_map_at_zero (x : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V) : family_restrict_to_inl (0 : graded_ideal_witt_constructions.valuation_ring_structure p ι K) x = x 0 := by
  classical
  rw [twisted_sum_map_apply, Finsupp.sum_eq_single 0]
  · rw [sigma_fst_is_type_fn, graded_ideal_witt_constructions.ev_preserves_zero, constantCoeff_monomial, ite_eq_left rfl, one_smul]
  · intro I _ hI
    rw [sigma_fst_is_type_fn, graded_ideal_witt_constructions.ev_preserves_zero, constantCoeff_monomial, ite_eq_right hI, zero_smul]
  · intro _
    exact smul_zero _

def sum_is_type_fn (Q : graded_ideal_witt_constructions.computable_with_exp_bound K dep) (v : V) : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V :=
  Finsupp.onFinset Q.support (fun I => Q.coeff I • v) fun _ h => mem_support_iff.2 (left_ne_zero_of_smul h)

theorem eval_apply_2 (Q : graded_ideal_witt_constructions.computable_with_exp_bound K dep) (v : V) (I : graded_ideal_witt_constructions.spanning_communicator_condition dep) : sum_is_type_fn Q v I = Q.coeff I • v := rfl

omit [Fact p.Prime] in
theorem twisted_sum_map_poly_smul (ξ : graded_ideal_witt_constructions.valuation_ring_structure p ι K) (Q : graded_ideal_witt_constructions.computable_with_exp_bound K dep) (v : V) : family_restrict_to_inl ξ (sum_is_type_fn Q v) = graded_ideal_witt_constructions.ev K dep ξ Q • v := by
  rw [sum_is_type_fn, twisted_sum_map_on_finset]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_smul, mul_comm, ← smul_eq_mul (Q.coeff I), ← map_smul, smul_monomial, smul_eq_mul, mul_one]

def shift (p : ℕ) [Fact p.Prime] (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) (Q : graded_ideal_witt_constructions.computable_with_exp_bound K dep) (v : V) : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V :=
  Finsupp.onFinset (graded_ideal_witt_constructions.frobenius_composition p dep K Q).support (fun J => sum_is_type_fn (monomial a 1 * graded_ideal_witt_constructions.D p K J Q) v) fun J h =>
    mem_support_iff.2 fun h0 => h (by ext I; simp [eval_apply_2, graded_ideal_witt_constructions.D_eq_coeff, h0])

theorem shift_coeff_2 (a J I : graded_ideal_witt_constructions.spanning_communicator_condition dep) (Q : graded_ideal_witt_constructions.computable_with_exp_bound K dep) (v : V) :
    shift p a Q v J I = (monomial a 1 * graded_ideal_witt_constructions.D p K J Q).coeff I • v := rfl

theorem shift_twisted_sum_composition (ξ ε : graded_ideal_witt_constructions.valuation_ring_structure p ι K) (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) (Q : graded_ideal_witt_constructions.computable_with_exp_bound K dep) (v : V) :
    family_restrict_to_inl ξ (family_restrict_to_inl ε (shift p a Q v)) = (sigma_fst_is_type_fn ξ a * graded_ideal_witt_constructions.ev K dep (ξ + ε) Q) • v := by
  rw [shift, twisted_sum_map_on_finset, map_sum, graded_ideal_witt_constructions.eval_difference_jacobian ξ ε Q subset_rfl, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, twisted_sum_map_poly_smul, smul_smul, map_mul]
  congr 1
  ring

omit [Fact p.Prime] in
theorem map_additive_on_ideal [DecidableEq ι] (a b : graded_ideal_witt_constructions.spanning_communicator_condition dep) : graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p (a + b) = graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p a + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p b :=
  funext fun _ => map_add _ _ _

theorem shift_monomial_degree_sum [DecidableEq ι] {a b J I : graded_ideal_witt_constructions.spanning_communicator_condition dep} {v : V} (h : shift p a (monomial b (1 : K)) v J I ≠ 0) :
    graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p a + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p b = graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p J := by
  have h1 : I ∈ (monomial a (1 : K) * graded_ideal_witt_constructions.D p K J (monomial b 1)).support :=
    mem_support_iff.2 (left_ne_zero_of_smul h)
  obtain ⟨a', ha', I', hI', rfl⟩ := Finset.mem_add.1 (support_mul _ _ h1)
  obtain ⟨b', hb', e⟩ := graded_ideal_witt_constructions.hasse_derivative_support_weight_bound hI'
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), map_additive_on_ideal, add_assoc, ← e,
    Finset.mem_singleton.1 (support_monomial_subset hb')]

variable [Infinite K]

omit [Fact p.Prime] in
private theorem poly_zero_if_eval_zero_everywhere {Q : graded_ideal_witt_constructions.computable_with_exp_bound K dep} (h : ∀ ξ : graded_ideal_witt_constructions.valuation_ring_structure p ι K, graded_ideal_witt_constructions.ev K dep ξ Q = 0) : Q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  let ξ : graded_ideal_witt_constructions.valuation_ring_structure p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hξ : graded_ideal_witt_constructions.ev K dep ξ = aeval x := by
    refine algHom_ext fun v => ?_
    rw [graded_ideal_witt_constructions.ev_X_eq, aeval_X]
    simp only [ξ, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h ξ
  rw [hξ] at this
  rw [map_zero]
  exact this

omit [Fact p.Prime] in
theorem linear_map_coeff_vanishes (φ : V →ₗ[K] V') {x : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V} (h : ∀ ξ : graded_ideal_witt_constructions.valuation_ring_structure p ι K, φ (family_restrict_to_inl ξ x) = 0)
    (I : graded_ideal_witt_constructions.spanning_communicator_condition dep) : φ (x I) = 0 := by
  classical
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro ℓ
  have h0 : (∑ L ∈ x.support, monomial L (ℓ (φ (x L))) : graded_ideal_witt_constructions.computable_with_exp_bound K dep) = 0 := by
    refine poly_zero_if_eval_zero_everywhere (p := p) fun ξ => ?_
    rw [← map_zero ℓ, ← h ξ, twisted_sum_map_apply, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have h1 := congrArg (fun Q : graded_ideal_witt_constructions.computable_with_exp_bound K dep => Q.coeff I) h0
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  split_ifs at h1 with hI
  · exact h1
  · rw [Finsupp.notMem_support_iff.1 hI, map_zero, map_zero]

omit [Fact p.Prime] in
theorem taylor_coeff_in_submodule {N : Submodule K V} (φ : V' →ₗ[K] V) {x : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V'}
    (h : ∀ ξ : graded_ideal_witt_constructions.valuation_ring_structure p ι K, φ (family_restrict_to_inl ξ x) ∈ N) (I : graded_ideal_witt_constructions.spanning_communicator_condition dep) : φ (x I) ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1 <|
    linear_map_coeff_vanishes (N.mkQ ∘ₗ φ) (fun ξ => (Submodule.Quotient.mk_eq_zero N).2 (h ξ)) I

omit [Fact p.Prime] in
theorem fin_support_ext_by_evaluations {x y : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V} (h : ∀ ξ : graded_ideal_witt_constructions.valuation_ring_structure p ι K, family_restrict_to_inl ξ x = family_restrict_to_inl ξ y) : x = y := by
  refine sub_eq_zero.1 (Finsupp.ext fun I => ?_)
  exact linear_map_coeff_vanishes (p := p) (LinearMap.id (R := K)) (x := x - y)
    (fun ξ => by rw [map_sub, h, sub_self, map_zero]) I

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.twisted_sum_maps

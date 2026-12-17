module

public import Proofs.witt_vector_evaluation_2

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.twisted_sum_maps
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

abbrev map_submodule_by_linear (ξ : graded_ideal_witt_constructions.triplet_structure p ι K) (I : graded_ideal_witt_constructions.spanning_communicator_condition dep) : K :=
  graded_ideal_witt_constructions.ev K dep ξ (monomial I 1)

def smul_linear_map (ξ : graded_ideal_witt_constructions.triplet_structure p ι K) : (graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V) →ₗ[K] V :=
  Finsupp.lsum K fun I => map_submodule_by_linear ξ I • LinearMap.id

omit [Fact p.Prime] in
theorem smul_linear_map_apply_sum (ξ : graded_ideal_witt_constructions.triplet_structure p ι K) (x : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V) :
    smul_linear_map ξ x = x.sum fun I v => map_submodule_by_linear ξ I • v := rfl

omit [Fact p.Prime] in
theorem smul_linear_map_single (ξ : graded_ideal_witt_constructions.triplet_structure p ι K) (I : graded_ideal_witt_constructions.spanning_communicator_condition dep) (v : V) :
    smul_linear_map ξ (Finsupp.single I v) = map_submodule_by_linear ξ I • v := by
  rw [smul_linear_map_apply_sum, Finsupp.sum_single_index]
  exact smul_zero _

omit [Fact p.Prime] in
theorem smul_linear_map_on_finset (ξ : graded_ideal_witt_constructions.triplet_structure p ι K) (s : Finset (graded_ideal_witt_constructions.spanning_communicator_condition dep))
    (f : graded_ideal_witt_constructions.spanning_communicator_condition dep → V) (h : ∀ I, f I ≠ 0 → I ∈ s) :
    smul_linear_map ξ (Finsupp.onFinset s f h) = ∑ I ∈ s, map_submodule_by_linear ξ I • f I := by
  rw [smul_linear_map_apply_sum, Finsupp.onFinset_sum _ fun _ => smul_zero _]

omit [Fact p.Prime] in
theorem smul_linear_map_commutes_with_linear (φ : V →ₗ[K] V') (ξ : graded_ideal_witt_constructions.triplet_structure p ι K)
    (x : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V) :
    φ (smul_linear_map ξ x) = smul_linear_map ξ (Finsupp.mapRange φ (map_zero φ) x) := by
  rw [smul_linear_map_apply_sum, smul_linear_map_apply_sum, Finsupp.sum_mapRange_index fun _ => smul_zero _, map_finsuppSum]
  simp only [map_smul]

omit [Fact p.Prime] in
theorem smul_linear_map_mem_submodule {N : Submodule K V} (φ : V' →ₗ[K] V) {x : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V'}
    (h : ∀ I, φ (x I) ∈ N) (ξ : graded_ideal_witt_constructions.triplet_structure p ι K) : φ (smul_linear_map ξ x) ∈ N := by
  rw [smul_linear_map_apply_sum, map_finsuppSum]
  exact Submodule.sum_mem _ fun I _ => by simp only [map_smul]; exact N.smul_mem _ (h I)

theorem smul_linear_map_zero (x : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V) :
    smul_linear_map (0 : graded_ideal_witt_constructions.triplet_structure p ι K) x = x 0 := by
  classical
  rw [smul_linear_map_apply_sum, Finsupp.sum_eq_single 0] <;>
    simp +contextual [map_submodule_by_linear, graded_ideal_witt_constructions.cong_app_zero, constantCoeff_monomial]

def submatrix_2 (Q : graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (v : V) : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V :=
  Finsupp.onFinset Q.support (fun I => Q.coeff I • v) fun _ h =>
    mem_support_iff.2 (left_ne_zero_of_smul h)

theorem eval_coeff_smul (Q : graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (v : V) (I : graded_ideal_witt_constructions.spanning_communicator_condition dep) :
    submatrix_2 Q v I = Q.coeff I • v := rfl

omit [Fact p.Prime] in
private theorem evaluation_mono (ξ : graded_ideal_witt_constructions.triplet_structure p ι K) (I : graded_ideal_witt_constructions.spanning_communicator_condition dep) (c : K) :
    graded_ideal_witt_constructions.ev K dep ξ (monomial I c) = c * map_submodule_by_linear ξ I := by
  conv_lhs => rw [← mul_one c, ← smul_eq_mul, ← smul_monomial]
  rw [map_smul, smul_eq_mul]

omit [Fact p.Prime] in
theorem smul_linear_map_poly_eval (ξ : graded_ideal_witt_constructions.triplet_structure p ι K) (Q : graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (v : V) :
    smul_linear_map ξ (submatrix_2 Q v) = graded_ideal_witt_constructions.ev K dep ξ Q • v := by
  conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_smul]
  rw [submatrix_2, smul_linear_map_on_finset]
  exact Finset.sum_congr rfl fun I _ => by rw [evaluation_mono, smul_smul, mul_comm]

def shift (p : ℕ) [Fact p.Prime] (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) (Q : graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)
    (v : V) : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V :=
  Finsupp.onFinset (graded_ideal_witt_constructions.distance_bound_for_approximants_probabilistic_independence_bounds p dep K Q).support
    (fun J => submatrix_2 (monomial a 1 * graded_ideal_witt_constructions.D p K J Q) v) fun J h =>
    mem_support_iff.2 fun h0 => h (by ext I; simp [eval_coeff_smul, graded_ideal_witt_constructions.d_eq_coeff_of, h0])

theorem shift_coeff_2 (a J I : graded_ideal_witt_constructions.spanning_communicator_condition dep) (Q : graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (v : V) :
    shift p a Q v J I = (monomial a 1 * graded_ideal_witt_constructions.D p K J Q).coeff I • v := rfl

theorem shift_eigenvalue_identity (ξ ε : graded_ideal_witt_constructions.triplet_structure p ι K) (a : graded_ideal_witt_constructions.spanning_communicator_condition dep)
    (Q : graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (v : V) :
    smul_linear_map ξ (smul_linear_map ε (shift p a Q v)) = (map_submodule_by_linear ξ a * graded_ideal_witt_constructions.ev K dep (ξ + ε) Q) • v := by
  rw [shift, smul_linear_map_on_finset, map_sum, graded_ideal_witt_constructions.ev_add_eq_sum_D ξ ε Q subset_rfl, Finset.mul_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, smul_linear_map_poly_eval, map_mul, smul_smul]
  simp only [map_submodule_by_linear]
  ring_nf

omit [Fact p.Prime] in
theorem map_additivity_witt_vector_filtration_construction [DecidableEq ι] (a b : graded_ideal_witt_constructions.spanning_communicator_condition dep) :
    graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p (a + b) = graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p a + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p b := by
  funext l
  exact map_add _ a b

theorem shift_support_weight_balance [DecidableEq ι] {a b J I : graded_ideal_witt_constructions.spanning_communicator_condition dep} {v : V}
    (h : shift p a (monomial b (1 : K)) v J I ≠ 0) :
    graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p a + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p b =
      graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p J := by
  rw [shift_coeff_2] at h
  obtain ⟨a', ha', c, hc, rfl⟩ :=
    Finset.mem_add.1 (support_mul _ _ (mem_support_iff.2 (left_ne_zero_of_smul h)))
  obtain ⟨b', hb', hb⟩ := graded_ideal_witt_constructions.derivation_support_bound hc
  rw [Finset.mem_singleton.1 (support_monomial_subset hb')] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), hb, map_additivity_witt_vector_filtration_construction, add_assoc]

variable [Infinite K]

omit [Fact p.Prime] in
private theorem ev_zero_implies_Q_zero {Q : graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (h : ∀ ξ : graded_ideal_witt_constructions.triplet_structure p ι K, graded_ideal_witt_constructions.ev K dep ξ Q = 0) : Q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  rw [map_zero, ← h fun l => WittVector.mk p fun j => if hj : j < dep l then x ⟨(l, j), hj⟩ else 0,
    graded_ideal_witt_constructions.ev]
  show eval x Q = eval _ Q
  congr 2
  funext v
  simp [v.2]
  rfl

omit [Fact p.Prime] in
theorem linear_map_coefficient_vanishing_twisted_sum_maps (φ : V →ₗ[K] V') {x : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V}
    (h : ∀ ξ : graded_ideal_witt_constructions.triplet_structure p ι K, φ (smul_linear_map ξ x) = 0) (I : graded_ideal_witt_constructions.spanning_communicator_condition dep) :
    φ (x I) = 0 := by
  classical
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun ℓ => ?_
  by_cases hI : I ∈ x.support
  swap
  · rw [Finsupp.notMem_support_iff.1 hI, map_zero, map_zero]
  have hP := ev_zero_implies_Q_zero (p := p) (Q := ∑ L ∈ x.support, monomial L (ℓ (φ (x L)))) fun ξ => by
    have := congrArg ℓ (h ξ)
    rw [smul_linear_map_apply_sum, map_finsuppSum, map_finsuppSum, map_zero, Finsupp.sum] at this
    rw [map_sum, ← this]
    exact Finset.sum_congr rfl fun L _ => by
      rw [evaluation_mono, map_smul, map_smul, smul_eq_mul, mul_comm]
  simpa [coeff_sum, coeff_monomial, hI] using congrArg (fun P => P.coeff I) hP

omit [Fact p.Prime] in
theorem finsupp_eval_mem_submodule {N : Submodule K V} (φ : V' →ₗ[K] V) {x : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V'}
    (h : ∀ ξ : graded_ideal_witt_constructions.triplet_structure p ι K, φ (smul_linear_map ξ x) ∈ N) (I : graded_ideal_witt_constructions.spanning_communicator_condition dep) :
    φ (x I) ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1
    (linear_map_coefficient_vanishing_twisted_sum_maps (N.mkQ ∘ₗ φ) (fun ξ => (Submodule.Quotient.mk_eq_zero N).2 (h ξ)) I)

omit [Fact p.Prime] in
theorem shift_determines_element {x y : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ V}
    (h : ∀ ξ : graded_ideal_witt_constructions.triplet_structure p ι K, smul_linear_map ξ x = smul_linear_map ξ y) : x = y := by
  ext I
  have := linear_map_coefficient_vanishing_twisted_sum_maps (p := p) (LinearMap.id : V →ₗ[K] V) (x := x - y)
    (fun ξ => by rw [LinearMap.id_apply, map_sub, h, sub_self]) I
  rwa [LinearMap.id_apply, Finsupp.sub_apply, sub_eq_zero] at this

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.twisted_sum_maps

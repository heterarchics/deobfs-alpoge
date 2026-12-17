module
public import Proofs.bounded_index_witt
import Proofs.variable_filtration_witt
import Proofs.auxiliary_polynomial_filtration

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem ev_X_eq (z : valuation_ring_structure p ι S) (v : tree_node_tree_pullback_submodule dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := aeval_X _ _

theorem eval_congr_on_vars {z z' : valuation_ring_structure p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' := by
  refine algHom_ext fun v => ?_
  rw [ev_X_eq, ev_X_eq]
  exact variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 (h v.1.1) v.1.2 v.2

theorem ev_map_commute (φ : S →ₐ[K] S') (z : valuation_ring_structure p ι S) (Q : computable_with_exp_bound K dep) :
    φ (ev K dep z Q) = ev K dep (valuation_ring_structure.map (φ : S →+* S') z) Q := by
  have : φ.comp (ev K dep z) = ev K dep (valuation_ring_structure.map (φ : S →+* S') z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, ev_X_eq, ev_X_eq, valuation_ring_structure.map, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem valuation_ring_structure.witt_map_add (f : S →+* S') (x y : valuation_ring_structure p ι S) : valuation_ring_structure.map f (x + y) = valuation_ring_structure.map f x + valuation_ring_structure.map f y := by
  funext l
  exact _root_.map_add (WittVector.map f) (x l) (y l)

theorem valuation_ring_structure.witt_map_teichmuller_graded_ideal_witt_constructions (f : S →+* S') (z : ι → ℤ) : valuation_ring_structure.map f (int_to_witt_vector p S z) = int_to_witt_vector p S' z := by
  funext l
  exact map_intCast (WittVector.map f) (z l)

theorem truncate_n_map_ghostComp_eq (z : valuation_ring_structure p ι S) (l : ι) :
    WittVector.truncate (dep l) (valuation_ring_structure.map (ev K dep z : computable_with_exp_bound K dep →+* S) (teichm_ller_lift p dep K) l) =
      WittVector.truncate (dep l) (z l) := by
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [valuation_ring_structure.map, WittVector.map_coeff, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hj]
  exact ev_X_eq z _

theorem ev_teichmuller_id (Q : computable_with_exp_bound K dep) : ev K dep (teichm_ller_lift p dep K) Q = Q := by
  have : ev K dep (teichm_ller_lift p dep K) = AlgHom.id K _ := by
    refine algHom_ext fun v => ?_
    rw [ev_X_eq, variable_filtration_witt_coefficient.witt_polynomial_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem ev_preserves_zero (Q : computable_with_exp_bound K dep) : ev K dep (0 : valuation_ring_structure p ι K) Q = constantCoeff Q := by
  have : ev K dep (0 : valuation_ring_structure p ι K) = aeval (0 : tree_node_tree_pullback_submodule dep → K) := by
    refine algHom_ext fun v => ?_
    rw [ev_X_eq, aeval_X]
    exact WittVector.zero_coeff _ _ _
  rw [this, aeval_zero]
  rfl

theorem truncate_teichmuller_congr [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ} (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (int_to_witt_vector p S z l) = WittVector.truncate n (int_to_witt_vector p S z' l) := by
  have hp : WittVector.truncate n ((p : WittVector p S) ^ n) = WittVector.truncate n 0 := by
    refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
    rw [WittVector.coeff_p_pow_eq_zero p S hj.ne, WittVector.zero_coeff]
  obtain ⟨c, hc⟩ := h.dvd
  have e : int_to_witt_vector p S z' l = int_to_witt_vector p S z l + (p : WittVector p S) ^ n * (c : WittVector p S) := by
    rw [int_to_witt_vector, int_to_witt_vector, eq_add_of_sub_eq' hc]
    push_cast
    rfl
  rw [e, map_add, map_mul, hp, map_zero, zero_mul, add_zero]

theorem teichmuller_coeff_zero_graded_ideal_witt_constructions (z : ι → ℤ) (l : ι) : (int_to_witt_vector p S z l).coeff 0 = (z l : S) := by
  exact map_intCast (WittVector.constantCoeff (p := p) (R := S)) (z l)

theorem D_eq_coeff (I : spanning_communicator_condition dep) (Q : computable_with_exp_bound K dep) : D p K I Q = (frobenius_composition p dep K Q).coeff I := rfl

private theorem valuation_ring_structure.sub_map_map {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B)
    (z : valuation_ring_structure p ι A) : valuation_ring_structure.map g (valuation_ring_structure.map f z) = valuation_ring_structure.map (g.comp f) z := by
  funext l
  ext j
  simp only [valuation_ring_structure.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem valuation_ring_structure.witt_map_zero {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    valuation_ring_structure.map f (0 : valuation_ring_structure p ι A) = 0 := by
  funext l
  exact _root_.map_zero (WittVector.map f)

private theorem map_teichmuller_ringHom {A B : Type} [CommRing A] [CommRing B] (f : computable_with_exp_bound A dep →+* computable_with_exp_bound B dep)
    (hf : ∀ v, f (X v) = X v) : valuation_ring_structure.map f (teichm_ller_lift p dep A) = teichm_ller_lift p dep B := by
  funext l
  ext1 j
  rw [valuation_ring_structure.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hj, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hj, hf]
  · simp [teichm_ller_lift, hj]

omit [Fact p.Prime] in
private theorem ev_teichmuller_map (Q : computable_with_exp_bound K dep) :
    ev K dep (teichm_ller_lift p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (teichm_ller_lift p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_X_eq, variable_filtration_witt_coefficient.witt_polynomial_coeff, mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

variable (K dep) in
private def computable_pair_computable_function_closure_5_2 (x η : valuation_ring_structure p ι S) : computable_with_exp_bound (computable_with_exp_bound K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem aeval_add_eq_eval_shift (x η : valuation_ring_structure p ι S) (Q : computable_with_exp_bound K dep) :
    computable_pair_computable_function_closure_5_2 dep K x η (frobenius_composition p dep K Q) = ev K dep (x + η) Q := by
  rw [frobenius_composition, ev_map_commute, valuation_ring_structure.witt_map_add, valuation_ring_structure.sub_map_map]
  refine DFunLike.congr_fun (eval_congr_on_vars fun l => ?_) Q
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, computable_pair_computable_function_closure_5_2, aevalTower_comp_C, truncate_n_map_ghostComp_eq]
  congr 1
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [valuation_ring_structure.map, WittVector.map_coeff, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hj]
  exact aevalTower_X _ _ _

omit [Fact p.Prime] in
private theorem aeval_monomial_eq_eval_mul (x η : valuation_ring_structure p ι S) (I : spanning_communicator_condition dep) (R : computable_with_exp_bound K dep) :
    computable_pair_computable_function_closure_5_2 dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [monomial_eq, monomial_eq, C_1, one_mul, map_mul, map_finsuppProd, map_finsuppProd, computable_pair_computable_function_closure_5_2, aevalTower_C]
  simp only [map_pow, aevalTower_X, ev_X_eq]

omit [Fact p.Prime] in
private theorem aeval_expand_sum_graded_ideal_witt_constructions (x η : valuation_ring_structure p ι S) {G : computable_with_exp_bound (computable_with_exp_bound K dep) dep} {s : Finset (spanning_communicator_condition dep)} (hs : G.support ⊆ s) :
    computable_pair_computable_function_closure_5_2 dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, ← Finset.sum_subset hs]
  · exact Finset.sum_congr rfl fun I _ => aeval_monomial_eq_eval_mul x η I _
  · intro I _ hI
    rw [notMem_support_iff.1 hI, map_zero, zero_mul]

theorem eval_difference_jacobian (x η : valuation_ring_structure p ι S) (Q : computable_with_exp_bound K dep) {s : Finset (spanning_communicator_condition dep)} (hs : (frobenius_composition p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← aeval_add_eq_eval_shift, aeval_expand_sum_graded_ideal_witt_constructions x η hs]
  rfl

private theorem ev_coeff_shifted_monomial (x : valuation_ring_structure p ι S) (I : spanning_communicator_condition dep) (Q : computable_with_exp_bound K dep) :
    (ev K dep (valuation_ring_structure.map (C : S →+* computable_with_exp_bound S dep) x + teichm_ller_lift p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (frobenius_composition p dep K Q) =
      ev K dep (valuation_ring_structure.map (C : S →+* computable_with_exp_bound S dep) x + teichm_ller_lift p dep S) Q := by
    rw [frobenius_composition, ev_map_commute, valuation_ring_structure.witt_map_add, valuation_ring_structure.sub_map_map,
      map_teichmuller_ringHom (A := computable_with_exp_bound K dep) (B := S) _ fun v => by rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (eval_congr_on_vars fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
    rw [valuation_ring_structure.map, valuation_ring_structure.map, WittVector.map_coeff, WittVector.map_coeff, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hj]
    exact (map_C _ _).trans (congrArg C (ev_X_eq x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl

theorem D_zero : D p K (0 : spanning_communicator_condition dep) = 1 := by
  refine LinearMap.ext fun Q => ?_
  have h : (computable_pair_computable_function_closure_5_2 dep K (teichm_ller_lift p dep K) 0 : computable_with_exp_bound (computable_with_exp_bound K dep) dep →+* computable_with_exp_bound K dep) = constantCoeff := by
    refine ringHom_ext (fun R => ?_) fun v => ?_
    · rw [RingHom.coe_coe, computable_pair_computable_function_closure_5_2, aevalTower_C, ev_teichmuller_id, constantCoeff_C]
    · rw [RingHom.coe_coe, computable_pair_computable_function_closure_5_2, aevalTower_X, constantCoeff_X]
      exact WittVector.zero_coeff _ _ _
  have h' := aeval_add_eq_eval_shift (teichm_ller_lift p dep K) 0 Q
  rw [add_zero, ev_teichmuller_id, ← RingHom.coe_coe, h] at h'
  exact h'

theorem constant_coeff_hasse_derivative (I : spanning_communicator_condition dep) (Q : computable_with_exp_bound K dep) : constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← ev_preserves_zero (p := p), ← ev_coeff_shifted_monomial, valuation_ring_structure.witt_map_zero, zero_add, ev_teichmuller_id]

theorem hasse_derivative_mul [DecidableEq ι] (I : spanning_communicator_condition dep) (Q R : computable_with_exp_bound K dep) :
    D p K I (Q * R) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  rw [D_eq_coeff, map_mul, coeff_mul]
  rfl

theorem hasse_derivative_support_weight_bound [DecidableEq ι] {I a : spanning_communicator_condition dep} {Q : computable_with_exp_bound K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, iterated_power_tower_bounded_height_finiteness p b = iterated_power_tower_bounded_height_finiteness p a + iterated_power_tower_bounded_height_finiteness p I := by
  exact variable_filtration_witt_coefficient.coeff_support_factorization ha

theorem weight_finite [Finite ι] [DecidableEq ι] (w : ι → ℕ) : {a : spanning_communicator_condition dep | iterated_power_tower_bounded_height_finiteness p a = w}.Finite := by
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v : tree_node_tree_pullback_submodule dep => w v.1.1)).subset ?_
  rintro a rfl v
  refine Finsupp.le_weight (fun u : tree_node_tree_pullback_submodule dep => if u.1.1 = v.1.1 then p ^ u.1.2 else 0) ?_ a
  simp [(Fact.out : p.Prime).ne_zero]

private theorem hasse_derivative_composition (I J : spanning_communicator_condition dep) (Q : computable_with_exp_bound K dep) {s : Finset (spanning_communicator_condition dep)} (hs : (frobenius_composition p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  have hw : ∀ R : computable_with_exp_bound K dep, ev K dep (valuation_ring_structure.map (C : computable_with_exp_bound (computable_with_exp_bound K dep) dep →+* computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K dep) dep) dep)
      (valuation_ring_structure.map (C : computable_with_exp_bound K dep →+* computable_with_exp_bound (computable_with_exp_bound K dep) dep) (teichm_ller_lift p dep K))) R = C (C R) := fun R => by
    rw [valuation_ring_structure.sub_map_map]
    have h := ev_map_commute (IsScalarTower.toAlgHom K (computable_with_exp_bound K dep) (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K dep) dep) dep)) (teichm_ller_lift p dep K) R
    rw [ev_teichmuller_id] at h
    exact h.symm
  rw [D_eq_coeff I, frobenius_composition, ← ev_coeff_shifted_monomial, valuation_ring_structure.witt_map_add, add_assoc, eval_difference_jacobian _ _ Q hs, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [hw, coeff_C_mul, coeff_C_mul, ev_coeff_shifted_monomial, ev_teichmuller_map, coeff_map, algebraMap_eq, mul_comm,
    smul_eq_C_mul]

private theorem hasse_derivative_coeff_symm (I J : spanning_communicator_condition dep) (R : computable_with_exp_bound K dep) : (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  have hw : ∀ T : computable_with_exp_bound K dep, ev K dep (valuation_ring_structure.map (C : computable_with_exp_bound K dep →+* computable_with_exp_bound (computable_with_exp_bound K dep) dep) (teichm_ller_lift p dep K)) T = C T := fun T => by
    have h := ev_map_commute (IsScalarTower.toAlgHom K (computable_with_exp_bound K dep) (computable_with_exp_bound (computable_with_exp_bound K dep) dep)) (teichm_ller_lift p dep K) T
    rw [ev_teichmuller_id] at h
    exact h.symm
  rw [D_eq_coeff J, frobenius_composition, add_comm, eval_difference_jacobian _ _ R (s := insert I (frobenius_composition p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, coeff_sum, Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _)]
  · rw [hw, mul_comm, coeff_C_mul, ev_teichmuller_map, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp
  · intro L _ hL
    rw [hw, mul_comm, coeff_C_mul, ev_teichmuller_map, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp [hL]

theorem hasse_derivative_product_formula [Finite ι] [DecidableEq ι] (I J : spanning_communicator_condition dep) :
    D p K I * D p K J =
      ∑ L ∈ (weight_finite (p := p) (iterated_power_tower_bounded_height_finiteness p I + iterated_power_tower_bounded_height_finiteness p J)).toFinset, (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, LinearMap.sum_apply,
    hasse_derivative_composition I J Q (s := (weight_finite (p := p) (iterated_power_tower_bounded_height_finiteness p I + iterated_power_tower_bounded_height_finiteness p J)).toFinset ∪ (frobenius_composition p dep K Q).support)
      Finset.subset_union_right]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  have h0 : (D p K J (monomial L 1)).coeff I = 0 := by
    by_contra h
    obtain ⟨b, hb, e⟩ := hasse_derivative_support_weight_bound (mem_support_iff.2 h)
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)] at e
    exact hL ((Set.Finite.mem_toFinset _).2 e)
  rw [h0, zero_smul]

theorem hasse_derivatives_commute (I J : spanning_communicator_condition dep) : Commute (D p K I) (D p K J) := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, hasse_derivative_composition I J Q subset_rfl, hasse_derivative_composition J I Q subset_rfl]
  exact Finset.sum_congr rfl fun L _ => by rw [hasse_derivative_coeff_symm]

theorem hasse_derivative_map_commutes {A : Type} [CommRing A] (f : K →+* A) (I : spanning_communicator_condition dep) (Q : computable_with_exp_bound K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  let _ : Algebra K A := f.toAlgebra
  have h := ev_coeff_shifted_monomial (teichm_ller_lift p dep A) I Q
  rw [ev_teichmuller_map] at h
  refine Eq.trans ?_ h
  rw [D_eq_coeff, frobenius_composition, ev, ev]
  exact congrArg (fun G : computable_with_exp_bound (computable_with_exp_bound A dep) dep => G.coeff I) (aeval_map_algebraMap A _ Q)

theorem aeval_aeval_rename (y : valuation_ring_structure p ι K) (x : valuation_ring_structure p ι S) (Q : computable_with_exp_bound K dep) :
    ev K dep x (sqrt_eight_lambda_eta dep K y Q) = ev K dep (valuation_ring_structure.map (algebraMap K S) y + x) Q := by
  rw [sqrt_eight_lambda_eta, ev_map_commute, valuation_ring_structure.witt_map_add, valuation_ring_structure.sub_map_map]
  refine DFunLike.congr_fun (eval_congr_on_vars fun l => ?_) Q
  have hC : (ev K dep x : computable_with_exp_bound K dep →+* S).comp C = algebraMap K S := (ev K dep x).comp_algebraMap
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, truncate_n_map_ghostComp_eq, hC]

theorem one_zero_id : sqrt_eight_lambda_eta dep K (0 : valuation_ring_structure p ι K) = AlgHom.id K _ := by
  refine AlgHom.ext fun Q => ?_
  rw [sqrt_eight_lambda_eta, valuation_ring_structure.witt_map_zero, zero_add, ev_teichmuller_id]
  rfl

theorem trdeg_extension_additivity (y y' : valuation_ring_structure p ι K) (Q : computable_with_exp_bound K dep) : sqrt_eight_lambda_eta dep K (y + y') Q = sqrt_eight_lambda_eta dep K y (sqrt_eight_lambda_eta dep K y' Q) := by
  conv_rhs => rw [sqrt_eight_lambda_eta, aeval_aeval_rename]
  rw [sqrt_eight_lambda_eta, valuation_ring_structure.witt_map_add, add_comm (valuation_ring_structure.map _ y), add_assoc]
  rfl

theorem teichmuller_injective_on_truncations {y y' : valuation_ring_structure p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    sqrt_eight_lambda_eta dep K y = sqrt_eight_lambda_eta dep K y' := by
  refine eval_congr_on_vars fun l => ?_
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
  congr 1
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [valuation_ring_structure.map, valuation_ring_structure.map, WittVector.map_coeff, WittVector.map_coeff, variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 (h l) j hj]

theorem teichmuller_coeff_equals_ev (y : valuation_ring_structure p ι K) (I : spanning_communicator_condition dep) (Q : computable_with_exp_bound K dep) :
    (sqrt_eight_lambda_eta dep K y Q).coeff I = ev K dep y (D p K I Q) := by
  exact ev_coeff_shifted_monomial y I Q

theorem teichmuller_D_commutes (y : valuation_ring_structure p ι K) (I : spanning_communicator_condition dep) (Q : computable_with_exp_bound K dep) :
    sqrt_eight_lambda_eta dep K y (D p K I Q) = D p K I (sqrt_eight_lambda_eta dep K y Q) := by
  rw [D_eq_coeff I (sqrt_eight_lambda_eta dep K y Q), frobenius_composition, aeval_aeval_rename, sqrt_eight_lambda_eta, ← ev_coeff_shifted_monomial, valuation_ring_structure.witt_map_add, valuation_ring_structure.sub_map_map, add_assoc]
  rfl

theorem teichmuller_support_bound [DecidableEq ι] {y : valuation_ring_structure p ι K} {a : spanning_communicator_condition dep} {Q : computable_with_exp_bound K dep} (ha : a ∈ (sqrt_eight_lambda_eta dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, iterated_power_tower_bounded_height_finiteness p a l ≤ iterated_power_tower_bounded_height_finiteness p b l) ∧ ∀ l, y l = 0 → iterated_power_tower_bounded_height_finiteness p a l = iterated_power_tower_bounded_height_finiteness p b l := by
  rw [mem_support_iff, teichmuller_coeff_equals_ev, (D p K a Q).as_sum, map_sum] at ha
  obtain ⟨c, hc, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := hasse_derivative_support_weight_bound hc
  refine ⟨b, hb, fun l => by rw [e]; exact Nat.le_add_left _ _, fun l hl => ?_⟩
  have h0 : iterated_power_tower_bounded_height_finiteness p c l = 0 := by
    rw [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v ratio_le_sum_cross => ?_
    have v_eval_ratio_eq : v.1.1 ≠ l := by
      rintro rfl
      refine kernel_nonzero ?_
      rw [ev, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero ratio_le_sum_cross, mul_zero]
      rw [hl, WittVector.zero_coeff, zero_pow (Finsupp.mem_support_iff.1 ratio_le_sum_cross)]
    simp [v_eval_ratio_eq]
  rw [e, Pi.add_apply, h0, zero_add]

theorem derivative_single_variable_cases [DecidableEq ι] (v u : tree_node_tree_pullback_submodule dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈ supported K {t : tree_node_tree_pullback_submodule dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [D_eq_coeff, variable_filtration_witt_coefficient.p_composed_coeff_decomposition]
  refine ⟨?_, fun h => ?_, add_mem ?_ (variable_filtration_witt_coefficient.auxiliary_poly_coeff_supported u _)⟩
  · rintro rfl
    rw [variable_filtration_witt_coefficient.auxiliary_poly_coeff_vanishes fun h => lt_irrefl _ h.2]
    simp
  · have kernel_nonzero : u ≠ v := by
      rintro rfl
      simp at h
    rw [variable_filtration_witt_coefficient.auxiliary_poly_coeff_vanishes fun ratio_le_sum_cross => h.elim (fun h => h ratio_le_sum_cross.1.symm) fun h => lt_asymm h ratio_le_sum_cross.2]
    simp [kernel_nonzero]
  · split_ifs
    exacts [one_mem _, zero_mem _]

private theorem hasse_derivative_product_rule [DecidableEq ι] (v : tree_node_tree_pullback_submodule dep) (Q R : computable_with_exp_bound K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [hasse_derivative_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [D_zero, add_comm]

theorem derivative_single_variable_expansion [Finite ι] [DecidableEq ι] (v : tree_node_tree_pullback_submodule dep) (Q : computable_with_exp_bound K dep) :
    D p K (Finsupp.single v 1) Q = ∑ u : tree_node_tree_pullback_submodule dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0 : (0 : spanning_communicator_condition dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [D_eq_coeff, algHom_C]
    change (C (C c) : computable_with_exp_bound (computable_with_exp_bound K dep) dep).coeff _ = _
    simp [coeff_C, h0]
  | add Q R hQ hR => simp only [map_add, hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q u hQ =>
    rw [hasse_derivative_product_rule, hQ, Finset.sum_mul]
    have h : Q * D p K (Finsupp.single v 1) (X u) =
        ∑ t : tree_node_tree_pullback_submodule dep, D p K (Finsupp.single v 1) (X t) * (Q * pderiv t (X u)) := by
      rw [Finset.sum_eq_single u]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro t _ ht
        rw [pderiv_X_of_ne ht.symm, mul_zero, mul_zero]
      · simp
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pderiv_mul]
    ring

theorem pderiv_vanishes_if_D_vanishes [Finite ι] [DecidableEq ι] {l : ι} {Q : computable_with_exp_bound K dep}
    (h : ∀ v : tree_node_tree_pullback_submodule dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : tree_node_tree_pullback_submodule dep) (ratio_le_sum_cross : v.1.1 = l) :
    pderiv v Q = 0 := by
  induction hn : dep l - v.1.2 using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have e := derivative_single_variable_expansion (p := p) v Q
    rw [h v ratio_le_sum_cross, Finset.sum_eq_single v, (derivative_single_variable_cases v v).1 rfl, one_mul] at e
    · exact e.symm
    · intro u _ hu
      by_cases hlt : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(derivative_single_variable_cases v u).2.1 hlt, zero_mul]
      · push Not at hlt
        have hul : u.1.1 = l := hlt.1.trans ratio_le_sum_cross
        have h_pos_zero_two : v.1.2 < u.1.2 := lt_of_le_of_ne hlt.2 fun e' => hu (variable_filtration_witt_coefficient.variable_injective hlt.1 e'.symm)
        have hu2 : u.1.2 < dep l := hul ▸ u.2
        rw [ih (dep l - u.1.2) (by omega) u hul rfl, mul_zero]
    · simp

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

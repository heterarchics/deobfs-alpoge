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
theorem ev_X_eq_coeff (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (v : tree_node_tree_pullback_submodule dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := aeval_X _ _

theorem ev_truncate_congruence {z z' : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' := by
  refine algHom_ext fun v => ?_
  rw [ev_X_eq_coeff, ev_X_eq_coeff]
  exact variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 (h v.1.1) v.1.2 v.2

theorem ev_map_commute (φ : S →ₐ[K] S') (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (Q : computable_with_exp_bound K dep) :
    φ (ev K dep z Q) = ev K dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (φ : S →+* S') z) Q := by
  have : φ.comp (ev K dep z) = ev K dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (φ : S →+* S') z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, ev_X_eq_coeff, ev_X_eq_coeff, main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_add (f : S →+* S') (x y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) : main_hypothesis_structure_valuation_geometric_conditions_2.map f (x + y) = main_hypothesis_structure_valuation_geometric_conditions_2.map f x + main_hypothesis_structure_valuation_geometric_conditions_2.map f y := by
  funext l
  exact _root_.map_add (WittVector.map f) (x l) (y l)

theorem main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_teichmuller_graded_ideal_witt_constructions (f : S →+* S') (z : ι → ℤ) : main_hypothesis_structure_valuation_geometric_conditions_2.map f (int_to_witt_vector p S z) = int_to_witt_vector p S' z := by
  funext l
  exact map_intCast (WittVector.map f) (z l)

theorem truncate_map_ev_teichmuller (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (l : ι) :
    WittVector.truncate (dep l) (main_hypothesis_structure_valuation_geometric_conditions_2.map (ev K dep z : computable_with_exp_bound K dep →+* S) (teichm_ller_lift p dep K) l) =
      WittVector.truncate (dep l) (z l) := by
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hj]
  exact ev_X_eq_coeff z _

theorem ev_teichmuller_id (Q : computable_with_exp_bound K dep) : ev K dep (teichm_ller_lift p dep K) Q = Q := by
  have : ev K dep (teichm_ller_lift p dep K) = AlgHom.id K _ := by
    refine algHom_ext fun v => ?_
    rw [ev_X_eq_coeff, variable_filtration_witt_coefficient.coeff_variable_eq_X]
    rfl
  exact DFunLike.congr_fun this Q

theorem map_zero_index_is_bot (Q : computable_with_exp_bound K dep) : ev K dep (0 : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) Q = constantCoeff Q := by
  have : ev K dep (0 : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) = aeval (0 : tree_node_tree_pullback_submodule dep → K) := by
    refine algHom_ext fun v => ?_
    rw [ev_X_eq_coeff, aeval_X]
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

theorem D_eq_coeff (I : grid_index_type dep) (Q : computable_with_exp_bound K dep) : D p K I Q = (frobenius_composition p dep K Q).coeff I := rfl

private theorem main_hypothesis_structure_valuation_geometric_conditions_2.sub_map_map {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B)
    (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι A) : main_hypothesis_structure_valuation_geometric_conditions_2.map g (main_hypothesis_structure_valuation_geometric_conditions_2.map f z) = main_hypothesis_structure_valuation_geometric_conditions_2.map (g.comp f) z := by
  funext l
  ext j
  simp only [main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_zero {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    main_hypothesis_structure_valuation_geometric_conditions_2.map f (0 : main_hypothesis_structure_valuation_geometric_conditions_2 p ι A) = 0 := by
  funext l
  exact _root_.map_zero (WittVector.map f)

private theorem map_teichmuller_ringHom {A B : Type} [CommRing A] [CommRing B] (f : computable_with_exp_bound A dep →+* computable_with_exp_bound B dep)
    (hf : ∀ v, f (X v) = X v) : main_hypothesis_structure_valuation_geometric_conditions_2.map f (teichm_ller_lift p dep A) = teichm_ller_lift p dep B := by
  funext l
  ext1 j
  rw [main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hj, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hj, hf]
  · simp [teichm_ller_lift, hj]

omit [Fact p.Prime] in
private theorem ev_teichmuller_map (Q : computable_with_exp_bound K dep) :
    ev K dep (teichm_ller_lift p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (teichm_ller_lift p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_X_eq_coeff, variable_filtration_witt_coefficient.coeff_variable_eq_X, mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

variable (K dep) in
private def shifted_pair (x η : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) : computable_with_exp_bound (computable_with_exp_bound K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem aeval_add_eq_eval_shift (x η : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (Q : computable_with_exp_bound K dep) :
    shifted_pair dep K x η (frobenius_composition p dep K Q) = ev K dep (x + η) Q := by
  rw [frobenius_composition, ev_map_commute, main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_add, main_hypothesis_structure_valuation_geometric_conditions_2.sub_map_map]
  refine DFunLike.congr_fun (ev_truncate_congruence fun l => ?_) Q
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, shifted_pair, aevalTower_comp_C, truncate_map_ev_teichmuller]
  congr 1
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hj]
  exact aevalTower_X _ _ _

omit [Fact p.Prime] in
private theorem aeval_monomial_eq_eval_mul (x η : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (I : grid_index_type dep) (R : computable_with_exp_bound K dep) :
    shifted_pair dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [monomial_eq, monomial_eq, C_1, one_mul, map_mul, map_finsuppProd, map_finsuppProd, shifted_pair, aevalTower_C]
  simp only [map_pow, aevalTower_X, ev_X_eq_coeff]

omit [Fact p.Prime] in
private theorem aeval_expand_sum_graded_ideal_witt_constructions (x η : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) {G : computable_with_exp_bound (computable_with_exp_bound K dep) dep} {s : Finset (grid_index_type dep)} (hs : G.support ⊆ s) :
    shifted_pair dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, ← Finset.sum_subset hs]
  · exact Finset.sum_congr rfl fun I _ => aeval_monomial_eq_eval_mul x η I _
  · intro I _ hI
    rw [notMem_support_iff.1 hI, map_zero, zero_mul]

theorem truncated_binomial_matrix (x η : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (Q : computable_with_exp_bound K dep) {s : Finset (grid_index_type dep)} (hs : (frobenius_composition p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← aeval_add_eq_eval_shift, aeval_expand_sum_graded_ideal_witt_constructions x η hs]
  rfl

private theorem ev_coeff_shifted_monomial (x : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (I : grid_index_type dep) (Q : computable_with_exp_bound K dep) :
    (ev K dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : S →+* computable_with_exp_bound S dep) x + teichm_ller_lift p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (frobenius_composition p dep K Q) =
      ev K dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : S →+* computable_with_exp_bound S dep) x + teichm_ller_lift p dep S) Q := by
    rw [frobenius_composition, ev_map_commute, main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_add, main_hypothesis_structure_valuation_geometric_conditions_2.sub_map_map,
      map_teichmuller_ringHom (A := computable_with_exp_bound K dep) (B := S) _ fun v => by rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (ev_truncate_congruence fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
    rw [main_hypothesis_structure_valuation_geometric_conditions_2.map, main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff, WittVector.map_coeff, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hj]
    exact (map_C _ _).trans (congrArg C (ev_X_eq_coeff x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl

theorem diameter_zero : D p K (0 : grid_index_type dep) = 1 := by
  refine LinearMap.ext fun Q => ?_
  have h : (shifted_pair dep K (teichm_ller_lift p dep K) 0 : computable_with_exp_bound (computable_with_exp_bound K dep) dep →+* computable_with_exp_bound K dep) = constantCoeff := by
    refine ringHom_ext (fun R => ?_) fun v => ?_
    · rw [RingHom.coe_coe, shifted_pair, aevalTower_C, ev_teichmuller_id, constantCoeff_C]
    · rw [RingHom.coe_coe, shifted_pair, aevalTower_X, constantCoeff_X]
      exact WittVector.zero_coeff _ _ _
  have h' := aeval_add_eq_eval_shift (teichm_ller_lift p dep K) 0 Q
  rw [add_zero, ev_teichmuller_id, ← RingHom.coe_coe, h] at h'
  exact h'

theorem constant_coeff_hasse_derivative (I : grid_index_type dep) (Q : computable_with_exp_bound K dep) : constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← map_zero_index_is_bot (p := p), ← ev_coeff_shifted_monomial, main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_zero, zero_add, ev_teichmuller_id]

theorem hasse_derivative_mul [DecidableEq ι] (I : grid_index_type dep) (Q R : computable_with_exp_bound K dep) :
    D p K I (Q * R) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  rw [D_eq_coeff, map_mul, coeff_mul]
  rfl

theorem hasse_derivative_support_weight_bound [DecidableEq ι] {I a : grid_index_type dep} {Q : computable_with_exp_bound K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, level_weight p b = level_weight p a + level_weight p I := by
  exact variable_filtration_witt_coefficient.coeff_support_factorization ha

theorem weight_finite [Finite ι] [DecidableEq ι] (w : ι → ℕ) : {a : grid_index_type dep | level_weight p a = w}.Finite := by
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v : tree_node_tree_pullback_submodule dep => w v.1.1)).subset ?_
  rintro a rfl v
  refine Finsupp.le_weight (fun u : tree_node_tree_pullback_submodule dep => if u.1.1 = v.1.1 then p ^ u.1.2 else 0) ?_ a
  simp [(Fact.out : p.Prime).ne_zero]

private theorem hasse_derivative_composition (I J : grid_index_type dep) (Q : computable_with_exp_bound K dep) {s : Finset (grid_index_type dep)} (hs : (frobenius_composition p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  have hw : ∀ R : computable_with_exp_bound K dep, ev K dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : computable_with_exp_bound (computable_with_exp_bound K dep) dep →+* computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K dep) dep) dep)
      (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : computable_with_exp_bound K dep →+* computable_with_exp_bound (computable_with_exp_bound K dep) dep) (teichm_ller_lift p dep K))) R = C (C R) := fun R => by
    rw [main_hypothesis_structure_valuation_geometric_conditions_2.sub_map_map]
    have h := ev_map_commute (IsScalarTower.toAlgHom K (computable_with_exp_bound K dep) (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K dep) dep) dep)) (teichm_ller_lift p dep K) R
    rw [ev_teichmuller_id] at h
    exact h.symm
  rw [D_eq_coeff I, frobenius_composition, ← ev_coeff_shifted_monomial, main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_add, add_assoc, truncated_binomial_matrix _ _ Q hs, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [hw, coeff_C_mul, coeff_C_mul, ev_coeff_shifted_monomial, ev_teichmuller_map, coeff_map, algebraMap_eq, mul_comm,
    smul_eq_C_mul]

private theorem hasse_derivative_coeff_symm (I J : grid_index_type dep) (R : computable_with_exp_bound K dep) : (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  have hw : ∀ T : computable_with_exp_bound K dep, ev K dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : computable_with_exp_bound K dep →+* computable_with_exp_bound (computable_with_exp_bound K dep) dep) (teichm_ller_lift p dep K)) T = C T := fun T => by
    have h := ev_map_commute (IsScalarTower.toAlgHom K (computable_with_exp_bound K dep) (computable_with_exp_bound (computable_with_exp_bound K dep) dep)) (teichm_ller_lift p dep K) T
    rw [ev_teichmuller_id] at h
    exact h.symm
  rw [D_eq_coeff J, frobenius_composition, add_comm, truncated_binomial_matrix _ _ R (s := insert I (frobenius_composition p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, coeff_sum, Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _)]
  · rw [hw, mul_comm, coeff_C_mul, ev_teichmuller_map, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp
  · intro L _ hL
    rw [hw, mul_comm, coeff_C_mul, ev_teichmuller_map, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp [hL]

theorem hasse_derivative_product_formula [Finite ι] [DecidableEq ι] (I J : grid_index_type dep) :
    D p K I * D p K J =
      ∑ L ∈ (weight_finite (p := p) (level_weight p I + level_weight p J)).toFinset, (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, LinearMap.sum_apply,
    hasse_derivative_composition I J Q (s := (weight_finite (p := p) (level_weight p I + level_weight p J)).toFinset ∪ (frobenius_composition p dep K Q).support)
      Finset.subset_union_right]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  have h0 : (D p K J (monomial L 1)).coeff I = 0 := by
    by_contra h
    obtain ⟨b, hb, e⟩ := hasse_derivative_support_weight_bound (mem_support_iff.2 h)
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)] at e
    exact hL ((Set.Finite.mem_toFinset _).2 e)
  rw [h0, zero_smul]

theorem hasse_derivatives_commute (I J : grid_index_type dep) : Commute (D p K I) (D p K J) := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, hasse_derivative_composition I J Q subset_rfl, hasse_derivative_composition J I Q subset_rfl]
  exact Finset.sum_congr rfl fun L _ => by rw [hasse_derivative_coeff_symm]

theorem hasse_derivative_map_commutes {A : Type} [CommRing A] (f : K →+* A) (I : grid_index_type dep) (Q : computable_with_exp_bound K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  let _ : Algebra K A := f.toAlgebra
  have h := ev_coeff_shifted_monomial (teichm_ller_lift p dep A) I Q
  rw [ev_teichmuller_map] at h
  refine Eq.trans ?_ h
  rw [D_eq_coeff, frobenius_composition, ev, ev]
  exact congrArg (fun G : computable_with_exp_bound (computable_with_exp_bound A dep) dep => G.coeff I) (aeval_map_algebraMap A _ Q)

theorem aeval_aeval_rename (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (Q : computable_with_exp_bound K dep) :
    ev K dep x (alg_ev_map dep K y Q) = ev K dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (algebraMap K S) y + x) Q := by
  rw [alg_ev_map, ev_map_commute, main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_add, main_hypothesis_structure_valuation_geometric_conditions_2.sub_map_map]
  refine DFunLike.congr_fun (ev_truncate_congruence fun l => ?_) Q
  have hC : (ev K dep x : computable_with_exp_bound K dep →+* S).comp C = algebraMap K S := (ev K dep x).comp_algebraMap
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, truncate_map_ev_teichmuller, hC]

theorem teichmuller_zero_is_identity_graded_ideal_witt_constructions : alg_ev_map dep K (0 : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) = AlgHom.id K _ := by
  refine AlgHom.ext fun Q => ?_
  rw [alg_ev_map, main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_zero, zero_add, ev_teichmuller_id]
  rfl

theorem teichmuller_add_composition (y y' : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) (Q : computable_with_exp_bound K dep) : alg_ev_map dep K (y + y') Q = alg_ev_map dep K y (alg_ev_map dep K y' Q) := by
  conv_rhs => rw [alg_ev_map, aeval_aeval_rename]
  rw [alg_ev_map, main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_add, add_comm (main_hypothesis_structure_valuation_geometric_conditions_2.map _ y), add_assoc]
  rfl

theorem teichmuller_injective_on_truncations {y y' : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    alg_ev_map dep K y = alg_ev_map dep K y' := by
  refine ev_truncate_congruence fun l => ?_
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
  congr 1
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [main_hypothesis_structure_valuation_geometric_conditions_2.map, main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff, WittVector.map_coeff, variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 (h l) j hj]

theorem teichmuller_coeff_equals_ev (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) (I : grid_index_type dep) (Q : computable_with_exp_bound K dep) :
    (alg_ev_map dep K y Q).coeff I = ev K dep y (D p K I Q) := by
  exact ev_coeff_shifted_monomial y I Q

theorem teichmuller_D_commutes (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) (I : grid_index_type dep) (Q : computable_with_exp_bound K dep) :
    alg_ev_map dep K y (D p K I Q) = D p K I (alg_ev_map dep K y Q) := by
  rw [D_eq_coeff I (alg_ev_map dep K y Q), frobenius_composition, aeval_aeval_rename, alg_ev_map, ← ev_coeff_shifted_monomial, main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_add, main_hypothesis_structure_valuation_geometric_conditions_2.sub_map_map, add_assoc]
  rfl

theorem teichmuller_support_bound [DecidableEq ι] {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} {a : grid_index_type dep} {Q : computable_with_exp_bound K dep} (ha : a ∈ (alg_ev_map dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, level_weight p a l ≤ level_weight p b l) ∧ ∀ l, y l = 0 → level_weight p a l = level_weight p b l := by
  rw [mem_support_iff, teichmuller_coeff_equals_ev, (D p K a Q).as_sum, map_sum] at ha
  obtain ⟨c, hc, kernel_nonzero_3⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := hasse_derivative_support_weight_bound hc
  refine ⟨b, hb, fun l => by rw [e]; exact Nat.le_add_left _ _, fun l hl => ?_⟩
  have h0 : level_weight p c l = 0 := by
    rw [level_weight, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v boolean_component_weight => ?_
    have v_eval_ratio_eq : v.1.1 ≠ l := by
      rintro rfl
      refine kernel_nonzero_3 ?_
      rw [ev, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero boolean_component_weight, mul_zero]
      rw [hl, WittVector.zero_coeff, zero_pow (Finsupp.mem_support_iff.1 boolean_component_weight)]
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
  · have kernel_nonzero_3 : u ≠ v := by
      rintro rfl
      simp at h
    rw [variable_filtration_witt_coefficient.auxiliary_poly_coeff_vanishes fun boolean_component_weight => h.elim (fun h => h boolean_component_weight.1.symm) fun h => lt_asymm h boolean_component_weight.2]
    simp [kernel_nonzero_3]
  · split_ifs
    exacts [one_mem _, zero_mem _]

private theorem hasse_derivative_product_rule [DecidableEq ι] (v : tree_node_tree_pullback_submodule dep) (Q R : computable_with_exp_bound K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [hasse_derivative_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [diameter_zero, add_comm]

theorem derivative_single_variable_expansion [Finite ι] [DecidableEq ι] (v : tree_node_tree_pullback_submodule dep) (Q : computable_with_exp_bound K dep) :
    D p K (Finsupp.single v 1) Q = ∑ u : tree_node_tree_pullback_submodule dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0 : (0 : grid_index_type dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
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
    (h : ∀ v : tree_node_tree_pullback_submodule dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : tree_node_tree_pullback_submodule dep) (boolean_component_weight : v.1.1 = l) :
    pderiv v Q = 0 := by
  induction hn : dep l - v.1.2 using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have e := derivative_single_variable_expansion (p := p) v Q
    rw [h v boolean_component_weight, Finset.sum_eq_single v, (derivative_single_variable_cases v v).1 rfl, one_mul] at e
    · exact e.symm
    · intro u _ hu
      by_cases hlt : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(derivative_single_variable_cases v u).2.1 hlt, zero_mul]
      · push Not at hlt
        have hul : u.1.1 = l := hlt.1.trans boolean_component_weight
        have h_pos_zero_two : v.1.2 < u.1.2 := lt_of_le_of_ne hlt.2 fun e' => hu (variable_filtration_witt_coefficient.variable_injective hlt.1 e'.symm)
        have hu2 : u.1.2 < dep l := hul ▸ u.2
        rw [ih (dep l - u.1.2) (by omega) u hul rfl, mul_zero]
    · simp

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

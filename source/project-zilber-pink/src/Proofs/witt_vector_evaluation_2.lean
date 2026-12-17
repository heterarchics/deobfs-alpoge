module
public import Proofs.bounded_index_witt_vector
import Proofs.filtered_algebra_filtration
import Proofs.poly_variable_filtration

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem ev_coeff (z : triplet_structure p ι S) (v : tree_node_tree_pullback_submodule dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _
theorem eval_congr_on_vars {z z' : triplet_structure p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' :=
  algHom_ext fun v => by rw [ev_coeff, ev_coeff]; exact variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 (h _) _ v.2
theorem ev_commutes_with_alg_hom_graded_ideal_witt_constructions (φ : S →ₐ[K] S') (z : triplet_structure p ι S) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    φ (ev K dep z Q) = ev K dep (triplet_structure.map (φ : S →+* S') z) Q := by
  rw [← AlgHom.comp_apply]; congr 1; ext v; simp [ev_coeff, triplet_structure.map]
theorem triplet_structure.map_add_graded_ideal_witt_constructions (f : S →+* S') (x y : triplet_structure p ι S) :
    triplet_structure.map f (x + y) = triplet_structure.map f x + triplet_structure.map f y :=
  _root_.funext fun _ => _root_.map_add (WittVector.map f) _ _
theorem triplet_structure.map_teichmuller_2 (f : S →+* S') (z : ι → ℤ) : triplet_structure.map f (int_to_witt_vector p S z) = int_to_witt_vector p S' z :=
  _root_.funext fun _ => _root_.map_intCast (WittVector.map f) _
theorem truncate_map_ev (z : triplet_structure p ι S) (l : ι) :
    WittVector.truncate (dep l) (triplet_structure.map (ev K dep z : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* S) (teichm_ller_lift p dep K) l) =
      WittVector.truncate (dep l) (z l) :=
  variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j h => by
    simp [triplet_structure.map, variable_filtration_witt_coefficient.coeff_of_witt_poly_eq_X h, variable_filtration_witt_coefficient.mk_variable]; exact ev_coeff _ _
theorem ev_of_teichmuller (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) : ev K dep (teichm_ller_lift p dep K) Q = Q := by
  simp [ev, variable_filtration_witt_coefficient.witt_vector_X_coeff]
theorem cong_app_zero (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) : ev K dep (0 : triplet_structure p ι K) Q = constantCoeff Q := by
  simp [ev]
theorem truncate_congr_graded_ideal_witt_constructions [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ}
    (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (int_to_witt_vector p S z l) = WittVector.truncate n (int_to_witt_vector p S z' l) := by
  have := TruncatedWittVector.charP_zmod p n
  have e : WittVector.truncate n (z l : WittVector p (ZMod p)) =
      WittVector.truncate n (z' l : WittVector p (ZMod p)) := by
    rw [_root_.map_intCast, _root_.map_intCast, CharP.intCast_eq_intCast _ (p ^ n)]
    exact_mod_cast h
  simp only [int_to_witt_vector, ← _root_.map_intCast (WittVector.map (p := p) (ZMod.castHom dvd_rfl S)) (z l),
    ← _root_.map_intCast (WittVector.map (p := p) (ZMod.castHom dvd_rfl S)) (z' l)]
  exact variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => by
    simp only [WittVector.map_coeff, variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 e j hj]
theorem has_deriv_at_coeff_zero_eq_z (z : ι → ℤ) (l : ι) : (int_to_witt_vector p S z l).coeff 0 = (z l : S) :=
  _root_.map_intCast (WittVector.constantCoeff (p := p)) (z l)
theorem d_eq_coeff_of (I : spanning_communicator_condition dep) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) : D p K I Q = (distance_bound_for_approximants_probabilistic_independence_bounds p dep K Q).coeff I := rfl
private theorem triplet_structure.sub_map_map_comp {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E)
    (f : A →+* B) (z : triplet_structure p ι A) : triplet_structure.map g (triplet_structure.map f z) = triplet_structure.map (g.comp f) z := rfl
private theorem triplet_structure.p_derivative_maps_zero_to_zero {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    triplet_structure.map f (0 : triplet_structure p ι A) = 0 :=
  _root_.funext fun _ => _root_.map_zero (WittVector.map f)
private theorem map_X_eq_X {A B : Type} [CommRing A] [CommRing B] (f : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep →+* main_hypotheses_bundle_automorphic_transfer_framework_2 B dep)
    (hf : ∀ v, f (X v) = X v) : triplet_structure.map f (teichm_ller_lift p dep A) = teichm_ller_lift p dep B := by
  refine _root_.funext fun l => WittVector.ext fun j => ?_
  simp only [triplet_structure.map, teichm_ller_lift, WittVector.map_coeff, WittVector.coeff_mk]
  split_ifs
  exacts [hf _, _root_.map_zero f]
omit [Fact p.Prime] in
private theorem ev_eq_map (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    ev K dep (teichm_ller_lift p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  induction Q using MvPolynomial.induction_on <;>
    simp_all [ev_coeff, variable_filtration_witt_coefficient.witt_vector_X_coeff, MvPolynomial.algebraMap_apply]
private theorem ev_map_constant (y : triplet_structure p ι S) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    ev K dep (triplet_structure.map (C : S →+* main_hypotheses_bundle_automorphic_transfer_framework_2 S dep) y) R = C (ev K dep y R) := by
  induction R using MvPolynomial.induction_on <;>
    simp_all [ev_coeff, triplet_structure.map, MvPolynomial.algebraMap_apply]
omit [Fact p.Prime] in
private theorem alg_hom_comp_C_eq_algebraMap (φ : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →ₐ[K] S) : (φ : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* S).comp C = algebraMap K S :=
  RingHom.ext (algHom_C φ)
variable (K dep) in
private def pair_height_add (x η : triplet_structure p ι S) : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem eq_ev_add (x η : triplet_structure p ι S) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    pair_height_add dep K x η (distance_bound_for_approximants_probabilistic_independence_bounds p dep K Q) = ev K dep (x + η) Q := by
  rw [distance_bound_for_approximants_probabilistic_independence_bounds, ev_commutes_with_alg_hom_graded_ideal_witt_constructions, triplet_structure.map_add_graded_ideal_witt_constructions, triplet_structure.sub_map_map_comp, show ((pair_height_add dep K x η : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep →+* S).comp C)
    = (ev K dep x : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* S) from RingHom.ext fun q => by simp [pair_height_add]]
  refine congr($(eval_congr_on_vars fun l => ?_) Q)
  rw [Pi.add_apply, Pi.add_apply, _root_.map_add, _root_.map_add, truncate_map_ev]
  exact congrArg _ (variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j h => by
    simp only [triplet_structure.map, WittVector.map_coeff, variable_filtration_witt_coefficient.coeff_of_witt_poly_eq_X h]
    exact aevalTower_X _ _ _)
omit [Fact p.Prime] in
private theorem monomial_eq_mul (x η : triplet_structure p ι S) (I : spanning_communicator_condition dep) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    pair_height_add dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [show monomial I R = C R * monomial I 1 by rw [C_mul_monomial, mul_one], _root_.map_mul]
  congr 1
  · exact aevalTower_C _ _ _
  · show eval₂ _ _ _ = aeval _ _
    rw [eval₂_monomial, aeval_monomial, _root_.map_one, _root_.map_one]
omit [Fact p.Prime] in
private theorem finset_sum_graded_ideal_witt_constructions (x η : triplet_structure p ι S) {G : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep} {s : Finset (spanning_communicator_condition dep)}
    (hs : G.support ⊆ s) :
    pair_height_add dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  simp only [_root_.map_sum, monomial_eq_mul]
  exact Finset.sum_subset hs fun I _ h => by simp only [mem_support_iff, not_not] at h; simp [h]
theorem ev_add_eq_sum_D (x η : triplet_structure p ι S) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) {s : Finset (spanning_communicator_condition dep)}
    (hs : (distance_bound_for_approximants_probabilistic_independence_bounds p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← eq_ev_add, finset_sum_graded_ideal_witt_constructions _ _ hs]; rfl
private theorem ev_coeff_shifted_monomial (x : triplet_structure p ι S) (I : spanning_communicator_condition dep) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    (ev K dep (triplet_structure.map (C : S →+* main_hypotheses_bundle_automorphic_transfer_framework_2 S dep) x + teichm_ller_lift p dep S) Q).coeff I =
      ev K dep x (D p K I Q) := by
  classical
  rw [ev_add_eq_sum_D _ _ Q (Finset.subset_insert I _)]
  simp [ev_map_constant, ev_eq_map, coeff_sum, coeff_monomial]
theorem D_zero : D p K (0 : spanning_communicator_condition dep) = 1 := by
  classical
  refine LinearMap.ext fun Q => ?_
  have := ev_add_eq_sum_D (teichm_ller_lift p dep K) 0 Q (Finset.subset_insert 0 (distance_bound_for_approximants_probabilistic_independence_bounds p dep K Q).support)
  simp only [add_zero, ev_of_teichmuller] at this
  simp only [ev, Pi.zero_apply, WittVector.zero_coeff, aeval_zero',
    constantCoeff_monomial] at this
  simpa using this.symm
theorem constantCoeff_D_eq_coeff (I : spanning_communicator_condition dep) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← cong_app_zero (p := p), ← ev_coeff_shifted_monomial, triplet_structure.p_derivative_maps_zero_to_zero, zero_add, ev_of_teichmuller]
theorem D_mul_eq_sum_antidiagonal [DecidableEq ι] (I : spanning_communicator_condition dep) (Q R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    D p K I (Q * R) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  simp only [d_eq_coeff_of, _root_.map_mul, coeff_mul]
theorem derivation_support_bound [DecidableEq ι] {I a : spanning_communicator_condition dep} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, iterated_power_tower_bounded_height_finiteness p b = iterated_power_tower_bounded_height_finiteness p a + iterated_power_tower_bounded_height_finiteness p I :=
  variable_filtration_witt_coefficient.coeff_degree_decomposition ha
theorem finite_weight_fiber [Finite ι] [DecidableEq ι] (w : ι → ℕ) :
    {a : spanning_communicator_condition dep | iterated_power_tower_bounded_height_finiteness p a = w}.Finite :=
  (Set.finite_Icc 0 (Finsupp.equivFunOnFinite.symm fun v : tree_node_tree_pullback_submodule dep => w v.1.1)).subset
    fun a ha => ⟨zero_le, fun v => by
      show a v ≤ w v.1.1
      rw [← show iterated_power_tower_bounded_height_finiteness p a = w from ha]
      exact Finsupp.le_weight _ (by simp [(Fact.out : p.Prime).ne_zero]) a⟩
private theorem derivation_composition_expansion (I J : spanning_communicator_condition dep) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) {s : Finset (spanning_communicator_condition dep)}
    (hs : (distance_bound_for_approximants_probabilistic_independence_bounds p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  rw [← ev_of_teichmuller (p := p) (D p K I (D p K J Q)), ← ev_coeff_shifted_monomial, ← ev_coeff_shifted_monomial, triplet_structure.map_add_graded_ideal_witt_constructions,
    add_assoc, ev_add_eq_sum_D _ _ Q hs]
  simp [coeff_sum, ev_map_constant, ev_of_teichmuller, ev_coeff_shifted_monomial, ev_eq_map, coeff_map, smul_eq_C_mul,
    mul_comm]
private theorem derivation_coeff_symmetry (I J : spanning_communicator_condition dep) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  conv_lhs => rw [d_eq_coeff_of, distance_bound_for_approximants_probabilistic_independence_bounds, add_comm, ev_add_eq_sum_D _ _ R (Finset.subset_insert I _)]
  simp [ev_map_constant, ev_of_teichmuller, ev_eq_map, coeff_sum, coeff_map, coeff_monomial, mul_comm _ (C _)]
theorem derivation_product_formula_graded_ideal_witt_constructions [Finite ι] [DecidableEq ι] (I J : spanning_communicator_condition dep) :
    D p K I * D p K J =
      ∑ L ∈ (finite_weight_fiber (p := p) (iterated_power_tower_bounded_height_finiteness p I + iterated_power_tower_bounded_height_finiteness p J)).toFinset,
        (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    derivation_composition_expansion I J Q (Finset.subset_union_right
      (s₁ := (finite_weight_fiber (p := p) (dep := dep) (iterated_power_tower_bounded_height_finiteness p I + iterated_power_tower_bounded_height_finiteness p J)).toFinset))]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  by_cases h : (D p K J (monomial L 1)).coeff I = 0
  · simp [h]
  obtain ⟨b, hb, e⟩ := derivation_support_bound (mem_support_iff.2 h)
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb)
  exact (hL (by simpa using e)).elim
theorem derivations_commute_graded_ideal_witt_constructions (I J : spanning_communicator_condition dep) : Commute (D p K I) (D p K J) :=
  LinearMap.ext fun Q => by simp only [Module.End.mul_apply, derivation_composition_expansion _ _ Q subset_rfl, derivation_coeff_symmetry I J]
theorem derivation_commutes_with_map {A : Type} [CommRing A] (f : K →+* A) (I : spanning_communicator_condition dep) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  have existence_special_eigenvector : triplet_structure.map (MvPolynomial.map (MvPolynomial.map f))
      (triplet_structure.map C (teichm_ller_lift p dep K) + teichm_ller_lift p dep (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) =
        triplet_structure.map C (teichm_ller_lift p dep A) + teichm_ller_lift p dep (main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) := by
    rw [triplet_structure.map_add_graded_ideal_witt_constructions, triplet_structure.sub_map_map_comp, map_comp_C, ← triplet_structure.sub_map_map_comp, map_X_eq_X _ fun _ => map_X _ _,
      map_X_eq_X _ fun _ => map_X _ _]
  rw [d_eq_coeff_of, d_eq_coeff_of, ← coeff_map]
  refine congrArg (fun P : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) dep => P.coeff I) ?_
  induction Q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add Q R hQ hR => simp [hQ, hR]
  | mul_X Q v ih =>
    rw [_root_.map_mul, _root_.map_mul, map_X, _root_.map_mul, ih, distance_bound_for_approximants_probabilistic_independence_bounds, distance_bound_for_approximants_probabilistic_independence_bounds, ev_coeff, ev_coeff, ← existence_special_eigenvector,
      _root_.map_mul]; rfl
theorem artin_hasse_schubert_evaluation (y : triplet_structure p ι K) (x : triplet_structure p ι S) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    ev K dep x (transpose_2 dep K y Q) = ev K dep (triplet_structure.map (algebraMap K S) y + x) Q := by
  rw [transpose_2, ev_commutes_with_alg_hom_graded_ideal_witt_constructions, triplet_structure.map_add_graded_ideal_witt_constructions, triplet_structure.sub_map_map_comp, alg_hom_comp_C_eq_algebraMap]
  refine congr($(eval_congr_on_vars fun l => ?_) Q)
  rw [Pi.add_apply, Pi.add_apply, _root_.map_add, _root_.map_add, truncate_map_ev]
theorem one_zero_id : transpose_2 dep K (0 : triplet_structure p ι K) = AlgHom.id K _ :=
  AlgHom.ext fun Q => by simp [transpose_2, triplet_structure.p_derivative_maps_zero_to_zero, ev_of_teichmuller]
theorem ahs_additive (y y' : triplet_structure p ι K) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    transpose_2 dep K (y + y') Q = transpose_2 dep K y (transpose_2 dep K y' Q) := by
  simp only [transpose_2]
  rw [ev_commutes_with_alg_hom_graded_ideal_witt_constructions, triplet_structure.map_add_graded_ideal_witt_constructions, triplet_structure.map_add_graded_ideal_witt_constructions, triplet_structure.sub_map_map_comp, alg_hom_comp_C_eq_algebraMap, algebraMap_eq]
  refine congr($(eval_congr_on_vars fun l => ?_) Q)
  simp only [Pi.add_apply, _root_.map_add, truncate_map_ev]; abel
theorem ahs_truncation_invariant {y y' : triplet_structure p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    transpose_2 dep K y = transpose_2 dep K y' :=
  eval_congr_on_vars fun l => by
    simp only [Pi.add_apply, _root_.map_add]
    congr 1
    exact variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => by
      simp only [triplet_structure.map, WittVector.map_coeff, variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 (h l) j hj]
theorem ahs_coeff_via_evaluation (y : triplet_structure p ι K) (I : spanning_communicator_condition dep) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    (transpose_2 dep K y Q).coeff I = ev K dep y (D p K I Q) :=
  ev_coeff_shifted_monomial y I Q
theorem ahs_commutes_with_derivation (y : triplet_structure p ι K) (I : spanning_communicator_condition dep) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    transpose_2 dep K y (D p K I Q) = D p K I (transpose_2 dep K y Q) := by
  rw [← ev_of_teichmuller (p := p) (transpose_2 dep K y (D p K I Q)), ← ev_of_teichmuller (p := p) (D p K I (transpose_2 dep K y Q)), artin_hasse_schubert_evaluation,
    ← ev_coeff_shifted_monomial, ← ev_coeff_shifted_monomial, artin_hasse_schubert_evaluation]
  simp only [triplet_structure.map_add_graded_ideal_witt_constructions, triplet_structure.sub_map_map_comp, IsScalarTower.algebraMap_eq K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep),
    algebraMap_eq, add_assoc]
theorem ahs_support_bound [DecidableEq ι] {y : triplet_structure p ι K} {a : spanning_communicator_condition dep} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (ha : a ∈ (transpose_2 dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, iterated_power_tower_bounded_height_finiteness p a l ≤ iterated_power_tower_bounded_height_finiteness p b l) ∧ ∀ l, y l = 0 → iterated_power_tower_bounded_height_finiteness p a l = iterated_power_tower_bounded_height_finiteness p b l := by
  rw [mem_support_iff, ahs_coeff_via_evaluation, ev, aeval_def, eval₂_eq] at ha
  obtain ⟨c, hc, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := derivation_support_bound hc
  refine ⟨b, hb, fun l => by simp [e], fun l hl => ?_⟩
  suffices iterated_power_tower_bounded_height_finiteness p c l = 0 by simp [e, this]
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v boolean_component_weight => ?_
  split_ifs with h
  · exact (kernel_nonzero (by rw [Finset.prod_eq_zero boolean_component_weight (by simp [h, hl, Finsupp.mem_support_iff.1 boolean_component_weight]),
      mul_zero])).elim
  · simp
theorem derivation_single_on_X [DecidableEq ι] (v u : tree_node_tree_pullback_submodule dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈
      supported K {t : tree_node_tree_pullback_submodule dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [d_eq_coeff_of, variable_filtration_witt_coefficient.coeff_single_polynomial_decomposition]
  refine ⟨fun h => ?_, fun h => ?_, add_mem ?_ (variable_filtration_witt_coefficient.p_poly_coeff_supported u _)⟩
  · subst h; rw [if_pos rfl, variable_filtration_witt_coefficient.p_poly_coeff_vanishes (by simp [variable_filtration_witt_coefficient.congr_ae_exp]), add_zero]
  · rw [if_neg (by rintro rfl; simp at h), zero_add,
      variable_filtration_witt_coefficient.p_poly_coeff_vanishes (by
        rintro ⟨h1, h2⟩; rcases h with h | h; exacts [h h1.symm, by omega])]
  · split_ifs
    exacts [one_mem _, zero_mem _]
private theorem derivation_leibniz_single_graded_ideal_witt_constructions [DecidableEq ι] (v : tree_node_tree_pullback_submodule dep) (Q R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [D_mul_eq_sum_antidiagonal, Finsupp.antidiagonal_single, Finset.sum_map,
    show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} from rfl]
  simp [D_zero, add_comm]
theorem derivative_of_single_finsupp_expansion [Finite ι] [DecidableEq ι] (v : tree_node_tree_pullback_submodule dep) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    D p K (Finsupp.single v 1) Q =
      ∑ u : tree_node_tree_pullback_submodule dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [d_eq_coeff_of, MvPolynomial.algebraMap_apply, coeff_C, eq_comm (a := (0 : spanning_communicator_condition dep))]
  | add Q R hQ hR => simp [hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q w h =>
    rw [derivation_leibniz_single_graded_ideal_witt_constructions, h]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm, add_comm]
theorem pderiv_vanishes_when_derivative_vanishes [Finite ι] [DecidableEq ι] {l : ι} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (h : ∀ v : tree_node_tree_pullback_submodule dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : tree_node_tree_pullback_submodule dep)
    (boolean_component_weight : v.1.1 = l) : pderiv v Q = 0 := by
  suffices ∀ k, ∀ v : tree_node_tree_pullback_submodule dep, v.1.1 = l → dep l - v.1.2 = k → pderiv v Q = 0 from
    this _ v boolean_component_weight rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v boolean_component_weight hk
    have key : ∑ u : tree_node_tree_pullback_submodule dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q =
        D p K (Finsupp.single v 1) (X v) * pderiv v Q := by
      refine Finset.sum_eq_single v (fun u _ huv => ?_) (by simp)
      by_cases hb : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(derivation_single_on_X v u).2.1 hb, zero_mul]
      push_neg at hb
      have kernel_nonzero : v.1.2 ≠ u.1.2 := fun e => huv (variable_filtration_witt_coefficient.pair_eq_of_components_eq hb.1 e.symm)
      have hu := u.2
      rw [hb.1, boolean_component_weight] at hu
      rw [ih _ (by omega) u (hb.1.trans boolean_component_weight) rfl, mul_zero]
    have := h v boolean_component_weight
    rwa [derivative_of_single_finsupp_expansion, key, (derivation_single_on_X v v).1 rfl, one_mul] at this
end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

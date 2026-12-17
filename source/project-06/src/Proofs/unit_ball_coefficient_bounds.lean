module
public import Proofs.witt_vector_monomial_eval
import Proofs.witt_hensel_lifting

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices.unit_ball_coefficient_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.graded_valuation_witt_vectors
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem set_membership_monotonicity {x y : ℝ} (h : x ≤ y) {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 x) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 y :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem constant_norm_zero (r : K) : (C r : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 0 :=
  mem_closed_sublevel_iff.2 fun a ha => by
    rw [C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [degree_2]

theorem one_in_filtered_module_at_zero : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 0 := by
  simpa using constant_norm_zero (p := p) (dep := dep) (1 : K)

theorem variable_in_valuation_set (v : tree_node_tree_pullback_submodule dep) : (X v : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (eqn_to_divisor p v) :=
  mem_closed_sublevel_iff.2 fun a ha => by
    have e : (X v : computable_with_exp_bound K dep) = monomial (Finsupp.single v 1) 1 := rfl
    rw [e] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [degree_2, Finsupp.weight_apply]

theorem product_in_weight_sum {κ : Type} (s : Finset κ) (x : κ → computable_with_exp_bound K dep) (e : κ → ℕ) (w : κ → ℝ)
    (h : ∀ i ∈ s, x i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (w i)) :
    ∏ i ∈ s, x i ^ e i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_in_filtered_module_at_zero (p := p) (dep := dep) (K := K)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (h i (Finset.mem_insert_self i s)) (e i))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mv_poly_eval_mem_filtered {ι' : Type} {h_dep : ι' → ℕ} (x : tree_node_tree_pullback_submodule dep → computable_with_exp_bound K h_dep)
    (hx : ∀ v, x v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K 1 (eqn_to_divisor p v)) {β : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 β) :
    aeval x Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K 1 β := by
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h1 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (constant_norm_zero (p := p) (dep := h_dep) (Q.coeff a))
    (product_in_weight_sum a.support x (fun v => a v) (fun v => eqn_to_divisor p v) fun v _ => hx v)
  refine set_membership_monotonicity ?_ h1
  have h2 := mem_closed_sublevel_iff.1 hQ a ha
  simpa [degree_2, Finsupp.weight_apply, Finsupp.sum] using h2

theorem int_mv_poly_eval_bound {σ : Type} (P : MvPolynomial σ ℤ) (x : σ → computable_with_exp_bound K dep) {w : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, x i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 w) : eval₂ (Int.castRingHom _) x P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1
        (P.totalDegree * w) := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : (Int.castRingHom (computable_with_exp_bound K dep) (P.coeff a)) = C ((P.coeff a : ℤ) : K) := by simp
  rw [hc]
  have h1 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (constant_norm_zero (p := p) (dep := dep) ((P.coeff a : ℤ) : K))
    (product_in_weight_sum a.support x (fun i => a i) (fun _ => w) fun i _ => hx i)
  refine set_membership_monotonicity ?_ h1
  rw [zero_add, ← Finset.sum_mul]
  have h2 := le_totalDegree ha
  have h3 : (∑ i ∈ a.support, (a i : ℝ)) ≤ P.totalDegree := by
    exact_mod_cast (show (∑ i ∈ a.support, a i) ≤ P.totalDegree from h2)
  exact mul_le_mul_of_nonneg_right h3 hw

theorem poly_product_coeff_bound {c c' : ℝ} {f g : Polynomial (computable_with_exp_bound K dep)}
    (hf : ∀ k, f.coeff k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (hg : ∀ k, g.coeff k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c') :
    ∀ k, (f * g).coeff k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (c + c') := fun k => by
  rw [Polynomial.coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hf _) (hg _)

theorem poly_finite_product_coeff_bound {κ : Type} (s : Finset κ) (f : κ → Polynomial (computable_with_exp_bound K dep)) {c : ℝ}
    (hf : ∀ i ∈ s, ∀ k, (f i).coeff k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) :
    ∀ k, (∏ i ∈ s, f i).coeff k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    split_ifs
    · exact one_in_filtered_module_at_zero
    · exact Submodule.zero_mem _
  | insert i s hi ih =>
    intro k
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine set_membership_monotonicity (le_of_eq (by push_cast; ring)) (poly_product_coeff_bound (hf i
        (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) k)

theorem matrix_det_coeff_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) (Polynomial (computable_with_exp_bound K dep))) {c : ℝ}
    (hA : ∀ i j k, (A i j).coeff k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) : ∀ k, A.det.coeff k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (m * c)
        := fun k => by
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h := poly_finite_product_coeff_bound Finset.univ (fun i => A (σ i) i) (fun i _ => hA _ _) k
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rwa [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul, Polynomial.coeff_neg]
    exact Submodule.neg_mem _ h

theorem charpoly_coeff_bound_unit_ball_coefficient_bounds_3 {m : ℕ} (M : Matrix (Fin m) (Fin m) (computable_with_exp_bound K dep)) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, M i j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) : ∀ k, M.charpoly.coeff k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (m * c) :=
  matrix_det_coeff_bound M.charmatrix fun i j k => by
    rw [Matrix.charmatrix_apply, Polynomial.coeff_sub, Matrix.diagonal_apply, Polynomial.coeff_C]
    refine Submodule.sub_mem _ ?_ ?_
    · split_ifs
      · rw [Polynomial.coeff_X]
        split_ifs
        · exact set_membership_monotonicity hc one_in_filtered_module_at_zero
        · exact Submodule.zero_mem _
      · rw [Polynomial.coeff_zero]
        exact Submodule.zero_mem _
    · split_ifs
      · exact hM i j
      · exact Submodule.zero_mem _

end Degrees

def zero_index_embedding {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) : tree_node_tree_pullback_submodule fun _ : ι => n := ⟨(i, 0), hn⟩

def reindex_degree {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : tree_node_tree_pullback_submodule fun _ : ι => n) : tree_node_tree_pullback_submodule fun _ : ι' => n :=
  ⟨(f u.1.1, u.1.2), u.2⟩

theorem single_var_weight_formula {p : ℕ} {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) :
    eqn_to_divisor p (zero_index_embedding hn i) = (p : ℝ) / (p : ℝ) ^ n := by
  simp [eqn_to_divisor, zero_index_embedding]

theorem weight_invariant_under_reindex {p : ℕ} {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : tree_node_tree_pullback_submodule fun _ : ι => n) :
    eqn_to_divisor p (reindex_degree f u) = eqn_to_divisor p u := by
  simp [eqn_to_divisor, reindex_degree]

theorem aeval_eigenvector_unit_ball_coefficient_bounds_3 {S : Type} [CommRing S] {d : ℕ} (m : Matrix (Fin d) (Fin d) S) (w : Fin d → S)
    (x : S)
    (h : m.mulVec w = x • w) (f : Polynomial S) : (Polynomial.aeval m f).mulVec w = f.eval x • w :=
        by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Polynomial.eval_C]
  | add f g hf hg => rw [map_add, Matrix.add_mulVec, hf, hg, Polynomial.eval_add, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_smul, ih,
      smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring


section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B)

theorem witt_vector_zero_coeff_eval {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S] (c : γ → WittVector p S)
    (x : ι → WittVector p S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (ring_hom_from_pq c x P).coeff 0 =
      eval₂ (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) P := by
  have h : (WittVector.constantCoeff (p := p) (R := S)).comp (ring_hom_from_pq c x) =
      eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) := by
    rw [ring_hom_from_pq, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y <;> rfl
  exact DFunLike.congr_fun h P

theorem mv_eval_commutes_with_ring_hom {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x : ι
    → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : ring_hom_from_pq (fun g => f (c g)) (fun i => f (x i)) P = f (ring_hom_from_pq c x
        P) := by
  rw [ring_hom_from_pq, ring_hom_from_pq, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext y
    cases y <;> rfl

theorem poly_eval_commutes_with_ring_hom_unit_ball_coefficient_bounds_3 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x :
    ι → S)
    (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    poly_eval_via_split_hom (fun g => f (c g)) (fun i => f (x i)) (f Θ) a = f (poly_eval_via_split_hom c x Θ a) := by
  rw [poly_eval_via_split_hom, poly_eval_via_split_hom, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (mv_eval_commutes_with_ring_hom f c x)

theorem ideal_containment_preserved_under_ring_hom {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c) : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I fun g => f (c g)
        := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

theorem witt_vector_condition_preserved_under_ring_hom {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : is_common_zero_point 𝓜 c T Θ v) :
    is_common_zero_point 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [mv_eval_commutes_with_ring_hom]; exact h1.map f, by rw [poly_eval_commutes_with_ring_hom_unit_ball_coefficient_bounds_3, h2, map_zero],
    fun g => by rw [mv_eval_commutes_with_ring_hom, poly_eval_commutes_with_ring_hom_unit_ball_coefficient_bounds_3, ← map_mul, h3]⟩

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))

def lift_to_power_ring : MvPolynomial (γ ⊕ Fin s) ℤ →+* computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (zero_index_embedding hn
      i))

variable {p n hn c}

theorem lift_eval_equals_aeval {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (T : tree_truncation_data p (Fin s) S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T (lift_to_power_ring p n hn c P) =
      (ring_hom_from_pq (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T P).coeff 0 := by
  rw [witt_vector_zero_coeff_eval]
  have h : (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T).toRingHom.comp (lift_to_power_ring p n hn c) =
      eval₂Hom (Int.castRingHom S) (Sum.elim
        (fun g => (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)).coeff 0) fun i => (T i).coeff 0) :=
            by
    rw [lift_to_power_ring, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y with
      | inl g =>
        simp only [Sum.elim_inl, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      | inr i =>
        simp only [Sum.elim_inr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact ev_coeff_at_X T _
  exact DFunLike.congr_fun h P

theorem witt_polynomial_eval_coeff_zero_identity {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (T : tree_truncation_data p (Fin s) S)
    (Θ : WittVector p S) :
    ((𝓜.W.map (lift_to_power_ring p n hn c)).map (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T).toRingHom).eval
        (Θ.coeff 0) =
      (poly_eval_via_split_hom (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T Θ 𝓜.W).coeff 0 := by
  have h : (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T).toRingHom.comp (lift_to_power_ring p n hn c) =
      (WittVector.constantCoeff (p := p)).comp
        (ring_hom_from_pq (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T) :=
    RingHom.ext fun P => by
      rw [RingHom.comp_apply, RingHom.comp_apply, WittVector.constantCoeff_apply]
      exact lift_eval_equals_aeval T P
  rw [Polynomial.map_map, h, Polynomial.eval_map, poly_eval_via_split_hom, ← WittVector.constantCoeff_apply,
    ← Polynomial.hom_eval₂, WittVector.constantCoeff_apply]

end Points

section Universal
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n)
  (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))

def mapped_witt_polynomial : Polynomial (Localization.Away (lift_to_power_ring p n hn c 𝓜.dl)) :=
  (𝓜.W.map (lift_to_power_ring p n hn c)).map (algebraMap _ _)

theorem monic_polynomial_from_witt_is_monic : (mapped_witt_polynomial 𝓜 hn c).Monic :=
  (𝓜.monic.1.map _).map _

theorem existence_of_witt_root_adjoin_data {I : Ideal (MvPolynomial γ ℤ)} (hM : implicit_function_property 𝓜 I) (hc : ideal_vanishes_at_point_diophantine_approximation_framework_2_2
    I c) :
    ∃ (flow_relation : tree_truncation_data p (Fin s) (AdjoinRoot (mapped_witt_polynomial 𝓜 hn c)))
      (h_witt_vector_3 : WittVector p (AdjoinRoot (mapped_witt_polynomial 𝓜 hn c))) (valuation_one_iff_unit : tree_truncation_data p Φ (AdjoinRoot
                       (mapped_witt_polynomial 𝓜 hn c))),
      is_common_zero_point 𝓜 (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _) (c g)) flow_relation h_witt_vector_3 valuation_one_iff_unit ∧
      (∀ P, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) flow_relation P =
        algebraMap _ _ (algebraMap _ (Localization.Away (lift_to_power_ring p n hn c 𝓜.dl)) P)) ∧
      h_witt_vector_3.coeff 0 = AdjoinRoot.root _ := by
  classical
  rcases subsingleton_or_nontrivial (AdjoinRoot (mapped_witt_polynomial 𝓜 hn c)) with hA | hA
  · have : Subsingleton (WittVector p (AdjoinRoot (mapped_witt_polynomial 𝓜 hn c))) :=
      ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨0, 0, 0, ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _
        _⟩,
      fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  set A := AdjoinRoot (mapped_witt_polynomial 𝓜 hn c)
  set δ := lift_to_power_ring p n hn c 𝓜.dl
  have : CharP A p := charP_of_injective_algebraMap (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) A).injective p
  let ι : (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) →+* A := (algebraMap (Localization.Away δ) A).comp
      (algebraMap _ _)
  let flow_relation : tree_truncation_data p (Fin s) A := fun i => WittVector.mk p fun j => if h : j < n then ι (X ⟨(i, j), h⟩)
      else 0
  have h_mem_filter : ∀ P, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) flow_relation P =
      algebraMap _ A (algebraMap (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) (Localization.Away δ) P) := by
    have h : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) flow_relation = (IsScalarTower.toAlgHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Localization.Away
        δ) A).comp
        (IsScalarTower.toAlgHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) (Localization.Away δ)) := by
      refine MvPolynomial.algHom_ext fun x => ?_
      rw [ev_coeff_at_X]
      simp [flow_relation, ι, x.2]
      rfl
    exact fun P => DFunLike.congr_fun h P
  let cc : WittVector p A →+* A := WittVector.constantCoeff
  let c' : γ → WittVector p A := fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) A) (c g)
  have hc' : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c' := ideal_containment_preserved_under_ring_hom (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) A)) hc
  have hc0 : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I fun g => cc (c' g) := ideal_containment_preserved_under_ring_hom cc hc'
  set D := ring_hom_from_pq c' flow_relation 𝓜.dl with hD
  have h_dual_deriv_2 : IsUnit (cc D) := by
    have h := lift_eval_equals_aeval (hn := hn) (c := c) flow_relation 𝓜.dl
    rw [h_mem_filter] at h
    rw [show cc D = D.coeff 0 from rfl, ← h]
    exact (IsLocalization.Away.algebraMap_isUnit δ).map _
  let θ : WittVector p A := WittVector.teichmuller p (AdjoinRoot.root _)
  have h_siegel_exists : θ.coeff 0 = AdjoinRoot.root _ := WittVector.teichmuller_coeff_zero p _
  have nonneg_product_6 : cc (poly_eval_via_split_hom c' flow_relation θ 𝓜.W) = 0 := by
    have h := witt_polynomial_eval_coeff_zero_identity 𝓜 (hn := hn) (c := c) flow_relation θ
    have homogeneous_form_eval_diophantine_approximation_main_2 : (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) flow_relation).toRingHom =
        (algebraMap (Localization.Away δ) A).comp (algebraMap _ _) := RingHom.ext h_mem_filter
    rw [homogeneous_form_eval_diophantine_approximation_main_2, ← Polynomial.map_map, h_siegel_exists] at h
    rw [show cc (poly_eval_via_split_hom c' flow_relation θ 𝓜.W) = (poly_eval_via_split_hom c' flow_relation θ 𝓜.W).coeff 0 from rfl, ← h,
        Polynomial.eval_map,
      AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root (mapped_witt_polynomial 𝓜 hn c)
  have hW' : IsUnit (cc (poly_eval_via_split_hom c' flow_relation θ (Polynomial.derivative 𝓜.W))) := by
    obtain ⟨u, hu⟩ := h_dual_deriv_2
    have existence_special_eigenvector := hM A (fun g => cc (c' g)) (fun i => cc (flow_relation i)) (cc θ)
      (fun f => poly_eval_via_split_hom (fun g => cc (c' g)) (fun i => cc (flow_relation i)) (cc θ) (𝓜.el f) * ↑u⁻¹) hc0
      (by rw [mv_eval_commutes_with_ring_hom, ← hu]; exact u.isUnit) (by rw [poly_eval_commutes_with_ring_hom_unit_ball_coefficient_bounds_3, nonneg_product_6])
      (fun f => by rw [mv_eval_commutes_with_ring_hom, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one])
    rw [← poly_eval_commutes_with_ring_hom_unit_ball_coefficient_bounds_3]
    exact existence_special_eigenvector.1
  let g : Polynomial (WittVector p A) := 𝓜.W.map (ring_hom_from_pq c' flow_relation)
  obtain ⟨h_witt_vector_3, hensel_iteration_witness, h_hensel_result⟩ := root_existence_lift.root_existence_lift_proposition p A 1 g θ one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      exact nonneg_product_6)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact hW')
  have h_is_unit_4 : IsUnit (D.coeff 0) := h_dual_deriv_2
  obtain ⟨u, hu⟩ := h_dual_deriv_2
  have key : cc (D * WittVector.teichmuller p (↑u⁻¹ : A) - 1) = 0 := by
    rw [map_sub, map_mul, map_one]
    change cc D * (WittVector.teichmuller p (↑u⁻¹ : A)).coeff 0 - 1 = 0
    rw [WittVector.teichmuller_coeff_zero, ← hu, Units.mul_inv, sub_self]
  obtain ⟨y, hy, -⟩ := root_existence_lift.root_existence_lift_proposition p A 1 (Polynomial.C D * Polynomial.X - 1)
    (WittVector.teichmuller p (↑u⁻¹ : A)) one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, WittVector.zero_coeff]
      exact key)
    (by simpa [Polynomial.derivative_mul] using h_is_unit_4)
  have h_d_eq_eval : D * y = 1 := by
    simpa [sub_eq_zero] using hy
  refine ⟨flow_relation, h_witt_vector_3, fun f => y * poly_eval_via_split_hom c' flow_relation h_witt_vector_3 (𝓜.el f),
    ⟨⟨⟨D, y, h_d_eq_eval, by rw [mul_comm]; exact h_d_eq_eval⟩, rfl⟩,
      (by rw [poly_eval_via_split_hom, ← Polynomial.eval_map]; exact hensel_iteration_witness),
      fun f => by rw [← mul_assoc, h_d_eq_eval, one_mul]⟩, h_mem_filter, ?_⟩
  rw [h_hensel_result 0 one_pos, h_siegel_exists]

theorem algebra_norm_nonzero_via_injective_eval (hδ : lift_to_power_ring p n hn c 𝓜.dl ≠ 0)
    (flow_relation : tree_truncation_data p (Fin s) (AdjoinRoot (mapped_witt_polynomial 𝓜 hn c)))
    (h_mem_filter : ∀ P, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) flow_relation P =
      algebraMap _ _ (algebraMap _ (Localization.Away (lift_to_power_ring p n hn c 𝓜.dl)) P))
    (y : AdjoinRoot (mapped_witt_polynomial 𝓜 hn c))
    (hy : ∀ (Ω : Type) [Field Ω] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] (ψ : AdjoinRoot (mapped_witt_polynomial 𝓜 hn c) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p]
        Ω),
      Function.Injective (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) fun i => WittVector.map (ψ : _ →+* Ω) (flow_relation
          i)) →
        ψ y ≠ 0) :
    Algebra.norm (Localization.Away (lift_to_power_ring p n hn c 𝓜.dl)) y ≠ 0 := by
  classical
  have : IsDomain (Localization.Away (lift_to_power_ring p n hn c 𝓜.dl)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
  have pb := AdjoinRoot.powerBasis' (monic_polynomial_from_witt_is_monic 𝓜 hn c)
  have : Module.Free (Localization.Away (lift_to_power_ring p n hn c 𝓜.dl)) (AdjoinRoot (mapped_witt_polynomial 𝓜 hn
      c)) := Module.Free.of_basis pb.basis
  have : Module.Finite (Localization.Away (lift_to_power_ring p n hn c 𝓜.dl)) (AdjoinRoot (mapped_witt_polynomial 𝓜
      hn c)) := Module.Finite.of_basis pb.basis
  let L := Localization (nonZeroDivisors (Localization.Away (lift_to_power_ring p n hn c 𝓜.dl)))
  let cost_structure := Localization (Algebra.algebraMapSubmonoid (AdjoinRoot (mapped_witt_polynomial 𝓜 hn c))
      (nonZeroDivisors (Localization.Away (lift_to_power_ring p n hn c 𝓜.dl))))
  intro hN
  have hL := Algebra.norm_localization (Localization.Away (lift_to_power_ring p n hn c 𝓜.dl))
      (nonZeroDivisors (Localization.Away (lift_to_power_ring p n hn c 𝓜.dl)))
    (Rₘ := L) (Sₘ := cost_structure) y
  rw [hN, map_zero] at hL
  have norm_sq_eq_2 : ¬ IsUnit (algebraMap (AdjoinRoot (mapped_witt_polynomial 𝓜 hn c)) cost_structure y) := fun hu => by
    have := hu.map (Algebra.norm L)
    rw [hL] at this
    exact not_isUnit_zero this
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap (AdjoinRoot (mapped_witt_polynomial
      𝓜 hn c)) cost_structure y})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field m
  let Ω := AlgebraicClosure (cost_structure ⧸ m)
  let ψ : AdjoinRoot (mapped_witt_polynomial 𝓜 hn c) →+* Ω := (algebraMap (cost_structure ⧸ m) Ω).comp
      ((Ideal.Quotient.mk m).comp (algebraMap (AdjoinRoot (mapped_witt_polynomial 𝓜 hn c)) cost_structure))
  have psi_eq_aeval : ψ y = 0 := by
    change algebraMap (cost_structure ⧸ m) Ω (Ideal.Quotient.mk m (algebraMap (AdjoinRoot (mapped_witt_polynomial 𝓜 hn
        c)) cost_structure y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self _)), map_zero]
  let : Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω := (ψ.comp (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (AdjoinRoot (mapped_witt_polynomial 𝓜 hn
      c)))).toAlgebra
  let alg_equiv_ext : AdjoinRoot (mapped_witt_polynomial 𝓜 hn c) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] Ω := { ψ with commutes' := fun r => rfl }
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (flow_relation i)) P =
      ψ (algebraMap _ (AdjoinRoot (mapped_witt_polynomial 𝓜 hn c)) (algebraMap _ (Localization.Away
          (lift_to_power_ring p n hn c 𝓜.dl)) P)) := fun P => by
    rw [← h_mem_filter]
    exact (ev_map_commute alg_equiv_ext flow_relation P).symm
  have hinj : Function.Injective (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) fun i => WittVector.map ψ (flow_relation i))
      := by
    have h1 : Function.Injective (algebraMap (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) (Localization.Away
        (lift_to_power_ring p n hn c 𝓜.dl))) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
    have h2 : Function.Injective (algebraMap (Localization.Away (lift_to_power_ring p n hn c 𝓜.dl)) L) :=
      IsLocalization.injective _ le_rfl
    have h3 : Function.Injective ((algebraMap (cost_structure ⧸ m) Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L cost_structure))) := RingHom.injective _
    have h4 : ∀ r, ψ (algebraMap _ (AdjoinRoot (mapped_witt_polynomial 𝓜 hn c)) r) = ((algebraMap (cost_structure ⧸ m)
        Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L cost_structure))) (algebraMap _ L r) := fun r => by
      simp only [ψ, RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply (Localization.Away (lift_to_power_ring p n hn c 𝓜.dl))
          (AdjoinRoot (mapped_witt_polynomial 𝓜 hn c)) cost_structure,
        ← IsScalarTower.algebraMap_apply (Localization.Away (lift_to_power_ring p n hn c 𝓜.dl)) L cost_structure]
    intro P P' h_closed_ball_prop
    rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2, h4, h4] at h_closed_ball_prop
    exact h1 (h2 (h3 h_closed_ball_prop))
  exact hy Ω alg_equiv_ext hinj psi_eq_aeval

end Universal

end bounded_height_framework.V.four_distinct_indices.unit_ball_coefficient_bounds

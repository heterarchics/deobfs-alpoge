module
public import Proofs.witt_vector_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.four_distinct_indices
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)


variable {p : ℕ} {m : ℕ}

private lemma weight_function_positive_weighted_degree_ideal [Fact p.Prime] {σ : Type} (v : tree_node_tree_pullback_submodule fun _ : σ => m + 1) :
    0 < witt_p_weight p m v.1.2 :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by have h := v.2; dsimp only at h; omega)

private lemma weight_monotone_number_field_approximation_and_witt_vectors {σ S : Type} [CommRing S] {a b : ℕ} {P : computable_with_exp_bound S fun _ : σ => m + 1}
    (h : good_bound_structure_ackermann_iterate_bounds_3 p m a P) (hb : b ≤ a) : good_bound_structure_ackermann_iterate_bounds_3 p m b P :=
  fun d hd => hb.trans (h d hd)

private lemma valuation_additive_number_field_approximation_and_witt_vectors {σ S : Type} [CommRing S] {a : ℕ} {P R : computable_with_exp_bound S fun _ : σ => m + 1}
    (hP : good_bound_structure_ackermann_iterate_bounds_3 p m a P) (hR : good_bound_structure_ackermann_iterate_bounds_3 p m a R) : good_bound_structure_ackermann_iterate_bounds_3 p m a (P + R) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  exacts [hP d h, hR d h]

private lemma weierstrass_congruence_sum {σ S α : Type} [CommRing S] {a : ℕ} (s : Finset α)
    (P : α → computable_with_exp_bound S fun _ : σ => m + 1) (h : ∀ i ∈ s, good_bound_structure_ackermann_iterate_bounds_3 p m a (P i)) :
    good_bound_structure_ackermann_iterate_bounds_3 p m a (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact valuation_additive_number_field_approximation_and_witt_vectors (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma weierstrass_congruence_mul {σ S : Type} [CommRing S] {a b : ℕ} {P R : computable_with_exp_bound S fun _ : σ => m + 1}
    (hP : good_bound_structure_ackermann_iterate_bounds_3 p m a P) (hR : good_bound_structure_ackermann_iterate_bounds_3 p m b R) : good_bound_structure_ackermann_iterate_bounds_3 p m (a + b) (P * R) := by
  classical
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P R hd)
  rw [map_add]
  exact Nat.add_le_add (hP e he) (hR f hf)

private lemma weierstrass_congruence_monomial {σ S : Type} [CommRing S] (d : spanning_communicator_condition fun _ : σ => m + 1) (r : S) :
    good_bound_structure_ackermann_iterate_bounds_3 p m (Finsupp.weight (fun v => witt_p_weight p m v.1.2) d) (monomial d r) := by
  intro e he
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset he)]

private lemma weierstrass_congruence_coeff_vanishes {σ S : Type} [CommRing S] {w : ℕ} {P : computable_with_exp_bound S fun _ : σ => m + 1}
    (h : good_bound_structure_ackermann_iterate_bounds_3 p m (w + 1) P) : index_var p m w P = 0 := by
  ext d
  simp only [index_var, coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · by_contra hc
    have := h d (MvPolynomial.mem_support_iff.2 (fun h' => hc (by simpa using h')))
    omega
  · simp

private lemma zero_constant_coeff_is_weight_one [Fact p.Prime] {σ S : Type} [CommRing S]
    {P : computable_with_exp_bound S fun _ : σ => m + 1} (h : constantCoeff P = 0) : good_bound_structure_ackermann_iterate_bounds_3 p m 1 P := by
  classical
  intro d hd
  have moller_character_formula : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) (by rw [← constantCoeff_eq]; exact h)
  obtain ⟨v, ratio_le_sum_cross⟩ := Finsupp.ne_iff.1 moller_character_formula
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hv' : v ∈ d.support := Finsupp.mem_support_iff.2 ratio_le_sum_cross
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => d i • witt_p_weight p m i.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  simp only [smul_eq_mul]
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero ratio_le_sum_cross (weight_function_positive_weighted_degree_ideal v).ne')

private lemma positive_weight_implies_zero_constant_coeff {σ S : Type} [CommRing S] {P : computable_with_exp_bound S fun _ : σ => m + 1}
    (h : good_bound_structure_ackermann_iterate_bounds_3 p m 1 P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra hc
  have := h 0 (MvPolynomial.mem_support_iff.2 hc)
  simp at this

private lemma witt_poly_rename_preserves {σ τ S : Type} [CommRing S] {a : ℕ}
    (R : (tree_node_tree_pullback_submodule fun _ : σ => m + 1) → tree_node_tree_pullback_submodule fun _ : τ => m + 1) (hR : ∀ v, (R v).1.2 = v.1.2)
    {P : computable_with_exp_bound S fun _ : σ => m + 1} (h : good_bound_structure_ackermann_iterate_bounds_3 p m a P) : good_bound_structure_ackermann_iterate_bounds_3 p m a (rename R P) := by
  classical
  rw [P.as_sum, map_sum]
  refine weierstrass_congruence_sum _ _ fun d hd => ?_
  rw [rename_monomial]
  refine weight_monotone_number_field_approximation_and_witt_vectors (weierstrass_congruence_monomial _ _) ((h d hd).trans (le_of_eq ?_))
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp)
    (by intros; simp [add_mul])]
  simp [hR]

private lemma frobenius_map_X {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) :
    linear_map_preserves_reduction p m J (X v) =
      ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) :=
  aeval_X _ _

private lemma frobenius_map_C {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S) :
    linear_map_preserves_reduction p m J (C a : computable_with_exp_bound S fun _ : ι => m + 1) = C a := by
  unfold linear_map_preserves_reduction
  rw [aeval_C, algebraMap_eq]

private lemma frobenius_map_C_mul_X {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S)
    (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) :
    linear_map_preserves_reduction p m J (C a * X v) =
      ∑ k, C a * (C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1)) := by
  rw [map_mul, frobenius_map_C, frobenius_map_X, Finset.mul_sum]
  rfl

private lemma linear_form_commutes_with_map {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (A : ι → κ → S) (P : computable_with_exp_bound S fun _ : ι => m + 1) :
    (linear_map_preserves_reduction p m A P).map f = linear_map_preserves_reduction p m (fun l k => f (A l k)) (P.map f) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [frobenius_map_C, MvPolynomial.map_C, MvPolynomial.map_C, frobenius_map_C]
  | add P R hP hR => simp only [map_add, hP, hR]
  | mul_X P v hP =>
    simp only [map_mul, hP]
    refine congrArg _ ?_
    refine ((congrArg (map f) (frobenius_map_X A v)).trans ?_).trans
      (congrArg (linear_map_preserves_reduction p m fun l k => f (A l k)) (MvPolynomial.map_X f v)).symm
    rw [frobenius_map_X, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (MvPolynomial.map_X _ _))
    exact (MvPolynomial.map_C _ _).trans (congrArg C (map_pow _ _ _))

private lemma frobenius_map_composition_teichmuller_lift_norm_bounds [Fact p.Prime] {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S]
    [CharP S p] (A : ι → κ → S) (B : κ → μ → S) (P : computable_with_exp_bound S fun _ : ι => m + 1) :
    linear_map_preserves_reduction p m B (linear_map_preserves_reduction p m A P) = linear_map_preserves_reduction p m (fun l a => ∑ k, A l k * B k a) P := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, frobenius_map_X, frobenius_map_X, map_sum]
  refine (Finset.sum_congr rfl fun k _ =>
    frobenius_map_C_mul_X B _ (⟨(k, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1)).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)
  simp only [sum_pow_char_pow, mul_pow, map_sum, map_mul]
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

private def exponent_right_inclusion {σ τ : Type} (v : tree_node_tree_pullback_submodule fun _ : τ => m + 1) : tree_node_tree_pullback_submodule fun _ : σ ⊕ τ => m + 1 :=
  ⟨(Sum.inr v.1.1, v.1.2), v.2⟩

private def sup_map_matrix {ι κ S : Type} [DecidableEq ι] [CommRing S] (J : ι → κ → S) : ι → ι ⊕ κ → S :=
  fun l c => Sum.elim (fun l' => if l' = l then 1 else 0) (J l) c

private lemma witt_decomposition_additive [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (adjoined_subalgebra : wit_jacobian_composition) {x : valuation_ring_structure p ι S} {A B : ι → κ → S}
    {y y' : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : κ => m + 1)} (hy : theta_algebraicity_bound_property p m x A y) (hy' : theta_algebraicity_bound_property p m 0 B y') :
    theta_algebraicity_bound_property p m x (fun l k => A l k + B l k) (y + y') := by
  classical
  have := Fintype.ofFinite ι
  have hs : theta_algebraicity_bound_property p m (Sum.elim x 0) (Sum.elim A B) (Sum.elim y y') := by
    rintro ⟨⟨l | l, j⟩, h⟩
    · have e : linear_map_preserves_reduction p m (Sum.elim A B) (X (⟨(Sum.inl l, j), h⟩ : tree_node_tree_pullback_submodule fun _ : ι ⊕ ι => m + 1)) =
          linear_map_preserves_reduction p m A (X (⟨(l, j), h⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1)) :=
        (frobenius_map_X _ _).trans (frobenius_map_X A ⟨(l, j), h⟩).symm
      change good_bound_structure_ackermann_iterate_bounds_3 _ _ _ (_ - _)
      rw [e]
      exact hy ⟨(l, j), h⟩
    · have e : linear_map_preserves_reduction p m (Sum.elim A B) (X (⟨(Sum.inr l, j), h⟩ : tree_node_tree_pullback_submodule fun _ : ι ⊕ ι => m + 1)) =
          linear_map_preserves_reduction p m B (X (⟨(l, j), h⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1)) :=
        (frobenius_map_X _ _).trans (frobenius_map_X B ⟨(l, j), h⟩).symm
      change good_bound_structure_ackermann_iterate_bounds_3 _ _ _ (_ - _)
      rw [e]
      exact hy' ⟨(l, j), h⟩
  have h := (adjoined_subalgebra p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim A B)).2 (Sum.elim y y') hs ι
    (fun l => X (Sum.inl l) + X (Sum.inr l))
  convert h using 1
  · funext l
    simp
  · funext l k
    simp [Pi.single_apply, Fintype.sum_sum_type, apply_ite (fun z : WittVector p S => z.coeff 0),
      ite_mul]
  · funext l
    simp

private lemma zero_matrix_number_field_approximation_and_witt_vectors [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (adjoined_subalgebra : wit_jacobian_composition) (x : valuation_ring_structure p ι S) :
    theta_algebraicity_bound_property p m x (fun _ _ => (0 : S)) (valuation_ring_structure.map C x : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : κ => m + 1)) := by
  have := Fintype.ofFinite ι
  have h := (adjoined_subalgebra p m S ι κ x fun _ _ => 0).1
  convert h using 1
  funext l
  simp [valuation_ring_structure.map]

private lemma jacobian_unit_injection [Fact p.Prime] {ι κ S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CommRing S] [CharP S p] (adjoined_subalgebra : wit_jacobian_composition) :
    theta_algebraicity_bound_property p m (0 : valuation_ring_structure p ι S)
      (fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c)
      (fun l => teichm_ller_lift p (fun _ : ι ⊕ κ => m + 1) S (Sum.inl l)) := by
  have h := (adjoined_subalgebra p m S ι (ι ⊕ κ) 0
    fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c).1
  convert h using 1
  funext l
  simp [Fintype.sum_sum_type, apply_ite, ite_mul]

private def poly_alg_equiv_inclusion (K : Type) (ι : Type) {κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] :
    (computable_with_exp_bound Ω fun _ : κ => m + 1) →ₐ[K] computable_with_exp_bound Ω fun _ : ι ⊕ κ => m + 1 :=
  (rename (exponent_right_inclusion (σ := ι) (m := m))).restrictScalars K

private lemma jacobian_block_embedding [Fact p.Prime] (K : Type) {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [Field K] [Field Ω] [Algebra K Ω] {x : valuation_ring_structure p ι Ω} {J : ι → κ → Ω}
    {x' : valuation_ring_structure p ι (computable_with_exp_bound Ω fun _ : κ => m + 1)}
    (h : theta_algebraicity_bound_property p m x J x') :
    theta_algebraicity_bound_property p m x (fun l c => Sum.elim (fun _ => 0) (J l) c)
      (valuation_ring_structure.map ((poly_alg_equiv_inclusion (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _) :
        (computable_with_exp_bound Ω fun _ : κ => m + 1) →+* computable_with_exp_bound Ω fun _ : ι ⊕ κ => m + 1) x') := by
  set φ := (poly_alg_equiv_inclusion (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  have hφ : ∀ a : Ω, φ (C a) = C a := fun a => rename_C _ _
  have h_phi_coeff_eq : ∀ w : tree_node_tree_pullback_submodule fun _ : κ => m + 1, φ (X w) = X (exponent_right_inclusion w) := fun w => rename_X _ _
  intro v
  have e1 : WittVector.map (φ : (computable_with_exp_bound Ω fun _ : κ => m + 1) →+* computable_with_exp_bound Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1) - WittVector.map C (x v.1.1) =
      WittVector.map (φ : (computable_with_exp_bound Ω fun _ : κ => m + 1) →+* computable_with_exp_bound Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1 - WittVector.map C (x v.1.1)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hφ _).symm
  have hq : p ^ v.1.2 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have e2 : linear_map_preserves_reduction p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v) =
      φ (linear_map_preserves_reduction p m J (X v)) := by
    refine (frobenius_map_X _ _).trans (Eq.trans ?_ (congrArg φ (frobenius_map_X J v)).symm)
    simp only [Fintype.sum_sum_type, map_sum, Sum.elim_inl, Sum.elim_inr, zero_pow hq, map_zero]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => zero_mul _) rfl).trans
      ((zero_add _).trans ?_)
    exact Finset.sum_congr rfl fun k _ =>
      ((map_mul φ (C _) (X (⟨(k, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1))).trans
        (congrArg₂ (· * ·) (hφ _) (h_phi_coeff_eq _))).symm
  change good_bound_structure_ackermann_iterate_bounds_3 p m _ ((WittVector.map (φ : (computable_with_exp_bound Ω fun _ : κ => m + 1) →+* computable_with_exp_bound Ω fun _ : ι ⊕ κ => m + 1)
    (x' v.1.1) - WittVector.map C (x v.1.1)).coeff v.1.2 -
    linear_map_preserves_reduction p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v))
  rw [e1, e2, WittVector.map_coeff, RingHom.coe_coe, ← map_sub]
  exact witt_poly_rename_preserves (exponent_right_inclusion (σ := ι)) (fun _ => rfl) (h v)

private lemma constant_coeff_evaluate [Fact p.Prime] {K ι κ Ω : Type} [Fintype κ] [Field K] [Field Ω]
    [Algebra K Ω] {x : valuation_ring_structure p ι Ω} {J : ι → κ → Ω} {x' : valuation_ring_structure p ι (computable_with_exp_bound Ω fun _ : κ => m + 1)}
    (h : theta_algebraicity_bound_property p m x J x') (g : local_chart_data_theta_series_lie_algebra K (m + 1) ι) :
    constantCoeff (ev K _ x' g) = ev K _ x g := by
  let φ : (computable_with_exp_bound Ω fun _ : κ => m + 1) →ₐ[K] Ω :=
    { (constantCoeff : (computable_with_exp_bound Ω fun _ : κ => m + 1) →+* Ω) with
      commutes' := fun r => by simp [MvPolynomial.algebraMap_apply] }
  have phi_eq_f : ∀ a : Ω, φ (C a) = a := fun a => constantCoeff_C _ _
  refine (ev_map_commute φ x' g).trans
    (congrArg (fun e : local_chart_data_theta_series_lie_algebra K (m + 1) ι →ₐ[K] Ω => e g) (eval_congr_on_vars fun l => ?_))
  have hz : ∀ v : tree_node_tree_pullback_submodule fun _ : ι => m + 1,
      φ ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2) = 0 := by
    intro v
    have hE := positive_weight_implies_zero_constant_coeff (weight_monotone_number_field_approximation_and_witt_vectors (h v) (by omega))
    rw [map_sub, sub_eq_zero] at hE
    refine hE.trans ?_
    rw [frobenius_map_X, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact (map_mul _ _ _).trans (mul_eq_zero_of_right _ (constantCoeff_X Ω _))
  have e : WittVector.map (φ : _ →+* Ω) (x' l) - x l =
      WittVector.map (φ : _ →+* Ω) (x' l - WittVector.map C (x l)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (phi_eq_f _).symm
  rw [← sub_eq_zero, ← map_sub]
  ext ⟨j, hj⟩
  rw [WittVector.coeff_truncate]
  simp only [valuation_ring_structure.map]
  rw [e, WittVector.map_coeff]
  simpa using hz ⟨(l, j), hj⟩

private lemma ev_rename_commute {K Ω ι τ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (e : ι → τ) (P : local_chart_data_theta_series_lie_algebra K (m + 1) ι) :
    ev K _ (fun l => teichm_ller_lift p (fun _ : τ => m + 1) Ω (e l)) P =
      rename (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => (⟨(e v.1.1, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule fun _ : τ => m + 1))
        (P.map (algebraMap K Ω)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine (AlgHom.commutes _ a).trans ?_
    rw [MvPolynomial.map_C, rename_C, MvPolynomial.algebraMap_apply]
    rfl
  | add P R hP hR =>
    simp only [map_add, hP, hR]
    rfl
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP, ev_X_eq]
    refine congrArg _ ((congrFun (WittVector.coeff_mk _ _) _).trans
      ((dite_eq_left_of_eq_true (eq_true v.2)).trans ?_))
    exact ((congrArg (rename fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 =>
      (⟨(e v.1.1, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule fun _ : τ => m + 1))
      (MvPolynomial.map_X (algebraMap K Ω) v)).trans
      (rename_X _ v)).symm

private lemma ev_map_constant [Fact p.Prime] {K Ω ι σ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : valuation_ring_structure p ι Ω) (g : local_chart_data_theta_series_lie_algebra K (m + 1) ι) :
    ev K _ (valuation_ring_structure.map (C : Ω →+* computable_with_exp_bound Ω fun _ : σ => m + 1) x) g = C (ev K _ x g) :=
  (ev_map_commute (IsScalarTower.toAlgHom K Ω (computable_with_exp_bound Ω fun _ : σ => m + 1)) x g).symm

private lemma shift_coeff_derivative [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : valuation_ring_structure p ι Ω) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (I : spanning_communicator_condition fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  classical
  have hu : ∀ I' : spanning_communicator_condition fun _ : ι => m + 1,
      ev K _ (teichm_ller_lift p (fun _ : ι => m + 1) Ω) (monomial I' (1 : K)) = monomial I' 1 := by
    intro I'
    refine (ev_rename_commute (Ω := Ω) id (monomial I' (1 : K))).trans ?_
    rw [MvPolynomial.map_monomial, map_one]
    exact AlgHom.congr_fun rename_id _
  unfold shift
  rw [eval_difference_jacobian _ _ Q (Finset.Subset.refl _), coeff_sum]
  simp only [ev_map_constant, hu, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [D_eq_coeff, MvPolynomial.notMem_support_iff.1 h, map_zero]

private lemma weight_monomial_evaluation {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (I : spanning_communicator_condition fun _ : ι => m + 1) :
    good_bound_structure_ackermann_iterate_bounds_3 p m (Finsupp.weight (fun v => witt_p_weight p m v.1.2) I)
      (ev K _ (fun l => teichm_ller_lift p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)) (monomial I (1 : K))) := by
  rw [ev_rename_commute, MvPolynomial.map_monomial, map_one]
  exact witt_poly_rename_preserves (p := p) (S := Ω)
    (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule fun _ : ι ⊕ κ => m + 1))
    (fun _ => rfl) (weierstrass_congruence_monomial (p := p) I (1 : Ω))

private lemma jacobian_zero_jacobian_eq [Fact p.Prime] (adjoined_subalgebra : wit_jacobian_composition) (germ_algebra_subalgebra : wit_shift_jacobian_transfer) {K Ω ι κ : Type}
    [Field K] [CharP K p] [Field Ω] [Algebra K Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (x : valuation_ring_structure p ι Ω) (J : ι → κ → Ω) (w : ℕ)
    (hA : good_bound_structure_ackermann_iterate_bounds_3 p m w (shift p m x Q)) (hS : wit_poly_jacobian_solvability p m K x J) :
    linear_map_preserves_reduction p m (sup_map_matrix J) (index_var p m w (shift p m x Q)) =
      linear_map_preserves_reduction p m (sup_map_matrix (0 : ι → κ → Ω)) (index_var p m w (shift p m x Q)) := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨x', h_linear_map, group_action_jet_smoothness⟩ := hS (w + 1)
  let η : valuation_ring_structure p ι (computable_with_exp_bound Ω fun _ : ι ⊕ κ => m + 1) :=
    fun l => teichm_ller_lift p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)
  let φ := (poly_alg_equiv_inclusion (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  let xs : valuation_ring_structure p ι (computable_with_exp_bound Ω fun _ : ι ⊕ κ => m + 1) :=
    valuation_ring_structure.map (φ : (computable_with_exp_bound Ω fun _ : κ => m + 1) →+* computable_with_exp_bound Ω fun _ : ι ⊕ κ => m + 1) x'
  have hη := jacobian_unit_injection (p := p) (m := m) (κ := κ) (S := Ω) (ι := ι) adjoined_subalgebra
  have h1 : theta_algebraicity_bound_property p m x (sup_map_matrix J) (xs + η) := by
    have left_kernel_of_one_minus_eps : sup_map_matrix J = fun l k =>
        Sum.elim (fun _ => 0) (J l) k +
          Sum.elim (fun l' => if l' = l then 1 else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [sup_map_matrix]
    rw [left_kernel_of_one_minus_eps]
    exact witt_decomposition_additive adjoined_subalgebra (jacobian_block_embedding K h_linear_map) hη
  have h0 : theta_algebraicity_bound_property p m x (sup_map_matrix 0) (valuation_ring_structure.map C x + η) := by
    have left_kernel_of_one_minus_eps : sup_map_matrix (0 : ι → κ → Ω) = fun l k =>
        0 + Sum.elim (fun l' => if l' = l then (1 : Ω) else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [sup_map_matrix]
    rw [left_kernel_of_one_minus_eps]
    exact witt_decomposition_additive adjoined_subalgebra (zero_matrix_number_field_approximation_and_witt_vectors (κ := ι ⊕ κ) adjoined_subalgebra x) hη
  rw [← (germ_algebra_subalgebra p m K Ω ι (ι ⊕ κ) Q x (sup_map_matrix J) (xs + η) w hA h1).2,
    ← (germ_algebra_subalgebra p m K Ω ι (ι ⊕ κ) Q x (sup_map_matrix 0) (valuation_ring_structure.map C x + η) w hA h0).2, ← sub_eq_zero]
  have hsub : ∀ a b : computable_with_exp_bound Ω fun _ : ι ⊕ κ => m + 1,
      index_var p m w a - index_var p m w b = index_var p m w (a - b) :=
    fun a b => (map_sub (weightedHomogeneousComponent _ w) a b).symm
  rw [hsub]
  refine weierstrass_congruence_coeff_vanishes ?_
  rw [eval_difference_jacobian xs η Q (Finset.Subset.refl _), eval_difference_jacobian (valuation_ring_structure.map C x) η Q (Finset.Subset.refl _),
    ← Finset.sum_sub_distrib]
  refine weierstrass_congruence_sum _ _ fun I _ => ?_
  rw [← sub_mul]
  have hM := weight_monomial_evaluation (p := p) (m := m) (K := K) (Ω := Ω) (κ := κ) I
  have hxs : ∀ g : local_chart_data_theta_series_lie_algebra K (m + 1) ι, ev K _ xs g = φ (ev K _ x' g) := fun g => (ev_map_commute φ x' g).symm
  rw [hxs, ev_map_constant]
  by_cases hI : Finsupp.weight (fun v => witt_p_weight p m v.1.2) I < w
  · have hc : ev K _ x (D p K I Q) = 0 := by
      rw [← shift_coeff_derivative]
      by_contra kernel_nonzero
      have := hA I (MvPolynomial.mem_support_iff.2 kernel_nonzero)
      omega
    rw [hc, map_zero, sub_zero]
    exact weight_monotone_number_field_approximation_and_witt_vectors (weierstrass_congruence_mul (witt_poly_rename_preserves (exponent_right_inclusion (σ := ι)) (fun _ => rfl) (group_action_jet_smoothness _ hc)) hM)
      (by omega)
  · have h_coeff_eq_13 : good_bound_structure_ackermann_iterate_bounds_3 p m 1 (φ (ev K _ x' (D p K I Q)) - C (ev K _ x (D p K I Q))) := by
      refine zero_constant_coeff_is_weight_one ?_
      rw [map_sub, constantCoeff_C]
      change constantCoeff (rename _ _) - _ = 0
      rw [constantCoeff_rename, constant_coeff_evaluate h_linear_map, sub_self]
    exact weight_monotone_number_field_approximation_and_witt_vectors (weierstrass_congruence_mul h_coeff_eq_13 hM) (by omega)

public theorem main_result_76 : implication_to_shifted_determinant_invariance := by
  intro adjoined_subalgebra germ_algebra_subalgebra p _ m K Ω ι κ μ _ _ _ _ _ _ _ Q x J w hA hS Ω' _ _ ν b
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap Ω Ω').injective p
  have hM := jacobian_zero_jacobian_eq adjoined_subalgebra germ_algebra_subalgebra Q x J w hA hS
  set P := index_var p m w (shift p m x Q)
  have key : ∀ A : ι → ι ⊕ κ → Ω,
      linear_map_preserves_reduction p m (fun l a => ∑ c, algebraMap Ω Ω' (A l c) * Sum.elim ν b c a)
                                     (P.map (algebraMap Ω Ω')) =
        linear_map_preserves_reduction p m (Sum.elim ν b) ((linear_map_preserves_reduction p m A P).map (algebraMap Ω Ω')) := by
    intro A
    rw [linear_form_commutes_with_map, frobenius_map_composition_teichmuller_lift_norm_bounds]
  have e1 : (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) =
      fun l a => ∑ c, algebraMap Ω Ω' (sup_map_matrix J l c) * Sum.elim ν b c a := by
    funext l a
    simp [sup_map_matrix, Fintype.sum_sum_type, apply_ite, ite_mul]
  have e0 : ν = fun l a => ∑ c, algebraMap Ω Ω' (sup_map_matrix (0 : ι → κ → Ω) l c) * Sum.elim ν b c a := by
    funext l a
    simp [sup_map_matrix, Fintype.sum_sum_type, apply_ite, ite_mul]
  calc linear_map_preserves_reduction p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) (P.map (algebraMap Ω Ω'))
      = linear_map_preserves_reduction p m (Sum.elim ν b) ((linear_map_preserves_reduction p m (sup_map_matrix J) P).map (algebraMap Ω Ω')) := by rw [e1, key]
    _ = linear_map_preserves_reduction p m (Sum.elim ν b) ((linear_map_preserves_reduction p m (sup_map_matrix 0) P).map (algebraMap Ω Ω')) := by rw [hM]
    _ = linear_map_preserves_reduction p m ν (P.map (algebraMap Ω Ω')) := by rw [← key, ← e0]

end bounded_height_framework_2.V.four_distinct_indices

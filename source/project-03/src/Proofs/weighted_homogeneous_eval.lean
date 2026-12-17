import Proofs.lattice_quotient_structure
import Proofs.relation_ring_hom_extension
import Proofs.lattice_analytic_topology
import Proofs.vanishing_ideal_lifting
import Proofs.vanishing_morphism_equivariant_bijection
import Proofs.scheme_section_evaluation_3
import Proofs.weighted_homogeneous_vanishing
import Proofs.weighted_poly_scaling
import Proofs.transcendence_basis_aut_lift

namespace vanishing_ideal_cone_geometry

open CategoryTheory AlgebraicGeometry Limits MvPolynomial galois_stabilizer_arithmetic kz_exponential_property
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ}
  {K F : intermediate_field_Q_galois_stabilizer_arithmetic}
section
variable {A R σ M : Type} [CommRing A] [CommRing R] [AddCommMonoid M]

theorem eval_weighted_homogeneous (g : A →+* R) (χ : Multiplicative M →* R) {w : σ → M} {p : MvPolynomial σ A}
    {d : M} (hp : IsWeightedHomogeneous w p d) (v : σ → R) :
    eval₂ g (fun s => χ (.ofAdd (w s)) * v s) p = χ (.ofAdd d) * eval₂ g v p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hp (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum, ofAdd_sum, map_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ofAdd_nsmul, map_pow]
  ring

theorem eval_homogeneous_scaling_vanishing_ideal_cone_geometry_2 (g : A →+* R) {p : MvPolynomial σ A} {d : ℕ} (hp : p.IsHomogeneous d) (c : R)
    (v : σ → R) : eval₂ g (c • v) p = c ^ d * eval₂ g v p := by
  have := eval_weighted_homogeneous g (powersHom R c) hp v
  simp only [Pi.one_apply, powersHom_apply, toAdd_ofAdd, pow_one] at this
  exact this

theorem eval_scaled_vanishes (g : A →+* R) {p : MvPolynomial (Σ _ : Fin 3, σ) A} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, σ => Finsupp.single s.1 1) p d)
    (c : Fin 3 → R) (v : Fin 3 → σ → R) (h : eval₂ g (fun s => v s.1 s.2) p = 0) :
    eval₂ g (fun s => (c s.1 • v s.1) s.2) p = 0 := by
  let χ : Multiplicative (Fin 3 →₀ ℕ) →* R :=
    { toFun := fun a => ∏ j, c j ^ a.toAdd j
      map_one' := by simp
      map_mul' := fun a b => by simp [pow_add, Finset.prod_mul_distrib] }
  have := eval_weighted_homogeneous g χ hp fun s => v s.1 s.2
  rw [h, mul_zero] at this
  rw [← this]
  congr 1
  ext s
  simp [χ, Finsupp.single_apply, pow_ite]

theorem rename_preserves_weighted_homogeneous_vanishing_ideal_cone_geometry {τ N : Type} [AddCommMonoid N] (φ : M →+ N) {w : σ → M} {w' : τ → N}
    {k : σ → τ} (hk : ∀ s, w' (k s) = φ (w s)) {p : MvPolynomial σ A} {d : M}
    (hp : IsWeightedHomogeneous w p d) : IsWeightedHomogeneous w' (rename k p) (φ d) := by
  intro m hm
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero k p m hm
  rw [← hp hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul ..), map_finsuppSum]
  simp only [hk, map_nsmul]

theorem eval_differentiable_vanishing_ideal_cone_geometry {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (g : A →+* ℂ)
    {v : X → σ → ℂ} (h : ∀ s, Differentiable ℂ fun x => v x s) (p : MvPolynomial σ A) :
    Differentiable ℂ fun x => eval₂ g (v x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p s hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (h s)

end

theorem eval_commutes_with_embedding_vanishing_ideal_cone_geometry {σ : Type} (y : σ → algebraic_closure_Q_galois_stabilizer_arithmetic) (p : MvPolynomial σ algebraic_closure_Q_galois_stabilizer_arithmetic) :
    eval₂ e (fun s => e (y s)) p = e (eval y p) := by
  rw [← eval₂_id, eval₂_comp_left, RingHom.comp_id]
  rfl

theorem proportional_after_embedding {σ : Type} {y y' : σ → algebraic_closure_Q_galois_stabilizer_arithmetic} {c : ℂ} (h0 : y' ≠ 0)
    (h : (fun i => e (y i)) = c • fun i => e (y' i)) : ∃ c' : algebraic_closure_Q_galois_stabilizer_arithmetic, y = c' • y' := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  refine ⟨y j / y' j, funext fun i => e.injective ?_⟩
  have a := congrFun h i
  have b := congrFun h j
  have : e (y' j) ≠ 0 := (map_ne_zero e).2 hj
  simp only [Pi.smul_apply, smul_eq_mul] at a b ⊢
  rw [map_mul, map_div₀, a, b, mul_div_cancel_right₀ _ this]

variable (e f) in
def is_proportional_to_embedding (z : E) (y : ι → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop := ∃ c : ℂ, c ≠ 0 ∧ f z = c • fun i => e (y i)

section
variable (h : complex_analytic_structure e Λ f) {z w : E} {y y' : ι → algebraic_closure_Q_galois_stabilizer_arithmetic}
include h
omit [FiniteDimensional ℂ E]

theorem proportional_of_nonzero_scalar {c : ℂ} (k : f z = c • fun i => e (y i)) : is_proportional_to_embedding e f z y :=
  ⟨c, fun c0 => h.ne z (by rw [k, c0, zero_smul]), k⟩

theorem proportional_implies_nonzero (k : is_proportional_to_embedding e f z y) : y ≠ 0 := by
  rintro rfl
  obtain ⟨c, -, k⟩ := k
  exact h.ne z (k.trans (funext fun i => by simp))

theorem quotient_eq_of_proportional (k : is_proportional_to_embedding e f z y) (k' : is_proportional_to_embedding e f w y') {a : algebraic_closure_Q_galois_stabilizer_arithmetic} (ha : y = a • y') :
    (z : E ⧸ Λ) = w := by
  obtain ⟨c, -, k⟩ := k
  obtain ⟨c', c0, k'⟩ := k'
  refine QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj z w).1 ⟨c * e a / c', ?_⟩)
  rw [k, k', ha]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  field_simp

theorem proportional_well_defined_on_quotient (k : is_proportional_to_embedding e f z y) (k' : (w : E ⧸ Λ) = z) : is_proportional_to_embedding e f w y := by
  obtain ⟨c, -, k⟩ := k
  obtain ⟨a, ha⟩ := (h.inj w z).2 (QuotientAddGroup.eq_iff_sub_mem.1 k')
  exact proportional_of_nonzero_scalar h (by rw [ha, k, smul_smul])

omit h [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] in
theorem proportional_vectors_are_scalar_multiples (k : is_proportional_to_embedding e f z y) (k' : is_proportional_to_embedding e f z y') (h0 : y' ≠ 0) : ∃ a : algebraic_closure_Q_galois_stabilizer_arithmetic, y = a • y' := by
  obtain ⟨c, c0, k⟩ := k
  obtain ⟨c', -, k'⟩ := k'
  exact proportional_after_embedding (e := e) (c := c⁻¹ * c') h0 (by rw [mul_smul, ← k', k, inv_smul_smul₀ c0])

theorem relation_preserved_under_ring_automorphism {σ : RingAut ℂ} {φ : E ⧸ Λ →+ E ⧸ Λ} (v : ring_aut_compatibility f σ φ) {g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic}
    (hg : ∀ a, σ (e a) = e (g a)) (k : is_proportional_to_embedding e f z y) (k' : φ z = w) :
    is_proportional_to_embedding e f w fun i => g (y i) := by
  obtain ⟨c, c0, k⟩ := k
  obtain ⟨a, ha⟩ := v z w k'
  have a0 : a ≠ 0 := by
    rintro rfl
    exact h.ne z (funext fun i => σ.injective (by simpa using congrFun ha i))
  refine proportional_of_nonzero_scalar h (c := a⁻¹ * σ c) ?_
  rw [mul_smul, eq_inv_smul_iff₀ a0, ← ha, k]
  ext i
  simp [hg]

end

theorem relation_defines_additive_subgroup (h : complex_analytic_structure e Λ f) :
    ∃ G : AddSubgroup (E ⧸ Λ), ∀ z : E, (z : E ⧸ Λ) ∈ G ↔ ∃ y, is_proportional_to_embedding e f z y := by
  let T : (Fin 2 → E) →L[ℂ] E := .proj 0 - .proj 1
  refine ⟨AddSubgroup.ofSub {a | ∃ y, is_proportional_to_embedding e f a.out y} ⟨0, ?_⟩ fun a ⟨y, hy⟩ b ⟨y', hy'⟩ => ?_,
    fun z => exists_congr fun y => ⟨fun k => proportional_well_defined_on_quotient h k (Quotient.out_eq _).symm,
      fun k => proportional_well_defined_on_quotient h k (Quotient.out_eq _)⟩⟩
  · obtain ⟨c, y, k⟩ := h.alg 0 1 one_ne_zero (by simp)
    exact ⟨y, proportional_well_defined_on_quotient h (proportional_of_nonzero_scalar h k) (Quotient.out_eq _)⟩
  · obtain ⟨c, y'', k⟩ := h.lattice_map_image_in_span h T (fun z hz => sub_mem (hz 0) (hz 1)) (z := ![a.out, b.out])
      (Fin.forall_fin_two.2 ⟨hy.imp fun _ k => ⟨_, k.2⟩, hy'.imp fun _ k => ⟨_, k.2⟩⟩)
    refine ⟨y'', proportional_well_defined_on_quotient h (proportional_of_nonzero_scalar h k) ((Quotient.out_eq _).trans ?_)⟩
    show _ = ((a.out - b.out : E) : E ⧸ Λ)
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', sub_eq_add_neg]

theorem eval2_vanishes_on_relation (h : complex_analytic_structure e Λ f) {p : MvPolynomial ι algebraic_closure_Q_galois_stabilizer_arithmetic}
    (k : ∀ z y, is_proportional_to_embedding e f z y → ∀ c : algebraic_closure_Q_galois_stabilizer_arithmetic, eval (c • y) p = 0) (c : ℂ) (z : E) :
    eval₂ e (c • f z) p = 0 := by
  have d := eval_differentiable_vanishing_ideal_cone_geometry e (v := fun z => c • f z)
    (fun s => (differentiable_pi.1 h.diff s).const_smul c) p
  refine congrFun (d.continuous.ext_on h.crt_extension continuous_const fun z ⟨n, n0, hn⟩ => ?_) z
  obtain ⟨a, y, hy⟩ := h.alg z n n0 hn
  let Q : Polynomial ℂ := eval₂ (Polynomial.C.comp e)
    (fun i => Polynomial.X * Polynomial.C (e (y i))) p
  have hQ : ∀ t, Q.eval t = eval₂ e (t • fun i => e (y i)) p := fun t => by
    rw [← Polynomial.coe_evalRingHom, eval₂_comp_left]
    congr 1 <;> ext <;> simp
    exact mul_comm _ _
  have : Q = 0 := Q.eq_zero_of_infinite_isRoot ((Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℂ))).mono (by
      rintro _ ⟨m, rfl⟩
      have := congrArg e (k z y (proportional_of_nonzero_scalar h hy) m)
      rw [← eval_commutes_with_embedding_vanishing_ideal_cone_geometry, map_zero] at this
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hQ, ← this]
      congr 1
      ext i
      simp))
  show eval₂ e (c • f z) p = 0
  rw [hy, smul_smul, ← hQ, this, Polynomial.eval_zero]

omit [FiniteDimensional ℂ E] in
theorem product_vanishing_implies_factor_vanishing (h : complex_analytic_structure e Λ f) {p q : MvPolynomial ι algebraic_closure_Q_galois_stabilizer_arithmetic}
    (k : ∀ (c : ℂ) z, eval₂ e (c • f z) (p * q) = 0) :
    (∀ (c : ℂ) z, eval₂ e (c • f z) p = 0) ∨ ∀ (c : ℂ) z, eval₂ e (c • f z) q = 0 := by
  by_contra! n
  obtain ⟨⟨c, z, h1⟩, c', z', h2⟩ := n
  have d : ∀ r : MvPolynomial ι algebraic_closure_Q_galois_stabilizer_arithmetic, AnalyticOnNhd ℂ
      (fun t : ℂ => eval₂ e ((c + t * (c' - c)) • f (z + t • (z' - z))) r) Set.univ := fun r =>
    Complex.analyticOnNhd_univ_iff_differentiable.2 (eval_differentiable_vanishing_ideal_cone_geometry e (fun s => by
      have := differentiable_pi.1 h.diff s
      simp only [Pi.smul_apply, smul_eq_mul]
      exact Differentiable.mul (by fun_prop) (this.comp (by fun_prop))) r)
  rcases (d p).eq_zero_or_eq_zero_of_mul_eq_zero (d q) (fun t _ => by
    rw [← eval₂_mul, k]) isPreconnected_univ with a | a
  · exact h1 (by simpa using a 0 trivial)
  · exact h2 (by simpa using a 1 trivial)

section
variable {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {c : affine_cover_data_vanishing_ideal_cone_geometry A.X ι} {x : main_structure_unitary_approximation_setup A → ι → algebraic_closure_Q_galois_stabilizer_arithmetic} {u : E → tree_truncation_data A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] in
theorem polynomial_determined_by_relation (hu : ∀ z, c.solution_point_data (u z).additive_spec_hom_left_component (f z)) {P : tree_truncation_data A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))} {y : ι → ℂ}
    {a : ℂ} {z : E} (k : c.solution_point_data P.additive_spec_hom_left_component y) (r : y = a • f z) : P = u z := by
  have a0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨j, -, n, -⟩ := k
    simp [r] at n
  exact affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.ext c k ((affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.smul c (hu z)).2 ⟨Units.mk0 a a0, r⟩)

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] in
theorem weighted_homogeneous_triple_vanishing (fl : ∀ P Q, ∃ z w, ∀ j : Fin 3, ∃ a : ℂ,
      (fun i => e (x (![P, Q, P + Q] j) i)) = a • f (![z, w, z + w] j))
    {q : MvPolynomial (Σ _ : Fin 3, ι) algebraic_closure_Q_galois_stabilizer_arithmetic} {d : Fin 3 →₀ ℕ}
    (hq : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) q d)
    (k : ∀ z w, eval₂ e (fun s => f (![z, w, z + w] s.1) s.2) q = 0) (P Q : main_structure_unitary_approximation_setup A) :
    eval (fun s => x (![P, Q, P + Q] s.1) s.2) q = 0 := by
  obtain ⟨z, w, ha⟩ := fl P Q
  choose a ha using ha
  refine e.injective ?_
  rw [← eval_commutes_with_embedding_vanishing_ideal_cone_geometry, map_zero, ← eval_scaled_vanishes e hq a (fun j => f (![z, w, z + w] j)) (k z w)]
  congr 1
  ext s
  exact congrFun (ha s.1) s.2

variable (h : complex_analytic_structure e Λ f) (t2 : ∀ P, c.solution_point_data P.additive_spec_hom_left_component (x P))
  (fl : ∀ P Q, ∃ z w, ∀ j : Fin 3, ∃ a : ℂ, (fun i => e (x (![P, Q, P + Q] j) i)) = a • f (![z, w, z + w] j))
  (hu : ∀ z, c.solution_point_data (u z).additive_spec_hom_left_component (f z))
include h t2 fl hu

theorem u_is_additive_vanishing_ideal_cone_geometry (z w : E) : u (z + w) = u z + u w := by
  obtain ⟨y, hy⟩ := c.local_ring_point_factorization_exists (u z + u w).additive_spec_hom_left_component
  obtain ⟨p, d, p1, p2, two_pow_le_ack_three⟩ := h.f_is_additive h (.proj 0 + .proj 1 : (Fin 2 → E) →L[ℂ] E)
    (fun z hz => add_mem (hz 0) (hz 1)) ![z, w]
  let k : (Σ _ : Fin 2, ι) → Σ _ : Fin 3, ι := fun s => ⟨s.1.castSucc, s.2⟩
  have hq : ∀ i j, IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1)
      (rename k (p i) * X ⟨2, j⟩) (d.mapDomain Fin.castSucc + Finsupp.single 2 1) := fun i j => by
    have a1 := rename_preserves_weighted_homogeneous_vanishing_ideal_cone_geometry (Finsupp.mapDomain.addMonoidHom (Fin.castSucc (n := 2)))
      (w' := fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) (k := k)
      (fun s => (Finsupp.mapDomain_single (f := Fin.castSucc) (a := s.1) (b := 1)).symm) (p1 i)
    have a2 := isWeightedHomogeneous_X algebraic_closure_Q_galois_stabilizer_arithmetic
      (fun s : Σ _ : Fin 3, ι => (Finsupp.single s.1 1 : Fin 3 →₀ ℕ)) ⟨2, j⟩
    exact a1.mul a2
  have ev : ∀ (v : Fin 3 → ι → ℂ) (z : Fin 2 → E), (∀ j, v j.castSucc = f (z j)) → ∀ i,
      eval₂ e (fun s => v s.1 s.2) (rename k (p i)) = eval₂ e (fun s => f (z s.1) s.2) (p i) :=
    fun v z boolean_component_weight i => by
      rw [eval₂_rename]
      congr 1
      ext s
      exact congrFun (boolean_component_weight s.1) s.2
  have hq' : ∀ i j, IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1)
      (rename k (p i) * X ⟨2, j⟩ - rename k (p j) * X ⟨2, i⟩)
      (d.mapDomain Fin.castSucc + Finsupp.single 2 1) := fun i j =>
    (mem_weightedHomogeneousSubmodule algebraic_closure_Q_galois_stabilizer_arithmetic _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule algebraic_closure_Q_galois_stabilizer_arithmetic _ _ _).2 (hq i j))
      ((mem_weightedHomogeneousSubmodule algebraic_closure_Q_galois_stabilizer_arithmetic _ _ _).2 (hq j i)))
  have eval2_vanishing_specialized : ∀ (z w : E) (y : ι → ℂ) (a : ℂ), (fun k => eval₂ e (fun s : Σ _ : Fin 2, ι =>
      f (![z, w] s.1) s.2) (p k)) = a • f (z + w) → ∀ i j, eval₂ e (fun s => ![f z, f w, y] s.1 s.2)
        (rename k (p i) * X ⟨2, j⟩ - rename k (p j) * X ⟨2, i⟩) =
          a * f (z + w) i * y j - a * f (z + w) j * y i := fun z w y a ha i j => by
    have := ev ![f z, f w, y] ![z, w] (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [eval₂_sub, eval₂_mul, eval₂_mul, this, this, eval₂_X, eval₂_X, congrFun ha i,
      congrFun ha j]
    rfl
  have coeff_matrix_eigenvector_relation : ∀ j, c.solution_point_data (![u z, u w, u z + u w] j).additive_spec_hom_left_component (![f z, f w, y] j) := fun j => by
    fin_cases j
    exacts [hu z, hu w, hy]
  have r := fun i j => additive_polynomial_identity_general_index c t2 (hq' i j) (weighted_homogeneous_triple_vanishing fl (hq' i j) fun z w => by
    obtain ⟨a, ha⟩ := two_pow_le_ack_three ![z, w]
    have e1 : (fun s : Σ _ : Fin 3, ι => f (![z, w, z + w] s.1) s.2) =
        fun s => ![f z, f w, f (z + w)] s.1 s.2 := by
      ext ⟨j, i⟩
      fin_cases j <;> rfl
    rw [e1, eval2_vanishing_specialized z w _ a ha]
    ring) ℂ e (u z) (u w) coeff_matrix_eigenvector_relation
  obtain ⟨a, ha⟩ := two_pow_le_ack_three ![z, w]
  have a0 : a ≠ 0 := by
    rintro rfl
    exact p2 (ha.trans (zero_smul _ _))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne (z + w))
  refine (polynomial_determined_by_relation hu hy (a := y i / f (z + w) i) (funext fun j => ?_)).symm
  have t := (eval2_vanishing_specialized z w y a ha i j).symm.trans (r i j)
  replace hi : f (z + w) i ≠ 0 := hi
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  exact mul_left_cancel₀ a0 (by linear_combination t)

theorem existence_of_additive_map_u : ∃ u : E →+ tree_truncation_data A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)), surjective_lattice_quotient_structure e A c Λ f u := by
  have add := u_is_additive_vanishing_ideal_cone_geometry h t2 fl hu
  refine ⟨AddMonoidHom.mk' u add, fun P => ?_, AddSubgroup.ext fun z => ?_, hu⟩
  · obtain ⟨y, hy⟩ := c.local_ring_point_factorization_exists P.additive_spec_hom_left_component
    obtain ⟨y', hy'⟩ := c.local_ring_point_factorization_exists (P + P).additive_spec_hom_left_component
    obtain ⟨z, a, r⟩ := h.shift_flow_instance (y := y) (by
      rintro rfl
      obtain ⟨j, -, n, -⟩ := hy
      simp at n) fun p d hp k => by
        have hq := rename_preserves_weighted_homogeneous_vanishing_ideal_cone_geometry (Finsupp.singleAddHom (0 : Fin 3))
          (w' := fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) (k := Sigma.mk 0)
          (fun s => rfl) hp
        have := additive_polynomial_identity_general_index c t2 hq (weighted_homogeneous_triple_vanishing fl hq fun z w => by rw [eval₂_rename]; exact k z) ℂ e P P
          (y := ![y, y, y']) fun j => by
            fin_cases j
            exacts [hy, hy, hy']
        rwa [eval₂_rename] at this
    exact ⟨z, (polynomial_determined_by_relation hu hy r).symm⟩
  · rw [AddMonoidHom.mem_ker, ← map_zero (AddMonoidHom.mk' u add), ← sub_zero z, ← h.inj, sub_zero]
    refine ⟨fun k => ?_, fun ⟨a, r⟩ => polynomial_determined_by_relation hu (hu z) r⟩
    replace k : u z = u 0 := k
    obtain ⟨a, r⟩ := (affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.smul c (hu 0)).1 (k ▸ hu z)
    exact ⟨a, r⟩

end

theorem complex_analytic_structure.existence_with_galois_condition (h : complex_analytic_structure e Λ f) (K : intermediate_field_Q_galois_stabilizer_arithmetic)
    (hK : ∀ σ : RingAut ℂ, (∀ x ∈ K, σ (e x) = e x) → ∃ φ : E ⧸ Λ →+ E ⧸ Λ, ring_aut_compatibility f σ φ) :
    ∃ (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (c : affine_cover_data_vanishing_ideal_cone_geometry A.X ι) (u : E →+ tree_truncation_data A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))),
      surjective_lattice_quotient_structure e A c Λ f u := by
  classical
  obtain ⟨G, hG⟩ := relation_defines_additive_subgroup h
  have rep : ∀ a : G, ((a.1.out : E) : E ⧸ Λ) = a.1 := fun a => Quotient.out_eq _
  choose x hx' using fun a : G => (hG a.1.out).1 ((rep a).symm ▸ a.2)
  have hx : ∀ (a : G) (z : E), (z : E ⧸ Λ) = a.1 → is_proportional_to_embedding e f z (x a) := fun a z k =>
    proportional_well_defined_on_quotient h (hx' a) (k.trans (rep a).symm)
  have x0 : ∀ a, x a ≠ 0 := fun a => proportional_implies_nonzero h (hx' a)
  have up : ∀ z y, is_proportional_to_embedding e f z y → ∃ (a : G) (c : algebraic_closure_Q_galois_stabilizer_arithmetic), a.1 = z ∧ y = c • x a := fun z y k =>
    (proportional_vectors_are_scalar_multiples k (hx ⟨z, (hG z).2 ⟨y, k⟩⟩ z rfl) (x0 _)).elim fun c hc => ⟨_, c, rfl, hc⟩
  choose σ hσ using fun g : stabilizer_of_intermediate_field K => ring_automorphism_lifting.base_ring_aut_lifts e g.1
  choose φ hφ using fun g : stabilizer_of_intermediate_field K => hK (σ g) fun a ha => by rw [hσ, g.2 a ha]
  have key : ∀ (g : stabilizer_of_intermediate_field K) {z w : E} {y}, is_proportional_to_embedding e f z y → φ g z = w →
      is_proportional_to_embedding e f w fun i => g.1 (y i) := fun g _ _ _ => relation_preserved_under_ring_automorphism h (hφ g) (hσ g)
  have F_a_relation : ∀ (g : stabilizer_of_intermediate_field K) (a : G), is_proportional_to_embedding e f (φ g a.1).out fun i => g.1 (x a i) := fun g a =>
    key g (hx' a) (by rw [rep, QuotientAddGroup.out_eq'])
  have mem : ∀ (g : stabilizer_of_intermediate_field K) (a : G), φ g a.1 ∈ G := fun g a =>
    QuotientAddGroup.out_eq' (φ g a.1) ▸ (hG _).2 ⟨_, F_a_relation g a⟩
  let _ : DistribMulAction (stabilizer_of_intermediate_field K) G :=
    { smul := fun g a => ⟨φ g a.1, mem g a⟩
      one_smul := fun a => Subtype.ext ((QuotientAddGroup.out_eq' _).symm.trans
        ((quotient_eq_of_proportional h (F_a_relation 1 a) (hx' a) (one_smul _ _).symm).trans (rep a)))
      mul_smul := fun g g' a => Subtype.ext ((QuotientAddGroup.out_eq' _).symm.trans
        ((quotient_eq_of_proportional h (F_a_relation (g * g') a) (key g (F_a_relation g' a) (w := (φ g (φ g' a.1)).out)
          (by rw [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']))
          (one_smul _ _).symm).trans (QuotientAddGroup.out_eq' _)))
      smul_zero := fun g => Subtype.ext (map_zero (φ g))
      smul_add := fun g a b => Subtype.ext (map_add (φ g) a.1 b.1) }
  have existence_nonzero_denominator : ∀ p : MvPolynomial ι algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ a (c : algebraic_closure_Q_galois_stabilizer_arithmetic), eval (c • x a) p = 0) ↔
      ∀ (c : ℂ) z, eval₂ e (c • f z) p = 0 := fun p => by
    refine ⟨fun k => eval2_vanishes_on_relation h fun z y r c => ?_, fun k a c => e.injective ?_⟩
    · obtain ⟨a, c', -, rfl⟩ := up z y r
      rw [smul_smul, k]
    · obtain ⟨c', c0, r⟩ := hx' a
      rw [← eval_commutes_with_embedding_vanishing_ideal_cone_geometry, map_zero, ← k (e c * c'⁻¹) a.1.out, r, mul_smul, inv_smul_smul₀ c0]
      congr 1
      ext i
      simp
  have divisibility_implies_zero_etale_ring_hom : ∀ {p : MvPolynomial ι algebraic_closure_Q_galois_stabilizer_arithmetic} {d}, p.IsHomogeneous d → (∀ z, eval₂ e (f z) p = 0) →
      ∀ a (c : algebraic_closure_Q_galois_stabilizer_arithmetic), eval (c • x a) p = 0 := fun hp k => (existence_nonzero_denominator _).2 fun c z => by
    rw [eval_homogeneous_scaling_vanishing_ideal_cone_geometry_2 e hp, k, mul_zero]
  have substitution_hom : group_action_frame K x :=
    { nonempty := ⟨0⟩
      ne := x0
      inj := fun a b c k => Subtype.ext ((rep a).symm.trans
        ((quotient_eq_of_proportional h (hx' a) (hx' b) k).trans (rep b)))
      smul := fun g a => proportional_vectors_are_scalar_multiples (F_a_relation g a) (hx' (g • a)) (x0 _)
      closed := fun y residual_vector k => by
        obtain ⟨z, c, hc⟩ := h.shift_flow_instance (y := fun i => e (y i))
          (fun n => residual_vector (funext fun i => e.injective ((congrFun n i).trans (map_zero e).symm)))
          fun p d hp r => by rw [eval_commutes_with_embedding_vanishing_ideal_cone_geometry, k p (divisibility_implies_zero_etale_ring_hom hp r), map_zero]
        have c0 : c ≠ 0 := by
          rintro rfl
          exact residual_vector (funext fun i => e.injective (by simpa using congrFun hc i))
        obtain ⟨a, c', -, r⟩ := up z y (proportional_of_nonzero_scalar h (c := c⁻¹) (by rw [hc, inv_smul_smul₀ c0]))
        exact ⟨a, c', r⟩
      irreducible_of_monic_mod_maximal := fun p q k => (product_vanishing_implies_factor_vanishing h ((existence_nonzero_denominator _).1 k)).imp (existence_nonzero_denominator _).2 (existence_nonzero_denominator _).2 }
  have flip : ∀ (a : G) (z : E), (z : E ⧸ Λ) = a.1 →
      ∃ c : ℂ, c ≠ 0 ∧ (fun i => e (x a i)) = c • f z := fun a z k => by
    obtain ⟨c, c0, r⟩ := hx a z k
    exact ⟨c⁻¹, inv_ne_zero c0, by rw [r, inv_smul_smul₀ c0]⟩
  obtain ⟨A, c, θ, -, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := substitution_hom.equivariant_bijejection_and_evaluation fun a₀ => by
    obtain ⟨p, d, p1, p2, two_pow_le_ack_three⟩ := ((h.f_is_additive h (.proj 0 - .proj 1 : (Fin 2 → E) →L[ℂ] E)
      fun z hz => sub_mem (hz 0) (hz 1)).congr
      (x' := fun (a : G × G) (j : Fin 2) i => e (x (![a.1, a.2] j) i))
      (y' := fun a i => e (x (a.1 - a.2) i)) fun a => ⟨![a.1.1.out, a.2.1.out],
        Fin.forall_fin_two.2 ⟨flip _ _ (rep _), flip _ _ (rep _)⟩,
        (hx (a.1 - a.2) (a.1.1.out - a.2.1.out) (by
          rw [QuotientAddGroup.mk_sub, rep, rep]; rfl)).imp fun _ k => k.2⟩) a₀
    simp only [eval_commutes_with_embedding_vanishing_ideal_cone_geometry] at p2 two_pow_le_ack_three
    exact ⟨p, d, p1, fun n => p2 (funext fun k => (congrArg e (congrFun n k)).trans (map_zero e)),
      fun a => (two_pow_le_ack_three a).elim fun _ r => proportional_after_embedding (x0 _) r⟩
  have unit : ∀ z, ∃ j, IsUnit (f z j) := fun z =>
    (Function.ne_iff.1 (h.ne z)).imp fun _ k => Ne.isUnit k
  choose u hu using fun z => (bound_on_bind_one_pow_lie_lattice_entry_bounds ℂ (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) (f z) (unit z)).2 fun p d hp k => by
    have := (existence_nonzero_denominator (map (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) p)).1 (fun a c => by
      rw [MvPolynomial.eval_map, eval_homogeneous_scaling_vanishing_ideal_cone_geometry_2 _ hp, k, mul_zero]) 1 z
    rwa [one_smul, eval₂_map] at this
  refine ⟨A, c, existence_of_additive_map_u h t2 (fun P Q => ⟨(θ P).1.out, (θ Q).1.out, fun j => ?_⟩) hu⟩
  refine (flip _ _ ?_).imp fun _ k => k.2
  fin_cases j
  · exact rep _
  · exact rep _
  · show (((θ P).1.out + (θ Q).1.out : E) : E ⧸ Λ) = (θ (P + Q)).1
    rw [QuotientAddGroup.mk_add, rep, rep, map_add]
    rfl

end vanishing_ideal_cone_geometry

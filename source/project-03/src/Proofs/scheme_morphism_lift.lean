import Proofs.galois_stabilizer_arithmetic
import Proofs.spec_morphism_factorization

namespace matrix_quadratic_forms

open CategoryTheory AlgebraicGeometry galois_stabilizer_spec galois_stabilizer_arithmetic.approximation_spec_factorization MonObj

variable {O R T : Type} [CommRing O] [CommRing R] [CommRing T] {G : Over (Spec (.of O))} {C : reduction_problem_data G.hom}
  {a : O →+* R} {b : O →+* T} {P Q : spec a ⟶ G} {u v o : C.R →+* R}

variable (C) in
def lifts_to (P : spec a ⟶ G) (u : C.R →+* R) : Prop := P.left = to_subspace_family u ≫ C.ι

theorem lifts_to.lifts_to_comp_algebraMap (h : lifts_to C P u) : u.comp (algebraMap O C.R) = a :=
  spec_map_injective_approximation_spec_factorization (by
    rw [spec_map_of_ring_hom_comp, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P)

theorem lifts_to.unique_2 (h : lifts_to C P u) (h' : lifts_to C P v) : u = v :=
  spec_map_cancel_right C.ι (h.symm.trans h')

theorem lifts_to.eq (h : lifts_to C P u) (h' : lifts_to C Q u) : P = Q :=
  Over.OverMorphism.ext (h.trans h'.symm)

theorem lifts_to.map (h : lifts_to C P u) (ψ : R →+* T) (e : ψ.comp a = b) :
    lifts_to C (spec_over_morphism ψ e ≫ P) (ψ.comp u) := by
  change to_subspace_family ψ ≫ P.left = _
  rw [spec_map_of_ring_hom_comp, Category.assoc]
  exact congrArg _ h

theorem lifts_to.congr (h : lifts_to C P u) (e : P = Q) : lifts_to C Q u := e ▸ h

theorem lifts_to.lift {ψ : R →+* T} {e : ψ.comp a = b} {w : C.R →+* T} (h : lifts_to C (spec_over_morphism ψ e ≫ P) w)
    (surjectivity_alpha : Function.Surjective ψ) (nil : ∀ x, ψ x = 0 → x * x = 0) : ∃ u, lifts_to C P u :=
  Lp_has_measurable_rep C.ι _ (by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap ψ) := by
      rw [range_comap_of_surjective _ _ surjectivity_alpha]
      exact fun x hx => (p.2.mem_or_mem (nil x hx ▸ zero_mem _)).elim id id
    exact ⟨to_subspace_family w q, (congrArg (fun f => f q) h.symm :)⟩)

theorem lift_exists_matrix_quadratic_forms (e : u.comp (algebraMap O C.R) = a) : ∃ P : spec a ⟶ G, lifts_to C P u :=
  ⟨Over.homMk (to_subspace_family u ≫ C.ι) (by
    rw [Category.assoc, C.comp, ← spec_map_of_ring_hom_comp, e]
    rfl), rfl⟩

def subring_diff_from_index_one (J : Ideal R) : Subring (Fin 3 → R) where
  carrier := {x | ∀ i, x i - x 1 ∈ J}
  mul_mem' hx hy i := Ideal.mul_sub_mul_mem J (hx i) (hy i)
  one_mem' i := by simp
  add_mem' hx hy i := by simpa only [Pi.add_apply, add_sub_add_comm] using add_mem (hx i) (hy i)
  zero_mem' i := by simp
  neg_mem' hx i := by simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using neg_mem (hx i)

def ring_hom_from_subring {J : Ideal R} (left_kernel_of_one_minus_eps : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) : subring_diff_from_index_one J →+* R where
  toFun x := x.1 0 - x.1 1 + x.1 2
  map_one' := by simp
  map_mul' x y := by
    simp only [Subring.coe_mul, Pi.mul_apply]
    linear_combination -left_kernel_of_one_minus_eps _ (x.2 0) _ (y.2 2) - left_kernel_of_one_minus_eps _ (x.2 2) _ (y.2 0)
  map_zero' := by simp
  map_add' x y := by
    simp only [Subring.coe_add, Pi.add_apply]
    ring

theorem eisenstein_extension_decomposition {J : Ideal R} (left_kernel_of_one_minus_eps : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) {u v o : T →+* R} (hu : u.comp b = o.comp b)
    (boolean_component_weight : v.comp b = o.comp b) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x, v x - o x ∈ J) :
    ∃ (S : Type) (_ : CommRing S) (π₀ π₁ π₂ σ : S →+* R) (U V : T →+* S), V.comp b = U.comp b ∧
      Function.Surjective π₁ ∧ (∀ x, π₁ x = 0 → x * x = 0) ∧ (∀ x, σ x = π₀ x - π₁ x + π₂ x) ∧
      π₀.comp U = u ∧ π₁.comp U = o ∧ π₂.comp U = o ∧ π₀.comp V = o ∧ π₁.comp V = o ∧ π₂.comp V = v := by
  let π : Fin 3 → subring_diff_from_index_one J →+* R := fun i => (Pi.evalRingHom (fun _ => R) i).comp (subring_diff_from_index_one J).subtype
  refine ⟨subring_diff_from_index_one J, inferInstance, π 0, π 1, π 2, ring_hom_from_subring left_kernel_of_one_minus_eps,
    (RingHom.pi ![u, o, o]).codRestrict _ fun x i => by fin_cases i <;> simp [hu' x],
    (RingHom.pi ![o, o, v]).codRestrict _ fun x i => by fin_cases i <;> simp [hv' x],
    RingHom.ext fun x => Subtype.ext (funext fun i => ?_), fun x => ⟨⟨fun _ => x, fun i => by simp⟩, rfl⟩,
    fun x hx => ?_, fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl,
    RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl⟩
  · fin_cases i
    exacts [(RingHom.congr_fun hu x).symm, rfl, RingHom.congr_fun boolean_component_weight x]
  · have m := fun i => x.2 i
    simp only [show x.1 1 = 0 from hx, sub_zero] at m
    exact Subtype.ext (funext fun i => left_kernel_of_one_minus_eps _ (m i) _ (m i))

variable [GrpObj G]

theorem lifts_to.mul {J : Ideal R} (left_kernel_of_one_minus_eps : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) (ho : lifts_to C (1 : spec a ⟶ G) o)
    (hu : lifts_to C P u) (boolean_component_weight : lifts_to C Q v) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x, v x - o x ∈ J) :
    ∃ w, lifts_to C (P * Q) w ∧ ∀ x, w x = u x - o x + v x := by
  obtain ⟨S, _, π₀, π₁, π₂, σ, U, V, k, surjectivity_alpha, nil, hσ, u₀, u₁, sum_problem_instance_parameters, v₀, v₁, v₂⟩ := eisenstein_extension_decomposition left_kernel_of_one_minus_eps
    (hu.lifts_to_comp_algebraMap.trans ho.lifts_to_comp_algebraMap.symm) (boolean_component_weight.lifts_to_comp_algebraMap.trans ho.lifts_to_comp_algebraMap.symm) hu' hv'
  obtain ⟨P', hP⟩ := lift_exists_matrix_quadratic_forms (u := U) rfl
  obtain ⟨Q', hQ⟩ := lift_exists_matrix_quadratic_forms k
  have e : ∀ (ψ : S →+* R) {P Q : spec a ⟶ G} {u v}, lifts_to C P u → lifts_to C Q v →
      ψ.comp U = u → ψ.comp V = v → ∃ s, spec_over_morphism ψ s ≫ (P' * Q') = P * Q := by
    rintro ψ P Q _ _ hu boolean_component_weight rfl rfl
    exact ⟨hu.lifts_to_comp_algebraMap, by rw [comp_mul, (hP.map ψ _).eq hu, (hQ.map ψ _).eq boolean_component_weight]⟩
  obtain ⟨s₀, e₀⟩ := e π₀ hu ho u₀ v₀
  obtain ⟨s₁, e₁⟩ := e π₁ ho ho u₁ v₁
  obtain ⟨s₂, e₂⟩ := e π₂ ho boolean_component_weight sum_problem_instance_parameters v₂
  simp only [RingHom.ext_iff, RingHom.comp_apply] at u₀ u₁ sum_problem_instance_parameters v₀ v₁ v₂
  obtain ⟨s₃, e₃⟩ := e σ hu boolean_component_weight (RingHom.ext fun x => by simp [*]) (RingHom.ext fun x => by simp [*])
  rw [_root_.mul_one] at e₀ e₁
  rw [_root_.one_mul] at e₂
  obtain ⟨W, hW⟩ := (ho.congr e₁.symm).lift surjectivity_alpha nil
  refine ⟨_, (hW.map _ s₃).congr e₃, fun x => ?_⟩
  rw [hu.unique_2 ((hW.map _ s₀).congr e₀), ho.unique_2 ((hW.map _ s₁).congr e₁), boolean_component_weight.unique_2 ((hW.map _ s₂).congr e₂)]
  exact hσ _

theorem lifts_to.pow {J : Ideal R} (left_kernel_of_one_minus_eps : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) (ho : lifts_to C (1 : spec a ⟶ G) o)
    (hu : lifts_to C P u) (hu' : ∀ x, u x - o x ∈ J) (n : ℕ) :
    ∃ w, lifts_to C (P ^ n) w ∧ ∀ x, w x - o x = n * (u x - o x) := by
  induction n with
  | zero => exact ⟨o, pow_zero P ▸ ho, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    obtain ⟨w', k, k'⟩ := ho.mul left_kernel_of_one_minus_eps hw hu (fun x => hw' x ▸ J.mul_mem_left _ (hu' x)) hu'
    exact ⟨w', pow_succ P n ▸ k, fun x => by rw [k', hw']; push_cast; ring⟩

theorem trivialize_section_local_ring [IsProper G.hom] [IsLocalRing R] {n : ℕ} (hn : IsUnit (n : R)) (hP : P ^ n = 1)
    (red : spec_over_morphism (IsLocalRing.residue R) rfl ≫ P = 1) : P = 1 := by
  obtain ⟨_, -, C, hC⟩ := proper_morphism_finite_affine_cover G.hom
  obtain ⟨j, hj⟩ := hC ((1 : spec a ⟶ G).left (IsLocalRing.closedPoint R))
  obtain ⟨o, ho⟩ : ∃ o, lifts_to (C j) (1 : spec a ⟶ G) o := spec_map_factorization_local_ring _ _ hj
  have ho' := ho.map (IsLocalRing.residue R) rfl
  rw [comp_one, ← red] at ho'
  obtain ⟨u, hu⟩ : ∃ u, lifts_to (C j) P u := spec_map_factorization_local_ring _ _ (by
    rw [← IsLocalRing.comap_closedPoint (IsLocalRing.residue R)]
    exact ⟨_, (congrArg (fun f => f (IsLocalRing.closedPoint _)) ho'.symm :)⟩)
  let I := Ideal.span (Set.range fun l => u ((C j).x l) - o ((C j).x l))
  have mem : ∀ x, u x - o x ∈ I := fun x => by
    induction (C j).gen.ge (Algebra.mem_top (x := x)) using Algebra.adjoin_induction with
    | mem x hx => exact hx.elim fun l e => e ▸ Ideal.subset_span ⟨l, rfl⟩
    | algebraMap r =>
      exact Ideal.Quotient.eq.1 (congrArg _ (RingHom.congr_fun (hu.lifts_to_comp_algebraMap.trans ho.lifts_to_comp_algebraMap.symm) r))
    | add x y _ _ hx hy => simpa only [map_add, add_sub_add_comm] using add_mem hx hy
    | mul x y _ _ hx hy => simpa only [map_mul] using Ideal.mul_sub_mul_mem I hx hy
  let π := Ideal.Quotient.mk (I * I)
  have h₁ := ho.map π rfl
  rw [comp_one] at h₁
  obtain ⟨w, hw, hw'⟩ := h₁.pow (J := I.map π) (fun x hx y hy => by
    simpa [← Ideal.map_mul, π] using Ideal.mul_mem_mul hx hy) (hu.map π rfl)
    (fun x => (map_sub π _ _).symm ▸ Ideal.mem_map_of_mem π (mem x)) n
  rw [← comp_pow, hP, comp_one] at hw
  have bot : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I I
    (Submodule.fg_span (Set.finite_range _)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      have := hw' ((C j).x l)
      rw [hw.unique_2 h₁, sub_self, ← map_natCast π, eq_comm, (hn.map π).mul_right_eq_zero, sub_eq_zero] at this
      exact Ideal.Quotient.eq.1 this)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      exact Ideal.Quotient.eq.1 (RingHom.congr_fun ((hu.map _ rfl).unique_2 ho') _)))
  exact hu.eq ((RingHom.ext fun x => sub_eq_zero.1 ((bot ▸ mem x :) : _ ∈ (⊥ : Ideal R)) : u = o) ▸ ho)

end matrix_quadratic_forms

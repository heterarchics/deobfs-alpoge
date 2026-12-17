import Proofs.prime_pullback_transcendence
import Proofs.ring_hom_quadratic_form
import Proofs.squarefree_pull_divisibility
import Proofs.bounded_height_subring
import Proofs.valuation_subring_transcendence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.W
open MvPolynomial IntermediateField E291425 height_chain_conjectures.approximation_germ_main
open reduction_valuation_roth (ratio_in_field sqrt_eight_lambda_eta witt_ideal)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]

abbrev epsilon_closure (κ : Type) [Field κ] [Algebra κ Ω] (s : Set Ω) : Set Ω := (AlgebraicIndependent.matroid κ Ω).closure s
theorem mem_closure_iff_algebraic {s : Set Ω} {a : Ω} : a ∈ epsilon_closure κ s ↔ IsAlgebraic (adjoin κ s) a := by
  rw [isAlgebraic_adjoin_iff, epsilon_closure, AlgebraicIndependent.matroid_closure_eq]; rfl
theorem limit_height_le_a {s t : Set Ω} (h : s ⊆ epsilon_closure κ t) : epsilon_closure κ s ⊆ epsilon_closure κ t := Matroid.closure_subset_closure_of_subset_closure h
theorem adjoin_subset_integral_closure {s : Set Ω} {a : Ω} (h : a ∈ adjoin κ s) : a ∈ epsilon_closure κ s := mem_closure_iff_algebraic.2 (isAlgebraic_algebraMap (⟨a, h⟩ : adjoin κ s))
theorem subset_alg_indep_closure (s : Set Ω) : s ⊆ epsilon_closure κ s := fun _ h => adjoin_subset_integral_closure (subset_adjoin _ _ h)
theorem alg_indep_closure_empty_iff_algebraic {a : Ω} : a ∈ epsilon_closure κ ∅ ↔ IsAlgebraic κ a := by
  rw [mem_closure_iff_algebraic, adjoin_empty]
  exact ⟨fun h => h.restrictScalars κ, fun h => h.tower_top _⟩
theorem computable_binary_composition_computable_function_closure_5 {a b c d e : Ω} (hc : c ∉ epsilon_closure κ ∅) (hd : d ∉ epsilon_closure κ {c}) (h : {e, d, c} ⊆ epsilon_closure κ {a, b}) : e ∈ epsilon_closure κ {d, c} :=
  by_contra fun n => by
    have := ((Matroid.eRk_mono _ h).trans_eq (Matroid.eRk_closure_eq _ _)).trans ((Matroid.eRk_le_encard _ _).trans
      (Set.encard_insert_le _ _))
    rw [Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, n⟩, Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, hd⟩,
      ← insert_empty_eq c, Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, hc⟩, Matroid.eRk_empty, Set.encard_singleton] at this
    exact absurd this (by decide)
theorem trace_nonzero_char_zero {s : Set Ω} : sqrt_eight_lambda_eta κ s = 1 ↔ ∃ u ∈ adjoin κ s, Transcendental κ u ∧ s ⊆ epsilon_closure κ {u} := by
  have k : ∀ u a : adjoin κ s, IsAlgebraic (Algebra.adjoin κ (Set.range fun _ : Unit => u)) a ↔ a.1 ∈ epsilon_closure κ {u.1} := fun u a => by
    have e := (Algebra.adjoin κ {u}).equivMapOfInjective (adjoin κ s).val Subtype.val_injective
    rw [mem_closure_iff_algebraic, isAlgebraic_adjoin_iff, Set.range_const, show Algebra.adjoin κ {u.1} = (Algebra.adjoin κ {u}).map (adjoin κ s).val by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl]
    exact (isAlgebraic_ringHom_iff_of_comp_eq ((Algebra.adjoin κ {u}).equivMapOfInjective (adjoin κ s).val Subtype.val_injective)
      (adjoin κ s).val Subtype.val_injective (by ext; rfl)).symm
  have t : ∀ u : adjoin κ s, AlgebraicIndependent κ (fun _ : Unit => u) ↔ Transcendental κ u.1 := fun u =>
    algebraicIndependent_unique_type_iff.trans (transcendental_algebraMap_iff (A := Ω) Subtype.val_injective).symm
  constructor
  · intro h
    obtain ⟨ι, v, ratio_le_sum_cross⟩ := exists_isTranscendenceBasis' κ (adjoin κ s)
    obtain ⟨e⟩ := Cardinal.eq.1 ((ratio_le_sum_cross.cardinalMk_eq_trdeg.trans h).trans Cardinal.mk_unit.symm)
    have w := (isTranscendenceBasis_equiv e.symm).2 ratio_le_sum_cross
    exact ⟨_, (v (e.symm ())).2, (t _).1 w.1, fun a ha => (k _ ⟨a, subset_adjoin _ _ ha⟩).1 (w.isAlgebraic.isAlgebraic _)⟩
  · rintro ⟨u, hu, h1, h2⟩
    exact ((((t ⟨u, hu⟩).2 h1).isTranscendenceBasis_iff_isAlgebraic.2
      ⟨fun a => (k _ a).2 (limit_height_le_a h2 (adjoin_subset_integral_closure a.2))⟩).cardinalMk_eq_trdeg).symm.trans Cardinal.mk_unit

theorem conj [IsAlgClosed Ω] {a b : Ω} (h : ∀ p : Polynomial κ, Polynomial.aeval a p = 0 ↔ Polynomial.aeval b p = 0) :
    ∃ σ : Ω ≃ₐ[κ] Ω, σ a = b := by
  have e : ∀ (c : Ω) (P : MvPolynomial Unit κ), aeval (fun _ => c) P = Polynomial.aeval c (aeval (fun _ => Polynomial.X) P) :=
    fun c P => by rw [comp_aeval_apply]; simp
  exact (reduction_valuation_roth.D.equiv_of_same_kernel (y := fun _ : Unit => a) (y' := fun _ => b) (Ideal.ext fun P => by
    simp only [witt_ideal, RingHom.mem_ker, e, h])).imp fun σ h => congrFun h ()
theorem finite_orbit_implies_algebraic_algebraic_independence_closure [IsAlgClosed Ω] [CharZero κ] {a : Ω} (h : (Set.range fun σ : Ω ≃ₐ[κ] Ω => σ a).Finite) : IsAlgebraic κ a :=
  by_contra fun n => Set.infinite_range_of_injective (f := fun c : κ => a + algebraMap κ Ω c)
    (fun _ _ e => (algebraMap κ Ω).injective (add_left_cancel e)) (h.subset (by
      rintro _ ⟨c, rfl⟩
      have m : Transcendental κ (a + algebraMap κ Ω c) := fun e => n (by simpa using e.sub (isAlgebraic_algebraMap c))
      exact conj fun p => ⟨fun e => by simp [_root_.transcendental_iff.1 n p e], fun e => by simp [_root_.transcendental_iff.1 m p e]⟩))
theorem holds_operator_norm_indicator_properties [IsAlgClosed Ω] [CharZero κ] {a : Ω} (h : ∀ σ : Ω ≃ₐ[κ] Ω, σ a = a) : a ∈ (algebraMap κ Ω).range := by
  classical
  have i := (finite_orbit_implies_algebraic_algebraic_independence_closure ((Set.finite_singleton a).subset (by rintro _ ⟨σ, rfl⟩; exact h σ))).isIntegral
  refine minpoly.natDegree_eq_one_iff.1 (le_antisymm ?_ (minpoly.natDegree_pos i))
  rw [← Polynomial.card_rootSet_eq_natDegree (K := Ω) (minpoly.irreducible i).separable (IsAlgClosed.splits _)]
  have k : ∀ b : (minpoly κ a).rootSet Ω, b.1 = a := fun b => by
    have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible i) (Polynomial.aeval_eq_zero_of_mem_rootSet b.2) (minpoly.monic i)
    obtain ⟨σ, hσ⟩ := conj (κ := κ) (a := a) (b := b) fun p => by rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, ← e]
    exact hσ.symm.trans (h σ)
  exact Fintype.card_le_one_iff.2 fun b c => Subtype.ext ((k b).trans (k c).symm)

variable (κ) in
def nonvanishing_on_nonzero_polys (x : Fin 3 → Ω) : Prop := ∀ A : hermitian_complex_structure κ 2, complex_structure_matrix A → aeval x A ≠ 0
variable {x y : Fin 3 → Ω} {f : homogeneous_injective_system κ 2} {q q' A : hermitian_complex_structure Ω 2} {b : ℕ}
theorem nonvanishing_on_nonzero_polys.alg_indep_implies_nonvanishing (h : AlgebraicIndependent κ x) : nonvanishing_on_nonzero_polys κ x := fun _ a => (map_ne_zero_iff _ h).2 a.1
theorem nonvanishing_on_nonzero_polys.map_ne_zero_2 (h : nonvanishing_on_nonzero_polys κ x) (i) : x i ≠ 0 := by simpa using h _ (complex_structure_matrix.is_nonzero_homogeneous_intro (isHomogeneous_X κ i) (X_ne_zero i)).1
theorem nonvanishing_on_nonzero_polys.smul (h : nonvanishing_on_nonzero_polys κ x) {c : Ω} (hc : c ≠ 0) : nonvanishing_on_nonzero_polys κ (c • x) := fun A a => by
  rw [aeval_smul_homogeneous_valuation_ring_hom_properties_8 a.2]; exact mul_ne_zero (pow_ne_zero _ hc) (h A a)
theorem normalized_family_in_closure (h : x 0 ≠ 0) : ratio_in_field x ⊆ epsilon_closure κ {x 1 / x 0, x 2 / x 0} := by
  have m : ∀ i, x i / x 0 ∈ adjoin κ {x 1 / x 0, x 2 / x 0} := fun i => by
    fin_cases i
    · exact (div_self h).symm ▸ one_mem _
    · exact subset_adjoin _ _ (.inl rfl)
    · exact subset_adjoin _ _ (.inr rfl)
  rintro _ ⟨i, j, rfl⟩
  exact adjoin_subset_integral_closure (div_div_div_cancel_right₀ h (x i) (x j) ▸ div_mem (m i) (m j))
theorem nonvanishing_on_nonzero_polys.nonvanishing_not_in_single_chart (h : nonvanishing_on_nonzero_polys κ x) (u : Ω) : ¬ ratio_in_field x ⊆ epsilon_closure κ {u} := fun c => by
  have ind : AlgebraicIndependent κ fun i : Fin 2 => x i.succ / x 0 := algebraicIndependent_iff.2 fun P e => by
    obtain ⟨G, g1, g2⟩ := exists_homogeneous_agreeing_at_unit (rename Fin.succ P) 0 le_rfl
    have g_at_base : G = 0 := by_contra fun n => h.smul (inv_ne_zero (h.map_ne_zero_2 0)) G (complex_structure_matrix.is_nonzero_homogeneous_intro g1 n).1 (by
      rw [g2 _ _ (inv_mul_cancel₀ (h.map_ne_zero_2 0)), aeval_rename, ← e]
      exact congrArg (aeval · P) (funext fun i => (div_eq_inv_mul _ _).symm))
    have := g2 _ (Fin.cons 1 X : Fin 3 → MvPolynomial (Fin 2) κ) rfl
    rwa [g_at_base, map_zero, aeval_rename, show (Fin.cons 1 X : Fin 3 → MvPolynomial (Fin 2) κ) ∘ Fin.succ = X from rfl,
      aeval_X_left_apply, eq_comm] at this
  have := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid κ Ω) ind.to_subtype_range
    (by rintro _ ⟨i, rfl⟩; exact c ⟨_, _, rfl⟩)).trans ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))
  rw [ind.injective.encard_range, Set.encard_singleton] at this
  simp at this
theorem alg_hom_congruence {Ω' σ : Type} [Field Ω'] (j : Ω →+* Ω') {A : MvPolynomial σ Ω} (h : complex_structure_matrix A) :
    complex_structure_matrix (MvPolynomial.map j A) ∧ (MvPolynomial.map j A).totalDegree = A.totalDegree :=
  complex_structure_matrix.is_nonzero_homogeneous_intro (h.2.map j) ((map_ne_zero_iff _ (map_injective j j.injective)).2 h.1)
abbrev map_subst_x (σ : Ω →ₐ[κ] Ω) : hermitian_complex_structure Ω 2 →+* hermitian_complex_structure Ω 2 := MvPolynomial.map (σ : Ω →+* Ω)
theorem mv_map_commutes_with_up (σ : Ω →ₐ[κ] Ω) (f : homogeneous_injective_system κ 2) (r : hermitian_complex_structure Ω 2) : map_subst_x σ (up Ω f r) = up Ω f (map_subst_x σ r) := by
  simp only [up, map_bind₁, MvPolynomial.map_map, AlgHom.comp_algebraMap]
theorem bijective_map_preserves_prime {σ : Ω →ₐ[κ] Ω} (hσ : Function.Bijective σ) (h : Prime q) : Prime (map_subst_x σ q) :=
  (MulEquiv.prime_iff (mapEquiv _ (RingEquiv.ofBijective (σ : Ω →+* Ω) hσ))).2 h
theorem bijective_map_preserves {σ : Ω →ₐ[κ] Ω} (hσ : Function.Bijective σ) (h : divisibility_condition_construction_data f b q) : divisibility_condition_construction_data f b (map_subst_x σ q) :=
  ⟨bijective_map_preserves_prime hσ h.1, (alg_hom_congruence _ h.2.1).1, fun i => (h.2.2 i).elim fun r ⟨a, c, d⟩ =>
    ⟨_, (alg_hom_congruence _ a).1, (alg_hom_congruence _ a).2.trans_le c, mv_map_commutes_with_up σ _ r ▸ _root_.map_dvd (map_subst_x σ) d⟩⟩
theorem linear_map_on_scalar_map (h : Associated q q') (α β) : q'.coeff α / q'.coeff β = q.coeff α / q.coeff β := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨c, hc, e⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  rw [e, mul_comm, coeff_C_mul, coeff_C_mul, mul_div_mul_left _ _ hc.ne_zero]
theorem fixed_coefficients_implies_scalar_multiple (σ : Ω →ₐ[κ] Ω) (h0 : q ≠ 0) (h : ∀ c ∈ eval_tuple q, σ c = c) : ∃ c, c ≠ 0 ∧ map_subst_x σ q = C c * q := by
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 h0
  have n := (_root_.map_ne_zero σ).2 hβ
  refine ⟨σ (q.coeff β) / q.coeff β, div_ne_zero n hβ, MvPolynomial.ext _ _ fun α => ?_⟩
  have := h _ ⟨α, β, rfl⟩
  rw [map_div₀, div_eq_iff n] at this
  rw [coeff_map, coeff_C_mul]
  exact this.trans (by ring)
variable (κ) in
def is_eigenform_under_fixing_subgroup (s : Set Ω) (A : hermitian_complex_structure Ω 2) : Prop := ∀ σ : Ω →ₐ[κ] Ω, (∀ a ∈ s, σ a = a) → ∃ c, c ≠ 0 ∧ map_subst_x σ A = C c * A
theorem eigenform_of_q_under_fixing_set {s : Set Ω} (h0 : q ≠ 0) (h : eval_tuple q ⊆ s) : is_eigenform_under_fixing_subgroup κ s q := fun σ e => fixed_coefficients_implies_scalar_multiple σ h0 fun c hc => e c (h hc)
theorem eval_commutes_with_twisted_form (σ : Ω →ₐ[κ] Ω) (y : Fin 3 → Ω) (q : hermitian_complex_structure Ω 2) : eval (σ ∘ y) (map_subst_x σ q) = σ (eval y q) :=
  (map_eval (σ : Ω →+* Ω) y q).symm

variable [IsAlgClosed κ]
variable (Ω) in
def span_2 {N : ℕ} (f : homogeneous_injective_system κ N) : homogeneous_injective_system Ω N where
  F i := MvPolynomial.map (algebraMap κ Ω) (f.F i)
  d := f.d
  d_pos := f.d_pos
  hom i := (f.hom i).map (algebraMap κ Ω)
  factorial_from_nonvanishing y h := by_contra fun c => f.eval_nonzero c (funext fun i => by rw [homogeneous_injective_system.primrec_fst_of_tuple, aeval_def, ← eval_map, h, Pi.zero_apply])
theorem lift_preserves_evaluation (f : homogeneous_injective_system κ 2) (y : Fin 3 → Ω) : (span_2 Ω f).primrec_fst_of_tuple y = f.primrec_fst_of_tuple y := funext fun i => aeval_map_algebraMap Ω y (f.F i)
theorem lift_preserves_underlying_polynomial (f : homogeneous_injective_system κ 2) : (span_2 Ω f).to_matrix = MvPolynomial.map (algebraMap κ Ω) f.to_matrix := by
  rw [homogeneous_injective_system.to_matrix, homogeneous_injective_system.to_matrix, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map (f := f.F i))
theorem up_eval_identity (f : homogeneous_injective_system κ 2) (y : Fin 3 → Ω) (r : hermitian_complex_structure Ω 2) : eval y (up Ω f r) = eval (f.primrec_fst_of_tuple y) r :=
  ((span_2 Ω f).pull_aeval_commute y r).trans (by rw [lift_preserves_evaluation]; rfl)
theorem up_mul_composition (f g : homogeneous_injective_system κ 2) (r : hermitian_complex_structure Ω 2) : up Ω (f.compose_morphism_pullback_composition g) r = up Ω f (up Ω g r) :=
  (congrArg (bind₁ · r) (funext fun _ => map_bind₁ _ _ _)).trans ((span_2 Ω f).compose_pull (span_2 Ω g) r)
omit [IsAlgClosed κ] in
theorem scale_zero_id (f : homogeneous_injective_system κ 2) (r : hermitian_complex_structure Ω 2) : up Ω (f.pow 0) r = r := by simp [up, homogeneous_injective_system.pow, homogeneous_injective_system.one_2]
theorem nonvanishing_on_nonzero_polys.primrec_fst_of_tuple (h : nonvanishing_on_nonzero_polys κ x) (f : homogeneous_injective_system κ 2) : nonvanishing_on_nonzero_polys κ (f.primrec_fst_of_tuple x) := fun A a => f.pull_aeval_commute x A ▸ h _ (f.pull_preserves_irreducibility_and_degree a).1
theorem nonvanishing_on_nonzero_polys.nonvanishing_reflects_under_eval (h : nonvanishing_on_nonzero_polys κ (f.primrec_fst_of_tuple x)) : nonvanishing_on_nonzero_polys κ x := fun A a e => by
  obtain ⟨U, u, V, d⟩ := f.exists_U_dividing_pull a
  exact h U u (by rw [← f.pull_aeval_commute, d, map_mul, e, zero_mul])
variable [CharZero κ]
theorem nonvanishing_on_nonzero_polys.to_matrix (h : nonvanishing_on_nonzero_polys κ x) (f : homogeneous_injective_system κ 2) : eval x (span_2 Ω f).to_matrix ≠ 0 := by
  rw [lift_preserves_underlying_polynomial, eval_map]
  exact h _ (complex_structure_matrix.is_nonzero_homogeneous_intro f.jacobian_is_homogeneous f.nonzero_charzero).1
variable [IsAlgClosed Ω]
omit [IsAlgClosed κ] in
theorem double_commutator_map (s : Set Ω) (h : complex_structure_matrix q) (hA : complex_structure_matrix A) (c : IsRelPrime q A) (hs : is_eigenform_under_fixing_subgroup κ s q) (hs' : is_eigenform_under_fixing_subgroup κ s A)
    (e : eval y q = 0) (e' : eval y A = 0) : ratio_in_field y ⊆ epsilon_closure κ s := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  rintro _ ⟨i, j, rfl⟩
  by_cases n : y j = 0
  · exact adjoin_subset_integral_closure (by rw [n, div_zero]; exact zero_mem _)
  refine mem_closure_iff_algebraic.2 (finite_orbit_implies_algebraic_algebraic_independence_closure (((common_zero_set_finite h hA c j).image (· i)).subset ?_))
  rintro _ ⟨σ, rfl⟩
  have k : ∀ G : hermitian_complex_structure Ω 2, complex_structure_matrix G → is_eigenform_under_fixing_subgroup κ s G → eval y G = 0 →
      eval ((σ.restrictScalars κ).toAlgHom ∘ ((y j)⁻¹ • y)) G = 0 := fun G g a e => by
    obtain ⟨c, c0, d⟩ := a (σ.restrictScalars κ).toAlgHom fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩
    have := eval_commutes_with_twisted_form (σ.restrictScalars κ).toAlgHom ((y j)⁻¹ • y) G
    rw [d, map_mul, eval_C, show eval ((y j)⁻¹ • y) G = 0 from (aeval_smul_homogeneous_valuation_ring_hom_properties_8 g.2 _ _).trans (mul_eq_zero_of_right _ e),
      map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left c0
  exact ⟨_, ⟨by simp [n], k q h hs e, k A hA hs' e'⟩,
    by simp [div_eq_inv_mul]⟩

theorem existence_of_common_multiple (d2 : 2 ≤ f.d) (b : ℕ) (h : nonvanishing_on_nonzero_polys κ x) : ∃ G : hermitian_complex_structure Ω 2, G ≠ 0 ∧ ∀ q, divisibility_condition_construction_data f b q → eval x q = 0 → q ∣ G := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  obtain ⟨g, hg⟩ : ∃ g, g = f.pow (b * b * b) := ⟨_, rfl⟩
  have fin : {z : Fin 3 → Ω | g.primrec_fst_of_tuple z = g.primrec_fst_of_tuple x}.Finite := by
    choose p p1 p2 using fun i => g.pull_is_integral (X i)
    refine (Set.Finite.pi' fun i => ((p i).map (aeval (g.primrec_fst_of_tuple x)).toRingHom).roots.finite_toSet).subset fun z hz i =>
      (Polynomial.mem_roots ((p1 i).map _).ne_zero).2 ?_
    have := congrArg (aeval z).toRingHom (p2 i)
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← hz, ← this]
    congr 1
    · exact RingHom.ext fun A => (g.pull_aeval_commute z A).symm
    · exact (aeval_X _ _).symm
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 3 → Ω), ∀ z, z ∈ S ↔ ∃ w, g.primrec_fst_of_tuple w = g.primrec_fst_of_tuple x ∧ (w 0)⁻¹ • w = z :=
    ⟨(fin.image _).toFinset, fun z => Set.Finite.mem_toFinset _⟩
  have poly_grade : ∀ w, g.primrec_fst_of_tuple w = g.primrec_fst_of_tuple x → nonvanishing_on_nonzero_polys κ w := fun w e => .nonvanishing_reflects_under_eval (f := g) (e ▸ h.primrec_fst_of_tuple g)
  have key : ∀ q, divisibility_condition_construction_data f b q → eval x q = 0 → ∀ q', divisibility_condition_construction_data f b q' → (∀ z ∈ S, eval z q = 0 → eval z q' = 0) → q ∣ q' := by
    intro q m e q' m' sub
    have dg : ∀ q : hermitian_complex_structure Ω 2, divisibility_condition_construction_data f b q → q.totalDegree ≤ b := fun q m => (m.2.2 0).elim fun r ⟨a, c, d⟩ =>
      (totalDegree_le_of_dvd_of_isDomain (scale_zero_id f r ▸ d) a.1).trans c
    obtain ⟨P', a'⟩ := C.alg_hom_lift_int m.2.1 m.1
    obtain ⟨r, r1, r2, real_inequality_convexity⟩ := m.2.2 (b * b * b)
    obtain ⟨H, h1, h2, h3⟩ := trdeg_quotient_chain_inequality ((span_2 Ω g).primrec_fst_of_tuple P'.y) r r1.1 (((span_2 Ω g).pull_aeval_commute _ _).symm.trans
      ((P'.aeval_pull_iff ((span_2 Ω g).pull_preserves_homogeneity r1.2)).2 (a'.dvd.trans (hg ▸ real_inequality_convexity))))
    obtain ⟨P, a⟩ := C.alg_hom_lift_int (r1.val_aeval_dvd h2) h1
    obtain ⟨o⟩ := C.j1_over_relation (span_2 Ω g) (P' := P') (P := P) (((P'.aeval_pull_iff ((span_2 Ω g).pull_preserves_homogeneity
      (r1.val_aeval_dvd h2).2)).1 (((span_2 Ω g).pull_aeval_commute _ _).trans h3)).trans (_root_.map_dvd _ a.symm.dvd))
    have z0 : ∀ {G G' : hermitian_complex_structure Ω 2} {z}, G ∣ G' → eval z G = 0 → eval z G' = 0 := fun d e =>
      zero_dvd_iff.1 (e ▸ _root_.map_dvd (eval _) d)
    obtain ⟨v, ratio_le_sum_cross⟩ := P'.root_yields_valid_vector (fun c => h.map_ne_zero_2 0 (congrFun c 0)) (z0 a'.symm.dvd e)
    have le := o.trans_degree_le_card (project_x o.φ v) (S.filter fun z => eval z q = 0) fun w hw => by
      obtain ⟨z, hz⟩ := w.kernel_nonempty P'.generating_tuple_nonzero
      obtain ⟨c, hc⟩ := (hw ▸ o.sequence_term hz).unique_2 (o.sequence_term ratio_le_sum_cross)
      obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c g.d_pos
      rw [lift_preserves_evaluation, lift_preserves_evaluation, ← g.lin_map_smul] at hc
      have p := poly_grade _ hc.symm
      have n := inv_ne_zero (p.map_ne_zero_2 0)
      have ce : w.special_inverse_set P'.y (((t • z) 0)⁻¹ • t • z) := by
        obtain ⟨-, c, hc⟩ := hz
        refine ⟨fun e => (p.smul n).map_ne_zero_2 0 (congrFun e 0), (((t • z) 0)⁻¹ * t) • c, fun i => ?_⟩
        convert (hc i).smul (((t • z) 0)⁻¹ * t) using 1
        simp [Algebra.smul_def, mul_sub, mul_assoc]
      refine ⟨_, Finset.mem_filter.2 ⟨(hS _).2 ⟨_, hc.symm, rfl⟩, (ce.valuation_pull_scaled m.2.1.2).1 ((surjective_valuation_structure.valuation_pull_scaled m.2.1.2).2 ?_)⟩, ce,
        (p.smul n).to_matrix g⟩
      rw [(P'.aeval_pull_iff m.2.1.2).2 a'.dvd]
      exact w.zero_all _
    have e1 := o.degree_identity_under_map
    have e2 : P.e ≤ b := (totalDegree_le_of_dvd_of_isDomain (a.dvd.trans h2) r1.1).trans r2
    have phi_preserves_sum_condition : P'.e ≤ b := (totalDegree_le_of_dvd_of_isDomain a'.dvd m.1.ne_zero).trans (dg q m)
    have bounded_rational_projection_from_linear_map : b * b * b < (span_2 Ω g).d := by rw [hg]; exact (Nat.lt_pow_self d2).trans_eq (f.pow_degree _).symm
    have one : ∀ z : S.filter fun z => eval z q = 0, z.1 0 = 1 := fun z => by
      obtain ⟨w, a, c⟩ := (hS _).1 (Finset.mem_filter.1 z.2).1
      exact c ▸ inv_mul_cancel₀ ((poly_grade w a).map_ne_zero_2 0)
    refine a'.symm.dvd.trans (P'.homogeneous_polynomial_divisibility_derivation_conductor_valuation m'.2.1.2 Finset.univ (fun z : S.filter fun z => eval z q = 0 => z.1) ?_
      (fun z c => one_ne_zero ((one z).symm.trans (congrFun c 0))) (fun i j n c e => n (Subtype.ext ?_))
      (fun z _ => z0 a'.symm.dvd (Finset.mem_filter.1 z.2).2) fun z _ => (Finset.mem_filter.1 z.2).elim (sub _))
    · rw [Finset.card_univ, Fintype.card_coe]
      refine (Nat.mul_le_mul (dg q' m') phi_preserves_sum_condition).trans_lt (lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right (a := b) ?_) le)
      exact bounded_rational_projection_from_linear_map.trans_le ((Nat.le_mul_of_pos_right _ P'.polynomial_e_positive).trans (e1.ge.trans (Nat.mul_le_mul_left _ e2)))
    · rw [e, show c = 1 by simpa [one] using (congrFun e 0).symm, one_smul]
  have ch : ∀ Z : Finset (Fin 3 → Ω), ∃ G : hermitian_complex_structure Ω 2, G ≠ 0 ∧ ∀ q, divisibility_condition_construction_data f b q → eval x q = 0 →
      (S.filter fun z => eval z q = 0) = Z → q ∣ G := fun Z => by
    by_cases e : ∃ q', divisibility_condition_construction_data f b q' ∧ (S.filter fun z => eval z q' = 0) = Z
    · obtain ⟨q', m', e⟩ := e
      exact ⟨q', m'.1.ne_zero, fun q m a c => key q m a q' m' fun z hz d =>
        (Finset.mem_filter.1 ((c.trans e.symm).subset (Finset.mem_filter.2 ⟨hz, d⟩))).2⟩
    · exact ⟨1, one_ne_zero, fun q m _ c => absurd ⟨q, m, c⟩ e⟩
  choose G g1 g2 using ch
  exact ⟨∏ Z ∈ S.powerset, G Z, Finset.prod_ne_zero_iff.2 fun Z _ => g1 Z, fun q m a => (g2 _ q m a rfl).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powerset.2 (Finset.filter_subset _ _)))⟩

theorem iterated_aeval_properties_main : iterated_aeval_properties := fun _ _ _ _ _ _ _ _ _ d b _ h => existence_of_common_multiple d b (.alg_indep_implies_nonvanishing h)

end
end height_chain_conjectures.W

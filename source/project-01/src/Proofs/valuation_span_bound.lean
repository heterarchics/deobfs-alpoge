import Proofs.good_valuation_family
import Proofs.fiber_joinedness_transfer
import Proofs.ideal_solution_independence
import Proofs.span_integrality_transcendence
import Proofs.ideal_power_trace_norm
import Proofs.valuation_subring_extension_7
set_option autoImplicit false

namespace transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.N.K
open MvPolynomial IntermediateField Set Function Submodule reduction_valuation_roth Filter
noncomputable section
variable {Ω R σ : Type} [Field Ω] [Field R] [Algebra Ω R]
section
variable [Fintype σ] {x : σ → R} {O : ValuationSubring R}
theorem valuation_div_membership (O : ValuationSubring R) {a b : R} (h : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]
theorem valuation_of_element_le_sup_valuation (i : σ) : O.valuation (x i) ≤ value_group_of_family O x := Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem sup_valuation_le_uniform_bound {c} (h : ∀ i, O.valuation (x i) ≤ c) : value_group_of_family O x ≤ c := Finset.sup_le fun i _ => h i
theorem valuation_span_power_bound_generic_point_valuation (o : Over Ω O) {n : ℕ} {g : R} (h : g ∈ span Ω (range x) ^ n) : O.valuation g ≤ value_group_of_family O x ^ n := by
  have c := fun r => (O.valuation_le_one_iff _).2 (o r)
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => exact (c r).trans_eq (pow_zero _).symm
  | add _ _ _ _ _ u v => exact O.valuation.map_add_le u v
  | mem_mul a m _ _ _ u =>
    rw [map_mul, pow_succ']
    refine mul_le_mul' ?_ u
    induction m using span_induction with
    | mem a m => obtain ⟨i, rfl⟩ := m; exact valuation_of_element_le_sup_valuation i
    | zero => exact (map_zero _).trans_le zero_le'
    | add _ _ _ _ u v => exact O.valuation.map_add_le u v
    | smul r _ _ u => rw [Algebra.smul_def, map_mul]; exact mul_le_of_le_one_of_le (c r) u
theorem _root_.transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.N.prime_ideal_with_homogeneous_conditions.valuation_bound_via_aeval {I : Ideal (MvPolynomial σ Ω)} {κ : ℕ} {ℓ : Fin (κ + 1) → MvPolynomial σ Ω} (h : prime_ideal_with_homogeneous_conditions I ℓ) (n : pairwise_independent_mapped_vectors I ℓ x) (o : Over Ω O) :
    value_group_of_family O x ≤ value_group_of_family O fun a => aeval x (ℓ a) := by
  obtain ⟨a, -, m⟩ := Finset.exists_max_image Finset.univ (fun a => O.valuation (aeval x (ℓ a))) Finset.univ_nonempty
  have z : aeval x (ℓ a) ≠ 0 := fun z => by simpa [z, n.2] using m 0 (Finset.mem_univ _)
  let := ((algebraMap Ω R).codRestrict O o).toAlgebra
  have : IsScalarTower Ω O R := .of_algebraMap_eq fun _ => rfl
  refine sup_valuation_le_uniform_bound fun j => le_trans ((valuation_div_membership O z).2 ?_) (valuation_of_element_le_sup_valuation (x := fun a => aeval x (ℓ a)) a)
  obtain ⟨c, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.int O (h.smul n.1 (aeval x (ℓ a))⁻¹) (fun b =>
    ⟨⟨_, (valuation_div_membership O z).1 (m b (Finset.mem_univ b))⟩, by rw [h.linear_map_preserves_reduction]; exact div_eq_inv_mul _ _⟩) j)
  rw [div_eq_inv_mul]
  exact (congrArg (· ∈ O) e).mp c.2
end
theorem adjoin_element_is_algebraic_generic_point_valuation (w : σ → R) (i : σ) : IsAlgebraic (Algebra.adjoin Ω (range w)) (w i) :=
  isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin Ω (range w))
theorem uncurry_fin_one_range_eq {α β : Type} (w : α → β) : range (uncurry fun _ : Fin 1 => w) = range w :=
  Set.ext fun _ => ⟨fun ⟨p, e⟩ => ⟨p.2, e⟩, fun ⟨p, e⟩ => ⟨(0, p), e⟩⟩
class good_ring (K : Type) [Field K] : Prop extends CharZero K where
  fg : (⊤ : IntermediateField ℚ K).FG
def weight_extension_under_galois : Prop := ∀ (E L σ : Type) [Field E] [good_ring E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype σ] [DecidableEq σ] (ψ : E →+* L)
  (Z : σ → E) D₀ n D (y : Fin (n + 1) → L), dual_basis_structure_galois_valuation_descent (k := ℚ) Z D₀ → dual_transcendence_basis_transcendence_bounded_freeness ℚ D y → (∀ i, y i ∈ ψ.fieldRange) → ∃ j : E, j ≠ 0 ∧
    ∀ O u, transcendental_valuation_approximation_2 ℚ O u → normalized_jacobian_ratio D u ≠ 0 ∧ ∃ u' i D', dual_basis_structure_galois_valuation_descent (k := ℚ) u' D' ∧ dual_basis_structure_galois_valuation_descent.derivation_structure_standard_etale_charts (O.comap ψ) u' i ∧
      O.valuation (ψ j) ≤ O.valuation (ψ (to_matrix D' Z * u' i) * normalized_jacobian_ratio D u)
theorem eval_sum_elim_poly : weight_extension_under_galois := by
  intro E L σ _ m_theorem _ _ _ _ _ ψ Z D₀ n D y morphism_evaluation_at_points cr hy
  let _ := ψ.toAlgebra
  have := morphism_evaluation_at_points.fin
  have join_span_pair_torus_invariant : IsTranscendenceBasis ℚ Z := morphism_evaluation_at_points.ind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  obtain ⟨al, e, j, ring_int_embedding, hj⟩ := derivation_dual_basis_valuation.existence_specialized_embedding join_span_pair_torus_invariant morphism_evaluation_at_points.dual cr.tb cr.dual hy
  refine ⟨j, ring_int_embedding, fun O u ⟨hk, u0, ht, hw⟩ => ?_⟩
  have unit_type_decidable := derivation_dual_basis_valuation.valuation_preserving_shift_gives_basis cr.tb u0 ht hw
  obtain ⟨u', h_transcendence_basis_4, h1, h2, pr⟩ := derivation_dual_basis_valuation.matrix_selector join_span_pair_torus_invariant e hk u0 ht hw
  obtain ⟨D', hD'⟩ := (transcendence_basis_property_foundations_2 E σ u' m_theorem.fg h_transcendence_basis_4).1
  refine ⟨derivation_dual_basis_valuation.nonzero_det_implies_nonzero_entries unit_type_decidable cr.dual, u', e 0, D', hD', ⟨fun c => ?_, h1, h2⟩, (congrArg O.valuation hj).trans_le
    (derivation_dual_basis_valuation.last_active_index unit_type_decidable hk u0 ht hw (fun N K h c hc => ?_) e h_transcendence_basis_4 hD'.dual pr)⟩
  · have := hk c
    rw [ValuationSubring.mem_comap]
    simpa using this
  · exact Val.quotient_property (D := D) (fun m => by simpa using hk (m : ℚ)⁻¹) (K := K) (fun a => h a a.2) hc

theorem m_theorem [good_ring Ω] [Finite σ] {w : σ → R} (t : adjoin Ω (range w) = ⊤) : good_ring R :=
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap Ω R).injective
  { fg := by
      have := fg_top_iff.1 (good_ring.fg (K := Ω))
      have := fg_top_iff.1 (t ▸ IntermediateField.fg_adjoin_of_finite (F := Ω) (finite_range w))
      exact fg_top_iff.2 (.comp ℚ Ω R) }
variable [good_ring Ω] (Φ : S.smooth_nonvanishing_theta_structure ℚ Ω)
structure generic_point_structure (ℓ : Fin (Φ.κ + 1) → tangent_space_structure Φ.M Ω) (x : Fin (Φ.M + 1) → R) : Prop where
  natural_transform_pullback_morphism : prime_ideal_with_homogeneous_conditions Φ.I ℓ
  rat : ∀ a, ∃ c : Fin (Φ.M + 1) → ℚ, ℓ a = ∑ i, C (c i : Ω) * X i
  alg_closed_val_extension_root : pairwise_independent_mapped_vectors Φ.I ℓ x
  ind : AlgebraicIndependent Ω (tail_2 ℓ x)
  top : adjoin Ω (range x) = ⊤
  ker : ∀ (P : tangent_space_structure Φ.M Ω) d, P.IsHomogeneous d → aeval x P = 0 → P ∈ Φ.I
theorem generic_point_exists : ∃ (R : Type) (_ : Field R) (_ : Algebra Ω R) (ℓ : _) (x : _ → R), generic_point_structure Φ ℓ x := by
  have : Φ.I.IsPrime := by
    have := Φ.holds_commutation_under_algebra_map Ω
    rwa [show MvPolynomial.map (algebraMap Ω Ω) = RingHom.id _ from RingHom.ext fun P => MvPolynomial.map_id P, Ideal.map_id] at this
  obtain ⟨K, _, _, ξ, k, t, d⟩ := span_set Φ.I
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Ω K).injective
  rw [Φ.dim] at d
  obtain ⟨c, -, i⟩ := transdegree_power_decomposition (k := ℚ) (K := Ω) ξ (Φ.κ + 1) (by rw [sqrt_eight_lambda_eta, t, topEquiv.trdeg_eq, d]) 1 one_ne_zero
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (Φ.κ + 1) → tangent_space_structure Φ.M Ω, ∀ a, ℓ a = ∑ i, C (c (a, i) : Ω) * X i := ⟨_, fun _ => rfl⟩
  rw [show (fun a => ∑ i, c (a, i) • ξ i) = fun a => aeval ξ (ℓ a) from _root_.funext fun a => by simp [hℓ, Rat.smul_def]] at i
  have h : prime_ideal_with_homogeneous_conditions Φ.I ℓ := ⟨Φ.hom, Φ.holds_commutation_under_algebra_map, fun a => hℓ a ▸ IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun j =>
    (integral_over_adjoin_implies_monic_poly (i j)).imp fun p q => ⟨q.1, (k _).1 ((Polynomial.hom_eval₂ p _ (aeval (R := Ω) ξ).toRingHom _).trans (by
      rw [← q.2, show (aeval (R := Ω) ξ).toRingHom.comp (aeval ℓ).toRingHom = (aeval fun a => aeval ξ (ℓ a)).toRingHom from
        ringHom_ext (fun c => by simp) fun i => by simp]
      exact congrArg (p.eval₂ _) (aeval_X ξ j)))⟩⟩
  have := algebraic_extension_from_algebraic_generators _ t fun j => (i j).isAlgebraic
  have z : aeval ξ (ℓ 0) ≠ 0 := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω (fun a => aeval ξ (ℓ a))
    (by simp [d])).1.linearIndependent.ne_zero 0
  have n : pairwise_independent_mapped_vectors Φ.I ℓ ((aeval ξ (ℓ 0))⁻¹ • ξ) := ⟨h.smul (fun P p => (k P).2 p) _, by rw [h.linear_map_preserves_reduction, inv_mul_cancel₀ z]⟩
  have e := smul_inv_smul₀ z ξ
  generalize (aeval ξ (ℓ 0))⁻¹ • ξ = ζ at n e
  generalize aeval ξ (ℓ 0) = u at e
  subst e
  obtain ⟨v, v0, v1⟩ : ∃ v : Fin (Φ.κ + 1) → K, v 0 = u ∧ v ∘ Fin.succ = tail_2 ℓ ζ :=
    ⟨Fin.cons u (tail_2 ℓ ζ), Fin.cons_zero _ _, _root_.funext (Fin.cons_succ _ _)⟩
  have := algebraic_extension_from_algebraic_generators (Algebra.adjoin Ω (range v)) t fun j => by
    rw [Pi.smul_apply, smul_eq_mul, ← v0]
    exact (adjoin_element_is_algebraic_generic_point_valuation v 0).mul (h.pair_snd_has_int_bound (Algebra.adjoin Ω (range v)) n
      (fun k => ⟨⟨_, Algebra.subset_adjoin (mem_range_self k.succ)⟩, congrFun v1 k⟩) j).isAlgebraic
  have a := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω v (by simp [d])).1.comp _ (Fin.succ_injective _)
  rw [v1] at a
  obtain ⟨x, hx, s⟩ := adjoin_factorization Ω ζ
  generalize adjoin Ω (range ζ) = E at x hx s
  subst hx
  exact ⟨E, _, _, ℓ, x, h, fun a => ⟨_, hℓ a⟩, (satisfies_system_comp_injective E.val.injective).1 n, .of_comp E.val (by rwa [← coordinate_map_comp]), s,
    fun P d p q => (k P).1 (by rw [eval_homogeneous_scaling_integral_nullstellensatz p, eval_analytic_at, q, map_zero, mul_zero])⟩
variable {Φ} {ℓ : Fin (Φ.κ + 1) → tangent_space_structure Φ.M Ω} {x : Fin (Φ.M + 1) → R}
theorem frobenius_preserves_membership (z : isometry_structure Φ.I x) : isometry_structure Φ.I (primrec_fst_of_tuple Φ.F x) := fun P p => (aeval_bind₁ x Φ.F P).symm.trans (z _ (Φ.maps P p))
theorem frobenius_in_span_power (x : Fin (Φ.M + 1) → R) (j) : primrec_fst_of_tuple Φ.F x j ∈ span Ω (range x) ^ Φ.δ := mem_span_iff_homogeneous_poly.2 ⟨_, Φ.map_field_element j, rfl⟩
variable (g : generic_point_structure Φ ℓ x)
include g
theorem generic_point_structure.one_2 : 1 ≤ span Ω (range x) := one_le.2 (g.alg_closed_val_extension_root.2 ▸ pow_one (span Ω (range x)) ▸ mem_span_iff_homogeneous_poly.2 ⟨_, g.natural_transform_pullback_morphism.one 0, rfl⟩)
theorem generic_point_structure.transcendence_basis_from_generic : IsTranscendenceBasis Ω (tail_2 ℓ x) := g.ind.isTranscendenceBasis_iff_isAlgebraic.2 (algebraic_extension_from_algebraic_generators _ g.top fun j =>
  (g.natural_transform_pullback_morphism.pair_snd_has_int_bound _ g.alg_closed_val_extension_root (fun k => ⟨⟨_, Algebra.subset_adjoin ⟨k, rfl⟩⟩, rfl⟩) j).isAlgebraic)
theorem generic_point_structure.hom {L : Type} [Field L] [Algebra Ω L] {w : _ → L} (n : pairwise_independent_mapped_vectors Φ.I ℓ w) (i : AlgebraicIndependent Ω (tail_2 ℓ w)) :
    ∃ ψ : R →ₐ[Ω] L, ψ ∘ x = w :=
  (isomorphism_from_kernel_equality g.top fun _ => ⟨g.natural_transform_pullback_morphism.fraction_field_existence g.alg_closed_val_extension_root g.ind n, g.natural_transform_pullback_morphism.fraction_field_existence n i g.alg_closed_val_extension_root⟩).imp fun _ => _root_.funext
theorem generic_point_structure.algebraic_elements_are_base (c : R) : IsAlgebraic Ω c → c ∈ (⊥ : IntermediateField Ω R) := g.natural_transform_pullback_morphism.algebraic_elements_are_base (z := fun _ : Fin 1 => x)
  ⟨fun _ => g.alg_closed_val_extension_root, g.ind.comp Prod.snd Prod.snd_injective⟩ (by rw [uncurry_fin_one_range_eq, g.top])
theorem generic_point_structure.frobenius_endomorphism_exists : ∃ (φ : R →ₐ[Ω] R) (c : R), c ≠ 0 ∧ (fun i => c * φ (x i)) = primrec_fst_of_tuple Φ.F x := by
  have v : ∀ O, Over Ω O → ∀ u ∈ span Ω (range x), O.valuation u ≤ value_group_of_family O (primrec_fst_of_tuple Φ.F x) := fun O o u m =>
    (valuation_span_power_bound_generic_point_valuation o (le_self_pow g.one_2 (by have := Φ.two; omega) m)).trans_eq (Φ.map_aeval_2 R O x (fun _ => o _) (fun _ => o _) g.alg_closed_val_extension_root.1).symm
  obtain ⟨j, z⟩ : ∃ j, primrec_fst_of_tuple Φ.F x j ≠ 0 := by_contra fun c => by
    simpa using (v ⊤ (fun _ => trivial) 1 (one_le.1 g.one_2)).trans (sup_valuation_le_uniform_bound (c := 0) fun i => by rw [not_not.1 (not_exists.1 c i), map_zero])
  have a : ∀ u ∈ span Ω (range x), IsAlgebraic (adjoin Ω (range ((primrec_fst_of_tuple Φ.F x j)⁻¹ • primrec_fst_of_tuple Φ.F x))) (u / primrec_fst_of_tuple Φ.F x j) := fun u m =>
    (val_preserves_integer_cast (Ω := adjoin Ω (range ((primrec_fst_of_tuple Φ.F x j)⁻¹ • primrec_fst_of_tuple Φ.F x))) fun O o =>
      (valuation_div_membership O z).1 ((v O (fun c => o (algebraMap Ω _ c)) u m).trans (sup_valuation_le_uniform_bound fun i => (valuation_div_membership O z).2 (by
      rw [div_eq_inv_mul]; exact o ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩)))).isAlgebraic
  have := algebraic_extension_from_algebraic_generators _ g.top fun i => (div_div_div_cancel_right₀ z (x i) 1).trans (div_one _) ▸ (div_eq_mul_inv (x i / _) _).symm ▸
    (a _ (subset_span ⟨i, rfl⟩)).mul (a 1 (one_le.1 g.one_2)).inv
  have d := trdeg_add_eq Ω (adjoin Ω (range ((primrec_fst_of_tuple Φ.F x j)⁻¹ • primrec_fst_of_tuple Φ.F x))) (A := R)
  rw [trdeg_eq_zero (A := R), add_zero, ← g.transcendence_basis_from_generic.cardinalMk_eq_trdeg, Cardinal.mk_fin] at d
  obtain ⟨c, w, e, p, -⟩ := g.natural_transform_pullback_morphism.is_unit_of_is_unit_submodule Φ.pos (x := fun _ : Fin 1 => (primrec_fst_of_tuple Φ.F x j)⁻¹ • primrec_fst_of_tuple Φ.F x)
    (fun _ => ⟨⟨g.natural_transform_pullback_morphism.smul (frobenius_preserves_membership g.alg_closed_val_extension_root.1) _, j, inv_mul_cancel₀ z⟩, d⟩) (by rw [uncurry_fin_one_range_eq, d, one_mul])
  obtain ⟨ψ, q⟩ := g.hom (p.1 0) (p.one_2 0)
  refine ⟨(IntermediateField.val _).comp ψ, primrec_fst_of_tuple Φ.F x j * c 0, mul_ne_zero z fun t => (e 0).1 (Subtype.ext t), _root_.funext fun i => ?_⟩
  rw [mul_assoc, ← eq_inv_mul_iff_mul_eq₀ z, AlgHom.comp_apply, show ψ (x i) = _ from congrFun q i]
  exact (congrFun (e 0).2 i).symm
theorem generic_point_structure.sd (fx : transcendence_basis_property_foundations_3) (nu : existence_filter_structure) (specialized_dimension : trace_span_power_bound) {q : ℕ} {t : Fin q → Ω} (ht : IsTranscendenceBasis ℚ t) [good_ring R] {Y : Type} [Field Y] [good_ring Y]
    [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R] {y : Fin Φ.κ → Y} (hy : algebraMap Y R ∘ y = tail_2 ℓ x) (ty : adjoin Ω (range y) = ⊤) :
    ∃ c d D, ∃ S : construction_data_foundations ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R, S.density_condition_good_points_density ℚ ∧ S.t = t ∧ S.y = y ∧ S.x = x := by
  obtain ⟨φ, u, u0, e⟩ := g.frobenius_endomorphism_exists
  obtain ⟨_, D, d, m, m1⟩ := basis_repr_decomposition Y g.top (g.natural_transform_pullback_morphism.pair_snd_has_int_bound Y g.alg_closed_val_extension_root fun k => ⟨y k, congrFun hy k⟩) g.one_2
  have alg_independent_y : AlgebraicIndependent Ω y := .of_comp (IsScalarTower.toAlgHom Ω Y R) (by rw [IsScalarTower.coe_toAlgHom', hy]; exact g.ind)
  have box_power := N.transcendence_basis_from_generic ht (alg_independent_y.isTranscendenceBasis_iff_isAlgebraic.2 (algebraic_extension_from_algebraic_generators _ ty (adjoin_element_is_algebraic_generic_point_valuation y)))
  have box_scalar_multiple : IsTranscendenceBasis ℚ (algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y) := by
    convert N.transcendence_basis_from_generic ht g.transcendence_basis_from_generic using 1
    exact _root_.funext (Sum.rec (fun i => (IsScalarTower.algebraMap_apply Ω Y R _).symm) (congrFun hy))
  generalize hz : algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y = z at box_scalar_multiple
  have card_le_two_pow_threshold : IsTranscendenceBasis ℚ (φ ∘ z) := (box_scalar_multiple.1.map' (f := φ.restrictScalars ℚ) φ.injective).isTranscendenceBasis_of_trdeg_le_of_finite
    box_scalar_multiple.cardinalMk_eq_trdeg.ge
  obtain ⟨E, f⟩ := (fx R _ z good_ring.fg box_scalar_multiple).1
  obtain ⟨⟨E', f'⟩, ring_int_embedding⟩ := fx R _ _ good_ring.fg card_le_two_pow_threshold
  replace ring_int_embedding := ring_int_embedding z E f
  have r : range (fun a => aeval x (ℓ a)) = insert 1 (range (algebraMap Y R ∘ y)) := by rw [Fin.range_fin_succ, g.alg_closed_val_extension_root.2, hy]; rfl
  obtain ⟨c, c1, c2⟩ := ((nu Ω R _ _ x (fun a => aeval x (ℓ a)) 1 one_pos (fun O o => (pow_one _).trans_le (g.natural_transform_pullback_morphism.valuation_bound_via_aeval g.alg_closed_val_extension_root o))
    fun a => mem_span_iff_homogeneous_poly.2 ⟨_, g.natural_transform_pullback_morphism.one a, rfl⟩).and (nu Ω R _ _ x (primrec_fst_of_tuple Φ.F x) Φ.δ (by have := Φ.two; omega)
      (fun O o => (Φ.map_aeval_2 R O x (fun _ => o _) (fun _ => o _) g.alg_closed_val_extension_root.1).ge) (frobenius_in_span_power x))).exists
  rw [r, add_comm 1 c] at c1
  rw [← e, add_comm _ c] at c2
  let τ : R →ₗ[Ω] R := ⟨⟨fun a => algebra_trace (φ : R →+* R) (a / to_matrix E (φ ∘ z)), fun a b => by rw [add_div]; exact map_add _ _ _⟩, fun s a => by
    change algebra_trace _ (s • a / _) = s • algebra_trace _ (a / _)
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← map_smul_comm]
    exact congrArg (fun w => algebra_trace (φ : R →+* R) (w * _)) (φ.commutes s).symm⟩
  subst hz
  refine ⟨c, d, D, ⟨t, y, x, m, φ, u, τ⟩, ⟨⟨inferInstance, inferInstance, inferInstance⟩, Φ.two,
    ⟨(fx Ω _ t good_ring.fg ht).1, (fx Y _ _ good_ring.fg box_power).1, E, f, ring_int_embedding, fun _ => rfl⟩, r.ge.trans (range_subset_iff.2 fun a => ?_), ty, m1,
    ⟨c1, fun j _ a s => ?_⟩, u0, fun s => ?_, span_le.2 (range_subset_iff.2 fun i => congrFun e i ▸ frobenius_in_span_power x i), c2⟩, rfl, rfl, rfl⟩
  · obtain ⟨k, s⟩ := g.rat a
    exact (mem_span_range_iff_exists_fun ℚ).2 ⟨k, by simp [s, Rat.smul_def]⟩
  · have := mem_map_of_mem (f := (IsScalarTower.toAlgHom Ω Y R).toLinearMap) (specialized_dimension Ω Y R _ y a j alg_independent_y ty fun O o => (valuation_span_power_bound_generic_point_valuation o s).trans
      (pow_le_pow_left' ((g.natural_transform_pullback_morphism.valuation_bound_via_aeval g.alg_closed_val_extension_root o).trans (sup_valuation_le_uniform_bound (Fin.cases (by rw [g.alg_closed_val_extension_root.2, map_one]; exact le_max_left _ _)
        fun k => le_max_of_le_right (by rw [hy]; exact valuation_of_element_le_sup_valuation k)))) j))
    rwa [Submodule.map_pow, map_span, image_insert_eq, ← range_comp, AlgHom.toLinearMap_apply _ 1, map_one] at this
  · have := f'.fin
    refine @trace_nonzero_char_zero R R _ _ (φ : R →+* R).toAlgebra _ ℚ _ _ _ this (fun a s => (adjoin_le_iff (T := (φ.restrictScalars ℚ).fieldRange)).2
      (range_subset_iff.2 fun i => ⟨_, rfl⟩) s) ?_
    rw [← div_self ring_int_embedding]
    exact LinearMap.congr_fun s _
end
end transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.N.K

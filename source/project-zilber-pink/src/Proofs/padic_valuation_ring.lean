import Proofs.valuation_adic_completeness_2
import Proofs.dvr_valuation_factorization
import Proofs.padic_valuation_theta
import Proofs.padic_valuation_matrix

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace almost_complex_lattice_automorphic.p_adic_galois_framework.structure_idempotent_commutation
open Matrix MvPolynomial Filter IsLocalRing
open matrix_degree_bounded (multiplier_structure transpose_2 refined_local_solution_data tale_data_structure transcendental_witness CoefficientData Lift)
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} [hp : Fact p.Prime] (u : p_adic_field_data p)

theorem poly_q_is : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
theorem divisibility_iff_valuation_bound_padic_valuation_ring {x : u.W} {n : ℕ} : (p : u.W) ^ n ∣ x ↔ u.v.ν x ≤ (p : ℝ)⁻¹ ^ n := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := pow_pos (inv_pos.2 (Nat.cast_pos.2 u.v.hp.1.pos)) n
  have e : u.v.ν (p ^ n) = (p : ℝ)⁻¹ ^ n := by rw [map_pow, u.v.hp.2]
  refine ⟨fun ⟨y, k⟩ => ?_, fun h => ⟨⟨x / p ^ n, (u.hW _).2 ⟨div_mem ((u.hW x).1 x.2).1 (pow_mem (natCast_mem _ p) n), by
    rwa [map_div₀, e, div_le_one p0]⟩⟩, Subtype.ext (mul_div_cancel₀ x.1 (pow_ne_zero n (Nat.cast_ne_zero.2 u.v.hp.1.ne_zero))).symm⟩⟩
  rw [show x.1 = p ^ n * y from congrArg Subtype.val k, map_mul, e]
  exact mul_le_of_le_one_right p0.le ((u.hW y).1 y.2).2
theorem adic_completeness : IsAdicComplete (Ideal.span {(p : u.W)}) u.W := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 p.cast_nonneg) (poly_q_is (p := p))
  simp only [swap_sum_components, divisibility_iff_valuation_bound_padic_valuation_ring, sub_zero, AddSubgroupClass.coe_sub]
  refine ⟨fun x h => Subtype.ext (u.v.ν.eq_zero.1 ((ge_of_tendsto' t h).antisymm (u.v.ν.nonneg _))), fun f h => ?_⟩
  obtain ⟨a, l, k⟩ := u.exists_compl_x (fun n => f n) (squeeze_zero (fun _ => u.v.ν.nonneg _) (fun n => (u.v.ν.map_sub _ _).trans_le
    (h n.le_succ)) t)
  have b : ∀ n, u.v.ν (f n - a) ≤ (p : ℝ)⁻¹ ^ n := fun n => (ge_of_tendsto (l.const_add _) ((eventually_ge_atTop n).mono fun m e =>
    (u.v.ν.sub_le _ (f m) a).trans (add_le_add (h e) le_rfl))).trans_eq (add_zero _)
  refine ⟨⟨a, (u.hW a).2 ⟨k fun i => ((u.hW _).1 (f i).2).1, ?_⟩⟩, b⟩
  rw [← sub_add_cancel a (f 0)]
  exact (u.v.le_add_dup _ _).trans (max_le ((u.v.ν.map_sub _ _).trans_le ((b 0).trans_eq (pow_zero _))) ((u.hW _).1 (f 0).2).2)
theorem w_of_EE_identity {x : u.W} : (p : u.W) ∣ x ↔ u.v.ν x < 1 := by
  rw [← pow_one (p : u.W), divisibility_iff_valuation_bound_padic_valuation_ring, pow_one]
  exact ⟨fun h => h.trans_lt poly_q_is, u.div_p_in_V.1 _ ((u.hW x).1 x.2).1⟩
def E_ring_hom_W_to_O : ℤ_[p] →+* u.W := (u.j.comp PadicInt.Coe.ringHom).codRestrict u.W fun a =>
  (u.hW _).2 ⟨(u.hj _).1, (u.hj _).2.trans_le a.2⟩
variable {u} {u' : p_adic_field_data p} {w : transcendental_witness p}
def W_to_V_ring_hom (e : product_dimension_structure u w) : u.W →+* w.V := u.W.subtype.codRestrict w.V fun a => (e _).2 ((u.hW _).1 a.2).2
theorem quotient_equiv_residue_field (e : product_dimension_structure u w) : Nonempty ((u.W ⧸ Ideal.span {(p : u.W)}) ≃+* ResidueField w.V) := by
  refine ⟨(Ideal.quotEquivOfEq (Ideal.ext fun x => ?_)).trans
    (RingHom.quotientKerEquivOfSurjective (f := (residue w.V).comp (W_to_V_ring_hom e)) fun r => ?_)⟩
  · exact Ideal.mem_span_singleton.trans ((w_of_EE_identity u).trans ((A.lower_tail_sup e).symm.trans (residue_zero_iff_valuation_lt_one_etale_ring_hom (W_to_V_ring_hom e x))))
  · obtain ⟨a, rfl⟩ := residue_surjective r
    obtain ⟨b, m, l⟩ := u.div_p_in_V.2 a ((e _).1 a.2)
    have t : b ∈ u.W := (u.hW b).2 ⟨m, (e _).1 (by simpa using sub_mem a.2 ((e _).2 l.le))⟩
    exact ⟨⟨b, t⟩, (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((residue_zero_iff_valuation_lt_one_etale_ring_hom (a - W_to_V_ring_hom e ⟨b, t⟩)).1 ((A.lower_tail_sup e).2 l)))).symm⟩
def equiv_of_compatible_embedding {τ : fixed_weight_structure} (h : matroid_isomorphism u u' τ) : u.W ≃+* u'.W := τ.restrict u.W u'.W fun x => by rw [u.hW, u'.hW, h.1, h.2]
theorem self_compatible_embedding {σ : fixed_weight_structure} (h : σ ∈ u.G ∅) : matroid_isomorphism u u σ :=
  ⟨h.1, fun a => ⟨fun m => σ.injective (h.2.1 _ m) ▸ m, fun m => (h.2.1 a m).symm ▸ m⟩⟩
def valuation_shift_equivalence (u u' : p_adic_field_data p) : Prop := ∀ b, IsAlgebraic ℚ (u.j b) → u'.j b = u.j b
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility}
theorem exists_compatible_beta (fn : homomorphism_compatibility) {d α τ y y₁ y₂} {a a' : sq_matrix D.n ℤ_[p]} (hk : multiplier_structure D D d α) (i : is_invariant_element D α) (m : structure_special_element_closure_congruence C τ y y₁ a)
    (m' : structure_special_element_closure_congruence C τ (transpose_2 α y) y₂ a') (un : IsUnit (pos_sqrt_matrix a)) (k : is_invariant_element D (pos_sqrt_matrix a)) (k' : is_invariant_element D (pos_sqrt_matrix a')) :
    ∃ β, multiplier_structure D D d β ∧ is_invariant_element D β ∧ y₂ = transpose_2 β y₁ := by
  obtain ⟨d0, h, α', h', e, -, den⟩ := hk
  obtain ⟨v, m, c⟩ := m
  obtain ⟨v', m', c'⟩ := m'
  obtain ⟨β, b, ⟨n, A, B, n0, l1, choice_q_H_pi_bound, l⟩, q⟩ := fn D D C C τ α y y₁ y₂ v v' h m m'
  have t : α'.map (Rat.cast : ℚ → ℝ) *ᵥ transpose_2 α y = y := by
    rw [transpose_2, mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  obtain ⟨β', b', ⟨n', A', B', h_nonzero_cond, h_one_le_l_2, order_preserved, l'⟩, -⟩ := fn D D C C τ α' _ y₂ y₁ v' v h' m' (t.symm ▸ m)
  have r := p_adic_integrality_commutation n0 l1 choice_q_H_pi_bound l c c'
  have r' := p_adic_integrality_commutation h_nonzero_cond h_one_le_l_2 order_preserved l' c' c
  have o : β' * β = 1 := Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective (un.mul_right_cancel (by
    show (β' * β).map _ * a.map _ = (1 : sq_matrix D.n ℚ).map _ * a.map _
    rw [Matrix.map_mul, mul_assoc, ← r, ← mul_assoc, ← r', mul_assoc, ← Matrix.map_mul, e,
      Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul]))
  obtain ⟨I, -, hI⟩ := C.inv _ _ _ _ m
  obtain ⟨I', -, hI'⟩ := C.inv _ _ _ _ m'
  exact ⟨β, ⟨d0, b, β', b', o, mul_eq_one_comm.1 o, fun i j => ⟨scalar_multiple_transfer n0 l1 choice_q_H_pi_bound (l n n0) (hI n n0) (fun i j => (den i j).1) i j,
    scalar_multiple_transfer h_nonzero_cond h_one_le_l_2 order_preserved (l' n' h_nonzero_cond) (hI' n' h_nonzero_cond) (fun i j => (den j i).2) j i⟩⟩,
    fun Q hQ => monotone_predicate_le.fixed_point_transfer un (k Q hQ) (k' Q hQ) (i Q hQ) r, q⟩
variable (C) (S : p_adic_field_data p → (fixed_weight_structure → sq_matrix D.n ℤ_[p]) → sq_matrix D.n ℂ) (Q : MvPolynomial (Fin D.n) ℚ)
structure bound_predicate (z : ℂ) : Prop where
  al : IsAlgebraic ℚ z
  main_bounded_result : ∀ F : Subfield ℂ, z ∈ F → C.ζ 3 ∈ F
  over_morphism_component_properties : ∀ (τ : fixed_weight_structure) y y' v, τ z = z → C.is_Galois_equivariant_pair τ y y' v → ∃ a : sq_matrix D.n ℤ_[p], structure_special_element_closure_congruence C τ y y' a ∧ IsUnit (pos_sqrt_matrix a) ∧ is_invariant_element D (pos_sqrt_matrix a)
  ex : ∀ (u : p_adic_field_data p) y, rational_point_def C u.K y → ∃! θ, Val C S u y θ
  m1 : ∀ (u u' : p_adic_field_data p) τ y y' θ θ' (a : sq_matrix D.n ℤ_[p]), matroid_isomorphism u u' τ → structure_special_element_closure_congruence C τ y y' a → is_invariant_element D (pos_sqrt_matrix a) → Val C S u y θ → Val C S u' y' θ' →
    aeval θ' Q = τ (aeval θ Q)
  double_poly_map : ∀ (u : p_adic_field_data p) j α y θ θ', multiplier_structure D D (p ^ j) α → is_invariant_element D α → Val C S u y θ → Val C S u (transpose_2 α y) θ' → aeval θ' Q = aeval θ Q
  ad_J_is_idempotent_cubed : ∀ (u : p_adic_field_data p) y θ i (η : ℝ), Val C S u y θ → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' θ', Val C S u y' θ' →
    (∀ j, u.v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → u.v.ν (aeval θ' Q - aeval θ Q) < η
  embed_single_coord : ∀ (u : p_adic_field_data p) a, ((∀ σ ∈ u.G ∅, σ a = a) → a ∈ u.K) ∧ (a ∈ u.K → u.v.σ a = a → a ∈ u.j.range)
def NonnegMulHom (u : p_adic_field_data p) (v : Fin (C.r 3) → ℂ) (q : ℂ) : Prop := ∃ y θ, triplet_structure C y v ∧ Val C S u y θ ∧ q = aeval θ Q
variable {C S Q} {z : ℂ}
theorem bound_predicate.pm (X : bound_predicate C S Q z) {τ : fixed_weight_structure} (h : τ z = z) {y y' v v'} (a : triplet_structure C y v) (a' : triplet_structure C y' v') (e : ∀ j, τ (v j) = v' j) :
    ∃ a : sq_matrix D.n ℤ_[p], structure_special_element_closure_congruence C τ y y' a ∧ IsUnit (pos_sqrt_matrix a) ∧ is_invariant_element D (pos_sqrt_matrix a) :=
  (a.fixed_element_existence a' (X.main_bounded_result (RingHom.eqLocusField τ.toRingHom (RingHom.id ℂ)) h) e).elim fun v => X.over_morphism_component_properties τ y y' v h
theorem bound_predicate.map_submodule_by_linear (X : bound_predicate C S Q z) {τ : fixed_weight_structure} (i : matroid_isomorphism u u' τ) (h : τ z = z) {v v' q q'} (e : ∀ j, τ (v j) = v' j) (a : NonnegMulHom C S Q u v q)
    (a' : NonnegMulHom C S Q u' v' q') : q' = τ q := by
  obtain ⟨y, θ, a, b, rfl⟩ := a
  obtain ⟨y', θ', a', b', rfl⟩ := a'
  obtain ⟨g, m, -, k⟩ := X.pm h a a' e
  exact X.m1 u u' τ y y' θ θ' g i m k b b'
theorem bound_predicate.val (X : bound_predicate C S Q z) (h : z ∈ u.K) {y v} (a : triplet_structure C y v) (e : ∀ j, v j ∈ u.K) : ∃ θ, Val C S u y θ :=
  (X.ex u y ⟨a.1, X.main_bounded_result _ h, fun i j => by
    have := a.bounded_div_instance j i
    rw [scaling_factor_existence] at this
    rw [this]; exact div_mem (e i) (e j)⟩).exists
variable {s : CoefficientData} {K : IntermediateField ℚ ℂ} {N : ℕ} {𝒢 : Set (tale_data_structure C s K N)} {𝔱 : nat_le_mul_class D.n} {𝒜 : Set (refined_local_solution_data w C s 3)}
  (A : good_data_structure_padic_valuation_ring 𝒢 𝔱 𝒜) (nat_poly_bound_growth_bound_predicates : product_dimension_structure u w) (hK : ∀ a ∈ K, a ∈ u.j.range) {b : refined_local_solution_data w C s 3} (hb : b ∈ 𝒜) {g : tale_data_structure C s K N} {ι : g.R →+* b.R}
  (e2_product_positive : dominates_via b g ι)
include A nat_poly_bound_growth_bound_predicates hK hb e2_product_positive
theorem good_data_structure_padic_valuation_ring.special_mu_set (component_x : valuation_shift_equivalence u u') (x : b.R →+* u'.W) : ∃ y E, g.is_pull_family (u'.W.subtype.comp (x.comp ι)) y E := (g.all _).2 fun a => by
  obtain ⟨β, e⟩ := hK _ (a : K).2
  have v : ∀ ξ : b.R →+* w.V, (ξ (ι (g.o a)) : ℂ) = u.j β := fun ξ => by
    obtain ⟨y, E, o⟩ := A.all b hb ξ
    exact ((g.all _).1 ⟨y, e2_product_positive ξ y E o⟩ a).trans e.symm
  haveI := A.dom b hb
  obtain ⟨ξ, -⟩ := A.bounded_vanishing_extends hb (r := 1) fun h => one_ne_zero ((map_one _).symm.trans (mk_eq_zero_iff_dvd.2 h))
  let α : ℤ_[p] := ⟨β, (u.hj β).2.symm.trans_le ((congrArg u.v.ν (v ξ)).symm.trans_le ((nat_poly_bound_growth_bound_predicates _).1 (ξ _).2))⟩
  have := ring_hom_agreement_on_vanishing_elements (adic_completeness u') (E_ring_hom_W_to_O u') (α := α) (r := ι (g.o a)) (fun n => A.dvd_lift_from_completion hb n fun ξ => by
    have t := map_dvd ((W_to_V_ring_hom nat_poly_bound_growth_bound_predicates).comp (E_ring_hom_W_to_O u)) (Ideal.mem_span_singleton.1 (α.appr_spec n))
    rw [map_pow, map_natCast, map_sub, map_natCast, dvd_sub_comm] at t
    rwa [map_sub, map_natCast, show ξ (ι (g.o a)) = (W_to_V_ring_hom nat_poly_bound_growth_bound_predicates).comp (E_ring_hom_W_to_O u) α from Subtype.ext (v ξ)]) x
  have al : IsAlgebraic ℚ ((a : K) : ℂ) := ((a.isIntegral_coe.tower_top (A := ℚ)).isAlgebraic).algHom K.val
  exact (congrArg Subtype.val this).trans ((component_x β (e.symm ▸ al)).trans e)
variable (aut : matrix_quadratic_form_bounds.F.structural_axioms) (etale_lifting_implies_lifting_axiom : lifting_axiom) (fn : homomorphism_compatibility) {α : ℤ_[p]} (X : bound_predicate C S Q (u.j α)) {φ : b.R →+* b.R} {δ : sq_matrix D.n ℚ} {n : ℕ}
  (p_lifts_to_ring : Lift b φ) (hk : multiplier_structure D D (p ^ n) δ) (h_val_ext : is_invariant_element D δ)
  (col_defect_vanishes : ∀ x y E, b.is_pull_family x y E → ∃ γ ∈ D.tag_of 3, ∃ E', b.is_pull_family (x.comp φ) (transpose_2 δ (multiplicative_action_instance γ y)) E')
include aut etale_lifting_implies_lifting_axiom fn X hk h_val_ext col_defect_vanishes
omit hK in
theorem good_data_structure_padic_valuation_ring.valued_unique_under_divisibility (component_x : valuation_shift_equivalence u u') (x : b.R →+* u'.W) (nat_log_eval : ∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) {q q'}
    (a : NonnegMulHom C S Q u' (fun l => x (ι (g.f l))) q) (a' : NonnegMulHom C S Q u' (fun l => x (φ (ι (g.f l)))) q') : q' = q := by
  obtain ⟨y, θ, a, v, rfl⟩ := a
  obtain ⟨y', θ', a', v', rfl⟩ := a'
  haveI := A.dom b hb
  haveI := almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.G.is_discrete_valuation_ring_p_adic_valuation_galois_3 u
  obtain ⟨l1, choice_q_H_pi_bound⟩ := etale_lifting_implies_lifting_axiom p u w nat_poly_bound_growth_bound_predicates _ b.R b.t ⟨b.list_to_fin_function, b.exists_compl_x⟩ (A.dom b hb) b.etale_and_subring
  obtain ⟨ξ, -⟩ := A.bounded_vanishing_extends hb (r := 1) fun h => one_ne_zero ((map_one _).symm.trans (mk_eq_zero_iff_dvd.2 h))
  obtain ⟨ξ, m, -⟩ := l1 ((residue w.V).comp ξ)
  obtain ⟨F, -, hF⟩ := choice_q_H_pi_bound ((w.V.subtype.comp ξ).codRestrict u.W fun r => (u.hW _).2 ⟨m r, (nat_poly_bound_growth_bound_predicates _).1 (ξ r).2⟩)
  obtain ⟨r₀, h₀⟩ := p_adic_approximation_in_ring b.exists_compl_x α
  let r : Option (Fin (C.r 3) ⊕ Fin (C.r 3)) → b.R := fun o => o.elim r₀ (Sum.elim (fun l => ι (g.f l)) fun l => φ (ι (g.f l)))
  obtain ⟨ξ, h⟩ := injective_ring_hom_existence ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.G.p_irreducible_and_powers_associated u).1) (adic_completeness u) (E_ring_hom_W_to_O u)
    (fun _ _ e => Subtype.ext (u.j.injective (congrArg Subtype.val e))) b.exists_compl_x F hF fun P : MvPolynomial _ ℤ => aeval r P
  obtain ⟨τ, t⟩ := complex_automorphism_extension_2 (fun L c => (aut L c).1) r (u.W.subtype.comp ξ) (u'.W.subtype.comp x) (fun P e => h P (Subtype.ext e))
    (Subtype.val_injective.comp ((injective_iff_map_eq_zero x).2 fun r e => by_contra fun n => by
      obtain ⟨k, r', rfl, d⟩ := bounded_factorial_instance b.exists_compl_x n
      rw [map_mul, map_pow, map_natCast, mul_eq_zero, or_iff_right (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at e
      exact d (nat_log_eval _ (e.symm ▸ dvd_zero _))))
  have poly_size_bound : τ (u.j α) = u.j α := (congrArg (fun a : u.W => τ a) (ring_hom_agreement_on_vanishing_elements (adic_completeness u) (E_ring_hom_W_to_O u) h₀ ξ)).symm.trans ((t none).trans
    ((congrArg Subtype.val (ring_hom_agreement_on_vanishing_elements (adic_completeness u') (E_ring_hom_W_to_O u') h₀ x)).trans (component_x _ X.al)))
  obtain ⟨y₀, E, o⟩ := A.all b hb ((W_to_V_ring_hom nat_poly_bound_growth_bound_predicates).comp ξ)
  obtain ⟨γ, hγ, E', o'⟩ := col_defect_vanishes _ _ _ o
  obtain ⟨c, m, un, k⟩ := X.pm poly_size_bound ((annihilator_is_zero e2_product_positive.restrict_upper o).multiplicative_action_instance hγ) a fun l => t (some (.inl l))
  obtain ⟨c', m', -, k'⟩ := X.pm poly_size_bound (annihilator_is_zero e2_product_positive.restrict_upper o') a' fun l => t (some (.inr l))
  obtain ⟨β, h1, h2, rfl⟩ := exists_compatible_beta fn hk h_val_ext m m' un k k'
  exact X.double_poly_map u' n β y θ θ' h1 h2 v v'
include p_lifts_to_ring
theorem good_data_structure_padic_valuation_ring.lift_factorization_existence (component_x : valuation_shift_equivalence u u') (x₀ : b.R →+* u'.W) (nat_log_eval : ∀ r, (p : u'.W) ∣ x₀ r → (p : b.R) ∣ r) : ∃ q : ℚ_[p],
    ∀ x : b.R →+* u'.W, (∀ f, (p : u'.W) ∣ x f - x₀ f) → ∀ q', NonnegMulHom C S Q u' (fun l => x (ι (g.f l))) q' ↔ q' = u'.j q := by
  have z_mul_J_mem_adjoin : u'.j α = u.j α := component_x _ X.al
  have h_size_bound_11 : u.j α ∈ u'.K := z_mul_J_mem_adjoin ▸ (u'.hj _).1
  have smul_linear_map : ∀ x : b.R →+* u'.W, ∃ q, NonnegMulHom C S Q u' (fun l => x (ι (g.f l))) q := fun x => by
    obtain ⟨y, E, o⟩ := A.special_mu_set nat_poly_bound_growth_bound_predicates hK hb e2_product_positive component_x x
    obtain ⟨θ, v⟩ := X.val h_size_bound_11 (ring_hom_implies_eigenvector o) fun j => ((u'.hW _).1 (x _).2).1
    exact ⟨_, y, θ, ring_hom_implies_eigenvector o, v, rfl⟩
  have one : ∀ x : b.R →+* u'.W, (x (ι (g.f g.i)) : ℂ) = 1 := fun x => by
    obtain ⟨y, E, o⟩ := A.special_mu_set nat_poly_bound_growth_bound_predicates hK hb e2_product_positive component_x x
    exact ((ring_hom_condition_decomposition o).2.2 _).trans (div_self (ring_hom_condition_decomposition o).2.1)
  choose a ha using smul_linear_map
  have residue_field_alg_inst : matroid_isomorphism u' u' u'.v.σ := ⟨fun a => (u'.v.fr a).1, u'.sigma_is_unit⟩
  have canonical_lift_to_function : u'.v.σ (u.j α) = u.j α := z_mul_J_mem_adjoin ▸ p_adic_galois_framework.A.valuation_preserving_ring_hom_agrees_on_j u' u' u'.v.σ.toRingHom residue_field_alg_inst.1 _
  obtain ⟨c1, c2⟩ := structure_idempotent_commutation.lift_factorization_existence (adic_completeness u') (equiv_of_compatible_embedding residue_field_alg_inst) (fun a => (w_of_EE_identity u').2 ((u'.v.fr a).2 ((u'.hW _).1 a.2).2)) φ
    (fun f => Ideal.mem_span_singleton.1 (p_lifts_to_ring f)) u'.v.ν u'.v.σ residue_field_alg_inst.1 a x₀ (fun x h => (X.map_submodule_by_linear residue_field_alg_inst canonical_lift_to_function
      (fun l => congrArg Subtype.val ((equiv_of_compatible_embedding residue_field_alg_inst).apply_symm_apply (x (φ (ι (g.f l))))))
      (ha (((equiv_of_compatible_embedding residue_field_alg_inst).symm.toRingHom.comp x).comp φ)) (ha (x.comp φ))).symm.trans
      (A.valued_unique_under_divisibility nat_poly_bound_growth_bound_predicates hb e2_product_positive aut etale_lifting_implies_lifting_axiom fn X hk h_val_ext col_defect_vanishes component_x x (fun r d => nat_log_eval r (by simpa using d.sub (h r))) (ha x) (ha (x.comp φ))))
    fun x η h => by
      obtain ⟨y, θ, pt, v, e⟩ := ha x
      obtain ⟨ε, e0, H⟩ := X.ad_J_is_idempotent_cubed u' y θ g.i η v (fun n => by simpa [scaling_factor_existence, n, one] using pt.bounded_div_instance g.i g.i) h
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one e0 (poly_q_is (p := p))
      refine ⟨N, fun x' d => ?_⟩
      obtain ⟨y', θ', nonvanishing_specialization_derivation_wronskian_galois_invariance, v', e'⟩ := ha x'
      rw [e, e']
      refine H y' θ' v' fun j => ?_
      have t := pt.bounded_div_instance g.i j
      have t' := nonvanishing_specialization_derivation_wronskian_galois_invariance.bounded_div_instance g.i j
      simp only [scaling_factor_existence, one, div_one] at t t'
      rw [t, t']
      exact ((divisibility_iff_valuation_bound_padic_valuation_ring u').1 (d _)).trans_lt hN
  obtain ⟨q, hq⟩ := (X.embed_single_coord u' _).2 ((X.embed_single_coord u' _).1 fun σ h => (X.map_submodule_by_linear (self_compatible_embedding h) (h.2.1 _ h_size_bound_11)
    (fun l => h.2.1 _ ((u'.hW _).1 (x₀ _).2).1) (ha x₀) (ha x₀)).symm) c2
  refine ⟨q, fun x h q' => ?_⟩
  rw [hq, ← c1 x h]
  exact ⟨X.map_submodule_by_linear (τ := RingEquiv.refl ℂ) ⟨fun _ => rfl, fun _ => Iff.rfl⟩ rfl (fun _ => rfl) (ha x), fun e => e ▸ ha x⟩
theorem good_data_structure_padic_valuation_ring.teichm_ller_lift (main_result_valuation_subring_residue_3 : approximation_axiom) (e : PowerSeries u.W →+* ℂ) : ∃ q : ℚ_[p], ∀ (u' : p_adic_field_data p) s' (x : b.R →+* u'.W) q', is_p_adic_valuation_cond u e u' s' →
    valuation_shift_equivalence u u' → (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) → NonnegMulHom C S Q u' (fun l => x (ι (g.f l))) q' → q' = u'.j q := by
  by_cases h : ∃ (u₁ : p_adic_field_data p) (s₁ : ℂ →+* ℂ) (x₁ : b.R →+* u₁.W), is_p_adic_valuation_cond u e u₁ s₁ ∧ valuation_shift_equivalence u u₁ ∧ ∀ r, (p : u₁.W) ∣ x₁ r → (p : b.R) ∣ r
  swap
  · exact ⟨0, fun u' s' x _ a b c => absurd ⟨u', s', x, a, b, c⟩ h⟩
  obtain ⟨u₁, s₁, x₁, g₁, a₁, i₁⟩ := h
  obtain ⟨q, hq⟩ := A.lift_factorization_existence nat_poly_bound_growth_bound_predicates hK hb e2_product_positive aut etale_lifting_implies_lifting_axiom fn X p_lifts_to_ring hk h_val_ext col_defect_vanishes a₁ x₁ i₁
  refine ⟨q, fun sum_problem_instance_parameters s₂ x₂ q' g₂ a₂ i₂ v => ?_⟩
  obtain ⟨_, etale_and_subring, -⟩ := b.etale_and_subring
  obtain ⟨m, t, ht⟩ := def_dense_subspace_set etale_and_subring
  choose r hr using fun i => Ideal.Quotient.mk_surjective (t i)
  have key : ∀ (u' : p_adic_field_data p) (x : b.R →+* u'.W), (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) → ∀ h : MvPolynomial (Fin m) ℤ,
      u'.v.ν (aeval (fun i => (x (r i) : ℂ)) h) < 1 ↔ (p : b.R) ∣ aeval r h := fun u' x i h => by
    rw [← show ((x (aeval r h) : u'.W) : ℂ) = aeval (fun i => (x (r i) : ℂ)) h from int_matrix_cast_bounded_complex_field_properties (u'.W.subtype.comp x) r h, ← w_of_EE_identity]
    exact ⟨i _, fun d => by simpa only [map_natCast] using map_dvd x d⟩
  obtain ⟨τ, iso, c⟩ := main_result_valuation_subring_residue_3 p u e sum_problem_instance_parameters u₁ s₂ s₁ (Fin m) (fun i => x₂ (r i)) (fun i => x₁ (r i)) g₂ g₁
    (fun i => ⟨((sum_problem_instance_parameters.hW _).1 (x₂ _).2).2, ((u₁.hW _).1 (x₁ _).2).2⟩) fun h => (key sum_problem_instance_parameters x₂ i₂ h).trans (key u₁ x₁ i₁ h).symm
  let x := (equiv_of_compatible_embedding iso).toRingHom.comp x₂
  have cg : mod_p_map p x = mod_p_map p x₁ := ht _ _ _ fun i => by
    rw [← hr i]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((w_of_EE_identity u₁ (x := x (r i) - x₁ (r i))).2 (c i)))
  have three_p_pow_j_pos := p_adic_galois_framework.A.valuation_preserving_ring_hom_agrees_on_j sum_problem_instance_parameters u₁ τ.toRingHom iso.1
  have := X.map_submodule_by_linear iso ((congrArg τ (a₂ _ X.al)).symm.trans ((three_p_pow_j_pos _).trans (a₁ _ X.al))) (fun _ => rfl) v
    ((hq x (fun f => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun cg (mod_p_ring_hom p _ f)))) _).2 rfl)
  exact τ.injective (this.symm.trans (three_p_pow_j_pos q).symm)

end almost_complex_lattice_automorphic.p_adic_galois_framework.structure_idempotent_commutation

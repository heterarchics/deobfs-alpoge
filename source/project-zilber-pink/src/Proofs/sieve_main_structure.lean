import Proofs.valuation_ring_hom
import Proofs.congruence_adic_completion
import Proofs.hasse_deriv_transport
import Proofs.special_vector_subgroup

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
open Matrix data_bundle_almost_complex_lattice_automorphic K filtration_structure_filtration_weight_decomposition IsLocalRing MvPowerSeries
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data Over)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p}
theorem existence_of_smaller_element_for_predicate {Q : ∀ {n l : ℕ}, frobenius_lift_framework.graded_structure n l → ℕ → algebraic_group_decomposition.lie_algebra_basis_structure l → Prop} (h : algebraic_group_decomposition.holds_free_lattice_evaluation Q) : set_indicator_representation fun {_ _ p _} e => ∃ c, c < p ∧ Q e.H c ⊤ :=
  fun _ _ g _ => let ⟨c, h0, u⟩ := h _ _ g.H g.hH.1; ⟨c, h0, fun _ _ _ t l => by subst t; exact ⟨c, l, u ⊤⟩⟩
theorem ev_as_linear_map {Q : ∀ (_ : ℕ) {n l : ℕ}, frobenius_lift_framework.graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → ℕ → Prop} (h : uniform_predicate_for_all_primes Q) :
    set_indicator_representation fun {_ _ p _} e => ∃ c, Q p e.H e.μ ⊤ c := (existence_of_smaller_element_for_predicate h).mono fun e ⟨c, l, u⟩ => ⟨c, u _ _ hasDerivAt_product_scaled l (wt_mu_dot_product_bound e.toapprox_condition_A)⟩
theorem eval_mod_p {Q : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : universal_property_over_primes Q) : set_indicator_representation fun e => ∃ c, Q e.toLoc c :=
  fun _ _ g _ => let ⟨c, h0, u⟩ := h g.toapprox_condition_A; ⟨c, h0, fun _ _ e t l => by subst t; exact ⟨c, u _ e.toLoc rfl l⟩⟩
theorem existence_for_discriminant_predicate {Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → ℕ → Prop} (h : uniformly_eventually_holds_p_adic_valuation_galois_2 Q) : set_indicator_representation fun e => ∃ c, Q e c :=
  fun D C g s => let ⟨c, h0, u⟩ := h D C g s; ⟨c, h0, fun p _ e t l => ⟨c, u p e t l⟩⟩
variable (e) in
structure hensel_lift_structure : Prop where
  k : modulus_exponent_shifted.hensel_lift_structure p e.H e.μ ⊤
  fb : ∀ m (R : Type) [CommRing R] (a : matrix_inverse_data _ m R), a.base_change_data p e.H e.μ ⊤ → hasse_deriv_uniqueness_and_properties p e.H e.μ ⊤ a
  leaf_2 : loc_global_hypotheses
  rel : ∀ (F : Type) [CommRing F] (A : Subring F) (j : e.W →+* F), (∀ w, j w ∈ A) → ∀ g ∈ algebraic_group_decomposition.G e.H ⊤ A,
    Lie.is_good_transform e.H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ algebraic_group_decomposition.G e.H ⊤ A, g * g' = 1
theorem factorial_invertible_in_subring_bounded (w : loc_global_hypotheses) {c : ℕ} (l : c < p) {F : Type} [CommRing F] {A : Subring F} (j : e.W →+* F) (h : ∀ w, j w ∈ A) : algebraic_group_decomposition.base_change_data c A := by
  obtain ⟨a, b, t⟩ : IsCoprime (c.factorial : e.W) p := Nat.Coprime.cast (hasDerivAt_product_scaled.coprime_factorial_of_lt l).symm
  obtain ⟨u, s⟩ := (isUnit_of_mul_isUnit_right (modulus_exponent_shifted.unit_of_one_minus_in_ideal (z := a * c.factorial) (w.2 p e.toLoc).2.1.2
    (Ideal.mem_span_singleton'.2 ⟨-b, by linear_combination -t⟩))).exists_left_inv
  exact ⟨j u, h u, by simpa using congrArg j s⟩
theorem main_structure_holds (ty : existence_uniqueness_of_solutions) (nat : intertwiner_compatibility) (gl_int_to_matrix_R : parametric_solver_property) (fb : frobenius_lift_theta_axioms_bundle) (w : loc_global_hypotheses) : set_indicator_representation hensel_lift_structure := ((ev_as_linear_map (modulus_exponent_shifted.main_structure_holds ty nat gl_int_to_matrix_R)).tower_le_prod ((ev_as_linear_map fb).tower_le_prod
  (existence_of_smaller_element_for_predicate algebraic_group_decomposition.approximate_derivation_structure))).mono fun _ ⟨⟨_, k⟩, ⟨_, f⟩, _, l, r⟩ => ⟨k, f, w, fun F _ A j h => (r F A (factorial_invertible_in_subring_bounded w l j h)).2.1⟩
variable {L L' d : ℕ} {a : refined_local_solution_data e.w 𝒞 e.s L} {b : refined_local_solution_data e.w 𝒞 e.s L'} {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {π : A}
  {x x' x'' : a.R →+* A} {Y Y' G G' k : sq_matrix e.s.N A} {φ : A →+* A} {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : sq_matrix D.n ℚ}
theorem good_matrix_ideal_congruence {φ₀} (h : weight_decomposition_data e.H (e.prod_pow_units a φ₀) I x x' Y) : ideal_congruence_condition a I x x' Y := fun _ => modulus_exponent_shifted.taylor_eval_irrelevant_extra_data h _ _
theorem relation_monotone_in_ideal (h : ideal_congruence_condition a I x x' Y) (τ : A →+* B) {J : Ideal B} (l : I ≤ J.comap τ) : ideal_congruence_condition a J (τ.comp x) (τ.comp x') (Y.map τ) :=
  fun φ => ideal_relation_map (h φ) τ l
theorem characterization_of_G_property : lift_approximation_property a φ G x k ↔ weight_condition_and_lattice_diff e.H ⊤ k ∧ strict_weight_vanishing e.H e.μ k ∧ ∃ G₁, lift_compatibility_condition e a φ x G₁ ∧ commutes_with_all_tovs φ G₁ G k :=
  ⟨fun ⟨φ₀, l, u, v, G₁, w, z⟩ => ⟨u, v, G₁, ⟨φ₀, l, w⟩, z⟩, fun ⟨u, v, G₁, ⟨φ₀, l, w⟩, z⟩ => ⟨φ₀, l, u, v, G₁, w, z⟩⟩
theorem G_property_under_ring_hom (h : lift_approximation_property a φ G x k) (τ : A →+* B) {ψ : B →+* B} (t : ψ.comp τ = τ.comp φ) :
    lift_approximation_property a ψ (G.map τ) (τ.comp x) (k.map τ) := let ⟨φ₀, l, u⟩ := h; ⟨φ₀, l, hasse_deriv_transport_with_module u τ t⟩
theorem dvd_map (e : Loc p) {u v : e.w.V} (z : v ≠ 0) (h : e.v.ν u.1 ≤ e.v.ν v.1) : v ∣ u :=
  have z : v.1 ≠ 0 := fun t => z (Subtype.ext t)
  ⟨⟨u.1 / v.1, (e.valuation_power_set_bound _).2 (by rw [map_div₀]; exact div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
theorem element_divides_prime_power (e : Loc p) {u v : e.w.V} (z : v ≠ 0) (h : u ∈ maximalIdeal _) : ∃ k, Ideal.span {u} ^ k ≤ Ideal.span {v} := by
  obtain ⟨k, t⟩ := exists_pow_lt_of_lt_one (e.v.ν.pos fun t => z (Subtype.ext t)) ((max_bound_bounded_arithmetic_instances_3_2 e u).1 h)
  exact ⟨k, by rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]; exact dvd_map e z (by simpa using t.le)⟩
theorem p_in_maximal_ideal_adic_topology_tale_lifting (e : Loc p) : (p : e.w.V) ∈ maximalIdeal e.w.V := (e.w.V.valuation_lt_one_iff _).2 e.w.lt
theorem equivalence_via_principal_ideal {x x' : a.R →+* e.w.V} (m : cell_lifting_data (maximalIdeal _) x x') :
    ∃ ϖ ∈ maximalIdeal e.w.V, (p : e.w.V) ∈ Ideal.span {ϖ} ∧ cell_lifting_data (Ideal.span {ϖ}) x x' := by
  classical
  obtain ⟨f, h, -⟩ := a.etale_and_subring
  have t : ((f.comp MvPolynomial.C).comp (Int.castRingHom (ZMod p))).FiniteType := (RingHom.FiniteType.comp
    (.of_finitePresentation ((RingHom.etale_iff_formallyUnramified_and_smooth f).1 h).2.finitePresentation)
    (RingHom.finiteType_algebraMap.2 inferInstance)).comp (.of_surjective _ (ZMod.ringHom_surjective _))
  rw [Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ _), RingHom.finiteType_algebraMap] at t
  obtain ⟨s, hs⟩ := t.1
  choose u hu using Ideal.Quotient.mk_surjective (I := Ideal.span {(p : a.R)})
  let T : Finset e.w.V := insert (p : e.w.V) (s.image fun r => x' (u r) - x (u r))
  obtain ⟨ϖ, w⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (T : Set e.w.V)) ⟨T, rfl⟩
  have w : ∀ v ∈ T, v ∈ Ideal.span {ϖ} := fun v h => w.le (Ideal.subset_span h)
  have nat_poly_bound_growth_bound_predicates := w p (Finset.mem_insert_self _ _)
  refine ⟨ϖ, (Ideal.span_le (s := T)).2 (fun v h => ?_) (‹_ = Submodule.span _ {ϖ}›.ge (Submodule.mem_span_singleton_self _)), nat_poly_bound_growth_bound_predicates, fun r => ?_⟩
  · obtain rfl | h := Finset.mem_insert.1 h
    · exact p_in_maximal_ideal_adic_topology_tale_lifting _
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 h; exact m _
  let q : ∀ x : a.R →+* e.w.V, a.R ⧸ Ideal.span {(p : a.R)} →+* e.w.V ⧸ Ideal.span {ϖ} := fun x =>
    Ideal.quotientMap _ x (span_le_comap_of_mem x (map_natCast x p ▸ nat_poly_bound_growth_bound_predicates))
  have : (q x').toIntAlgHom = (q x).toIntAlgHom := AlgHom.ext_of_adjoin_eq_top hs fun r h => by
    rw [← hu r]; exact Ideal.Quotient.eq.2 (w _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)))
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun this (Ideal.Quotient.mk _ r))
namespace hensel_lift_structure
variable (κ : hensel_lift_structure e)
include κ
theorem p_gt_three : 3 < p := κ.k.hp.2
theorem prime_span_is_prime (P : p_adic_complete_regular p A) : subspace_data_structure p (Ideal.span {(p : A)}) p := modulus_exponent_shifted.teichmuller_lift_p_odd_prime hasDerivAt_product_scaled κ.p_gt_three P
theorem h_mu_property (P : p_adic_complete_regular p A) : hypothesis_structure_nonzero_weights e.H e.μ A := κ.k.h_mu_property A _ P.2 (Ideal.mem_span_singleton_self _)
theorem w_is : p_adic_complete_regular p e.W := (κ.leaf_2.2 p e.toLoc).2.1
theorem lift_p_exists : Lift p e.sigma_on_W := (κ.leaf_2.2 p e.toLoc).2.2.2.1
theorem maximal_ideal_eq_span_p_group_congruence_and_maximal_ideal : maximalIdeal e.W = Ideal.span {(p : e.W)} :=
  let ⟨_, t⟩ := (κ.leaf_2.2 p e.toLoc).1.2; t.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))
theorem swap_sum_components : (maximalIdeal e.w.V).comap e.ι = Ideal.span {(p : e.W)} :=
  ((κ.maximal_ideal_eq_span_p_group_congruence_and_maximal_ideal ▸ maximalIdeal.isMaximal e.W).eq_of_le (Ideal.comap_ne_top _ (maximalIdeal.isMaximal _).ne_top)
    (span_le_comap_of_mem _ (map_natCast e.ι p ▸ p_in_maximal_ideal_adic_topology_tale_lifting _))).symm
theorem unit_inverse_in_group {g : sq_matrix e.s.N e.K} (h : g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', u, v⟩ := κ.rel _ ⊤ e.W.subtype (fun _ => trivial) g h
  rw [inv_eq_right_inv v]; exact ⟨v, mul_eq_one_comm.1 v, u⟩
theorem inverse_and_lift_in_subring {g : sq_matrix e.s.N e.K} (h : g ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring) :
    g⁻¹ ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring ∧ ∃ k : sq_matrix e.s.N e.W, k.map e.W.subtype = g ∧ weight_condition_and_lattice_diff e.H ⊤ k := by
  obtain ⟨s, t, g', u, v⟩ := κ.rel _ _ e.W.subtype (fun w => w.2) g h
  have t' := (κ.rel _ _ e.W.subtype (fun w => w.2) g' u).2.1
  have i : Function.Injective fun M : sq_matrix e.s.N e.W => M.map e.W.subtype := Matrix.map_injective Subtype.val_injective
  refine ⟨inv_eq_right_inv v ▸ u, of fun i j => ⟨_, t i j⟩, rfl, ⟨.of_mul_eq_one (of fun i j => ⟨_, t' i j⟩) (i
    (Matrix.map_mul.trans (v.trans (Matrix.map_one _ rfl rfl).symm))), fun z => i ?_⟩, fun _ _ _ => trivial⟩
  simp only [Matrix.map_mul, ← map_ad_map, ← phi_mul_vec_compat]
  exact s.2 _
variable (ha : a ∈ e.𝒜 L)
include ha
section
variable (P : subspace_data_structure p I π) (m : cell_lifting_data (Ideal.span {π}) x x')
include P m
theorem unique_transition_matrix : ∃ Y, ideal_congruence_condition a I x x' Y :=
  let ⟨_, l⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha; (κ.k.ty _ _ _ (modulus_exponent_shifted.lift_trivial_congruence e ha l) A I π x x' P m).1.exists.imp fun _ => good_matrix_ideal_congruence
theorem unique_group_congruence_and_maximal_ideal (h : ideal_congruence_condition a I x x' Y) (h' : ideal_congruence_condition a I x x' Y') : Y = Y' :=
  let ⟨_, l⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha; (κ.k.ty _ _ _ (modulus_exponent_shifted.lift_trivial_congruence e ha l) A I π x x' P m).1.unique (h _) (h' _)
theorem implies_conditions (h : ideal_congruence_condition a I x x' Y) : weight_condition_and_lattice_diff e.H ⊤ Y ∧ algebraic_group_decomposition.comparison_condition (Ideal.span {π}) Y 1 :=
  let ⟨_, l⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha; ((κ.k.ty _ _ _ (modulus_exponent_shifted.lift_trivial_congruence e ha l) A I π x x' P m).2 Y (h _)).imp_right (·.1)
theorem transitive_product (h : ideal_congruence_condition a I x x' Y) (m' : cell_lifting_data (Ideal.span {π}) x' x'') (h' : ideal_congruence_condition a I x' x'' Y') : ideal_congruence_condition a I x x'' (Y' * Y) :=
  let ⟨_, l⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha; good_matrix_ideal_congruence (((κ.k.ty _ _ _ (modulus_exponent_shifted.lift_trivial_congruence e ha l) A I π x x' P m).2 Y (h _)).2.2.2 _ _ m' (h' _))
theorem semitriviality_mod_p (h : ideal_congruence_condition a I x x' Y) (f : strict_weight_vanishing e.H e.μ Y) : x = x' ∧ Y = 1 := by
  obtain ⟨_, l⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha
  obtain rfl := κ.k.semitriviality_mod_p (modulus_exponent_shifted.lift_trivial_congruence e ha l) P m (h _) f
  exact ⟨rfl, κ.unique_group_congruence_and_maximal_ideal ha P m h (good_matrix_ideal_congruence (κ.k.one_2 (modulus_exponent_shifted.lift_trivial_congruence e ha l) P x))⟩
theorem ring_hom_agreement_on_vanishing_elements {c} (h : ∀ i, a.d i c = 0) : x c = x' c := by
  obtain ⟨φ, l⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha
  have o := modulus_exponent_shifted.lift_trivial_congruence e ha l
  obtain ⟨Y, t⟩ := κ.unique_transition_matrix ha P m
  obtain z | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin e.s.N)
  · rw [(κ.semitriviality_mod_p ha P m t fun i => z.elim i).1]
  have := κ.k.nat _ _ _ o A _ _ _ ⊤ (.id _) (scalar _ c) o (fun i => by
    have : (scalar (Fin e.s.N) c).map (a.d i) = 0 := by ext j k; by_cases c : j = k <;> simp [c, h]
    exact (congrArg (· + _) this).trans ((zero_add _).trans (scalar_commute c (fun _ => .all _ _) _).eq)) I π x x' Y Y P m (t φ) (t φ)
  rw [scalar_apply, diagonal_map (map_zero _), diagonal_map (map_zero _), ← scalar_apply, ← scalar_apply,
    ← (scalar_commute _ (fun _ => .all _ _) _).eq, (κ.implies_conditions ha P m t).1.1.1.mul_left_inj] at this
  simpa using congrFun₂ this i i
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
theorem lift_compat_map_eq (h : ideal_congruence_condition a I x x' Y) (h' : ideal_congruence_condition b I (x.comp η) (x'.comp η) Y') : Y' * g.1.map x = g.1.map x' * Y :=
  let ⟨_, l⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha; let ⟨_, l'⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e hb
  κ.k.nat _ _ _ (modulus_exponent_shifted.lift_trivial_congruence e ha l) A _ _ _ ⊤ η g.1 (modulus_exponent_shifted.lift_trivial_congruence e hb l') (over_implies_valuation_compat o _ _) I π x x' Y Y' P m (h _) (h' _)
theorem equiv_transform_under_composition (h : ideal_congruence_condition a I x x' Y) : ideal_congruence_condition b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x) := by
  obtain ⟨Y', t⟩ := κ.unique_transition_matrix hb P (relation_respects_composition m η)
  rwa [← κ.lift_compat_map_eq ha P m hb o h t, mul_assoc, unit_mul_inv_right, mul_one]
omit m in
theorem congruence_lifting {y} (m : cell_lifting_data (Ideal.span {π}) (x.comp η) y) : ∃ x', cell_lifting_data (Ideal.span {π}) x x' ∧ x'.comp η = y :=
  let ⟨_, l⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha; let ⟨_, l'⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e hb
  κ.k.congruence_lifting (modulus_exponent_shifted.lift_trivial_congruence e ha l) P (modulus_exponent_shifted.lift_trivial_congruence e hb l') (over_implies_top_bound o) (over_implies_mu_bound o) (over_implies_valuation_compat o _ _) x y m
end
section
variable (P : p_adic_complete_regular p A) (l : Lift p φ)
include P l
theorem exists_for_ring_hom (x : a.R →+* A) : ∃ G, lift_compatibility_condition e a φ x G :=
  let ⟨φ₀, u⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha; (κ.fb _ _ _ (modulus_exponent_shifted.lift_trivial_congruence e ha u) A φ x P l).1.exists.imp fun _ h => ⟨φ₀, u, h⟩
theorem implies_group_congruence_and_maximal_ideal_2 (h : lift_compatibility_condition e a φ x G) {φ₀} (u : matrix_degree_bounded.Lift a φ₀) : is_eisenstein_conjugate p e.H (e.prod_pow_units a φ₀) φ x G :=
  let ⟨_, v, w⟩ := h; modulus_exponent_shifted.lift_independence e κ.k ha v u P l w
theorem implies_group_congruence_and_maximal_ideal_3 (h : lift_compatibility_condition e a φ x G) : index_type_third_coproduct p e.H e.μ ⊤ G := let ⟨_, v, w⟩ := h; ((κ.fb _ _ _ (modulus_exponent_shifted.lift_trivial_congruence e ha v) A φ x P l).2 G w).1
theorem uniqueness_mod_p_group_congruence_and_maximal_ideal (h : lift_compatibility_condition e a φ x G) (h' : lift_compatibility_condition e a φ x' G') (t : ideal_congruence_condition a (Ideal.span {(p : A)}) x x' Y) : commutes_with_all_tovs φ G G' Y :=
  let ⟨_, v, w⟩ := h; ((κ.fb _ _ _ (modulus_exponent_shifted.lift_trivial_congruence e ha v) A φ x P l).2 G w).2.2 x' G' Y (κ.implies_group_congruence_and_maximal_ideal_2 ha P l h' v) (t _)
variable (hb : b ∈ e.𝒜 L') (c : d.Coprime p) (h : multiplier_structure D D d α) (o : Over a b η g α)
include hb c h o
theorem via_composition (u : lift_compatibility_condition e a φ x G) (v : lift_compatibility_condition e b φ (x.comp η) G') : commutes_with_all_tovs φ G G' (g.1.map x) := by
  obtain ⟨ψ, v, Y', t', rfl⟩ := v
  obtain ⟨ψ', w, s, z⟩ := e.full_system_cond.nat L L' a ha b hb η g α d c h o ψ v
  obtain ⟨Y, t, rfl⟩ := κ.implies_group_congruence_and_maximal_ideal_2 ha P l u w
  have := κ.lift_compat_map_eq ha (κ.prime_span_is_prime P) t.1 hb o (good_matrix_ideal_congruence t) (by
    have := good_matrix_ideal_congruence t'; rwa [show (x.comp η).comp (e.prod_pow_units b ψ).φ = (x.comp ψ').comp η from congrArg x.comp s.symm] at this)
  have z := congrArg (·.map x) z
  simp only [Matrix.map_mul] at z
  exact (mul_assoc _ _ _).trans ((congrArg (Y' * ·) z).trans ((mul_assoc _ _ _).symm.trans
    ((congrArg (· * _) this).trans (mul_assoc _ _ _))))
theorem equiv_composition_iff : lift_approximation_property a φ G x (k * g.1.map x) ↔ lift_approximation_property b φ G (x.comp η) k := by
  have u := map_weight_support_and_adic_conditions_3 (over_implies_top_bound o) x
  have f := quotient_ker_map_first (over_implies_mu_bound o) x
  have i := mul_nonsing_inv_cancel_right _ k (bounded_det_F u)
  simp only [characterization_of_G_property]
  refine ⟨fun ⟨r, s, G₁, t, z⟩ => ⟨i ▸ bounded_mul_F r (action_inverse_id u), cancel_2 f (bounded_det_F u).isRegular s, ?_⟩, fun ⟨r, s, G₁, t, z⟩ => ⟨bounded_mul_F r u, relation_mul_limit_integral_valuation s f, ?_⟩⟩
  · exact (κ.exists_for_ring_hom hb P l _).imp fun _ v => ⟨v, i ▸ sandwich_mul_distrib (phi_galois_inverse (κ.via_composition ha P l hb c h o t v) (bounded_det_F u)) z⟩
  · exact (κ.exists_for_ring_hom ha P l _).imp fun _ v => ⟨v, sandwich_mul_distrib (κ.via_composition ha P l hb c h o v t) z⟩
theorem forward_direction (u : lift_approximation_property a φ G x k) : lift_approximation_property b φ G (x.comp η) (k * g⁻¹.1.map x) :=
  (κ.equiv_composition_iff ha P l hb c h o).1 (by rwa [mul_assoc, unit_mul_inv_left, mul_one])
end
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
theorem twisted_discriminant : IsUnit (Matrix.of fun i j => a.d i (η (b.t j))).det := by
  obtain ⟨φ, l⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha
  obtain ⟨φ', l'⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e hb
  have P : p_adic_complete_regular p a.R := ⟨a.list_to_fin_function, a.exists_compl_x⟩
  have m := Ideal.mem_span_singleton_self (p : a.R)
  have : ∀ j : Fin e.s.m, ∃ v : Fin e.s.m → a.R, ∀ i, (p : a.R) ∣ (1 : sq_matrix e.s.m a.R) j i - ∑ r, v r * a.d r (η (b.t i)) := fun j => by
    obtain ⟨y, ⟨u, v⟩, -⟩ := (modulus_exponent_shifted.lift_trivial_congruence e hb l').etale_and_subring _ _ a.exists_compl_x m η (fun i => η (b.t i) + p * (1 : sq_matrix e.s.m a.R) j i) fun i =>
      (congrArg (· ∈ Ideal.span {(p : a.R)}) (add_sub_cancel_left (η (b.t i)) _)).mpr (Ideal.mul_mem_right _ _ m)
    obtain ⟨x, s, rfl⟩ := κ.congruence_lifting ha (x := .id _) (κ.prime_span_is_prime P) hb o u
    choose w hw using fun i => Ideal.mem_span_singleton.1 (s (a.t i))
    refine ⟨w, fun i => ?_⟩
    obtain ⟨z, t⟩ := modulus_exponent_shifted.box_projection_property (modulus_exponent_shifted.lift_trivial_congruence e ha l) m s (Ideal.span_singleton_pow _ 2).le (fun i => ⟨_, hw i⟩) (η (b.t i))
    refine ⟨z, a.list_to_fin_function.left ?_⟩
    have v : x (η (b.t i)) = _ := v i
    have hw : ∀ i, x ((e.prod_pow_units a φ).t i) - RingHom.id _ ((e.prod_pow_units a φ).t i) = _ := hw
    simp only [hw, v] at t
    simp only [mul_sub, Finset.mul_sum, ← mul_assoc, ← pow_two, ← t, RingHom.id_apply, add_sub_add_left_eq_sub]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => (mul_comm _ _).trans (mul_assoc _ _ _).symm)
  choose v boolean_component_weight using this
  refine is_unit_mod_p_adic ((Ideal.span_singleton_le_iff_mem _).2 (filtration_structure_filtration_weight_decomposition.twisted_discriminant P)) ?_
  rw [RingHom.map_det]
  refine isUnit_det_of_left_inverse (B := (Ideal.Quotient.mk _).mapMatrix (of v)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : a.R)})).mapMatrix]
  exact Matrix.ext fun i j => (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (boolean_component_weight i j))).symm
theorem zmod_multiplication_identity {x x' : a.R →+* e.w.V} (m : cell_lifting_data (maximalIdeal _) x x') (h : x.comp η = x'.comp η) : x = x' := by
  obtain ⟨φ, l⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha
  obtain ⟨ϖ, w, nat_poly_bound_growth_bound_predicates, m⟩ := equivalence_via_principal_ideal m
  have P := (κ.leaf_2.2 p e.toLoc).2.2.1
  let δ : Fin e.s.m → e.w.V := fun i => x' (a.t i) - x (a.t i)
  obtain ⟨π, s⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (Set.range δ)) (Submodule.fg_span (Set.finite_range δ))
  have d : ∀ i, π ∣ δ i := fun i => Ideal.mem_span_singleton.1 (s.le (Ideal.subset_span ⟨i, rfl⟩))
  have le : ∀ J : Ideal e.w.V, (∀ i, δ i ∈ J) → π ∈ J := fun J t =>
    Ideal.span_le.2 (Set.range_subset_iff.2 t) (s.ge (Submodule.mem_span_singleton_self _))
  obtain rfl | z := eq_or_ne π 0
  · obtain ⟨k, t⟩ := element_divides_prime_power e.toLoc P.1.ne_zero w
    exact ((modulus_exponent_shifted.lift_trivial_congruence e ha l).etale_and_subring _ _ (modulus_exponent_shifted.is_adic_complete_of_le_pow P.2 ((Ideal.span_singleton_le_iff_mem _).2 nat_poly_bound_growth_bound_predicates) t) nat_poly_bound_growth_bound_predicates x _ fun i => m _).unique
      ⟨reflexivity_of_relation, fun i => (sub_eq_zero.1 (zero_dvd_iff.1 (d i))).symm⟩ ⟨m, fun _ => rfl⟩
  obtain ⟨k, t⟩ := element_divides_prime_power e.toLoc (pow_ne_zero 2 z) w
  have u := (κ.twisted_discriminant ha hb o).map x
  rw [RingHom.map_det] at u
  obtain ⟨c, t⟩ := Ideal.mem_span_singleton.1 (le (Ideal.span {π ^ 2}) fun i => by
    rw [← vecMul_one δ, ← mul_nonsing_inv _ u, ← vecMul_vecMul]
    show ∑ j : Fin e.s.m, _ * _ ∈ _
    refine sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 ?_)
    have := modulus_exponent_shifted.box_projection_property (modulus_exponent_shifted.lift_trivial_congruence e ha l) nat_poly_bound_growth_bound_predicates m t d (η (b.t j))
    rw [show x' (η (b.t j)) = x (η (b.t j)) from (DFunLike.congr_fun h _).symm, sub_add_cancel_left, dvd_neg] at this
    exact this.trans (dvd_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)))
  exact ((Ideal.span_singleton_le_iff_mem _).2 w (le _ fun i => m _) (.of_mul_eq_one c
    (mul_left_cancel₀ z (by rw [mul_one, ← mul_assoc, ← pow_two, ← t])))).elim
theorem factor_through {x : a.R →+* e.w.V} {x₀} (h : x.comp η = e.ι.comp x₀) : ∃ x₁, x = e.ι.comp x₁ := by
  let q := Ideal.quotientMap (maximalIdeal e.w.V) e.ι κ.swap_sum_components.ge
  let ε := RingEquiv.ofBijective q ⟨Ideal.quotientMap_injective' κ.swap_sum_components.le, fun v => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨w, t⟩ := (κ.leaf_2.2 p e.toLoc).2.2.2.2.2.2.1 v
    exact ⟨Ideal.Quotient.mk _ w, (Ideal.Quotient.eq.2 ((max_bound_bounded_arithmetic_instances_3_2 _ _).2 t)).symm⟩⟩
  let z := ε.symm.toRingHom.comp ((Ideal.Quotient.mk _).comp x)
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (z (a.t i))
  obtain ⟨y, ⟨u, -⟩, -⟩ := etale_lift_kernel_control.fixed_point_neighborhood_convergence p _ _ a.t ⟨a.list_to_fin_function, a.exists_compl_x⟩ a.etale_and_subring _ _ κ.w_is.2 (Ideal.mem_span_singleton_self _) z τ hτ
  have m : cell_lifting_data (maximalIdeal _) x (e.ι.comp y) := fun f =>
    Ideal.Quotient.eq.1 ((congrArg ε (DFunLike.congr_fun u f)).trans (ε.apply_symm_apply _))
  obtain ⟨x₁, s, t⟩ := κ.congruence_lifting ha (x := y) (κ.prime_span_is_prime κ.w_is) hb o (y := x₀) fun f => κ.swap_sum_components.le (by
    have := congruent_symm (relation_respects_composition m η) f
    rw [h] at this; exact Ideal.mem_comap.2 (map_sub e.ι _ _ ▸ this))
  exact ⟨x₁, κ.zmod_multiplication_identity ha hb o (congruent_trans m (relation_respects_ideal_map s _ κ.swap_sum_components.ge)) (by rw [h, ← t]; rfl)⟩
end hensel_lift_structure
theorem main_result_sieve_and_relation_foundation (k : set_indicator_representation hensel_lift_structure) : over_morphism_lift_property := k.mono fun _ κ _ _ _ ha _ hb _ _ _ _ c h o _ _ _ =>
  ⟨fun _ _ _ P l => κ.equiv_composition_iff ha P l hb c h o, fun _ _ _ _ P m => κ.equiv_transform_under_composition ha P m hb o⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X

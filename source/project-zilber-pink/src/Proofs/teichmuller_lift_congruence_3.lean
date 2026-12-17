import Proofs.p_adic_unit_avoidance

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification.N
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open matrix_degree_bounded (transcendental_witness refined_local_solution_data multiplier_structure transpose_2 le_pow_base_bound Over bool_eq)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : good_tuple_structure_polynomial_representation_and_determinant_solvers C p} {M M' d d' : ℕ} {a : refined_local_solution_data e.v C e.s M} {b : refined_local_solution_data e.v C e.s M'}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α β : sq_matrix D.n ℚ} {x : a.R →+* e.v.V} {k : sq_matrix e.s.N e.v.V} {y : vec_2 D.n ℝ}
  {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ φ' : a.R →+* a.R} {G G' : sq_matrix e.s.N a.R} {ψ : b.R →+* b.R} {Γ : sq_matrix e.s.N b.R}

variable (a) in
abbrev auxiliary_element_data {A : Type} [CommRing A] (x x' : a.R →+* A) (Y : sq_matrix e.s.N A) : Prop := weight_decomposition_data e.H (prod_pow_units a (.id _) 0) (.span {(p : A)}) x x' Y
variable (a φ G) in
def lifting_condition_teichmuller_lift_congruence (x : a.R →+* e.v.V) (k : sq_matrix e.s.N e.v.V) : Prop := ∃ Y, auxiliary_element_data a (e.σ'.comp x) (x.comp φ) Y ∧ G.map x * k = Y * (k.map e.σ' * e.G₀)
variable (a φ G) in
def approximation_property_teichmuller_lift_congruence : Prop := (prod_pow_units a φ G).base_change_data p e.H e.μ ⊤ ∧ ∃ h, ¬ (p : a.R) ∣ h ∧ ∀ x k, growth_bound_structure a x k → IsUnit (x h) → lifting_condition_teichmuller_lift_congruence a φ G x k
include e in
theorem prime_span_is_prime {A : Type} [CommRing A] (h : p_adic_complete_regular p A) : subspace_data_structure p (.span {(p : A)}) p := teichmuller_lift_p_odd_prime e.K.hp.1 e.K.hp.2 h
theorem prime_in_base_ring : p_adic_complete_regular p a.R := ⟨a.list_to_fin_function, a.exists_compl_x⟩
theorem height_of_nat_inv_le_two (l : Lift p φ) (l' : Lift p φ') : cell_lifting_data (.span {(p : a.R)}) φ φ' := fun r =>
  sub_sub_sub_cancel_right (φ' r) (φ r) (r ^ p) ▸ sub_mem (l' r) (l r)
theorem Z_satisfies_relation (l : Lift p φ) {x' : a.R →+* e.v.V} (h : cell_lifting_data (.span {(p : e.v.V)}) (x.comp φ) x') (f) : ¬ IsUnit (x' f - e.σ'.comp x f) := by
  have q : Ideal.span {(p : e.v.V)} ≤ IsLocalRing.maximalIdeal _ := (Ideal.span_singleton_le_iff_mem _).2 p_is_nonunit
  have t : e.σ' (x f) - x f ^ p ∈ IsLocalRing.maximalIdeal _ := nonunit_iff_valuation_lt_one.2 (by
    simpa [e.sigma_is_unit.2] using e.sigma_is_unit.1 _ (x f).2)
  have := sub_mem (add_mem (q (h f)) (q (ideal_pp_map x (Ideal.mem_map_of_mem x (l f))))) t
  rwa [map_sub, map_pow, RingHom.comp_apply, sub_add_sub_cancel, sub_sub_sub_cancel_right] at this
section
variable (m : a ∈ e.𝒜 M)
include m
theorem unique_teichmuller_lift {A : Type} [CommRing A] (c : p_adic_complete_regular p A) {x x' : a.R →+* A} (h : cell_lifting_data (.span {(p : A)}) x x') : ∃! Y, auxiliary_element_data a x x' Y :=
  (lift_condition_for_members m).unique_transition_matrix Fact.out (prime_span_is_prime (e := e) c) h
theorem group_hom_ext_on_dense {X} (h : is_clearable_by_scaling p X) (q : ∀ x ∈ X, G.map x = G'.map (x : a.R →+* e.v.V)) : G = G' :=
  Matrix.ext fun i j => h.eq e.pad.1 p_is_nonunit prime_in_base_ring fun x u => congrFun₂ (q x u) i j
theorem lifting_condition_teichmuller_lift_congruence.lift (h : lifting_condition_teichmuller_lift_congruence a φ G x k) {Y} (t : auxiliary_element_data a φ φ' Y) : lifting_condition_teichmuller_lift_congruence a φ' (Y * G) x k := by
  obtain ⟨Z, z, q⟩ := h
  have t' := ideal_relation_map x t (ideal_pp_map x)
  exact ⟨_, (lift_condition_for_members m).transition_matrix_transitivity Fact.out (prime_span_is_prime (e := e) e.pad) z.1 z t'.1 t', by rw [Matrix.map_mul, mul_assoc, q, mul_assoc]⟩
theorem approximation_property_teichmuller_lift_congruence.lift (h : approximation_property_teichmuller_lift_congruence a φ G) (l : Lift p φ') {Y} (t : auxiliary_element_data a φ φ' Y) : approximation_property_teichmuller_lift_congruence a φ' (Y * G) :=
  have f := (use weight_decomposition_data.special_theta_set e.lt.1 _ _ _ h.1 _ φ' (.id _) prime_in_base_ring l).2 (Y * G) ⟨Y, taylor_eval_irrelevant_extra_data t _ _, rfl⟩
  ⟨lift_verification_with_data m l f.1 fun _ => f.2.1 _, h.2.imp fun _ u => ⟨u.1, fun x k o c => (u.2 x k o c).lift m t⟩⟩
theorem approximation_property_teichmuller_lift_congruence.is_lift_unique (h : approximation_property_teichmuller_lift_congruence a φ G) (h' : approximation_property_teichmuller_lift_congruence a φ G') : G = G' := by
  obtain ⟨-, r, n, u⟩ := h
  obtain ⟨-, r', n', u'⟩ := h'
  refine group_hom_ext_on_dense m (((den m).unit_avoidance_subset (p_prime_in_ring m) n).unit_avoidance_subset (p_prime_in_ring m) n') fun x ⟨⟨⟨k, o⟩, c⟩, c'⟩ => ?_
  obtain ⟨Y, t, q⟩ := u x k o c
  obtain ⟨Y', t', q'⟩ := u' x k o c'
  exact (o.gamma_in_level3_implies_L_property m).1.1.1.mul_right_cancel (q.trans ((unique_teichmuller_lift m e.pad t.1).unique t t' ▸ q'.symm))
variable (m' : b ∈ e.𝒜 M') (o : Over a b η g α)
include m' o
theorem eta_properties : (∀ r, (p : a.R) ∣ η r → (p : b.R) ∣ r) ∧ (∀ ψ, Lift p ψ → ∃ φ, Lift p φ ∧ φ.comp η = η.comp ψ) ∧
    ∀ x x' : a.R →+* e.v.V, (∀ f, ¬ IsUnit (x' f - x f)) → x'.comp η = x.comp η → x' = x :=
  have h := (use e.mor e.lt.2.1 _ _ _ _ _ η (lift_condition_for_members m') global_lift_condition (t_is_divisible_by_p m') _ (lift_condition_for_members m) global_lift_condition (t_is_divisible_by_p m) (over_morphism_component_properties o).1 (over_morphism_component_properties o).2.1 (over_morphism_component_properties o).2.2).2
  ⟨h.1, h.2.1, fun x x' => h.2.2 _ x x' e.pad.2.toIsHausdorff⟩
variable (c : φ.comp η = η.comp ψ)
include c
theorem three_way_shifted_sum (h : cell_lifting_data (.span {(p : e.v.V)}) (e.σ'.comp x) (x.comp φ)) : ∃ Y Y', (lifting_condition_teichmuller_lift_congruence a φ G x k ↔ G.map x * k = Y) ∧
    (lifting_condition_teichmuller_lift_congruence b ψ Γ (x.comp η) (g.1.map x * k) ↔ (Γ.map η * g.1).map x * k = Y') ∧ Y' = (g.1.map φ).map x * Y := by
  obtain ⟨Y, t, u⟩ := unique_teichmuller_lift m e.pad h
  have q : (x.comp φ).comp η = (x.comp η).comp ψ := congrArg x.comp c
  obtain ⟨Y', t', u'⟩ := unique_teichmuller_lift m' e.pad (x := e.σ'.comp (x.comp η)) (x' := (x.comp η).comp ψ) (q ▸ fun f => h (η f))
  have n := (lift_condition_for_members m).transition_matrix_ring_homomorphism_compat Fact.out (prime_span_is_prime (e := e) e.pad) h t (lift_condition_for_members m') (over_morphism_component_properties o).2.2 (q ▸ t')
  have z : Γ.map (x.comp η) * (g.1.map x * k) = (Γ.map η * g.1).map x * k := by rw [Matrix.map_mul, mul_assoc]; rfl
  refine ⟨_, _, ⟨fun ⟨_, s, w⟩ => u _ s ▸ w, fun w => ⟨Y, t, w⟩⟩, ⟨fun ⟨_, s, w⟩ => z ▸ u' _ s ▸ w, fun w => ⟨Y', t', z ▸ w⟩⟩, ?_⟩
  rw [Matrix.map_mul, mul_assoc, ← mul_assoc Y', ← mul_assoc _ Y]
  exact congrArg (· * _) n
theorem lifting_condition_teichmuller_lift_congruence.teichmuller_downward (n : Γ.map η * g.1 = g.1.map φ * G) (h : lifting_condition_teichmuller_lift_congruence a φ G x k) : lifting_condition_teichmuller_lift_congruence b ψ Γ (x.comp η) (g.1.map x * k) := by
  obtain ⟨Y, _, s, t, rfl⟩ := three_way_shifted_sum m m' o c (G := G) (k := k) (Γ := Γ) h.choose_spec.1.1
  rw [t, n, Matrix.map_mul, mul_assoc, s.1 h]
theorem lifting_condition_teichmuller_lift_congruence.up (u : (prod_pow_units a φ G).base_change_data p e.H e.μ ⊤) (u' : (prod_pow_units b ψ Γ).base_change_data p e.H e.μ ⊤) (n : Γ.map η * g.1 = g.1.map φ * G)
    (h : lifting_condition_teichmuller_lift_congruence b ψ Γ (x.comp η) (g.1.map x * k)) : lifting_condition_teichmuller_lift_congruence a φ G x k := by
  obtain ⟨x', w, q⟩ := e.K.congruence_lifting u (prime_span_is_prime (e := e) e.pad) u' (over_morphism_component_properties o).1 (over_morphism_component_properties o).2.1 (over_morphism_component_properties o).2.2 (x.comp φ) (e.σ'.comp (x.comp η))
    ((congrArg x.comp c : (x.comp φ).comp η = (x.comp η).comp ψ) ▸ congruent_symm h.choose_spec.1.1)
  obtain rfl := (eta_properties m m' o).2.2 _ _ (Z_satisfies_relation u.pad.2 w) q
  obtain ⟨Y, _, s, t, rfl⟩ := three_way_shifted_sum m m' o c (G := G) (k := k) (Γ := Γ) (congruent_symm w)
  rw [t, n, Matrix.map_mul, mul_assoc] at h
  exact s.2 ((map_weight_support_and_adic_conditions_3 (map_weight_support_and_adic_conditions_3 (over_morphism_component_properties o).1 φ) x).1.1.mul_left_cancel h)
theorem approximation_property_teichmuller_lift_congruence.lift_compat_map_eq (w : d.Coprime p) (v : multiplier_structure D D d α) (h : approximation_property_teichmuller_lift_congruence a φ G) (h' : approximation_property_teichmuller_lift_congruence b ψ Γ) : Γ.map η * g.1 = g.1.map φ * G := by
  obtain ⟨-, r, n, u⟩ := h
  obtain ⟨-, r', n', u'⟩ := h'
  refine group_hom_ext_on_dense m (((den m).unit_avoidance_subset (p_prime_in_ring m) n).unit_avoidance_subset (p_prime_in_ring m) (mt ((eta_properties m m' o).1 r') n')) fun x ⟨⟨⟨k, z⟩, i⟩, i'⟩ => ?_
  obtain ⟨Y, _, s, t, rfl⟩ := three_way_shifted_sum m m' o c (G := G) (k := k) (Γ := Γ) (u x k z i).choose_spec.1.1
  refine (z.gamma_in_level3_implies_L_property m).1.1.1.mul_right_cancel ((t.1 (u' _ _ (z.map m m' w v o) i')).trans ?_)
  rw [Matrix.map_mul, mul_assoc, s.1 (u x k z i)]
omit o c m m' in
theorem trivial_intertwining_iff_identity : Γ.map η * (1 : GL _ a.R).1 = (1 : GL _ a.R).1.map φ * G ↔ Γ.map η = G := by
  rw [Units.val_one, mul_one, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
omit o in
theorem approximation_property_teichmuller_lift_congruence.pull (s : bool_eq a b η) (l : Lift p φ) (h : approximation_property_teichmuller_lift_congruence b ψ Γ) : approximation_property_teichmuller_lift_congruence a φ (Γ.map η) := by
  have f := (use weight_decomposition_data.special_theta_set e.lt.1 _ _ _ h.1 _ φ η prime_in_base_ring l).2 _ ((use e.can e.lt.2.2 _ _ _ h.1 _).2.1 φ η c.symm)
  have u : (prod_pow_units a φ (Γ.map η)).base_change_data p e.H e.μ ⊤ := lift_verification_with_data m l f.1 fun i => by
    simpa only [derivation_compatibility_condition_p_adic_valuation_galois_2, prod_pow_units, RingHom.comp_apply, RingHom.id_apply, fun j => (s.1 j).1, fun j => (s.1 j).2] using f.2.1 (a.d i)
  obtain ⟨u', r, n, t⟩ := h
  exact ⟨u, η r, mt ((eta_properties m m' s.2).1 r) n, fun x k z i =>
    (t _ _ (z.map m m' (Nat.coprime_one_left p) positive_d s.2) i).up m m' s.2 c u u' (trivial_intertwining_iff_identity.2 rfl)⟩
end

variable (a φ) in
def epsilon_lift : sq_matrix e.s.N a.R := Classical.epsilon (approximation_property_teichmuller_lift_congruence a φ)
theorem lift_conjugation_transfer (ι : b.R ≃+* a.R) (l : Lift p φ) (h : ∀ f, ι (ψ f) = φ (ι f)) : Lift p ψ := fun f => by
  have := ideal_pp_map ι.symm.toRingHom (Ideal.mem_map_of_mem _ (l (ι f)))
  rw [← h] at this
  simpa using this
theorem lift_conjugation_existence (ι : b.R ≃+* a.R) (φ : a.R →+* a.R) : ∃ ψ : b.R →+* b.R, ∀ f, ι (ψ f) = φ (ι f) :=
  ⟨ι.symm.toRingHom.comp (φ.comp ι.toRingHom), fun _ => ι.apply_symm_apply _⟩
variable (e) in
def root_system_parameters : Prop := ∀ a ∈ e.𝒜 3, ∀ φ, Lift p φ → ∃ G, approximation_property_teichmuller_lift_congruence a φ G
variable (ex : root_system_parameters e) (m : a ∈ e.𝒜 M)
include ex m
theorem epsilon_lift_satisfies_predicate (l : Lift p φ) : approximation_property_teichmuller_lift_congruence a φ (epsilon_lift a φ) := by
  obtain ⟨-, b, m', j, s⟩ := e.F.tag_of M a m
  obtain ⟨ψ, h⟩ := lift_conjugation_existence j φ
  obtain ⟨Γ, u⟩ := ex b m' ψ (lift_conjugation_transfer j l h)
  exact Classical.epsilon_spec ⟨_, u.pull m m' (RingHom.ext fun f => (h f).symm) s l⟩
theorem epsilon_ratio_multiplicative (l : Lift p φ) (l' : Lift p φ') : ∃ Y, auxiliary_element_data a φ φ' Y ∧ epsilon_lift a φ' = Y * epsilon_lift a φ :=
  (unique_teichmuller_lift m prime_in_base_ring (height_of_nat_inv_le_two l l')).exists.imp fun _ t => ⟨t, (epsilon_lift_satisfies_predicate ex m l').is_lift_unique m ((epsilon_lift_satisfies_predicate ex m l).lift m l' t)⟩
theorem lift_compat_map_eq (m' : b ∈ e.𝒜 M') (w : d.Coprime p) (v : multiplier_structure D D d α) (o : Over a b η g α) (l : Lift p ψ) :
    ∃ φ, Lift p φ ∧ φ.comp η = η.comp ψ ∧ (epsilon_lift b ψ).map η * g.1 = g.1.map φ * epsilon_lift a φ :=
  ((eta_properties m m' o).2.1 ψ l).imp fun _ h => ⟨h.1, h.2, (epsilon_lift_satisfies_predicate ex m h.1).lift_compat_map_eq m m' o h.2 w v (epsilon_lift_satisfies_predicate ex m' l)⟩
omit ex in
theorem lift_exists_teichmuller_lift_congruence : ∃ φ : a.R →+* a.R, Lift p φ := (e.p_adic_norm_formula p _ _ _ Fact.out (t_is_divisible_by_p m)).2.2.2.2.1
theorem lifting_condition_teichmuller_lift_congruence.predicate_invariant_under_lift (l : Lift p φ) (l' : Lift p φ') (h : lifting_condition_teichmuller_lift_congruence a φ (epsilon_lift a φ) x k) : lifting_condition_teichmuller_lift_congruence a φ' (epsilon_lift a φ') x k :=
  let ⟨_, t, q⟩ := epsilon_ratio_multiplicative ex m l l'; q ▸ h.lift m t
theorem growth_bound_structure.predicate_from_base_condition (h : growth_bound_structure a x k) (l : Lift p φ) : lifting_condition_teichmuller_lift_congruence a φ (epsilon_lift a φ) x k := by
  have i : structure_involution_properties e fun a x k => ∀ φ, Lift p φ → lifting_condition_teichmuller_lift_congruence a φ (epsilon_lift a φ) x k := fun _ _ a m b m' η g d α w v o x k _ =>
    ⟨fun t ψ l => let ⟨φ, l', c, n⟩ := lift_compat_map_eq ex m m' w v o l; (t φ l').teichmuller_downward m m' o c n, fun t φ' l' =>
      let ⟨ψ, l⟩ := lift_exists_teichmuller_lift_congruence m'; let ⟨_, l'', c, n⟩ := lift_compat_map_eq ex m m' w v o l
      ((t ψ l).up m m' o c (epsilon_lift_satisfies_predicate ex m l'').1 (epsilon_lift_satisfies_predicate ex m' l).1 n).predicate_invariant_under_lift ex m l'' l'⟩
  obtain ⟨-, r, n, u⟩ := epsilon_lift_satisfies_predicate ex m l
  obtain ⟨x', ⟨k', o⟩, c⟩ := den m r n
  exact (predicate_equiv_base_point i m h).2 ((predicate_equiv_base_point i m o).1 fun _ l' => (u _ _ o c).predicate_invariant_under_lift ex m l l') φ l
theorem lift_commute_and_matrix_identity (f₀ : strict_weight_vanishing e.H e.μ e.G₀ ∧ IsRegular e.G₀.det) (l : Lift p φ) (f : strict_weight_vanishing e.H e.μ (epsilon_lift a φ)) (h : growth_bound_structure a x k) :
    x.comp φ = e.σ'.comp x ∧ (epsilon_lift a φ).map x * k = k.map e.σ' * e.G₀ := by
  obtain ⟨Y, t, q⟩ := h.predicate_from_base_condition ex m l
  have u := h.gamma_in_level3_implies_L_property m
  have o := (epsilon_lift_satisfies_predicate ex m l).1
  have := e.K.semitriviality_mod_p o (prime_span_is_prime (e := e) e.pad) t.1 (taylor_eval_irrelevant_extra_data t _ _) (cancel_2 (relation_mul_limit_integral_valuation (quotient_ker_map_first u.2 _) f₀.1)
    (det_mul _ e.G₀ ▸ (bounded_det_F (map_weight_support_and_adic_conditions_3 u.1 e.σ')).isRegular.mul f₀.2) (q ▸ relation_mul_limit_integral_valuation (quotient_ker_map_first f x) u.2))
  rw [← this] at t
  rw [(unique_teichmuller_lift m e.pad t.1).unique t (taylor_eval_irrelevant_extra_data (e.K.one_2 o (prime_span_is_prime (e := e) e.pad) _) _ _), one_mul] at q
  exact ⟨this.symm, q⟩
omit ex m in
theorem isunit_equiv_mod_p {z w : a.R} {u : a.Rˣ} (h : (p : a.R) ∣ z - u * w) : IsUnit (x z) ↔ IsUnit (x w) := by
  obtain ⟨t, q⟩ := h
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← IsUnit.mul_iff.trans (and_iff_right (u.isUnit.map x)),
    ← IsLocalRing.residue_ne_zero_iff_isUnit, ← map_mul, eq_add_of_sub_eq q, map_add, map_add, map_mul x, map_mul, map_natCast x,
    (IsLocalRing.residue_eq_zero_iff _).2 (p_is_nonunit (e := e)), zero_mul, zero_add]
theorem isunit_equiv_across_lifts (m' : b ∈ e.𝒜 M') (w : d.Coprime p) (v : multiplier_structure D D d α) (o : Over a b η g α) (l : Lift p φ) (l' : Lift p ψ) :
    IsUnit (x (restricted_submatrix_determinant e.H e.μ (epsilon_lift a φ))) ↔ IsUnit (x (η (restricted_submatrix_determinant e.H e.μ (epsilon_lift b ψ)))) := by
  obtain ⟨φ', l₁, c, n⟩ := lift_compat_map_eq ex m m' w v o l'
  obtain ⟨Y, t, q⟩ := epsilon_ratio_multiplicative ex m l₁ l
  have c1 := use e.can e.lt.2.2 _ _ _ (epsilon_lift_satisfies_predicate ex m' l').1 a.R
  obtain ⟨-, _, u⟩ := c1.2.2.1 φ' η _ _ _ prime_in_base_ring l₁ (c1.2.1 φ' η c.symm) (epsilon_lift_satisfies_predicate ex m l₁).1.wn (over_morphism_component_properties o).1 (over_morphism_component_properties o).2.1 n
  obtain ⟨-, _, u'⟩ := (use e.can e.lt.2.2 _ _ _ (epsilon_lift_satisfies_predicate ex m l₁).1 a.R).2.2.1 φ (.id _) _ _ 1 prime_in_base_ring l ⟨Y, taylor_eval_irrelevant_extra_data t _ _, q⟩
    (epsilon_lift_satisfies_predicate ex m l).1.wn one_weight_support_and_adic_conditions one_satisfies_congruence (by rw [commutes_with_all_tovs, mul_one, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]; rfl)
  exact (isunit_equiv_mod_p u').trans (isunit_equiv_mod_p u)
omit ex m in
theorem det_equals : (of fun i j : {c // e.s.w c = 2} => G i.1 j.1).det = restricted_submatrix_determinant e.H e.μ G :=
  det_submatrix_equiv_self (Equiv.subtypeEquivRight fun i => by
    have := e.hH.2.2 i
    rw [Fin.ext_iff]
    change _ = 2 ↔ _
    omega) (G.submatrix (fun i : {i // e.H.wt i ⬝ᵥ e.μ = 1} => i.1) fun i => i.1)
theorem epsilon_lift_property (l : Lift p φ) : matrix_degree_bounded.epsilon_lift a φ (epsilon_lift a φ) := by
  have o := (epsilon_lift_satisfies_predicate ex m l).1
  obtain ⟨g, u, q⟩ := o.wn
  replace q : epsilon_lift a φ = _ := q
  refine ⟨fun i => (e.hH.2.1 ▸ o.flat i :), fun z => ?_, u.1.1.unit, diagonal_matrix_identity (e := e) a.R ▸ q⟩
  rw [q, ← e.hH.2.1, mul_assoc, u.1.2, ← mul_assoc, ← smul_mul_assoc,
    (e.K.h_mu_property _ _ a.exists_compl_x (Ideal.mem_span_singleton_self _)).scalar_mul_ad_commute, mulVec_mulVec, mul_assoc]
theorem epsilon_difference_divisibility (l : Lift p φ) (l' : Lift p φ') (q : (Fin e.s.m → ℕ) → a.R)
    (h : ∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) (k : ℕ) : ∀ᶠ n in Filter.atTop,
      ∃ Q : sq_matrix e.s.N a.R, epsilon_lift a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (matrix_degree_bounded.cons_vector a (matrix_degree_bounded.product_eval I)).map φ) * epsilon_lift a φ =
        p ^ k • Q := by
  obtain ⟨Y, ⟨-, q', h', t⟩, w⟩ := epsilon_ratio_multiplicative ex m l l'
  obtain rfl : q = q' := funext fun I => (weight_decomposition_data.lie_ideal_is_full Fact.out (prime_span_is_prime (e := e) prime_in_base_ring)).eq_of_forall_mul_equiv
    (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _) ((h I).trans (h' I).symm)
  have j : cons_vector e.H (prod_pow_units a (.id _) 0) = matrix_degree_bounded.cons_vector a := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [cons_vector, ih, e.hH.2.1]; rfl
  refine (t k).mono fun n s => ?_
  simp only [j, algebraic_group_decomposition.comparison_condition, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at s
  choose Z z using s
  refine ⟨of Z * epsilon_lift a φ, ?_⟩
  rw [w, ← sub_mul, ← smul_mul_assoc]
  exact congrArg (· * _) (Matrix.ext fun i j => (z i j).trans (by simp))
theorem lift_factorization_existence (l : Lift p φ) (o : a.is_pull_family x y E) (h : IsUnit (x (restricted_submatrix_determinant e.H e.μ (epsilon_lift a φ)))) : ∃ b ∈ e.𝒜 M, ∃ η c x' φ',
    Over b a η c 1 ∧ (∃ E', b.is_pull_family x' y E') ∧ RingHom.comp x' η = x ∧ Lift p φ' ∧ matrix_degree_bounded.strict_weight_vanishing (epsilon_lift b φ') := by
  obtain ⟨b, m', η, s⟩ := e.F.loc M a m _ fun u => p_is_nonunit (isUnit_of_dvd_unit (map_natCast x p ▸ map_dvd x u) h)
  obtain ⟨x', rfl, -⟩ := s.2.2.2.2.2 _ x e.pad.2 h
  obtain ⟨ψ, l', -, n⟩ := lift_compat_map_eq ex m' m (Nat.coprime_one_left p) positive_d s.1.2 l
  obtain ⟨ψ', ⟨l₁, _, ⟨Y, t, rfl⟩, f⟩, -⟩ := (use e.can e.lt.2.2 _ _ _ (epsilon_lift_satisfies_predicate ex m' l').1 a.R).2.2.2.2 (by
    have := s.2.1
    rw [restricted_submatrix_determinant, RingHom.map_det] at this
    exact show IsUnit (restricted_submatrix_determinant e.H e.μ (epsilon_lift b ψ)) from trivial_intertwining_iff_identity.1 n ▸ this)
  exact ⟨b, m', η, 1, x', ψ', s.1.2, ⟨E, s.2.2.2.2.1 _ _ _ o⟩, rfl, l₁,
    galois_equiv_iff.2 (((epsilon_lift_satisfies_predicate ex m' l').lift m' l₁ (taylor_eval_irrelevant_extra_data t _ _)).is_lift_unique m' (epsilon_lift_satisfies_predicate ex m' l₁) ▸ f)⟩
theorem lift_map_ring_equiv_compat {b : refined_local_solution_data e.v C e.s M} {c : refined_local_solution_data e.v C e.s 3} (m' : b ∈ e.𝒜 M) (m'' : c ∈ e.𝒜 3) (ι : b.R ≃+* a.R) (j : c.R ≃+* b.R)
    (s : bool_eq b c j.toRingHom) (s' : bool_eq a c (j.trans ι).toRingHom) {ψ} (l : Lift p φ) (h : ∀ f, ι (ψ f) = φ (ι f)) :
    (epsilon_lift b ψ).map ι = epsilon_lift a φ := by
  obtain ⟨χ, u⟩ := lift_conjugation_existence j ψ
  have l' := lift_conjugation_transfer ι l h
  have t := epsilon_lift_satisfies_predicate ex m'' (lift_conjugation_transfer j l' u)
  rw [(epsilon_lift_satisfies_predicate ex m' l').is_lift_unique m' (t.pull m' m'' (RingHom.ext fun f => (u f).symm) s l'),
    (epsilon_lift_satisfies_predicate ex m l).is_lift_unique m (t.pull m m'' (RingHom.ext fun f => ((congrArg ι (u f)).trans (h _)).symm) s' l)]
  rfl

end almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification.N
